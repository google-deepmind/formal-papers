module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerRoots

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.LocalExtr.Rolle

/-!
# Smoothness of Kummer Root Branches and First-Parameter Roots

This module completes the real branch theory of positive spatial roots `Real.kummerPosRoot` and
constructs the countably infinite negative first-parameter root branches `Real.kummerParamRoot` of
Kummer's confluent hypergeometric function `Real.kummerM a b z` (`0 < b`, `0 < z`), proved under
standard Lean axioms:

1. **Joint `C^∞` smoothness, `a`-monotonicity, and boundary limits of `Real.kummerPosRoot`**:
   joint `ContDiffOn ℝ ∞` regularity of `(a, b) ↦ kummerPosRoot a b m` on
   `{p : ℝ × ℝ | p.1 < -(m - 1) ∧ 0 < p.2}`, strict positivity of `∂_a z_m(a, b)`, strict
   monotonicity in `a`, divergence `z_m(a, b) → +∞` as `a → (-(m - 1))⁻`, and Bessel confluence
   vanishing `z_m(a, b) → 0` as `a → -∞`.
2. **Countably infinite parameter root branches `Real.kummerParamRoot`**:
   for `0 < b`, `1 ≤ m`, and `0 < z`, the `m`-th negative root `a_m(b, z)` of `a ↦ kummerM a b z`,
   satisfying `a_m(b, z) < -(m - 1) ≤ 0`, exact inverse duality with `a ↦ kummerPosRoot a b m`,
   strict anti-monotonicity `a_1(b, z) > a_2(b, z) > ⋯`, exhaustive characterization of all real
   roots of `a ↦ kummerM a b z`, uniqueness of strictly decreasing enumerations, alternating signs
   of `∂_a kummerM`, joint `C^∞` smoothness on `(0, ∞)²`, positive `z`-derivative and strict
   `z`-monotonicity, asymptotic limits `a_m(b, z) → -(m - 1)` as `z → +∞` and `a_m(b, z) → -∞` as
   `z → 0⁺`, strict anti-monotonicity of `b ↦ a_1(b, z)`, and the witness `a_1(b, b) = -1`.

## Main declarations

* `Real.contDiffOn_kummerPosRoot`, `Real.continuousOn_kummerPosRoot`,
  `Real.deriv_kummerPosRoot_pos`, `Real.kummerPosRoot_strictMono_left`,
  `Real.tendsto_kummerPosRoot_atTop`, `Real.tendsto_kummerPosRoot_atBot`.
* `Real.exists_kummerPosRoot_eq`, `Real.kummerParamRoot`, `Real.kummerParamRoot_def`,
  `Real.kummerParamRoot_lt_neg_sub_one`, `Real.kummerParamRoot_neg`,
  `Real.kummerPosRoot_kummerParamRoot`, `Real.kummerM_kummerParamRoot`,
  `Real.kummerParamRoot_eq_iff_kummerPosRoot_eq`, `Real.kummerParamRoot_kummerPosRoot`,
  `Real.kummerParamRoot_strictAnti_index`, `Real.kummerM_eq_zero_iff_exists_kummerParamRoot`,
  `Real.eq_kummerParamRoot_of_strictAnti`, `Real.sign_deriv_kummerM_param_kummerParamRoot`.
* `Real.contDiffOn_kummerParamRoot`, `Real.continuousOn_kummerParamRoot`,
  `Real.kummerParamRoot_strictMono_right`, `Real.deriv_kummerParamRoot_pos`,
  `Real.tendsto_kummerParamRoot_atTop`, `Real.tendsto_kummerParamRoot_nhdsGT_zero`,
  `Real.kummerParamRoot_one_strictAnti_left`, `Real.kummerParamRoot_self_one`.

## References

* Matthias Baur, Timo Weidl, *Eigenvalues of the magnetic Dirichlet Laplacian with constant
  magnetic field on disks in the strong field limit*, arXiv:2402.01474 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff Interval Nat

namespace Real

private lemma add_natCast_ne_zero_of_pos' {b : ℝ} (hb : 0 < b) (n : ℕ) : b + n ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma isOpen_posRootDom (m : ℕ) :
    IsOpen {p : ℝ × ℝ | p.1 < -((m : ℝ) - 1) ∧ 0 < p.2} :=
  (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd)

private lemma isOpen_paramRootDom : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

private lemma eq_of_filter_le_card_eq {Z : Finset ℝ} {x y : ℝ} (hx : x ∈ Z) (hy : y ∈ Z)
    (hcard : (Z.filter (· ≤ x)).card = (Z.filter (· ≤ y)).card) : x = y := by
  rcases le_total x y with hle | hge
  · have heq : Z.filter (· ≤ x) = Z.filter (· ≤ y) := Finset.eq_of_subset_of_card_le
      (fun z hz ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hle⟩) hcard.ge
    have hy_in : y ∈ Z.filter (· ≤ y) := Finset.mem_filter.mpr ⟨hy, le_rfl⟩
    rw [← heq] at hy_in
    exact le_antisymm hle (Finset.mem_filter.mp hy_in).2
  · have heq : Z.filter (· ≤ y) = Z.filter (· ≤ x) := Finset.eq_of_subset_of_card_le
      (fun z hz ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hge⟩) hcard.le
    have hx_in : x ∈ Z.filter (· ≤ x) := Finset.mem_filter.mpr ⟨hx, le_rfl⟩
    rw [← heq] at hx_in
    exact le_antisymm (Finset.mem_filter.mp hx_in).2 hge

/-! ### 1. Smoothness, `a`-Monotonicity, and Boundary Limits of `Real.kummerPosRoot` -/

private lemma exists_contDiffAt_implicit_root {F : (ℝ × ℝ) × ℝ → ℝ} {q₀ : ℝ × ℝ} {z₀ : ℝ}
    (hF : ContDiffAt ℝ ∞ F (q₀, z₀)) (hroot : F (q₀, z₀) = 0)
    (hdz : deriv (fun z ↦ F (q₀, z)) z₀ ≠ 0) :
    ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g q₀ ∧ g q₀ = z₀ ∧
      ∃ δ > 0, ∃ ε > 0, ∀ q ∈ Metric.ball q₀ δ,
        g q ∈ Ioo (z₀ - ε) (z₀ + ε) ∧
        (∀ z ∈ Ioo (z₀ - ε) (z₀ + ε), F (q, z) = 0 ↔ z = g q) := by
  set c : ℝ := deriv (fun z ↦ F (q₀, z)) z₀
  have hF_diff : DifferentiableAt ℝ F (q₀, z₀) := hF.differentiableAt (by simp)
  let D : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := fderiv ℝ F (q₀, z₀)
  let L₁ : ℝ × ℝ →L[ℝ] ℝ := D.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
  have hD_snd : ∀ dz : ℝ, D (0, dz) = c * dz := fun dz ↦ by
    have hcomp : HasDerivAt (fun z ↦ F (q₀, z)) (D (0, 1)) z₀ :=
      hF_diff.hasFDerivAt.comp_hasDerivAt z₀ ((hasDerivAt_const z₀ q₀).prodMk (hasDerivAt_id z₀))
    have hsmul : ((0 : ℝ × ℝ), dz) = dz • ((0 : ℝ × ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsmul, map_smul, hcomp.deriv.symm, smul_eq_mul, mul_comm]
  have hD_decomp : ∀ v : (ℝ × ℝ) × ℝ, D v = L₁ v.1 + c * v.2 := fun v ↦ by
    conv_lhs => rw [show v = (v.1, 0) + (0, v.2) by ext <;> simp]
    rw [map_add, hD_snd]; rfl
  let Φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun x ↦ (x.1, F x)
  let Φ₁ : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod D
  let Φ₂ : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod
      (c⁻¹ • (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ -
        L₁.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)))
  let Φ'_equiv : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
    ContinuousLinearEquiv.ofContinuousLinearMap Φ₁ Φ₂
      (ContinuousLinearMap.ext fun w ↦ Prod.ext rfl (by
        change D (w.1, c⁻¹ * (w.2 - L₁ w.1)) = w.2
        rw [hD_decomp]; dsimp
        rw [← mul_assoc, mul_inv_cancel₀ hdz, one_mul, add_sub_cancel]))
      (ContinuousLinearMap.ext fun v ↦ by ext <;> simp [Φ₁, Φ₂, hD_decomp, hdz])
  have hΦ_cd : ContDiffAt ℝ ∞ Φ (q₀, z₀) := contDiffAt_fst.prodMk hF
  have hΦ_fderiv : HasFDerivAt Φ (Φ'_equiv : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ)) (q₀, z₀) :=
    (hasFDerivAt_fst.prodMk hF_diff.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ Prod.ext rfl rfl)
  let e := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_fderiv (by simp)
  let Ψ := hΦ_cd.localInverse hΦ_fderiv (by simp)
  have h0 : Φ (q₀, z₀) = (q₀, 0) := by simp [Φ, hroot]
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ (q₀, 0) := by
    simpa only [h0] using hΦ_cd.to_localInverse hΦ_fderiv (by simp)
  let g : ℝ × ℝ → ℝ := fun q ↦ (Ψ (q, 0)).2
  have hg_cd : ContDiffAt ℝ ∞ g q₀ :=
    contDiffAt_snd.comp q₀ (hΨ_cd.comp q₀ (contDiffAt_id.prodMk contDiffAt_const))
  have hg_q₀ : g q₀ = z₀ := by
    have hl := hΦ_cd.localInverse_apply_image hΦ_fderiv (by simp)
    rw [h0] at hl; exact congrArg Prod.snd hl
  obtain ⟨u, hu_nhds, v, hv_nhds, huv_sub⟩ := mem_nhds_prod_iff.mp
    (e.open_source.mem_nhds (hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_fderiv (by simp)))
  obtain ⟨δ₁, hδ₁, hball_u⟩ := Metric.mem_nhds_iff.mp hu_nhds
  obtain ⟨ε₁, hε₁, hball_v⟩ := Metric.mem_nhds_iff.mp hv_nhds
  have hIoo_v : Ioo (z₀ - ε₁) (z₀ + ε₁) ⊆ v := fun z hz ↦ hball_v (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
  have hmem_tgt : (q₀, (0 : ℝ)) ∈ e.target := by
    simpa only [h0] using hΦ_cd.image_mem_toOpenPartialHomeomorph_target hΦ_fderiv (by simp)
  have hpre_tgt : (fun q : ℝ × ℝ ↦ (q, (0 : ℝ))) ⁻¹' e.target ∈ 𝓝 q₀ :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds hmem_tgt)
  have hg_in_Ioo : g ⁻¹' Ioo (z₀ - ε₁) (z₀ + ε₁) ∈ 𝓝 q₀ :=
    hg_cd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith [hg_q₀]) (by linarith [hg_q₀]))
  obtain ⟨δ₂, hδ₂, hball_tgt⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre_tgt hg_in_Ioo)
  refine ⟨g, hg_cd, hg_q₀, min δ₁ δ₂, lt_min hδ₁ hδ₂, ε₁, hε₁, fun q hq ↦ ?_⟩
  have hq₁ := Metric.ball_subset_ball (min_le_left _ _) hq
  have hq₂ := hball_tgt (Metric.ball_subset_ball (min_le_right _ _) hq)
  have hΨ_eq : Ψ (q, 0) = e.symm (q, 0) := rfl
  have hright : Φ (Ψ (q, 0)) = (q, 0) := hΨ_eq ▸ e.right_inv hq₂.1
  have hΨ_eta : Ψ (q, 0) = (q, g q) :=
    Prod.ext_iff.mpr ⟨by simpa [Φ] using congrArg Prod.fst hright, rfl⟩
  have hFg : F (q, g q) = 0 := by simpa [Φ, hΨ_eta] using congrArg Prod.snd hright
  refine ⟨hq₂.2, fun z hz ↦ ⟨fun hFz ↦ ?_, fun hzg ↦ hzg ▸ hFg⟩⟩
  have hqz_src : (q, z) ∈ e.source := huv_sub ⟨hball_u hq₁, hIoo_v hz⟩
  have hqg_src : (q, g q) ∈ e.source := hΨ_eta ▸ hΨ_eq ▸ e.map_target hq₂.1
  exact (Prod.mk.inj (e.injOn hqz_src hqg_src (by change Φ _ = Φ _; simp [Φ, hFz, hFg]))).2

private lemma exists_sep_radius_kummerPosRoot {m : ℕ} (hm : 1 ≤ m) {q₀ : ℝ × ℝ}
    (ha₀ : q₀.1 < -((m : ℝ) - 1)) (hb₀ : 0 < q₀.2) (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    let r₀ : Fin m → ℝ := fun j ↦ kummerPosRoot q₀.1 q₀.2 (j.val + 1)
    ∃ η > 0, (∀ z ∈ Ioc (r₀ ⟨m - 1, by omega⟩) (r₀ ⟨m - 1, by omega⟩ + η),
        kummerM q₀.1 q₀.2 z ≠ 0) ∧
      η < r₀ ⟨0, by omega⟩ / 2 ∧ (∀ j : Fin m, η < ε j) ∧
      (∀ j₁ j₂ : Fin m, j₁ < j₂ → 2 * η < r₀ j₂ - r₀ j₁) := by
  intro r₀
  have hr₀_pos : ∀ j : Fin m, 0 < r₀ j := fun j ↦ kummerPosRoot_pos (by omega)
    (by have : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega); linarith) hb₀
  have hr₀_mono : StrictMono r₀ := fun j₁ j₂ hlt ↦ kummerPosRoot_strictMono_index (by omega)
    (by have : j₁.val < j₂.val := hlt; omega)
    (by have : ((j₂.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega); linarith) hb₀
  set rm : ℝ := r₀ ⟨m - 1, by omega⟩
  have hfin₀ := finite_posZeros_kummerM q₀.1 hb₀
  let Z_gt : Finset ℝ := hfin₀.toFinset.filter (rm < ·)
  have hex_sep : ∃ η_top > 0, ∀ z ∈ Ioc rm (rm + η_top), kummerM q₀.1 q₀.2 z ≠ 0 := by
    by_cases hne : Z_gt.Nonempty
    · have hgt : rm < Z_gt.min' hne := (Finset.mem_filter.mp (Finset.min'_mem Z_gt hne)).2
      refine ⟨(Z_gt.min' hne - rm) / 2, half_pos (sub_pos.mpr hgt), fun z hz h0 ↦ ?_⟩
      have hz_mem : z ∈ Z_gt := Finset.mem_filter.mpr
        ⟨hfin₀.mem_toFinset.mpr ⟨(hr₀_pos ⟨m - 1, by omega⟩).trans hz.1, h0⟩, hz.1⟩
      linarith [Finset.min'_le Z_gt z hz_mem, hz.2]
    · refine ⟨1, zero_lt_one, fun z hz h0 ↦ hne ⟨z, Finset.mem_filter.mpr
        ⟨hfin₀.mem_toFinset.mpr ⟨(hr₀_pos ⟨m - 1, by omega⟩).trans hz.1, h0⟩, hz.1⟩⟩⟩
  obtain ⟨η_top, hη_top, hno_above⟩ := hex_sep
  let S₁ : Finset ℝ := Finset.univ.image fun j : Fin m ↦ ε j / 2
  let S₂ : Finset ℝ := (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).image
    fun p ↦ (r₀ p.2 - r₀ p.1) / 3
  let S : Finset ℝ := insert η_top (insert (r₀ ⟨0, by omega⟩ / 3) (S₁ ∪ S₂))
  have hS_pos : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact hη_top
    rcases Finset.mem_insert.mp hx with rfl | hx; · linarith [hr₀_pos ⟨0, by omega⟩]
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact half_pos (hε j)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      linarith [hr₀_mono (Finset.mem_filter.mp hp).2]
  set η := S.min' (Finset.insert_nonempty _ _)
  have hη_le_top : η ≤ η_top := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨η, hS_pos η (Finset.min'_mem _ _),
    fun z hz ↦ hno_above z ⟨hz.1, by linarith [hz.2]⟩, ?_, fun j ↦ ?_, fun j₁ j₂ hlt ↦ ?_⟩
  · linarith [Finset.min'_le S (r₀ ⟨0, by omega⟩ / 3)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hr₀_pos ⟨0, by omega⟩]
  · linarith [Finset.min'_le S (ε j / 2) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))), hε j]
  · linarith [Finset.min'_le S ((r₀ j₂ - r₀ j₁) / 3) (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (j₁, j₂), hlt⟩))))), hr₀_mono hlt]

/-- Joint `C^∞` smoothness of `(a, b) ↦ Real.kummerPosRoot a b m` (`1 ≤ m`) on the open domain
`{p : ℝ × ℝ | p.1 < -((m : ℝ) - 1) ∧ 0 < p.2}`. -/
theorem contDiffOn_kummerPosRoot {m : ℕ} (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ kummerPosRoot p.1 p.2 m)
      {p : ℝ × ℝ | p.1 < -((m : ℝ) - 1) ∧ 0 < p.2} := by
  rw [(isOpen_posRootDom m).contDiffOn_iff]
  intro q₀ ⟨ha₀, hb₀⟩
  let r₀ : Fin m → ℝ := fun j ↦ kummerPosRoot q₀.1 q₀.2 (j.val + 1)
  have hr₀_adm : ∀ j : Fin m, q₀.1 < -(((j.val + 1 : ℕ) : ℝ) - 1) := fun j ↦ by
    have : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega); linarith
  have hr₀_pos : ∀ j : Fin m, 0 < r₀ j := fun j ↦ kummerPosRoot_pos (by omega) (hr₀_adm j) hb₀
  have hr₀_mono : StrictMono r₀ := fun j₁ j₂ hlt ↦ kummerPosRoot_strictMono_index (by omega)
    (by have : j₁.val < j₂.val := hlt; omega) (hr₀_adm j₂) hb₀
  let F : (ℝ × ℝ) × ℝ → ℝ := fun x ↦ kummerM x.1.1 x.1.2 x.2
  have hF_cd : ∀ z : ℝ, ContDiffAt ℝ ∞ F (q₀, z) := fun z ↦ by
    have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
      isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
    exact (contDiffOn_kummerM_uncurry.contDiffAt (x := (q₀.1, q₀.2, z))
      (hopen.mem_nhds hb₀)).comp (q₀, z) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk
      ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
  have hloc : ∀ j : Fin m, ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g q₀ ∧ g q₀ = r₀ j ∧
      ∃ δ > 0, ∃ ε > 0, ∀ q ∈ Metric.ball q₀ δ, g q ∈ Ioo (r₀ j - ε) (r₀ j + ε) ∧
        (∀ z ∈ Ioo (r₀ j - ε) (r₀ j + ε), kummerM q.1 q.2 z = 0 ↔ z = g q) := fun j ↦
    exists_contDiffAt_implicit_root (hF_cd (r₀ j))
      (kummerM_kummerPosRoot (by omega) (hr₀_adm j) hb₀)
      (deriv_kummerM_kummerPosRoot_ne_zero (by omega) (hr₀_adm j) hb₀)
  choose g hg_cd hg_q₀ δ hδ ε hε hg_spec using hloc
  obtain ⟨η, hη, hno_above, hη_r0, hη_ε, hη_gap⟩ :=
    exists_sep_radius_kummerPosRoot hm ha₀ hb₀ ε hε
  set rm : ℝ := r₀ ⟨m - 1, by omega⟩
  let K : Set ℝ := Icc 0 (rm + η) \ ⋃ j : Fin m, Ioo (r₀ j - η) (r₀ j + η)
  have hK_compact : IsCompact K := isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_Ioo)
  have hK_no_zero : ∀ z ∈ K, kummerM q₀.1 q₀.2 z ≠ 0 := fun z hz h0 ↦ by
    rcases eq_or_lt_of_le hz.1.1 with rfl | hz_pos
    · simp at h0
    · rcases lt_or_ge rm z with hgt | hle
      · exact hno_above z ⟨hgt, hz.1.2⟩ h0
      · obtain ⟨k, hk1, hk_lt, hzk⟩ :=
          (kummerM_eq_zero_iff_exists_kummerPosRoot q₀.1 hb₀ hz_pos).mp h0
        have hk_le : k ≤ m := by
          by_contra hk_gt; push Not at hk_gt
          have : rm < kummerPosRoot q₀.1 q₀.2 k := by
            dsimp [rm, r₀]; rw [show m - 1 + 1 = m by omega]
            exact kummerPosRoot_strictMono_index hm hk_gt hk_lt hb₀
          linarith
        have hzr : z = r₀ ⟨k - 1, by omega⟩ := by
          dsimp [r₀]; rw [show k - 1 + 1 = k by omega]; exact hzk
        exact hz.2 (mem_iUnion.mpr ⟨⟨k - 1, by omega⟩, by rw [hzr]; constructor <;> linarith⟩)
  let B₀ : Set (ℝ × ℝ) := Metric.closedBall q₀ (q₀.2 / 2)
  have hB₀_pos : ∀ q ∈ B₀, 0 < q.2 := fun q hq ↦ by
    have hd := (le_max_right |q.1 - q₀.1| |q.2 - q₀.2|).trans (Metric.mem_closedBall.mp hq)
    linarith [abs_le.mp hd]
  have hF_cont_BK : ContinuousOn F (B₀ ×ˢ K) :=
    (contDiffOn_kummerM_uncurry.comp
      (show ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × ℝ ↦ (x.1.1, x.1.2, x.2)) by fun_prop).contDiffOn
      fun x (hx : x ∈ B₀ ×ˢ K) ↦ hB₀_pos x.1 hx.1).continuousOn
  let G : ↥(B₀ ×ˢ K) → ℝ := fun x ↦ F x.val
  have hG_cont : Continuous G := hF_cont_BK.comp_continuous continuous_subtypeVal fun x ↦ x.property
  have _ : CompactSpace ↥(B₀ ×ˢ K) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall _ _).prod hK_compact)
  let P_bad : Set (ℝ × ℝ) := (fun x : ↥(B₀ ×ˢ K) ↦ x.val.1) '' (G ⁻¹' {0})
  have hP_compact : IsCompact P_bad :=
    (isClosed_singleton.preimage hG_cont).isCompact.image
      (continuous_fst.comp continuous_subtypeVal)
  have hq₀_not_bad : q₀ ∉ P_bad := fun ⟨⟨⟨q, z⟩, hqz⟩, hz0, hqq₀⟩ ↦ by
    have hF0 : F (q, z) = 0 := hz0
    dsimp at hqq₀; rw [hqq₀] at hF0; exact hK_no_zero z hqz.2 hF0
  have hgood_K : B₀ ∩ P_badᶜ ∈ 𝓝 q₀ :=
    Filter.inter_mem (Metric.closedBall_mem_nhds q₀ (half_pos hb₀))
      (hP_compact.isClosed.compl_mem_nhds hq₀_not_bad)
  have hall_δ : (⋂ j : Fin m, Metric.ball q₀ (δ j)) ∈ 𝓝 q₀ :=
    Filter.iInter_mem.mpr fun j ↦ Metric.ball_mem_nhds q₀ (hδ j)
  have hall_η : (⋂ j : Fin m, g j ⁻¹' Ioo (r₀ j - η) (r₀ j + η)) ∈ 𝓝 q₀ :=
    Filter.iInter_mem.mpr fun j ↦ (hg_cd j).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith [hg_q₀ j]) (by linarith [hg_q₀ j]))
  refine ((hg_cd ⟨m - 1, by omega⟩).congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_posRootDom m).mem_nhds ⟨ha₀, hb₀⟩, hgood_K, hall_δ, hall_η]
    with q hqU hqK hqδ hqη
  have hq_δ : ∀ j : Fin m, q ∈ Metric.ball q₀ (δ j) := mem_iInter.mp hqδ
  have hq_η : ∀ j : Fin m, g j q ∈ Ioo (r₀ j - η) (r₀ j + η) := mem_iInter.mp hqη
  have hg_pos : ∀ j : Fin m, 0 < g j q := fun j ↦ by
    have := hr₀_mono.monotone
      (show (⟨0, by omega⟩ : Fin m) ≤ j from Fin.mk_le_mk.mpr (Nat.zero_le _))
    linarith [hr₀_pos ⟨0, by omega⟩, hη_r0, (hq_η j).1]
  have hg_root : ∀ j : Fin m, kummerM q.1 q.2 (g j q) = 0 := fun j ↦
    ((hg_spec j q (hq_δ j)).2 (g j q) (Ioo_subset_Ioo (by linarith [hη_ε j])
      (by linarith [hη_ε j]) (hq_η j))).mpr rfl
  have hg_mono : StrictMono (fun j : Fin m ↦ g j q) := fun j₁ j₂ hlt ↦ by
    linarith [hη_gap j₁ j₂ hlt, (hq_η j₁).2, (hq_η j₂).1]
  have honly_g : ∀ z ∈ Ioc 0 (rm + η), kummerM q.1 q.2 z = 0 → ∃ j : Fin m, z = g j q := by
    intro z hz h0
    by_cases hzK : z ∈ K
    · exact False.elim (hqK.2 ⟨⟨(q, z), ⟨hqK.1, hzK⟩⟩, h0, rfl⟩)
    · have hnot : ¬(z ∈ Icc 0 (rm + η) ∧ z ∉ ⋃ j : Fin m, Ioo (r₀ j - η) (r₀ j + η)) := hzK
      push Not at hnot
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hnot ⟨hz.1.le, hz.2⟩)
      exact ⟨j, ((hg_spec j q (hq_δ j)).2 z
        (Ioo_subset_Ioo (by linarith [hη_ε j]) (by linarith [hη_ε j]) hj)).mp h0⟩
  have hfin_q := finite_posZeros_kummerM q.1 hqU.2
  let Zq := hfin_q.toFinset
  let Gm : Finset ℝ := Finset.univ.image fun j : Fin m ↦ g j q
  set gm_top := g ⟨m - 1, by omega⟩ q
  have hGm_eq : Gm = Zq.filter (· ≤ gm_top) := by
    ext z; simp only [Finset.mem_filter]
    refine ⟨fun hz ↦ ?_, fun ⟨hzZ, hz_le⟩ ↦ ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨hfin_q.mem_toFinset.mpr ⟨hg_pos j, hg_root j⟩,
        hg_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
    · have hm_z := hfin_q.mem_toFinset.mp hzZ
      obtain ⟨j, rfl⟩ := honly_g z ⟨hm_z.1, hz_le.trans (hq_η ⟨m - 1, by omega⟩).2.le⟩ hm_z.2
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  let Km : Finset ℝ := Finset.univ.image fun j : Fin m ↦ kummerPosRoot q.1 q.2 (j.val + 1)
  have hKm_mono : StrictMono (fun j : Fin m ↦ kummerPosRoot q.1 q.2 (j.val + 1)) :=
    fun j₁ j₂ hlt ↦ kummerPosRoot_strictMono_index (by omega)
      (by have : j₁.val < j₂.val := hlt; omega)
      (by have : ((j₂.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega); linarith [hqU.1])
      hqU.2
  set km_top := kummerPosRoot q.1 q.2 m
  have hKm_eq : Km = Zq.filter (· ≤ km_top) := by
    ext z; simp only [Finset.mem_filter]
    refine ⟨fun hz ↦ ?_, fun ⟨hzZ, hz_le⟩ ↦ ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      have hj_adm : q.1 < -(((j.val + 1 : ℕ) : ℝ) - 1) := by
        have : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega); linarith [hqU.1]
      refine ⟨hfin_q.mem_toFinset.mpr ⟨kummerPosRoot_pos (by omega) hj_adm hqU.2,
        kummerM_kummerPosRoot (by omega) hj_adm hqU.2⟩, ?_⟩
      have heq_m : kummerPosRoot q.1 q.2 ((⟨m - 1, by omega⟩ : Fin m).val + 1) = km_top := by
        dsimp [km_top]; rw [show m - 1 + 1 = m by omega]
      rw [← heq_m]; exact hKm_mono.monotone (Fin.mk_le_mk.mpr (by omega))
    · have hm_z := hfin_q.mem_toFinset.mp hzZ
      obtain ⟨k, hk1, hk_lt, rfl⟩ :=
        (kummerM_eq_zero_iff_exists_kummerPosRoot q.1 hqU.2 hm_z.1).mp hm_z.2
      have hk_le : k ≤ m := by
        by_contra hk_gt; push Not at hk_gt
        linarith [kummerPosRoot_strictMono_index hm hk_gt hk_lt hqU.2]
      rw [Finset.mem_image]
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; rw [show k - 1 + 1 = k by omega]⟩
  refine (eq_of_filter_le_card_eq (x := gm_top) (y := km_top)
    (hfin_q.mem_toFinset.mpr ⟨hg_pos ⟨m - 1, by omega⟩, hg_root ⟨m - 1, by omega⟩⟩)
    (hfin_q.mem_toFinset.mpr
      ⟨kummerPosRoot_pos hm hqU.1 hqU.2, kummerM_kummerPosRoot hm hqU.1 hqU.2⟩) ?_).symm
  rw [← hGm_eq, ← hKm_eq, Finset.card_image_of_injective _ hg_mono.injective,
    Finset.card_image_of_injective _ hKm_mono.injective]

/-- Joint continuity of `(a, b) ↦ Real.kummerPosRoot a b m` (`1 ≤ m`) on
`{p : ℝ × ℝ | p.1 < -((m : ℝ) - 1) ∧ 0 < p.2}`. -/
theorem continuousOn_kummerPosRoot {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ kummerPosRoot p.1 p.2 m)
      {p : ℝ × ℝ | p.1 < -((m : ℝ) - 1) ∧ 0 < p.2} :=
  (contDiffOn_kummerPosRoot hm).continuousOn

/-- Strict positivity of the `a`-derivative of `Real.kummerPosRoot`: for `1 ≤ m`,
`a < -((m : ℝ) - 1)`, and `0 < b`, `0 < deriv (fun a' ↦ Real.kummerPosRoot a' b m) a`. -/
theorem deriv_kummerPosRoot_pos {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : a < -((m : ℝ) - 1))
    (hb : 0 < b) :
    0 < deriv (fun a' ↦ kummerPosRoot a' b m) a := by
  let r : ℝ → ℝ := fun a' ↦ kummerPosRoot a' b m
  have hr_cd : ContDiffAt ℝ ∞ r a :=
    ((contDiffOn_kummerPosRoot hm).contDiffAt ((isOpen_posRootDom m).mem_nhds ⟨ha, hb⟩)).comp a
      (contDiffAt_id.prodMk contDiffAt_const)
  have hr_deriv : HasDerivAt r (deriv r a) a := (hr_cd.differentiableAt (by simp)).hasDerivAt
  let F : ℝ × ℝ → ℝ := fun p ↦ kummerM p.1 b p.2
  have hF_diff : DifferentiableAt ℝ F (a, r a) :=
    (contDiff_kummerM_uncurry hb).differentiable (by simp) (a, r a)
  let D : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ F (a, r a)
  have hD_fst : D (1, 0) = deriv (fun a' ↦ kummerM a' b (r a)) a :=
    (hF_diff.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a (r a)))).deriv.symm
  have hD_snd : D (0, 1) = deriv (kummerM a b) (r a) :=
    (hF_diff.hasFDerivAt.comp_hasDerivAt (r a)
      ((hasDerivAt_const (r a) a).prodMk (hasDerivAt_id (r a)))).deriv.symm
  have hcomp_deriv : HasDerivAt (fun a' ↦ F (a', r a'))
      (deriv (fun a' ↦ kummerM a' b (r a)) a + deriv r a * deriv (kummerM a b) (r a)) a := by
    refine (hF_diff.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id a).prodMk hr_deriv)).congr_deriv ?_
    change D (1, deriv r a) = _
    rw [show ((1 : ℝ), deriv r a) = (1, 0) + deriv r a • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, hD_fst, hD_snd, smul_eq_mul]
  have hev_zero : (fun a' ↦ F (a', r a')) =ᶠ[𝓝 a] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ha] with a' ha' using kummerM_kummerPosRoot hm ha' hb
  have hzero_deriv : deriv (fun a' ↦ kummerM a' b (r a)) a +
      deriv r a * deriv (kummerM a b) (r a) = 0 :=
    hcomp_deriv.unique ((hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hev_zero)
  dsimp only [r] at hzero_deriv
  have hprod_neg := deriv_kummerM_mul_deriv_param_neg_of_eq_zero hb
    (kummerPosRoot_pos hm ha hb) (kummerM_kummerPosRoot hm ha hb)
  have heq_da : deriv (fun a' ↦ kummerM a' b (kummerPosRoot a b m)) a =
      -deriv (fun a' ↦ kummerPosRoot a' b m) a * deriv (kummerM a b) (kummerPosRoot a b m) := by
    linarith [hzero_deriv]
  rw [heq_da] at hprod_neg
  nlinarith [sq_pos_of_ne_zero (deriv_kummerM_kummerPosRoot_ne_zero hm ha hb)]

/-- Strict monotonicity of `a ↦ Real.kummerPosRoot a b m` on `(-∞, -((m : ℝ) - 1))`:
if `1 ≤ m`, `a₁ < a₂`, `a₂ < -((m : ℝ) - 1)`, and `0 < b`, then
`Real.kummerPosRoot a₁ b m < Real.kummerPosRoot a₂ b m`. -/
theorem kummerPosRoot_strictMono_left {a₁ a₂ b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : a₁ < a₂)
    (ha₂ : a₂ < -((m : ℝ) - 1)) (hb : 0 < b) :
    kummerPosRoot a₁ b m < kummerPosRoot a₂ b m := by
  have hcont : ContinuousOn (fun a ↦ kummerPosRoot a b m) (Iio (-((m : ℝ) - 1))) :=
    (continuousOn_kummerPosRoot hm).comp (continuous_id.prodMk continuous_const).continuousOn
      fun a (ha' : a < _) ↦ ⟨ha', hb⟩
  refine strictMonoOn_of_deriv_pos (convex_Iio _) hcont (fun a ha_int ↦ ?_) (ha.trans ha₂) ha₂ ha
  rw [interior_Iio] at ha_int
  exact deriv_kummerPosRoot_pos hm ha_int hb

private lemma lt_of_kummerPosRoot_lt {a₁ a₂ b : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (ha₁ : a₁ < -((m : ℝ) - 1)) (_ha₂ : a₂ < -((m : ℝ) - 1)) (hb : 0 < b)
    (h : kummerPosRoot a₁ b m < kummerPosRoot a₂ b m) : a₁ < a₂ := by
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact lt_irrefl _ h
  · exact h.not_gt (kummerPosRoot_strictMono_left hm hlt ha₁ hb)

/-- Upper boundary divergence: as `a → (-((m : ℝ) - 1))⁻`, `Real.kummerPosRoot a b m → +∞`
for `1 ≤ m` and `0 < b`. -/
theorem tendsto_kummerPosRoot_atTop {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    Tendsto (fun a ↦ kummerPosRoot a b m) (𝓝[<] (-((m : ℝ) - 1))) atTop := by
  set a_star : ℝ := -((m : ℝ) - 1)
  refine tendsto_atTop.mpr fun B ↦ ?_
  suffices hex : ∃ a₀ < a_star, max B 1 ≤ kummerPosRoot a₀ b m by
    obtain ⟨a₀, ha₀_lt, ha₀_ge⟩ := hex
    filter_upwards [Ioo_mem_nhdsLT ha₀_lt] with a ha
    exact ((le_max_left B 1).trans ha₀_ge).trans
      (kummerPosRoot_strictMono_left hm ha.1 ha.2 hb).le
  by_contra hbdd; push Not at hbdd
  let a_seq : ℕ → ℝ := fun n ↦ a_star - 1 / ((n : ℝ) + 1)
  have ha_seq_lt : ∀ n : ℕ, a_seq n < a_star := fun n ↦ by
    dsimp [a_seq]; linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
  have ha_seq_lim : Tendsto a_seq atTop (𝓝 a_star) := by
    simpa [a_seq] using
      (tendsto_const_nhds (x := a_star)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  let x_seq : ℕ → Fin m → ℝ := fun n j ↦ kummerPosRoot (a_seq n) b (j.val + 1)
  have hx_adm : ∀ (n : ℕ) (j : Fin m), a_seq n < -(((j.val + 1 : ℕ) : ℝ) - 1) := fun n j ↦ by
    have : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega); linarith [ha_seq_lt n]
  have hx_mem : ∀ n : ℕ, x_seq n ∈ Set.pi univ (fun _ : Fin m ↦ Icc (0 : ℝ) (max B 1)) :=
    fun n j _ ↦ ⟨(kummerPosRoot_pos (by omega) (hx_adm n j) hb).le, by
      have hle_m : x_seq n j ≤ kummerPosRoot (a_seq n) b m := by
        rcases eq_or_lt_of_le (show j.val + 1 ≤ m by omega) with heq | hlt
        · dsimp [x_seq]; rw [heq]
        · exact (kummerPosRoot_strictMono_index (by omega) hlt (ha_seq_lt n) hb).le
      exact hle_m.trans (hbdd (a_seq n) (ha_seq_lt n)).le⟩
  obtain ⟨y, hy_mem, sub, hsub_mono, hsub_lim⟩ :=
    (isCompact_univ_pi fun _ : Fin m ↦ isCompact_Icc).tendsto_subseq hx_mem
  have hy_coord : ∀ j : Fin m, Tendsto (fun n ↦ x_seq (sub n) j) atTop (𝓝 (y j)) :=
    fun j ↦ (continuous_apply j).tendsto y |>.comp hsub_lim
  have ha_sub_lim : Tendsto (a_seq ∘ sub) atTop (𝓝 a_star) :=
    ha_seq_lim.comp hsub_mono.tendsto_atTop
  have hy_root : ∀ j : Fin m, kummerM a_star b (y j) = 0 := fun j ↦
    tendsto_nhds_unique ((((contDiff_kummerM_uncurry hb).continuous.tendsto (a_star, y j)).comp
      (ha_sub_lim.prodMk_nhds (hy_coord j))).congr
      fun n ↦ kummerM_kummerPosRoot (by omega) (hx_adm (sub n) j) hb) tendsto_const_nhds
  have hy_pos : ∀ j : Fin m, 0 < y j := fun j ↦
    lt_of_le_of_ne (hy_mem j trivial).1 fun h0 ↦ by
      have hr := hy_root j; rw [← h0, kummerM_zero_right] at hr; exact one_ne_zero hr
  have hy_strict : StrictMono y := fun j₁ j₂ hlt ↦ by
    have hle : y j₁ ≤ y j₂ := le_of_tendsto_of_tendsto (hy_coord j₁) (hy_coord j₂)
      (Eventually.of_forall fun n ↦ (kummerPosRoot_strictMono_index (by omega)
        (by have : j₁.val < j₂.val := hlt; omega) (hx_adm (sub n) j₂) hb).le)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hrolle : ∀ n : ℕ, ∃ ξ ∈ Ioo (x_seq (sub n) j₁) (x_seq (sub n) j₂),
        deriv (kummerM (a_seq (sub n)) b) ξ = 0 := fun n ↦
      exists_deriv_eq_zero
        (kummerPosRoot_strictMono_index (by omega) (by have : j₁.val < j₂.val := hlt; omega)
          (hx_adm (sub n) j₂) hb)
        (continuous_kummerM _ (add_natCast_ne_zero_of_pos' hb)).continuousOn
        ((kummerM_kummerPosRoot (by omega) (hx_adm (sub n) j₁) hb).trans
          (kummerM_kummerPosRoot (by omega) (hx_adm (sub n) j₂) hb).symm)
    choose ξ hξ_mem hξ_zero using hrolle
    have hξ_lim : Tendsto ξ atTop (𝓝 (y j₁)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (hy_coord j₁) (heq ▸ hy_coord j₂)
        (fun n ↦ (hξ_mem n).1.le) (fun n ↦ (hξ_mem n).2.le)
    have hd_lim : Tendsto (fun n ↦ deriv (kummerM (a_seq (sub n)) b) (ξ n)) atTop
        (𝓝 (deriv (kummerM a_star b) (y j₁))) := by
      simp_rw [fun a' z' ↦ deriv_kummerM a' (add_natCast_ne_zero_of_pos' hb) z']
      exact (ha_sub_lim.div_const b).mul
        (((contDiff_kummerM_uncurry (by linarith : 0 < b + 1)).continuous.tendsto
          (a_star + 1, y j₁)).comp ((ha_sub_lim.add_const 1).prodMk_nhds hξ_lim))
    exact deriv_kummerM_ne_zero_of_eq_zero hb (hy_pos j₁) (hy_root j₁)
      (tendsto_nhds_unique (hd_lim.congr hξ_zero) tendsto_const_nhds)
  have hm_le_ncard : m ≤ {z : ℝ | 0 < z ∧ kummerM a_star b z = 0}.ncard := by
    calc m = (univ : Set (Fin m)).ncard := by simp
      _ = (range y).ncard := by
          rw [← image_univ, Set.ncard_image_of_injective _ hy_strict.injective]
      _ ≤ {z : ℝ | 0 < z ∧ kummerM a_star b z = 0}.ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨j, rfl⟩; exact ⟨hy_pos j, hy_root j⟩)
            (finite_posZeros_kummerM a_star hb)
  have hceil_star : ⌈-a_star⌉₊ = m - 1 := by
    rw [show -a_star = ((m - 1 : ℕ) : ℝ) by dsimp [a_star]; rw [Nat.cast_sub hm]; push_cast; ring,
      Nat.ceil_natCast]
  rw [ncard_posZeros_kummerM a_star hb, hceil_star] at hm_le_ncard
  omega

private lemma eventually_mul_neg_of_hasDerivAt_zero {f : ℝ → ℝ} {x₀ f' : ℝ}
    (hf0 : f x₀ = 0) (hd : HasDerivAt f f' x₀) (hf' : f' ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), f (x₀ - δ) * f (x₀ + δ) < 0 := by
  have hp : Tendsto (fun t ↦ f (x₀ + t) / t) (𝓝[>] 0) (𝓝 f') := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hd).comp (f := fun t ↦ x₀ + t)
      (tendsto_nhdsWithin_iff.mpr
        ⟨add_zero x₀ ▸ (tendsto_const_nhds (x := x₀)).add (tendsto_id.mono_left nhdsWithin_le_nhds),
         Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by simp [ht.ne']⟩)
    exact h.congr fun t ↦ by simp [Function.comp_apply, slope_def_field, hf0]
  have hm : Tendsto (fun t ↦ f (x₀ - t) / (-t)) (𝓝[>] 0) (𝓝 f') := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hd).comp (f := fun t ↦ x₀ - t)
      (tendsto_nhdsWithin_iff.mpr
        ⟨sub_zero x₀ ▸ (tendsto_const_nhds (x := x₀)).sub (tendsto_id.mono_left nhdsWithin_le_nhds),
         Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by simp [ht.ne']⟩)
    exact h.congr fun t ↦ by simp [Function.comp_apply, slope_def_field, hf0]
  filter_upwards [self_mem_nhdsWithin,
    (hm.mul hp).eventually (Ioi_mem_nhds (mul_self_pos.mpr hf'))] with δ (hδ : 0 < δ) hpos
  have hrew : (f (x₀ - δ) / (-δ)) * (f (x₀ + δ) / δ) = -(f (x₀ - δ) * f (x₀ + δ)) / δ ^ 2 := by
    field_simp [hδ.ne']
  rw [hrew, div_pos_iff_of_pos_right (sq_pos_of_pos hδ)] at hpos
  linarith

/-- Lower boundary confluence limit: as `a → -∞`, `Real.kummerPosRoot a b m → 0`
for `1 ≤ m` and `0 < b`. -/
theorem tendsto_kummerPosRoot_atBot {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    Tendsto (fun a ↦ kummerPosRoot a b m) atBot (𝓝 0) := by
  set ν : ℝ := b - 1
  have hν : -1 < ν := by dsimp [ν]; linarith
  have hν_ne : ∀ n : ℕ, ν + 1 + n ≠ 0 := fun n ↦ by
    dsimp [ν]; ring_nf; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast add_natCast_ne_zero_of_pos' hb n
  let bzero : Fin m → ℝ := fun j ↦ besselJOrderZero ν (j.val + 1)
  have hbzero_pos : ∀ j : Fin m, 0 < bzero j := fun j ↦ besselJOrderZero_pos hν (by omega)
  have hbzero_mono : StrictMono bzero := fun j₁ j₂ hlt ↦
    strictMono_besselJOrderZero hν (by have : j₁.val < j₂.val := hlt; omega)
  have hex_bracket : ∀ j : Fin m, ∃ δ > 0, δ < bzero j / 2 ∧
      (∀ j' : Fin m, j' ≠ j → δ ≤ |bzero j' - bzero j| / 3) ∧
      besselJ ν (bzero j - δ) * besselJ ν (bzero j + δ) < 0 := fun j ↦ by
    have hd := hasDerivAt_besselJ ν (hbzero_pos j)
    have hd_ne : deriv (besselJ ν) (bzero j) ≠ 0 :=
      deriv_besselJ_besselJOrderZero_ne_zero hν (m := j.val + 1) (by omega)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (eventually_mul_neg_of_hasDerivAt_zero
      (besselJ_besselJOrderZero hν (by omega)) hd (hd.deriv ▸ hd_ne))
    let S_gap : Finset ℝ := (Finset.univ.filter fun j' : Fin m ↦ j' ≠ j).image
      fun j' ↦ |bzero j' - bzero j| / 3
    let S_all : Finset ℝ := insert (ρ / 2) (insert (bzero j / 3) S_gap)
    have hS_pos : ∀ x ∈ S_all, 0 < x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact half_pos hρ
      rcases Finset.mem_insert.mp hx with rfl | hx; · linarith [hbzero_pos j]
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hx
      exact div_pos
        (abs_pos.mpr (sub_ne_zero.mpr (hbzero_mono.injective.ne (Finset.mem_filter.mp hj').2)))
        (by norm_num)
    set δ := S_all.min' (Finset.insert_nonempty _ _)
    have hδ : 0 < δ := hS_pos δ (Finset.min'_mem _ _)
    have hδ_lt_ρ : δ < ρ :=
      (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans_lt (half_lt_self hρ)
    refine ⟨δ, hδ, ?_, fun j' hj' ↦ Finset.min'_le S_all _ (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'⟩)))),
      hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]; exact hδ_lt_ρ, hδ⟩⟩
    linarith [Finset.min'_le S_all (bzero j / 3)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hbzero_pos j]
  choose δ hδ hδ_lt hδ_gap hδ_sign using hex_bracket
  let u : Fin m → ℝ := fun j ↦ bzero j - δ j
  let v : Fin m → ℝ := fun j ↦ bzero j + δ j
  have hu_pos : ∀ j : Fin m, 0 < u j := fun j ↦ by dsimp [u]; linarith [hδ_lt j, hbzero_pos j]
  have huv_lt : ∀ j : Fin m, u j < v j := fun j ↦ by dsimp [u, v]; linarith [hδ j]
  have hv_pos : ∀ j : Fin m, 0 < v j := fun j ↦ (hu_pos j).trans (huv_lt j)
  have hvu_lt : ∀ j₁ j₂ : Fin m, j₁ < j₂ → v j₁ < u j₂ := fun j₁ j₂ hlt ↦ by
    dsimp [u, v]
    have h1 := hδ_gap j₁ j₂ hlt.ne'; have h2 := hδ_gap j₂ j₁ hlt.ne
    rw [abs_of_pos (sub_pos.mpr (hbzero_mono hlt))] at h1
    rw [abs_of_neg (sub_neg.mpr (hbzero_mono hlt)), neg_sub] at h2
    linarith [hbzero_mono hlt]
  have hconfl : ∀ r : ℝ, 0 < r → Tendsto (fun a : ℝ ↦ kummerM a b ((r ^ 2 / 4) / (-a))) atBot
      (𝓝 (Gamma b * (r / 2) ^ (-ν) * besselJ ν r)) := fun r hr ↦ by
    have hnorm : Tendsto (fun a : ℝ ↦ (a : ℂ)) atBot (comap (fun z : ℂ ↦ ‖z‖) atTop) := by
      rw [tendsto_comap_iff]
      exact tendsto_neg_atBot_atTop.congr' (by
        filter_upwards [eventually_le_atBot (0 : ℝ)] with a ha
        simp [Complex.norm_real, abs_of_nonpos ha])
    have hlimC := (Complex.continuous_re.tendsto _).comp
      ((Complex.tendsto_kummerM_div_param hbC ((-(r ^ 2 / 4) : ℝ) : ℂ)).comp hnorm)
    rw [show (b : ℂ) = ((ν + 1 : ℝ) : ℂ) by dsimp [ν]; push_cast; ring,
      hypergeometric0F1_re_neg_sq_div_four_eq_Gamma_mul_besselJ hν_ne hr,
      show ν + 1 = b by dsimp [ν]; ring] at hlimC
    refine hlimC.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with a _
    dsimp [Function.comp_apply]
    rw [show ((-(r ^ 2 / 4) : ℝ) : ℂ) / (a : ℂ) = (((r ^ 2 / 4) / (-a) : ℝ) : ℂ) by
      push_cast; ring, complex_kummerM_ofReal, Complex.ofReal_re]
  have hev_all : ∀ᶠ a : ℝ in atBot, ∀ j : Fin m,
      kummerM a b ((u j ^ 2 / 4) / (-a)) * kummerM a b ((v j ^ 2 / 4) / (-a)) < 0 := by
    rw [eventually_all]; intro j
    have hp : 0 < (Gamma b * (u j / 2) ^ (-ν)) * (Gamma b * (v j / 2) ^ (-ν)) :=
      mul_pos (mul_pos (Gamma_pos_of_pos hb) (rpow_pos_of_pos (half_pos (hu_pos j)) _))
        (mul_pos (Gamma_pos_of_pos hb) (rpow_pos_of_pos (half_pos (hv_pos j)) _))
    have hlim_neg : (Gamma b * (u j / 2) ^ (-ν) * besselJ ν (u j)) *
        (Gamma b * (v j / 2) ^ (-ν) * besselJ ν (v j)) < 0 := by
      linarith [mul_neg_of_pos_of_neg hp (hδ_sign j)]
    exact ((hconfl (u j) (hu_pos j)).mul (hconfl (v j) (hv_pos j))).eventually
      (Iio_mem_nhds hlim_neg)
  rw [Metric.tendsto_nhds]; intro ε hε
  set vm := v ⟨m - 1, by omega⟩
  filter_upwards [eventually_lt_atBot (-((m : ℝ) - 1)), eventually_lt_atBot (0 : ℝ),
    eventually_lt_atBot (-(vm ^ 2 / (4 * ε))), hev_all] with a ha_adm ha_neg ha_ε hsign_a
  rw [Real.dist_eq, sub_zero, abs_of_pos (kummerPosRoot_pos hm ha_adm hb)]
  have hneg_a_pos : 0 < -a := neg_pos.mpr ha_neg
  have hvm_lt_ε : (vm ^ 2 / 4) / (-a) < ε := by
    rw [div_lt_iff₀ hneg_a_pos]
    linarith [(div_lt_iff₀ (by positivity : 0 < 4 * ε)).mp (by linarith : vm ^ 2 / (4 * ε) < -a)]
  have hex_roots : ∀ j : Fin m,
      ∃ z ∈ Icc ((u j ^ 2 / 4) / (-a)) ((v j ^ 2 / 4) / (-a)), kummerM a b z = 0 := fun j ↦ by
    set xj := (u j ^ 2 / 4) / (-a); set yj := (v j ^ 2 / 4) / (-a)
    have hxy_lt : xj < yj := div_lt_div_of_pos_right (div_lt_div_of_pos_right
      (sq_lt_sq.mpr (by rw [abs_of_pos (hu_pos j), abs_of_pos (hv_pos j)]; exact huv_lt j))
      (by norm_num)) hneg_a_pos
    have hcont : ContinuousOn (kummerM a b) (Icc xj yj) :=
      (continuous_kummerM a (add_natCast_ne_zero_of_pos' hb)).continuousOn
    have hsj : kummerM a b xj * kummerM a b yj < 0 := hsign_a j
    rcases le_or_gt (kummerM a b xj) 0 with hle | hgt
    · have hy0 : 0 ≤ kummerM a b yj := by
        by_contra hy; push Not at hy
        linarith [mul_nonneg_of_nonpos_of_nonpos hle hy.le, hsj]
      exact intermediate_value_Icc hxy_lt.le hcont (mem_Icc.mpr ⟨hle, hy0⟩)
    · have hy0 : kummerM a b yj ≤ 0 := by
        by_contra hy; push Not at hy
        linarith [mul_pos hgt hy, hsj]
      exact intermediate_value_Icc' hxy_lt.le hcont (mem_Icc.mpr ⟨hy0, hgt.le⟩)
  choose zr hzr_mem hzr_root using hex_roots
  have hzr_pos : ∀ j : Fin m, 0 < zr j := fun j ↦
    (div_pos (div_pos (sq_pos_of_pos (hu_pos j)) (by norm_num)) hneg_a_pos).trans_le (hzr_mem j).1
  have hzr_mono : StrictMono zr := fun j₁ j₂ hlt ↦
    ((hzr_mem j₁).2.trans_lt (div_lt_div_of_pos_right (div_lt_div_of_pos_right
      (sq_lt_sq.mpr (by rw [abs_of_pos (hv_pos j₁), abs_of_pos (hu_pos j₂)]; exact hvu_lt _ _ hlt))
      (by norm_num)) hneg_a_pos)).trans_le (hzr_mem j₂).1
  have hzr_lt_ε : ∀ j : Fin m, zr j < ε := fun j ↦ by
    have hv_le : v j ≤ vm := by
      rcases eq_or_lt_of_le (show j ≤ ⟨m - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
        with rfl | hlt
      · exact le_rfl
      · exact (hvu_lt j ⟨m - 1, by omega⟩ hlt).le.trans (huv_lt _).le
    exact ((hzr_mem j).2.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hv_pos j).le hv_le 2) (by norm_num)) hneg_a_pos.le)).trans_lt hvm_lt_ε
  by_contra hge_ε; push Not at hge_ε
  have hlt_km : ∀ j : Fin m, ∃ k : Fin (m - 1), zr j = kummerPosRoot a b (k.val + 1) := fun j ↦ by
    obtain ⟨k, _, hk_adm, hzk⟩ :=
      (kummerM_eq_zero_iff_exists_kummerPosRoot a hb (hzr_pos j)).mp (hzr_root j)
    have hk_lt_m : k < m := by
      by_contra hkm_ge; push Not at hkm_ge
      have hge_root : kummerPosRoot a b m ≤ kummerPosRoot a b k := by
        rcases eq_or_lt_of_le hkm_ge with rfl | hlt'
        · exact le_rfl
        · exact (kummerPosRoot_strictMono_index hm hlt' hk_adm hb).le
      linarith [hzr_lt_ε j, hzk]
    exact ⟨⟨k - 1, by omega⟩, by rw [show k - 1 + 1 = k by omega]; exact hzk⟩
  choose idx hidx using hlt_km
  have hcard_le := Fintype.card_le_of_injective idx fun j₁ j₂ heq ↦
    hzr_mono.injective (by rw [hidx j₁, hidx j₂, heq])
  simp only [Fintype.card_fin] at hcard_le; omega

/-! ### 2. Negative Parameter Root Branches `Real.kummerParamRoot` -/

/-- Surjectivity of `a ↦ Real.kummerPosRoot a b m` onto `(0, ∞)` on `(-∞, -((m : ℝ) - 1))`:
for `1 ≤ m`, `0 < b`, and `0 < z`, there exists `a < -((m : ℝ) - 1)` with
`Real.kummerPosRoot a b m = z`. -/
theorem exists_kummerPosRoot_eq {b z : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) (hz : 0 < z) :
    ∃ a < -((m : ℝ) - 1), kummerPosRoot a b m = z := by
  obtain ⟨a₁, ha₁_lt_z, ha₁_adm⟩ :=
    (((tendsto_kummerPosRoot_atBot hm hb).eventually (Iio_mem_nhds hz)).and
      (eventually_lt_atBot (-((m : ℝ) - 1)))).exists
  obtain ⟨a₂, hz_lt_a₂, ha₂_mem⟩ :=
    (((tendsto_kummerPosRoot_atTop hm hb).eventually_gt_atTop z).and
      (Ioo_mem_nhdsLT ha₁_adm)).exists
  have hcont : ContinuousOn (fun a ↦ kummerPosRoot a b m) (Icc a₁ a₂) :=
    (continuousOn_kummerPosRoot hm).comp (continuous_id.prodMk continuous_const).continuousOn
      fun a ha ↦ ⟨ha.2.trans_lt ha₂_mem.2, hb⟩
  obtain ⟨a, ha_Icc, ha_eq⟩ :=
    intermediate_value_Icc ha₂_mem.1.le hcont ⟨ha₁_lt_z.le, hz_lt_a₂.le⟩
  exact ⟨a, ha_Icc.2.trans_lt ha₂_mem.2, ha_eq⟩

/-- The `m`-th negative first-parameter root (`1`-indexed, in strictly decreasing order) of
`a ↦ Real.kummerM a b z` for `1 ≤ m`, `0 < b`, and `0 < z` (taking the default value `0` outside
this domain). -/
def kummerParamRoot (b : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  if h : 1 ≤ m ∧ 0 < b ∧ 0 < z then (exists_kummerPosRoot_eq h.1 h.2.1 h.2.2).choose else 0

/-- Definitional unfolding of `Real.kummerParamRoot`. -/
theorem kummerParamRoot_def (b : ℝ) (m : ℕ) (z : ℝ) :
    kummerParamRoot b m z =
      if h : 1 ≤ m ∧ 0 < b ∧ 0 < z then
        (exists_kummerPosRoot_eq h.1 h.2.1 h.2.2).choose
      else 0 := by
  rw [kummerParamRoot]

/-- Upper threshold bound `Real.kummerParamRoot b m z < -((m : ℝ) - 1)` for `1 ≤ m`, `0 < b`,
and `0 < z`. -/
theorem kummerParamRoot_lt_neg_sub_one {b z : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) (hz : 0 < z) :
    kummerParamRoot b m z < -((m : ℝ) - 1) := by
  have h : 1 ≤ m ∧ 0 < b ∧ 0 < z := ⟨hm, hb, hz⟩
  rw [kummerParamRoot_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (exists_kummerPosRoot_eq hm hb hz).choose_spec.1

/-- Strict negativity `Real.kummerParamRoot b m z < 0` for `1 ≤ m`, `0 < b`, and `0 < z`. -/
theorem kummerParamRoot_neg {b z : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) (hz : 0 < z) :
    kummerParamRoot b m z < 0 := by
  linarith [kummerParamRoot_lt_neg_sub_one hm hb hz, (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m)]

/-- Right-inverse identity `Real.kummerPosRoot (Real.kummerParamRoot b m z) b m = z` for `1 ≤ m`,
`0 < b`, and `0 < z`. -/
@[simp, grind =]
theorem kummerPosRoot_kummerParamRoot {b z : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) (hz : 0 < z) :
    kummerPosRoot (kummerParamRoot b m z) b m = z := by
  have h : 1 ≤ m ∧ 0 < b ∧ 0 < z := ⟨hm, hb, hz⟩
  rw [kummerParamRoot_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (exists_kummerPosRoot_eq hm hb hz).choose_spec.2

/-- Parameter-root evaluation `Real.kummerM (Real.kummerParamRoot b m z) b z = 0` for `1 ≤ m`,
`0 < b`, and `0 < z`. -/
@[simp, grind =]
theorem kummerM_kummerParamRoot {b z : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) (hz : 0 < z) :
    kummerM (kummerParamRoot b m z) b z = 0 := by
  have h := kummerM_kummerPosRoot hm (kummerParamRoot_lt_neg_sub_one hm hb hz) hb
  rwa [kummerPosRoot_kummerParamRoot hm hb hz] at h

/-- Inverse-duality equivalence between `Real.kummerParamRoot` and `Real.kummerPosRoot`:
for `1 ≤ m`, `a < -((m : ℝ) - 1)`, `0 < b`, and `0 < z`,
`Real.kummerParamRoot b m z = a ↔ Real.kummerPosRoot a b m = z`. -/
theorem kummerParamRoot_eq_iff_kummerPosRoot_eq {a b z : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (ha : a < -((m : ℝ) - 1)) (hb : 0 < b) (hz : 0 < z) :
    kummerParamRoot b m z = a ↔ kummerPosRoot a b m = z := by
  refine ⟨fun h ↦ h ▸ kummerPosRoot_kummerParamRoot hm hb hz, fun h ↦ ?_⟩
  have h_eq : kummerPosRoot (kummerParamRoot b m z) b m = kummerPosRoot a b m :=
    (kummerPosRoot_kummerParamRoot hm hb hz).trans h.symm
  have hk_lt := kummerParamRoot_lt_neg_sub_one hm hb hz
  rcases lt_trichotomy (kummerParamRoot b m z) a with hlt | heq | hgt
  · exact absurd h_eq (kummerPosRoot_strictMono_left hm hlt ha hb).ne
  · exact heq
  · exact absurd h_eq (kummerPosRoot_strictMono_left hm hgt hk_lt hb).ne'

/-- Left-inverse identity `Real.kummerParamRoot b m (Real.kummerPosRoot a b m) = a` for `1 ≤ m`,
`a < -((m : ℝ) - 1)`, and `0 < b`. -/
@[grind =]
theorem kummerParamRoot_kummerPosRoot {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : a < -((m : ℝ) - 1))
    (hb : 0 < b) :
    kummerParamRoot b m (kummerPosRoot a b m) = a :=
  (kummerParamRoot_eq_iff_kummerPosRoot_eq hm ha hb (kummerPosRoot_pos hm ha hb)).mpr rfl

/-- Strict decreasing order of parameter root branches in the index `m`:
if `1 ≤ m₁ < m₂`, `0 < b`, and `0 < z`, then
`Real.kummerParamRoot b m₂ z < Real.kummerParamRoot b m₁ z`. -/
theorem kummerParamRoot_strictAnti_index {b z : ℝ} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂)
    (hb : 0 < b) (hz : 0 < z) :
    kummerParamRoot b m₂ z < kummerParamRoot b m₁ z := by
  have ha₂ : kummerParamRoot b m₂ z < -((m₂ : ℝ) - 1) :=
    kummerParamRoot_lt_neg_sub_one (by omega) hb hz
  have ha₂_m₁ : kummerParamRoot b m₂ z < -((m₁ : ℝ) - 1) := by
    have : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hlt; linarith
  refine lt_of_kummerPosRoot_lt hm₁ ha₂_m₁ (kummerParamRoot_lt_neg_sub_one hm₁ hb hz) hb ?_
  calc kummerPosRoot (kummerParamRoot b m₂ z) b m₁
      < kummerPosRoot (kummerParamRoot b m₂ z) b m₂ :=
        kummerPosRoot_strictMono_index hm₁ hlt ha₂ hb
    _ = z := kummerPosRoot_kummerParamRoot (by omega) hb hz
    _ = kummerPosRoot (kummerParamRoot b m₁ z) b m₁ :=
        (kummerPosRoot_kummerParamRoot hm₁ hb hz).symm

/-- Exhaustive characterization of all real first-parameter roots of `a ↦ Real.kummerM a b z`
(`0 < b`, `0 < z`): `Real.kummerM a b z = 0` if and only if `a = Real.kummerParamRoot b m z`
for some `1 ≤ m`. -/
theorem kummerM_eq_zero_iff_exists_kummerParamRoot (a : ℝ) {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    kummerM a b z = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ a = kummerParamRoot b m z := by
  refine ⟨fun h0 ↦ ?_, fun ⟨m, hm, ha⟩ ↦ ha ▸ kummerM_kummerParamRoot hm hb hz⟩
  obtain ⟨m, hm, ha_lt, hzr⟩ := (kummerM_eq_zero_iff_exists_kummerPosRoot a hb hz).mp h0
  exact ⟨m, hm, ((kummerParamRoot_eq_iff_kummerPosRoot_eq hm ha_lt hb hz).mpr hzr.symm).symm⟩

/-- Uniqueness of `Real.kummerParamRoot` as the strictly decreasing `1`-indexed enumeration of
`{a : ℝ | Real.kummerM a b z = 0}` (`0 < b`, `0 < z`). -/
theorem eq_kummerParamRoot_of_strictAnti {b z : ℝ} (hb : 0 < b) (hz : 0 < z) {f : ℕ → ℝ}
    (hf_anti : ∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → m₁ < m₂ → f m₂ < f m₁)
    (hf_zero : ∀ a : ℝ, kummerM a b z = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ a = f m)
    {m : ℕ} (hm : 1 ≤ m) :
    f m = kummerParamRoot b m z := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨n, hn1, hfm_eq⟩ :=
      (kummerM_eq_zero_iff_exists_kummerParamRoot (f m) hb hz).mp ((hf_zero (f m)).mpr ⟨m, hm, rfl⟩)
    have hle₁ : f m ≤ kummerParamRoot b m z := by
      rcases lt_trichotomy n m with hlt | rfl | hgt
      · exfalso; have := ih n hlt hn1; linarith [hf_anti hn1 hlt]
      · exact hfm_eq.le
      · exact hfm_eq.trans_le (kummerParamRoot_strictAnti_index hm hgt hb hz).le
    obtain ⟨n', hn'1, hkm_eq⟩ :=
      (hf_zero (kummerParamRoot b m z)).mp (kummerM_kummerParamRoot hm hb hz)
    have hle₂ : kummerParamRoot b m z ≤ f m := by
      rcases lt_trichotomy n' m with hlt | rfl | hgt
      · exfalso; have := ih n' hlt hn'1
        linarith [kummerParamRoot_strictAnti_index hn'1 hlt hb hz]
      · exact hkm_eq.le
      · exact hkm_eq.trans_le (hf_anti hm hgt).le
    exact le_antisymm hle₁ hle₂

/-- Alternating sign of the parameter derivative `∂_a M` at `Real.kummerParamRoot b m z`:
for `1 ≤ m`, `0 < b`, and `0 < z`,
`0 < (-1)^(m + 1) * deriv (fun a ↦ Real.kummerM a b z) (Real.kummerParamRoot b m z)`. -/
theorem sign_deriv_kummerM_param_kummerParamRoot {b z : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b)
    (hz : 0 < z) :
    0 < (-1 : ℝ) ^ (m + 1) * deriv (fun a ↦ kummerM a b z) (kummerParamRoot b m z) := by
  set a₀ := kummerParamRoot b m z
  have hprod :=
    deriv_kummerM_mul_deriv_param_neg_of_eq_zero hb hz (kummerM_kummerParamRoot hm hb hz)
  have hsz := sign_deriv_kummerM_kummerPosRoot hm (kummerParamRoot_lt_neg_sub_one hm hb hz) hb
  rw [kummerPosRoot_kummerParamRoot hm hb hz] at hsz
  have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; simp
  have hmul_pos : 0 < ((-1 : ℝ) ^ m * deriv (kummerM a₀ b) z) *
      ((-1 : ℝ) ^ (m + 1) * deriv (fun a ↦ kummerM a b z) a₀) := by
    rw [show ((-1 : ℝ) ^ m * deriv (kummerM a₀ b) z) *
        ((-1 : ℝ) ^ (m + 1) * deriv (fun a ↦ kummerM a b z) a₀) =
        -(((-1 : ℝ) ^ m) ^ 2 * (deriv (kummerM a₀ b) z * deriv (fun a ↦ kummerM a b z) a₀)) by
      rw [pow_succ]; ring, hsq, one_mul]
    linarith
  nlinarith

/-! ### 3. Joint Smoothness, Monotonicity, and Asymptotic Limits of `Real.kummerParamRoot` -/

/-- Joint `C^∞` smoothness of `(b, z) ↦ Real.kummerParamRoot b m z` (`1 ≤ m`) on `(0, ∞)²`. -/
theorem contDiffOn_kummerParamRoot {m : ℕ} (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ kummerParamRoot p.1 m p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  rw [isOpen_paramRootDom.contDiffOn_iff]
  intro q₀ ⟨hb₀, hz₀⟩
  set a₀ : ℝ := kummerParamRoot q₀.1 m q₀.2
  have ha₀ : a₀ < -((m : ℝ) - 1) := kummerParamRoot_lt_neg_sub_one hm hb₀ hz₀
  have hroot₀ : kummerM a₀ q₀.1 q₀.2 = 0 := kummerM_kummerParamRoot hm hb₀ hz₀
  let F : (ℝ × ℝ) × ℝ → ℝ := fun x ↦ kummerM x.2 x.1.1 x.1.2
  have hF_cd : ContDiffAt ℝ ∞ F (q₀, a₀) := by
    have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
      isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
    exact (contDiffOn_kummerM_uncurry.contDiffAt (x := (a₀, q₀.1, q₀.2))
      (hopen.mem_nhds hb₀)).comp (q₀, a₀)
      (contDiffAt_snd.prodMk ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk
        (contDiffAt_snd.comp _ contDiffAt_fst)))
  obtain ⟨g, hg_cd, -, δ, hδ, ε, hε, hg_spec⟩ :=
    exists_contDiffAt_implicit_root hF_cd hroot₀
      (deriv_kummerM_param_ne_zero_of_eq_zero hb₀ hz₀ hroot₀)
  set η : ℝ := min (ε / 2) ((-((m : ℝ) - 1) - a₀) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos (sub_pos.mpr ha₀))
  have hη_lt_ε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have ha_hi : a₀ + η < -((m : ℝ) - 1) := by
    linarith [min_le_right (ε / 2) ((-((m : ℝ) - 1) - a₀) / 2)]
  have ha_lo : a₀ - η < -((m : ℝ) - 1) := by linarith
  have hz_lo : kummerPosRoot (a₀ - η) q₀.1 m < q₀.2 :=
    (kummerPosRoot_strictMono_left hm (by linarith) ha₀ hb₀).trans_eq
      (kummerPosRoot_kummerParamRoot hm hb₀ hz₀)
  have hz_hi : q₀.2 < kummerPosRoot (a₀ + η) q₀.1 m :=
    (kummerPosRoot_kummerParamRoot hm hb₀ hz₀).symm.trans_lt
      (kummerPosRoot_strictMono_left hm (by linarith) ha_hi hb₀)
  have hcont_lo : ContinuousAt (fun q : ℝ × ℝ ↦ kummerPosRoot (a₀ - η) q.1 m) q₀ :=
    ((continuousOn_kummerPosRoot hm).continuousAt
      ((isOpen_posRootDom m).mem_nhds ⟨ha_lo, hb₀⟩)).comp
      (continuousAt_const.prodMk continuousAt_fst)
  have hcont_hi : ContinuousAt (fun q : ℝ × ℝ ↦ kummerPosRoot (a₀ + η) q.1 m) q₀ :=
    ((continuousOn_kummerPosRoot hm).continuousAt
      ((isOpen_posRootDom m).mem_nhds ⟨ha_hi, hb₀⟩)).comp
      (continuousAt_const.prodMk continuousAt_fst)
  refine hg_cd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_paramRootDom.mem_nhds ⟨hb₀, hz₀⟩, Metric.ball_mem_nhds q₀ hδ,
    (continuousAt_snd.sub hcont_lo).eventually (Ioi_mem_nhds (sub_pos.mpr hz_lo)),
    (hcont_hi.sub continuousAt_snd).eventually (Ioi_mem_nhds (sub_pos.mpr hz_hi))]
    with q hqW hqδ hq_lo hq_hi
  have haq_adm := kummerParamRoot_lt_neg_sub_one hm hqW.1 hqW.2
  have hzq := kummerPosRoot_kummerParamRoot hm hqW.1 hqW.2
  have haq_gt : a₀ - η < kummerParamRoot q.1 m q.2 :=
    lt_of_kummerPosRoot_lt hm ha_lo haq_adm hqW.1 (by dsimp at hq_lo; linarith)
  have haq_lt : kummerParamRoot q.1 m q.2 < a₀ + η :=
    lt_of_kummerPosRoot_lt hm haq_adm ha_hi hqW.1 (by dsimp at hq_hi; linarith)
  exact ((hg_spec q hqδ).2 (kummerParamRoot q.1 m q.2)
    ⟨by linarith, by linarith⟩).mp (kummerM_kummerParamRoot hm hqW.1 hqW.2)

/-- Joint continuity of `(b, z) ↦ Real.kummerParamRoot b m z` (`1 ≤ m`) on `(0, ∞)²`. -/
theorem continuousOn_kummerParamRoot {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ kummerParamRoot p.1 m p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  (contDiffOn_kummerParamRoot hm).continuousOn

/-- Strict monotonicity of `z ↦ Real.kummerParamRoot b m z` on `(0, ∞)` (`1 ≤ m`, `0 < b`). -/
theorem kummerParamRoot_strictMono_right {b z₁ z₂ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b)
    (hz₁ : 0 < z₁) (hz : z₁ < z₂) :
    kummerParamRoot b m z₁ < kummerParamRoot b m z₂ :=
  lt_of_kummerPosRoot_lt hm (kummerParamRoot_lt_neg_sub_one hm hb hz₁)
    (kummerParamRoot_lt_neg_sub_one hm hb (hz₁.trans hz)) hb
    (by rw [kummerPosRoot_kummerParamRoot hm hb hz₁,
          kummerPosRoot_kummerParamRoot hm hb (hz₁.trans hz)]; exact hz)

/-- Strict positivity of the spatial derivative of `Real.kummerParamRoot`:
for `1 ≤ m`, `0 < b`, and `0 < z`, `0 < deriv (Real.kummerParamRoot b m) z`. -/
theorem deriv_kummerParamRoot_pos {b z : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) (hz : 0 < z) :
    0 < deriv (kummerParamRoot b m) z := by
  set a₀ : ℝ := kummerParamRoot b m z
  have ha₀ : a₀ < -((m : ℝ) - 1) := kummerParamRoot_lt_neg_sub_one hm hb hz
  have hg_cd : ContDiffAt ℝ ∞ (kummerParamRoot b m) z :=
    ((contDiffOn_kummerParamRoot hm).contDiffAt (isOpen_paramRootDom.mem_nhds ⟨hb, hz⟩)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  have hg_deriv : HasDerivAt (kummerParamRoot b m) (deriv (kummerParamRoot b m) z) z :=
    (hg_cd.differentiableAt (by simp)).hasDerivAt
  have hr_cd : ContDiffAt ℝ ∞ (fun a ↦ kummerPosRoot a b m) a₀ :=
    ((contDiffOn_kummerPosRoot hm).contDiffAt ((isOpen_posRootDom m).mem_nhds ⟨ha₀, hb⟩)).comp a₀
      (contDiffAt_id.prodMk contDiffAt_const)
  have hr_deriv : HasDerivAt (fun a ↦ kummerPosRoot a b m)
      (deriv (fun a ↦ kummerPosRoot a b m) a₀) a₀ :=
    (hr_cd.differentiableAt (by simp)).hasDerivAt
  have hev : ((fun a ↦ kummerPosRoot a b m) ∘ kummerParamRoot b m) =ᶠ[𝓝 z] id := by
    filter_upwards [Ioi_mem_nhds hz] with w hw using kummerPosRoot_kummerParamRoot hm hb hw
  have hmul_one :
      deriv (fun a ↦ kummerPosRoot a b m) a₀ * deriv (kummerParamRoot b m) z = 1 :=
    ((hr_deriv.comp z hg_deriv).congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id z)
  nlinarith [deriv_kummerPosRoot_pos hm ha₀ hb]

/-- Large-argument limit: as `z → +∞`, `Real.kummerParamRoot b m z → -((m : ℝ) - 1)` for `1 ≤ m`
and `0 < b`. -/
theorem tendsto_kummerParamRoot_atTop {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    Tendsto (kummerParamRoot b m) atTop (𝓝 (-((m : ℝ) - 1))) := by
  set a_star : ℝ := -((m : ℝ) - 1)
  rw [Metric.tendsto_nhds]; intro ε hε
  set a₀ : ℝ := a_star - ε / 2
  have ha₀ : a₀ < a_star := by dsimp [a₀]; linarith
  filter_upwards [eventually_gt_atTop (kummerPosRoot a₀ b m)] with z hz
  have hz_pos : 0 < z := (kummerPosRoot_pos hm ha₀ hb).trans hz
  have ha_lt := kummerParamRoot_lt_neg_sub_one hm hb hz_pos
  have ha_gt : a₀ < kummerParamRoot b m z :=
    lt_of_kummerPosRoot_lt hm ha₀ ha_lt hb
      (hz.trans_eq (kummerPosRoot_kummerParamRoot hm hb hz_pos).symm)
  rw [Real.dist_eq, abs_lt]
  constructor <;> dsimp [a₀] at ha_gt <;> linarith

/-- Small-argument divergence: as `z → 0⁺`, `Real.kummerParamRoot b m z → -∞` for `1 ≤ m` and
`0 < b`. -/
theorem tendsto_kummerParamRoot_nhdsGT_zero {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    Tendsto (kummerParamRoot b m) (𝓝[>] 0) atBot := by
  refine tendsto_atBot.mpr fun B ↦ ?_
  set a₀ : ℝ := min (B - 1) (-((m : ℝ) - 1) - 1)
  have ha₀_adm : a₀ < -((m : ℝ) - 1) := (min_le_right _ _).trans_lt (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (kummerPosRoot_pos hm ha₀_adm hb)] with z hz
  have ha_lt : kummerParamRoot b m z < a₀ :=
    lt_of_kummerPosRoot_lt hm (kummerParamRoot_lt_neg_sub_one hm hb hz.1) ha₀_adm hb
      ((kummerPosRoot_kummerParamRoot hm hb hz.1).trans_lt hz.2)
  exact ha_lt.le.trans ((min_le_left _ _).trans (by linarith))

/-- Strict anti-monotonicity of the first parameter root `Real.kummerParamRoot b 1 z` with respect
to the middle parameter `b > 0` for every fixed `0 < z`. -/
theorem kummerParamRoot_one_strictAnti_left {b b' z : ℝ} (hb : 0 < b) (hbb' : b < b')
    (hz : 0 < z) :
    kummerParamRoot b' 1 z < kummerParamRoot b 1 z := by
  have hb' : 0 < b' := hb.trans hbb'
  refine lt_of_kummerPosRoot_lt le_rfl (kummerParamRoot_lt_neg_sub_one le_rfl hb' hz)
    (kummerParamRoot_lt_neg_sub_one le_rfl hb hz) hb ?_
  calc kummerPosRoot (kummerParamRoot b' 1 z) b 1
      < kummerPosRoot (kummerParamRoot b' 1 z) b' 1 :=
        kummerPosRoot_one_strictMono_right (kummerParamRoot_neg le_rfl hb' hz) hb hbb'
    _ = z := kummerPosRoot_kummerParamRoot le_rfl hb' hz
    _ = kummerPosRoot (kummerParamRoot b 1 z) b 1 :=
        (kummerPosRoot_kummerParamRoot le_rfl hb hz).symm

/-- Explicit diagonal witness: for `0 < b`, `Real.kummerParamRoot b 1 b = -1`. -/
@[simp, grind =]
theorem kummerParamRoot_self_one {b : ℝ} (hb : 0 < b) :
    kummerParamRoot b 1 b = -1 :=
  (kummerParamRoot_eq_iff_kummerPosRoot_eq le_rfl (by norm_num) hb hb).mpr
    (kummerPosRoot_neg_one hb)

end Real
