/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.DivergenceL1Regularity

import PaperLib.Data.EReal.Lattice
import PaperLib.MeasureTheory.Function.Lp.Dual
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# General-Space Hahn--Banach Strong Duality on $L^1(P)$

This module establishes the Hahn--Banach / Fenchel--Moreau strong duality theorem for
$f$-divergence induced risk measures $\rho_{\phi,\delta}$ on `Lp ℝ 1 P` over arbitrary
probability spaces $(\Omega, P)$ when $\delta > 0$ and $1 \in \mathrm{int}(\mathrm{dom}(\phi))$:

* `ProbabilityTheory.fDivRisk_eq_iSup_density_of_pos_delta`:
  $\rho_{\phi,\delta}(f) = \sup_{Z \in M_{\phi,\delta}(P) \cap L^\infty(P)} \mathbb{E}_P[f Z]$
  for every `f : Lp ℝ 1 P`, guarding against non-integrable $f Z$ pairings outside $L^\psi(P)$ via
  `MemLp Z ∞ P`.
* `ProbabilityTheory.fDivRisk_eq_iSup_density_of_pos_delta_integrable`: equivalent formulation over
  all `Z ∈ fDivDensityBall P φ δ` for which `f * Z` is `P`-integrable.

## Main declarations

* `ProbabilityTheory.fDivRisk_eq_iSup_density_of_pos_delta`
* `ProbabilityTheory.fDivRisk_eq_iSup_density_of_pos_delta_integrable`

## References

* Rui Ding, *f-Betas and Portfolio Optimization with f-Divergence induced Risk Measures*,
  arXiv:2302.00452 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set InformationTheory Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Hahn--Banach density-ball strong duality on `Lp ℝ 1 P` ($\delta > 0$) -/

section L1StrongDuality

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def argmaxRat (Z₀ : Ω → ℝ) (ψr : ℚ → ℝ) (q₀ : ℚ) : List ℚ → Ω → ℚ
  | [] => fun _ ↦ q₀
  | q :: qs => fun ω ↦
    if (argmaxRat Z₀ ψr q₀ qs ω : ℝ) * Z₀ ω - ψr (argmaxRat Z₀ ψr q₀ qs ω) ≤
        (q : ℝ) * Z₀ ω - ψr q then q else argmaxRat Z₀ ψr q₀ qs ω

private lemma argmaxRat_spec {Z₀ : Ω → ℝ} (hZ : Measurable Z₀) (ψr : ℚ → ℝ) (q₀ : ℚ)
    (l : List ℚ) :
    (∀ ω, argmaxRat Z₀ ψr q₀ l ω ∈ q₀ :: l) ∧
    Measurable (fun ω ↦ (argmaxRat Z₀ ψr q₀ l ω : ℝ)) ∧
    Measurable (fun ω ↦ ψr (argmaxRat Z₀ ψr q₀ l ω)) ∧
    (∀ r ∈ q₀ :: l, ∀ ω,
      (r : ℝ) * Z₀ ω - ψr r ≤
        (argmaxRat Z₀ ψr q₀ l ω : ℝ) * Z₀ ω - ψr (argmaxRat Z₀ ψr q₀ l ω)) := by
  induction l with
  | nil =>
    refine ⟨fun _ ↦ List.mem_cons_self, ?_, ?_, fun r hr ω ↦ ?_⟩
    · change Measurable (fun _ : Ω ↦ (q₀ : ℝ)); exact measurable_const
    · change Measurable (fun _ : Ω ↦ ψr q₀); exact measurable_const
    · rcases List.mem_singleton.mp hr with rfl; exact le_rfl
  | cons q qs ih =>
    rcases ih with ⟨ih_mem, ih_m1, ih_m2, ih_max⟩
    set s : Set Ω := {ω | (argmaxRat Z₀ ψr q₀ qs ω : ℝ) * Z₀ ω -
      ψr (argmaxRat Z₀ ψr q₀ qs ω) ≤ (q : ℝ) * Z₀ ω - ψr q}
    have hs : MeasurableSet s :=
      measurableSet_le ((ih_m1.mul hZ).sub ih_m2) ((measurable_const.mul hZ).sub measurable_const)
    have hmem : ∀ ω, argmaxRat Z₀ ψr q₀ (q :: qs) ω ∈ q₀ :: q :: qs := fun ω ↦ by
      dsimp only [argmaxRat]
      split_ifs
      · exact List.mem_cons_of_mem q₀ List.mem_cons_self
      · rcases List.mem_cons.mp (ih_mem ω) with heq | htail
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem q₀ (List.mem_cons_of_mem q htail)
    have heq1 : (fun ω ↦ (argmaxRat Z₀ ψr q₀ (q :: qs) ω : ℝ)) =
        s.piecewise (fun _ ↦ (q : ℝ)) (fun ω ↦ (argmaxRat Z₀ ψr q₀ qs ω : ℝ)) := by
      ext ω
      dsimp only [argmaxRat, s, Set.piecewise, Set.mem_ofPred_eq]
      split_ifs <;> rfl
    have heq2 : (fun ω ↦ ψr (argmaxRat Z₀ ψr q₀ (q :: qs) ω)) =
        s.piecewise (fun _ ↦ ψr q) (fun ω ↦ ψr (argmaxRat Z₀ ψr q₀ qs ω)) := by
      ext ω
      dsimp only [argmaxRat, s, Set.piecewise, Set.mem_ofPred_eq]
      split_ifs <;> rfl
    refine ⟨hmem, heq1 ▸ Measurable.piecewise hs measurable_const ih_m1,
      heq2 ▸ Measurable.piecewise hs measurable_const ih_m2, fun r hr ω ↦ ?_⟩
    dsimp only [argmaxRat]
    split_ifs with hcond
    · rcases List.mem_cons.mp hr with h_eq | hrest
      · subst h_eq; exact (ih_max r List.mem_cons_self ω).trans hcond
      · rcases List.mem_cons.mp hrest with rfl | htail
        · exact le_rfl
        · exact (ih_max r (List.mem_cons_of_mem q₀ htail) ω).trans hcond
    · rcases List.mem_cons.mp hr with h_eq | hrest
      · subst h_eq; exact ih_max r List.mem_cons_self ω
      · rcases List.mem_cons.mp hrest with rfl | htail
        · exact (not_le.mp hcond).le
        · exact ih_max r (List.mem_cons_of_mem q₀ htail) ω

private lemma mem_fDivDensityBall_of_forall_bdd_le_fDivRisk {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0)
    (hz₁ : ∃ z₁ < 1, φ z₁ ≠ ⊤) (hz₂ : ∃ z₂ > 1, φ z₂ ≠ ⊤)
    {δ : ℝ} (hδ : 0 ≤ δ) {Z : Ω → ℝ}
    (hZ_meas : AEStronglyMeasurable Z P) (hZ_bdd : ∃ M, ∀ᵐ ω ∂P, |Z ω| ≤ M)
    (hbound : ∀ Y : Ω → ℝ, Measurable Y → (∃ K : ℝ, ∀ ω, |Y ω| ≤ K) →
      ((∫ ω, Y ω * Z ω ∂P : ℝ) : EReal) ≤ fDivRisk P φ δ Y) :
    Z ∈ fDivDensityBall P φ δ := by
  obtain ⟨a, ha⟩ := exists_subgrad_one_of_interior hconv hbot h1 hz₁ hz₂
  let φ₀ : ℝ → EReal := fun z ↦ φ z + (((-a) * (z - 1) : ℝ) : EReal)
  have hconv₀ : Convex ℝ {p : ℝ × ℝ | φ₀ p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_ereal_add_linear hconv (-a)
  have hlsc₀ : LowerSemicontinuous φ₀ := lowerSemicontinuous_ereal_add_linear hlsc hbot (-a)
  have hbot₀ : ∀ z, φ₀ z ≠ ⊥ := fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hbot z, EReal.coe_ne_bot _⟩
  have hneg₀ : ∀ z < 0, φ₀ z = ⊤ := fun z hz ↦ by
    dsimp only [φ₀]; rw [hneg z hz]; exact EReal.top_add_coe _
  have h1₀ : φ₀ 1 = 0 := by
    dsimp only [φ₀]; rw [h1, sub_self, mul_zero, EReal.coe_zero, add_zero]
  have hnn₀ : ∀ z, 0 ≤ φ₀ z := fun z ↦ by
    induction hfz : φ z with
    | bot => exact absurd hfz (hbot z)
    | top => dsimp only [φ₀]; rw [hfz]; exact (EReal.top_add_coe _).symm ▸ le_top
    | coe r =>
      have hle := ha z
      rw [hfz, EReal.coe_le_coe_iff] at hle
      dsimp only [φ₀]; rw [hfz, ← EReal.coe_add, EReal.coe_nonneg]; linarith
  rw [← fDivDensityBall_add_linear P φ hbot (-a) δ]
  have hbound₀ : ∀ Y : Ω → ℝ, Measurable Y → (∃ K : ℝ, ∀ ω, |Y ω| ≤ K) →
      ((∫ ω, Y ω * Z ω ∂P : ℝ) : EReal) ≤ fDivRisk P φ₀ δ Y := fun Y hYm hYb ↦ by
    simpa only [φ₀, fDivRisk_add_linear_eq] using hbound Y hYm hYb
  rcases hZ_bdd with ⟨M_Z, hZM⟩
  let Z₀ : Ω → ℝ := hZ_meas.mk Z
  have hZ₀_meas : Measurable Z₀ := hZ_meas.stronglyMeasurable_mk.measurable
  have hZ_eq : Z =ᵐ[P] Z₀ := hZ_meas.ae_eq_mk
  have hZ_int : Integrable Z P :=
    (integrable_const (max M_Z 0)).mono' hZ_meas
      (hZM.mono fun _ h ↦ by rw [Real.norm_eq_abs]; exact h.trans (le_max_left M_Z 0))
  have hZ₀_int : Integrable Z₀ P := hZ_int.congr hZ_eq
  have hZ_one : ∫ ω, Z ω ∂P = 1 := by
    have hle1 : ((∫ ω, (1 : ℝ) * Z ω ∂P : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) :=
      (hbound₀ (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by norm_num⟩).trans_eq
        (fDivRisk_const hconv₀ hlsc₀ hbot₀ h1₀ hδ 1)
    have hlem1 : ((∫ ω, (-1 : ℝ) * Z ω ∂P : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) :=
      (hbound₀ (fun _ ↦ -1) measurable_const ⟨1, fun _ ↦ by norm_num⟩).trans_eq
        (fDivRisk_const hconv₀ hlsc₀ hbot₀ h1₀ hδ (-1))
    rw [EReal.coe_le_coe_iff] at hle1 hlem1
    simp only [one_mul, neg_mul, integral_neg] at hle1 hlem1
    linarith
  have hZ_nn : ∀ᵐ ω ∂P, 0 ≤ Z ω := by
    let s := {ω : Ω | Z₀ ω < 0}
    have hs : MeasurableSet s := measurableSet_lt hZ₀_meas measurable_const
    let Y : Ω → ℝ := s.indicator (fun _ ↦ (-1 : ℝ))
    have hYm : Measurable Y := measurable_const.indicator hs
    have hYb : ∀ ω, |Y ω| ≤ 1 := fun ω ↦ by by_cases hω : ω ∈ s <;> simp [Y, hω]
    have hY_nonpos : Y ≤ 0 := fun ω ↦ by by_cases hω : ω ∈ s <;> simp [Y, hω]
    have hY_int : Integrable Y P := Integrable.of_bound hYm.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hYb ω)
    have hrisk_le : fDivRisk P φ₀ δ Y ≤ 0 :=
      (fDivRisk_mono hneg₀ h1₀ δ hY_int (integrable_zero _ _ _) hY_nonpos).trans_eq
        (fDivRisk_zero hconv₀ hlsc₀ hbot₀ h1₀ hδ)
    have hXZ_le : ∫ ω, Y ω * Z₀ ω ∂P ≤ 0 := by
      have heq : ∫ ω, Y ω * Z ω ∂P = ∫ ω, Y ω * Z₀ ω ∂P :=
        integral_congr_ae (hZ_eq.mono fun ω hω ↦ by dsimp only; rw [hω])
      have h1' := (hbound₀ Y hYm ⟨1, hYb⟩).trans hrisk_le
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h1'
      linarith
    have hrewrite : (fun ω ↦ Y ω * Z₀ ω) = s.indicator (fun ω ↦ -Z₀ ω) := by
      ext ω; by_cases hω : ω ∈ s <;> simp [Y, hω]
    have hs_zero : P s = 0 := by
      rw [hrewrite, integral_indicator hs] at hXZ_le
      by_contra hs_ne
      have hpos : 0 < ∫ ω in s, (-Z₀ ω) ∂P :=
        (setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem hs).mono fun ω hω ↦ neg_nonneg.mpr (le_of_lt hω))
          hZ₀_int.neg.integrableOn).mpr (by
            refine pos_iff_ne_zero.mpr fun h0 ↦ hs_ne ?_
            refine measure_mono_null (fun ω (hω : Z₀ ω < 0) ↦ ?_) h0
            exact ⟨neg_ne_zero.mpr hω.ne, hω⟩)
      linarith
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs_zero, hZ_eq] with ω hω heq
    rw [heq]; exact not_lt.mp hω
  let ψ := divConjugate φ₀
  have hψ_bot : ∀ y, ψ y ≠ ⊥ := fun y ↦
    divConjugate_ne_bot (φ := φ₀) (by simp [h1₀] : φ₀ 1 ≠ ⊤) y
  have hψ0 : ψ 0 = 0 := by
    refine le_antisymm ?_ ?_
    · rw [divConjugate_le_iff]; intro z; simpa using EReal.sub_le_sub (le_refl (0 : EReal)) (hnn₀ z)
    · simpa using id_le_divConjugate h1₀ 0
  have hψ_mono : Monotone ψ := monotone_divConjugate hneg₀
  have hbiconj_rat : ∀ z : ℝ, φ₀ z = ⨆ q : {q : ℚ // ψ (q : ℝ) ≠ ⊤},
      (((q.val : ℝ) * z : ℝ) : EReal) - ψ (q.val : ℝ) := by
    have hB : ∀ ℓ : ℝ →L[ℝ] ℝ, ∃ y : ℝ, ∀ x : ℝ, (LinearMap.mul ℝ ℝ) x y = ℓ x := fun ℓ ↦
      ⟨ℓ 1, fun x ↦ by
        change x * ℓ 1 = ℓ x
        rw [← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]⟩
    have hbic := congrFun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hconv₀ hlsc₀ hbot₀)
    intro z
    rw [← hbic z, TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun y ↦ ?_) (iSup_le fun q ↦ le_iSup_of_le (q.val : ℝ) (by
      simp only [LinearMap.flip_apply, LinearMap.mul_apply', mul_comm, ← divConjugate_def]
      rfl))
    simp only [LinearMap.flip_apply, LinearMap.mul_apply', mul_comm z y, ← divConjugate_def]
    set S : EReal := ⨆ q : {q : ℚ // ψ (q : ℝ) ≠ ⊤},
      (((q.val : ℝ) * z : ℝ) : EReal) - ψ (q.val : ℝ)
    by_cases hy_top : ψ y = ⊤
    · change ((y * z : ℝ) : EReal) - ψ y ≤ S
      rw [hy_top, EReal.sub_top]; exact bot_le
    · set ry := (ψ y).toReal
      have hry : ψ y = (ry : EReal) := (EReal.coe_toReal hy_top (hψ_bot y)).symm
      change ((y * z : ℝ) : EReal) - ψ y ≤ S
      rw [hry, ← EReal.coe_sub]
      by_contra! hlt
      have hS_ge0 : (0 : EReal) ≤ S := by
        refine le_iSup_of_le ⟨0, by simp [hψ0]⟩ ?_
        simp [hψ0]
      have hS_bot : S ≠ ⊥ := (EReal.bot_lt_coe 0 |>.trans_le hS_ge0).ne'
      have hS_top : S ≠ ⊤ := (hlt.trans (EReal.coe_lt_top _)).ne
      have hS_coe : S = ((S.toReal : ℝ) : EReal) := (EReal.coe_toReal hS_top hS_bot).symm
      rw [hS_coe, EReal.coe_lt_coe_iff] at hlt
      set ε := y * z - ry - S.toReal
      have hε : 0 < ε := sub_pos.mpr hlt
      set δ₀ := ε / (|z| + 1)
      have hδ₀ : 0 < δ₀ := div_pos hε (by positivity)
      obtain ⟨q, _, hq_hi⟩ := exists_rat_btwn (sub_lt_self y hδ₀)
      have hq_le : ψ (q : ℝ) ≤ ψ y := hψ_mono hq_hi.le
      have hq_top : ψ (q : ℝ) ≠ ⊤ := fun htop ↦ by
        rw [htop, hry] at hq_le
        exact EReal.coe_ne_top ry (top_le_iff.mp hq_le)
      set rq := (ψ (q : ℝ)).toReal
      have hrq : ψ (q : ℝ) = (rq : EReal) := (EReal.coe_toReal hq_top (hψ_bot _)).symm
      have hrq_le : rq ≤ ry := by rw [hrq, hry, EReal.coe_le_coe_iff] at hq_le; exact hq_le
      have hdiff_z : y * z - (q : ℝ) * z < ε := by
        have h1' : y * z - (q : ℝ) * z ≤ |y - (q : ℝ)| * |z| := by
          rw [← sub_mul]; calc (y - (q : ℝ)) * z ≤ |(y - (q : ℝ)) * z| := le_abs_self _
            _ = |y - (q : ℝ)| * |z| := abs_mul _ _
        have h2' : |y - (q : ℝ)| < δ₀ := by rw [abs_of_pos (sub_pos.mpr hq_hi)]; linarith
        have h3' : |y - (q : ℝ)| * |z| < δ₀ * (|z| + 1) := by
          nlinarith [abs_nonneg z, abs_nonneg (y - (q : ℝ))]
        have h4' : δ₀ * (|z| + 1) = ε := by dsimp [δ₀]; field_simp [(by positivity : |z| + 1 ≠ 0)]
        linarith
      have hlt_q : S.toReal < (q : ℝ) * z - rq := by dsimp [ε] at hdiff_z; linarith
      have hle_S : (((q : ℝ) * z - rq : ℝ) : EReal) ≤ S := by
        refine le_iSup_of_le ⟨q, hq_top⟩ ?_
        rw [hrq, ← EReal.coe_sub]
      rw [hS_coe, EReal.coe_le_coe_iff] at hle_S
      linarith
  obtain ⟨enum, henum⟩ := exists_surjective_nat ℚ
  let ψr : ℚ → ℝ := fun q ↦ (ψ (q : ℝ)).toReal
  have hψr0 : ψr 0 = 0 := by simp [ψr, hψ0]
  let F : ℕ → List ℚ := Nat.rec [] fun n acc ↦
    if ψ (enum n : ℝ) ≠ ⊤ then enum n :: acc else acc
  have hF_top : ∀ n : ℕ, ∀ q ∈ (0 : ℚ) :: F n, ψ (q : ℝ) ≠ ⊤ := by
    intro n
    induction n with
    | zero =>
      intro q hq
      rcases List.mem_singleton.mp hq with rfl
      simp [hψ0]
    | succ n ih =>
      intro q hq
      dsimp only [F] at hq
      split_ifs at hq with hn
      · rcases List.mem_cons.mp hq with rfl | hmem
        · simp [hψ0]
        · rcases List.mem_cons.mp hmem with rfl | htail
          · exact hn
          · exact ih q (List.mem_cons_of_mem 0 htail)
      · exact ih q hq
  have hF_mono : ∀ n : ℕ, F n ⊆ F (n + 1) := fun n q hq ↦ by
    dsimp only [F]; split_ifs; exacts [List.mem_cons_of_mem _ hq, hq]
  have hF_surj : ∀ q : ℚ, ψ (q : ℝ) ≠ ⊤ → ∃ n : ℕ, q ∈ (0 : ℚ) :: F n := fun q hq ↦ by
    obtain ⟨n, rfl⟩ := henum q
    refine ⟨n + 1, List.mem_cons_of_mem 0 ?_⟩
    change enum n ∈ if ψ (enum n : ℝ) ≠ ⊤ then enum n :: F n else F n
    split_ifs
    exact List.mem_cons_self
  let g : ℕ → Ω → ℝ := fun n ω ↦
    (argmaxRat Z₀ ψr 0 (F n) ω : ℝ) * Z₀ ω - ψr (argmaxRat Z₀ ψr 0 (F n) ω)
  have hg_nn : ∀ n ω, 0 ≤ g n ω := fun n ω ↦ by
    have hspec := (argmaxRat_spec hZ₀_meas ψr 0 (F n)).2.2.2 0 List.mem_cons_self ω
    simpa only [Rat.cast_zero, zero_mul, hψr0, sub_zero] using hspec
  have hg_mono : Monotone g := monotone_nat_of_le_succ fun n ω ↦ by
    have hmem := (argmaxRat_spec hZ₀_meas ψr 0 (F n)).1 ω
    have hsub : (0 : ℚ) :: F n ⊆ (0 : ℚ) :: F (n + 1) := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem 0 (hF_mono n htl)
    exact (argmaxRat_spec hZ₀_meas ψr 0 (F (n + 1))).2.2.2 _ (hsub hmem) ω
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    ((argmaxRat_spec hZ₀_meas ψr 0 (F n)).2.1.mul hZ₀_meas).sub
      (argmaxRat_spec hZ₀_meas ψr 0 (F n)).2.2.1
  have hg_int_le : ∀ n, Integrable (g n) P ∧ ∫ ω, g n ω ∂P ≤ δ := by
    intro n
    have hspec := argmaxRat_spec hZ₀_meas ψr 0 (F n)
    let Y : Ω → ℝ := fun ω ↦ (argmaxRat Z₀ ψr 0 (F n) ω : ℝ)
    have hYm : Measurable Y := hspec.2.1
    set K : ℝ := ∑ q ∈ ((0 : ℚ) :: F n).toFinset, |(q : ℝ)|
    have hYb : ∀ ω, |Y ω| ≤ K := fun ω ↦
      Finset.single_le_sum (f := fun q : ℚ ↦ |(q : ℝ)|) (fun _ _ ↦ abs_nonneg _)
        (List.mem_toFinset.mpr (hspec.1 ω))
    have hY_int : Integrable Y P := Integrable.of_bound hYm.aestronglyMeasurable K
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hYb ω)
    have hψY_top : ∀ᵐ ω ∂P, divConjugate φ₀ (Y ω / 1 - 0) ≠ ⊤ :=
      ae_of_all _ fun ω ↦ by simpa [div_one, sub_zero, ψ] using hF_top n _ (hspec.1 ω)
    set Kψ : ℝ := ∑ q ∈ ((0 : ℚ) :: F n).toFinset, |ψr q|
    have hψY_bdd : ∀ ω, |(ψ (Y ω)).toReal| ≤ Kψ := fun ω ↦
      Finset.single_le_sum (f := fun q : ℚ ↦ |ψr q|) (fun _ _ ↦ abs_nonneg _)
        (List.mem_toFinset.mpr (hspec.1 ω))
    have hψY_int : Integrable (fun ω ↦ (divConjugate φ₀ (Y ω / 1 - 0)).toReal) P := by
      have h0 : Integrable (fun ω ↦ (ψ (Y ω)).toReal) P :=
        Integrable.of_bound hspec.2.2.1.aestronglyMeasurable Kψ
          (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hψY_bdd ω)
      simpa [div_one, sub_zero, ψ] using h0
    have hYZ₀_int : Integrable (fun ω ↦ Y ω * Z₀ ω) P :=
      (hZ₀_int.abs.const_mul K).mono' (hYm.aestronglyMeasurable.mul hZ₀_int.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hYb ω) (abs_nonneg (Z₀ ω)))
    have hg_eq : g n = fun ω ↦ Y ω * Z₀ ω - (ψ (Y ω)).toReal := rfl
    have hg_int : Integrable (g n) P := hg_eq ▸ hYZ₀_int.sub (by simpa [ψ] using hψY_int)
    have hbd := (hbound₀ Y hYm ⟨K, hYb⟩).trans (fDivRisk_le_obj P φ₀ δ Y zero_lt_one 0)
    have hYZ_congr : ∫ ω, Y ω * Z ω ∂P = ∫ ω, Y ω * Z₀ ω ∂P :=
      integral_congr_ae (hZ_eq.mono fun ω hω ↦ by dsimp only; rw [hω])
    rw [fDivRiskObj_eq_mul_add_integral h1₀ δ hY_int zero_lt_one 0 hψY_top hψY_int,
      hYZ_congr, EReal.coe_le_coe_iff] at hbd
    have hint_g : ∫ ω, g n ω ∂P =
        ∫ ω, Y ω * Z₀ ω ∂P - ∫ ω, (divConjugate φ₀ (Y ω / 1 - 0)).toReal ∂P := by
      rw [hg_eq]; simp only [div_one, sub_zero, ψ]
      exact integral_sub hYZ₀_int (by simpa [div_one, sub_zero, ψ] using hψY_int)
    refine ⟨hg_int, ?_⟩
    linarith
  have hφ_eq : ∀ ω, φ₀ (Z₀ ω) = ⨆ n : ℕ, ((g n ω : ℝ) : EReal) := fun ω ↦ by
    rw [hbiconj_rat (Z₀ ω)]
    refine le_antisymm (iSup_le fun q ↦ ?_) (iSup_le fun n ↦ ?_)
    · obtain ⟨n, hn⟩ := hF_surj q.val q.property
      have hle := (argmaxRat_spec hZ₀_meas ψr 0 (F n)).2.2.2 q.val hn ω
      have hq_coe : ψ (q.val : ℝ) = (ψr q.val : EReal) :=
          (EReal.coe_toReal q.property (hψ_bot _)).symm
      rw [hq_coe, ← EReal.coe_sub]
      exact (EReal.coe_le_coe_iff.mpr hle).trans (le_iSup (fun m ↦ ((g m ω : ℝ) : EReal)) n)
    · have hmem := (argmaxRat_spec hZ₀_meas ψr 0 (F n)).1 ω
      have htop : ψ ((argmaxRat Z₀ ψr 0 (F n) ω : ℚ) : ℝ) ≠ ⊤ := hF_top n _ hmem
      have hq_coe : ψ ((argmaxRat Z₀ ψr 0 (F n) ω : ℚ) : ℝ) =
          (ψr (argmaxRat Z₀ ψr 0 (F n) ω) : EReal) := (EReal.coe_toReal htop (hψ_bot _)).symm
      refine le_iSup_of_le ⟨argmaxRat Z₀ ψr 0 (F n) ω, htop⟩ ?_
      rw [hq_coe, ← EReal.coe_sub]
  have hφ_iSup : ∀ ω, (φ₀ (Z₀ ω)).toENNReal = ⨆ n : ℕ, ENNReal.ofReal (g n ω) := fun ω ↦ by
    refine le_antisymm ?_ (iSup_le fun n ↦ by
      have hle := EReal.toENNReal_le_toENNReal
        (hφ_eq ω ▸ le_iSup (fun m ↦ ((g m ω : ℝ) : EReal)) n)
      simpa only [EReal.real_coe_toENNReal] using hle)
    set S := ⨆ n : ℕ, ENNReal.ofReal (g n ω)
    by_cases hS : S = ⊤
    · rw [hS]; exact le_top
    · have hle_S : φ₀ (Z₀ ω) ≤ (S.toReal : EReal) := by
        rw [hφ_eq ω]
        refine iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr ?_
        have h1' : ENNReal.ofReal (g n ω) ≤ ENNReal.ofReal S.toReal :=
          (le_iSup (fun m ↦ ENNReal.ofReal (g m ω)) n).trans_eq (ENNReal.ofReal_toReal hS).symm
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1'
      have hto := EReal.toENNReal_le_toENNReal hle_S
      simpa only [EReal.real_coe_toENNReal, ENNReal.ofReal_toReal hS] using hto
  have hlint_le : ∫⁻ ω, (φ₀ (Z₀ ω)).toENNReal ∂P ≤ ENNReal.ofReal δ := by
    rw [show (fun ω ↦ (φ₀ (Z₀ ω)).toENNReal) = fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (g n ω) from
      funext hφ_iSup]
    rw [lintegral_iSup (fun n ↦ (hg_meas n).ennreal_ofReal)
      (monotone_nat_of_le_succ fun n ω ↦ ENNReal.ofReal_le_ofReal (hg_mono (Nat.le_succ n) ω))]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int_le n).1 (ae_of_all _ (hg_nn n))]
    exact ENNReal.ofReal_le_ofReal (hg_int_le n).2
  have hmeas_φZ₀ : AEMeasurable (fun ω ↦ (φ₀ (Z₀ ω)).toENNReal) P := by
    rw [show (fun ω ↦ (φ₀ (Z₀ ω)).toENNReal) = fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (g n ω) from
      funext hφ_iSup]
    exact (Measurable.iSup fun n ↦ (hg_meas n).ennreal_ofReal).aemeasurable
  have hl_ne_top : ∫⁻ ω, (φ₀ (Z₀ ω)).toENNReal ∂P ≠ ⊤ :=
    (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hφZ₀_top : ∀ᵐ ω ∂P, φ₀ (Z₀ ω) ≠ ⊤ := by
    filter_upwards [ae_lt_top' hmeas_φZ₀ hl_ne_top] with ω hω htop
    rw [htop, EReal.toENNReal_top] at hω; exact lt_irrefl _ hω
  have hφZ₀_int : Integrable (fun ω ↦ (φ₀ (Z₀ ω)).toReal) P := by
    rw [show (fun ω ↦ (φ₀ (Z₀ ω)).toReal) = fun ω ↦ ((φ₀ (Z₀ ω)).toENNReal).toReal from
      funext fun ω ↦ (EReal.toReal_toENNReal (hnn₀ _)).symm]
    exact integrable_toReal_of_lintegral_ne_top hmeas_φZ₀ hl_ne_top
  have hφZ₀_le : ∫ ω, (φ₀ (Z₀ ω)).toReal ∂P ≤ δ := by
    have heq_ae : (fun ω ↦ ENNReal.ofReal (φ₀ (Z₀ ω)).toReal) =ᵐ[P]
        fun ω ↦ (φ₀ (Z₀ ω)).toENNReal :=
      hφZ₀_top.mono fun ω htop ↦ (EReal.toENNReal_of_ne_top htop).symm
    have hof : ENNReal.ofReal (∫ ω, (φ₀ (Z₀ ω)).toReal ∂P) =
        ∫⁻ ω, (φ₀ (Z₀ ω)).toENNReal ∂P :=
      (ofReal_integral_eq_lintegral_ofReal hφZ₀_int
        (ae_of_all _ fun ω ↦ EReal.toReal_nonneg (hnn₀ _))).trans (lintegral_congr_ae heq_ae)
    rw [← ENNReal.ofReal_le_ofReal_iff hδ, hof]
    exact hlint_le
  rw [mem_fDivDensityBall_iff]
  refine ⟨hZ_int, hZ_nn, hZ_one, ?_, ?_, ?_⟩
  · filter_upwards [hφZ₀_top, hZ_eq] with ω hω heq; rwa [heq]
  · exact hφZ₀_int.congr (hZ_eq.mono fun _ hω ↦ congrArg (fun z ↦ (φ₀ z).toReal) hω.symm)
  · exact (integral_congr_ae (hZ_eq.mono fun _ hω ↦ congrArg (fun z ↦ (φ₀ z).toReal) hω)).trans_le
      hφZ₀_le

private lemma convex_epigraph_l1FDivRisk {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Convex ℝ {p : Lp ℝ 1 P × ℝ | l1FDivRisk P φ δ p.1 ≤ (p.2 : EReal)} := by
  intro ⟨f₁, r₁⟩ h₁ ⟨f₂, r₂⟩ h₂ a b ha hb hab
  change l1FDivRisk P φ δ (a • f₁ + b • f₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  change l1FDivRisk P φ δ f₁ ≤ (r₁ : EReal) at h₁
  change l1FDivRisk P φ δ f₂ ≤ (r₂ : EReal) at h₂
  have hsub := l1FDivRisk_add_le h1 hδ (a • f₁) (b • f₂)
  rw [l1FDivRisk_const_smul_of_nonneg hconv hlsc hbot h1 hδ ha,
    l1FDivRisk_const_smul_of_nonneg hconv hlsc hbot h1 hδ hb] at hsub
  have hscale (c : ℝ) (hc : 0 ≤ c) (x : EReal) (r : ℝ) (hx : x ≤ (r : EReal)) :
      (c : EReal) * x ≤ ((c * r : ℝ) : EReal) := by
    rcases hc.eq_or_lt with rfl | hc_pos
    · simp
    · rw [EReal.coe_mul]
      exact (EReal.coe_mul_le_coe_mul_iff hc_pos x (r : EReal)).mpr hx
  exact hsub.trans ((add_le_add (hscale a ha _ r₁ h₁) (hscale b hb _ r₂ h₂)).trans_eq
    (EReal.coe_add _ _).symm)

private lemma integrable_mul_of_memLp_top {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : MemLp Z ∞ P) (f : Lp ℝ 1 P) :
    Integrable (fun ω ↦ (f : Ω → ℝ) ω * Z ω) P := by
  have hlt : eLpNormEssSup Z P < ⊤ := by
    have he := hZ.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top hZ.aestronglyMeasurable] at he
  rw [eLpNormEssSup_lt_top_iff_isBoundedUnder] at hlt
  rcases hlt with ⟨C, hC⟩
  refine ((L1.integrable_coeFn f).abs.const_mul (C : ℝ)).mono'
    ((Lp.aestronglyMeasurable f).mul hZ.aestronglyMeasurable) ?_
  filter_upwards [eventually_map.mp hC] with ω hω
  have hZ_le : |Z ω| ≤ (C : ℝ) := by
    simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hω
  rw [Real.norm_eq_abs, abs_mul, mul_comm (C : ℝ)]
  exact mul_le_mul_of_nonneg_left hZ_le (abs_nonneg ((f : Ω → ℝ) ω))

/-- **General-space strong duality on `Lp ℝ 1 P`** ($\delta > 0$,
$1 \in \mathrm{int}(\mathrm{dom}(\phi))$): `fDivRisk P φ δ f` equals the supremum of
`∫ f * Z dP` over essentially bounded densities `Z ∈ {Z ∈ fDivDensityBall P φ δ | MemLp Z ∞ P}`,
preventing undefined non-integrable pairings when `f ∈ L¹(P) \ L^ψ(P)`. -/
theorem fDivRisk_eq_iSup_density_of_pos_delta {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0)
    (hz₁ : ∃ z₁ < 1, φ z₁ ≠ ⊤) (hz₂ : ∃ z₂ > 1, φ z₂ ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) (f : Lp ℝ 1 P) :
    fDivRisk P φ δ f =
      ⨆ Z ∈ {Z ∈ fDivDensityBall P φ δ | MemLp Z ∞ P},
        ((∫ ω, (f : Ω → ℝ) ω * Z ω ∂P : ℝ) : EReal) := by
  set S : EReal := ⨆ Z ∈ {Z ∈ fDivDensityBall P φ δ | MemLp Z ∞ P},
    ((∫ ω, (f : Ω → ℝ) ω * Z ω ∂P : ℝ) : EReal)
  refine le_antisymm ?_ (iSup₂_le fun Z ⟨hZ, hZ_memLp⟩ ↦ ?_)
  · by_contra! hlt
    have h1_memLp : MemLp (fun _ : Ω ↦ (1 : ℝ)) ∞ P := memLp_const (1 : ℝ)
    have hS_ge : ((∫ ω, (f : Ω → ℝ) ω ∂P : ℝ) : EReal) ≤ S := by
      have hle := le_iSup₂_of_le
        (f := fun Z (_ : Z ∈ {Z ∈ fDivDensityBall P φ δ | MemLp Z ∞ P}) ↦
          ((∫ ω, (f : Ω → ℝ) ω * Z ω ∂P : ℝ) : EReal))
        (fun _ : Ω ↦ (1 : ℝ)) ⟨mem_fDivDensityBall_self h1 hδ.le, h1_memLp⟩ le_rfl
      simpa only [mul_one] using hle
    have hS_ne_bot : S ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) hS_ge).ne'
    have hS_ne_top : S ≠ ⊤ := (hlt.trans_le le_top).ne
    have hS_coe : S = (S.toReal : EReal) := (EReal.coe_toReal hS_ne_top hS_ne_bot).symm
    obtain ⟨t₀, ht₀_gt, ht₀_lt⟩ :
        ∃ t₀ : ℝ, S.toReal < t₀ ∧ (t₀ : EReal) < l1FDivRisk P φ δ f := by
      rw [l1FDivRisk_apply]
      induction hr : fDivRisk P φ δ f with
      | bot => exact absurd hr (fDivRisk_ne_bot P φ hδ.le f)
      | top => exact ⟨S.toReal + 1, lt_add_one _, EReal.coe_lt_top _⟩
      | coe r =>
        rw [hr, hS_coe, EReal.coe_lt_coe_iff] at hlt
        exact ⟨(S.toReal + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    obtain ⟨ℓ, c, hle_ℓ, hℓf⟩ := TauCeti.exists_affine_le_of_lt
      (convex_epigraph_l1FDivRisk hconv hlsc hbot h1 hδ.le)
      (lowerSemicontinuous_l1FDivRisk hconv hbot h1 hz₁ hz₂ hδ)
      (fun g ↦ (l1FDivRisk_apply P φ δ g).symm ▸ fDivRisk_ne_bot P φ hδ.le g) ht₀_lt
    have hc_le : c ≤ 0 := by
      have h0 := hle_ℓ 0
      have hzero : l1FDivRisk P φ δ (0 : Lp ℝ 1 P) = 0 := by
        rw [l1FDivRisk_apply, fDivRisk_congr_ae φ δ (Lp.coeFn_zero ℝ 1 P)]
        exact fDivRisk_zero hconv hlsc hbot h1 hδ.le
      rw [hzero, map_zero, zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
      exact h0
    set Z_lp : Lp ℝ ∞ P := (MeasureTheory.Lp.dualOneEquivSigmaFinite ℝ P).symm ℓ
    set Z : Ω → ℝ := (Z_lp : Ω → ℝ)
    have hZ_bdd : ∃ M : ℝ, ∀ᵐ ω ∂P, |Z ω| ≤ M := by
      have hlt' : eLpNormEssSup Z P < ⊤ := by
        have he := (Lp.memLp Z_lp).eLpNorm_lt_top
        rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable Z_lp)] at he
      rw [eLpNormEssSup_lt_top_iff_isBoundedUnder] at hlt'
      rcases hlt' with ⟨C, hC⟩
      exact ⟨(C : ℝ), (eventually_map.mp hC).mono fun ω hω ↦ by
        simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hω⟩
    have hbound : ∀ Y : Ω → ℝ, Measurable Y → (∃ K : ℝ, ∀ ω, |Y ω| ≤ K) →
        ((∫ ω, Y ω * Z ω ∂P : ℝ) : EReal) ≤ fDivRisk P φ δ Y := by
      intro Y hYm ⟨K, hYb⟩
      have hY_int : Integrable Y P := Integrable.of_bound hYm.aestronglyMeasurable K
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hYb ω)
      set gY : Lp ℝ 1 P := (memLp_one_iff_integrable.mpr hY_int).toLp Y
      have hgY_ae : (gY : Ω → ℝ) =ᵐ[P] Y := MemLp.coeFn_toLp _
      have hYZ_eq : ∫ ω, Y ω * Z ω ∂P = ℓ gY := by
        have hdual := MeasureTheory.Lp.integral_dualOneEquivSigmaFinite_symm_mul ℓ gY
        have hcongr : ∫ ω, Y ω * Z ω ∂P = ∫ ω, Z ω * (gY : Ω → ℝ) ω ∂P :=
          integral_congr_ae (hgY_ae.mono fun ω hω ↦ by dsimp only; rw [hω, mul_comm])
        exact hcongr.trans hdual
      have hrisk_eq : l1FDivRisk P φ δ gY = fDivRisk P φ δ Y := by
        rw [l1FDivRisk_apply, fDivRisk_congr_ae φ δ hgY_ae]
      rw [hYZ_eq]
      induction hrv : fDivRisk P φ δ Y with
      | bot => exact absurd hrv (fDivRisk_ne_bot P φ hδ.le Y)
      | top => exact le_top
      | coe v =>
        have hstep (n : ℕ) : ((n : ℝ) + 1) * ℓ gY + c ≤ ((n : ℝ) + 1) * v := by
          have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h1' := hle_ℓ (((n : ℝ) + 1) • gY)
          rw [map_smul, smul_eq_mul, l1FDivRisk_const_smul_of_nonneg hconv hlsc hbot h1 hδ.le
            hn_pos.le, hrisk_eq, hrv, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h1'
          exact h1'
        rw [EReal.coe_le_coe_iff]
        by_contra! hv
        obtain ⟨n, hn⟩ := exists_nat_gt (-c / (ℓ gY - v))
        have hdiff : 0 < ℓ gY - v := sub_pos.mpr hv
        have hn' : -c < ((n : ℝ) + 1) * (ℓ gY - v) := by
          have := mul_lt_mul_of_pos_right (hn.trans (lt_add_one (n : ℝ))) hdiff
          rwa [div_mul_cancel₀ _ hdiff.ne'] at this
        linarith [hstep n]
    have hZ_mem : Z ∈ fDivDensityBall P φ δ :=
      mem_fDivDensityBall_of_forall_bdd_le_fDivRisk hconv hlsc hbot hneg h1 hz₁ hz₂ hδ.le
        (Lp.aestronglyMeasurable Z_lp) hZ_bdd hbound
    have hfZ_le : ((∫ ω, (f : Ω → ℝ) ω * Z ω ∂P : ℝ) : EReal) ≤ (S.toReal : EReal) := by
      have hle := le_iSup₂_of_le
        (f := fun Z (_ : Z ∈ {Z ∈ fDivDensityBall P φ δ | MemLp Z ∞ P}) ↦
          ((∫ ω, (f : Ω → ℝ) ω * Z ω ∂P : ℝ) : EReal))
        Z ⟨hZ_mem, Lp.memLp Z_lp⟩ le_rfl
      exact hle.trans_eq hS_coe
    have hdual_f : ∫ ω, (f : Ω → ℝ) ω * Z ω ∂P = ℓ f := by
      have hdual := MeasureTheory.Lp.integral_dualOneEquivSigmaFinite_symm_mul ℓ f
      rwa [show ∫ ω, (Z_lp : Ω → ℝ) ω * (f : Ω → ℝ) ω ∂P =
        ∫ ω, (f : Ω → ℝ) ω * Z ω ∂P from integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)]
        at hdual
    rw [EReal.coe_le_coe_iff, hdual_f] at hfZ_le
    linarith
  · rw [mem_fDivDensityBall_iff] at hZ
    rcases hZ with ⟨hZ_int, _, hZ_one, hφZ_top, hφZ_int, hφZ_le⟩
    exact integral_mul_le_fDivRisk h1 hbot δ (L1.integrable_coeFn f) hZ_int
      (integrable_mul_of_memLp_top hZ_memLp f) hZ_one hφZ_top hφZ_int hφZ_le

/-- **General-space strong duality on `Lp ℝ 1 P`** ($\delta > 0$, integrable-pairing guard):
`fDivRisk P φ δ f` equals the supremum of `∫ f * Z dP` over `Z ∈ fDivDensityBall P φ δ` for
which `f * Z` is `P`-integrable. -/
theorem fDivRisk_eq_iSup_density_of_pos_delta_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0)
    (hz₁ : ∃ z₁ < 1, φ z₁ ≠ ⊤) (hz₂ : ∃ z₂ > 1, φ z₂ ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) (f : Lp ℝ 1 P) :
    fDivRisk P φ δ f =
      ⨆ Z ∈ {Z ∈ fDivDensityBall P φ δ | Integrable (fun ω ↦ (f : Ω → ℝ) ω * Z ω) P},
        ((∫ ω, (f : Ω → ℝ) ω * Z ω ∂P : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun Z ⟨hZ, hfZ⟩ ↦ ?_)
  · rw [fDivRisk_eq_iSup_density_of_pos_delta hconv hlsc hbot hneg h1 hz₁ hz₂ hδ f]
    refine iSup₂_le fun Z ⟨hZ, hZ_memLp⟩ ↦ le_iSup₂_of_le
      (f := fun Z (_ : Z ∈ {Z ∈ fDivDensityBall P φ δ |
        Integrable (fun ω ↦ (f : Ω → ℝ) ω * Z ω) P}) ↦
        ((∫ ω, (f : Ω → ℝ) ω * Z ω ∂P : ℝ) : EReal))
      Z ⟨hZ, integrable_mul_of_memLp_top hZ_memLp f⟩ le_rfl
  · rw [mem_fDivDensityBall_iff] at hZ
    rcases hZ with ⟨hZ_int, _, hZ_one, hφZ_top, hφZ_int, hφZ_le⟩
    exact integral_mul_le_fDivRisk h1 hbot δ (L1.integrable_coeFn f) hZ_int hfZ
      hZ_one hφZ_top hφZ_int hφZ_le

end L1StrongDuality

end ProbabilityTheory
