/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Covering.ApproximateDiff.WhitneyLusin

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count

/-!
# Federer's Area Formula and Lusin Condition (N)

This module proves Federer's area / change-of-variables formula and the null-set
redefinition theorem for maps failing Lusin's condition (N):

1. **Lusin condition (N)**: `MeasureTheory.SatisfiesLusinN` and its invariance under
   `DifferentiableOn` maps (`DifferentiableOn.satisfiesLusinN`).
2. **Countable `C¹`-injective exhaustion**: an a.e. approximately differentiable map
   `Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` on an open set `U` decomposes `U`
   into countably many pairwise disjoint Borel sets `A p` on each of which `Φ` agrees with an
   injective `C¹` map, a Borel singular set `U_sing` on which `approxDeriv Φ U = 0` det and
   `volume (Φ '' U_sing) = 0`, and a Lebesgue-null set `Z`.
3. **Federer's Area Formula**: both the `ℝ≥0∞`-valued `lintegral` version
   (`MeasureTheory.lintegral_comp_mul_abs_det_approxDeriv_eq_lintegral_mul_encard`) and the
   Bochner `IntegrableOn` / `integral` versions
   (`MeasureTheory.integrableOn_abs_det_approxDeriv_smul_iff`,
   `MeasureTheory.integral_comp_abs_det_approxDeriv_smul_eq_integral_encard_toReal_smul`), plus
   null-set redefinition (`MeasureTheory.exists_null_redefine_satisfiesLusinN`).

## Main declarations

* `MeasureTheory.SatisfiesLusinN`
* `MeasureTheory.lintegral_comp_mul_abs_det_approxDeriv_eq_lintegral_mul_encard`
* `MeasureTheory.integrableOn_abs_det_approxDeriv_smul_iff`
* `MeasureTheory.integral_comp_abs_det_approxDeriv_smul_eq_integral_encard_toReal_smul`
* `MeasureTheory.exists_null_redefine_satisfiesLusinN`

## References

* Paweł Goldstein, Zofia Grochulska, Piotr Hajłasz, *Constructing diffeomorphisms and
  homeomorphisms with prescribed derivative*, arXiv:2312.13078 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set Topology MeasureTheory.Measure
open scoped ENNReal NNReal

namespace MeasureTheory

section LusinConditionN

variable {E F : Type*} [MeasureSpace E] [MeasureSpace F]

/-- A map `Φ : E → F` satisfies **Lusin's condition (N)** on `s : Set E` if it maps every
Lebesgue-null subset of `s` to a Lebesgue-null subset of `F`. -/
def SatisfiesLusinN (Φ : E → F) (s : Set E) : Prop :=
  ∀ Z ⊆ s, volume Z = 0 → volume (Φ '' Z) = 0

/-- Definitional unfolding of `MeasureTheory.SatisfiesLusinN`. -/
theorem satisfiesLusinN_def (Φ : E → F) (s : Set E) :
    SatisfiesLusinN Φ s = (∀ Z ⊆ s, volume Z = 0 → volume (Φ '' Z) = 0) :=
  rfl

/-- Equivalence unfolding of `MeasureTheory.SatisfiesLusinN`. -/
@[simp, grind =]
theorem satisfiesLusinN_iff {Φ : E → F} {s : Set E} :
    SatisfiesLusinN Φ s ↔ ∀ Z ⊆ s, volume Z = 0 → volume (Φ '' Z) = 0 :=
  Iff.rfl

theorem SatisfiesLusinN.mono {Φ : E → F} {s t : Set E}
    (h : SatisfiesLusinN Φ t) (hst : s ⊆ t) : SatisfiesLusinN Φ s :=
  fun Z hZs hZ0 ↦ h Z (hZs.trans hst) hZ0

theorem SatisfiesLusinN.image_eq_zero {Φ : E → F} {s Z : Set E}
    (h : SatisfiesLusinN Φ s) (hZs : Z ⊆ s) (hZ0 : volume Z = 0) : volume (Φ '' Z) = 0 :=
  h Z hZs hZ0

theorem SatisfiesLusinN.congr {Φ Ψ : E → F} {s : Set E}
    (hEq : EqOn Φ Ψ s) (h : SatisfiesLusinN Φ s) : SatisfiesLusinN Ψ s := fun Z hZs hZ0 ↦ by
  rw [← (hEq.mono hZs).image_eq]
  exact h Z hZs hZ0

end LusinConditionN

/-- Any differentiable map on `s` in a finite-dimensional normed space with an additive Haar
`volume` satisfies Lusin's condition (N) on `s`. -/
theorem _root_.DifferentiableOn.satisfiesLusinN {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {Φ : E → E} {s : Set E}
    (hΦ : DifferentiableOn ℝ Φ s) : SatisfiesLusinN Φ s := fun _ hZs hZ0 ↦
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hΦ.mono hZs) hZ0

section Congruences

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Congruence of `approxDeriv` when approximate differentiability holds for the same linear
maps. -/
theorem approxDeriv_congr_iff {f g : E → F} {s t : Set E} {x : E}
    (h : ∀ L, HasApproxDiffAtOn f s x L ↔ HasApproxDiffAtOn g t x L) :
    approxDeriv f s x = approxDeriv g t x := by
  have heq : HasApproxDiffAtOn f s x = HasApproxDiffAtOn g t x := funext fun L ↦ propext (h L)
  simp only [approxDeriv_def]
  change (fun P : (E →L[ℝ] F) → Prop ↦
      @dite _ (∃ L, P L) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0))
      (HasApproxDiffAtOn f s x) =
    (fun P : (E →L[ℝ] F) → Prop ↦
      @dite _ (∃ L, P L) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0))
      (HasApproxDiffAtOn g t x)
  rw [heq]

end Congruences

section OpenRestriction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On an open subset `V ⊆ U`, approximate differentiability at `x ∈ V` agrees with approximate
differentiability on `U`. -/
theorem hasApproxDiffAtOn_of_subset_isOpen_iff {f : E → F} {V U : Set E} (hV : IsOpen V)
    (hVU : V ⊆ U) {x : E} (hxV : x ∈ V) {L : E →L[ℝ] F} :
    HasApproxDiffAtOn f V x L ↔ HasApproxDiffAtOn f U x L := by
  refine ⟨fun h ↦ h.mono hVU, fun h ε hε ↦ ?_⟩
  have heq : {y ∈ V | ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖} =
      V ∩ {y ∈ U | ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖} := by
    ext y; simp only [mem_inter_iff, mem_ofPred_eq]; exact ⟨fun ⟨hv, hle⟩ ↦ ⟨hv, hVU hv, hle⟩,
      fun ⟨hv, _, hle⟩ ↦ ⟨hv, hle⟩⟩
  rw [heq, TauCeti.essentialInterior_inter hV.measurableSet.nullMeasurableSet]
  exact ⟨TauCeti.interior_subset_essentialInterior (by rwa [hV.interior_eq]), h ε hε⟩

/-- On an open subset `V ⊆ U`, `approxDeriv f V x = approxDeriv f U x` for every `x ∈ V`. -/
theorem approxDeriv_eq_of_subset_isOpen {f : E → F} {V U : Set E} (hV : IsOpen V)
    (hVU : V ⊆ U) {x : E} (hxV : x ∈ V) : approxDeriv f V x = approxDeriv f U x :=
  approxDeriv_congr_iff fun _ ↦ hasApproxDiffAtOn_of_subset_isOpen_iff hV hVU hxV

end OpenRestriction

section FedererAreaFormula

private lemma coe_encard_iUnion_eq_tsum {α : Type*} (t : ℕ → Set α)
    (ht : Pairwise (Disjoint on t)) :
    ((⋃ p : ℕ, t p).encard : ℝ≥0∞) = ∑' p : ℕ, ((t p).encard : ℝ≥0∞) := by
  have h1 : @Measure.count α ⊤ (⋃ p : ℕ, t p) = ∑' p : ℕ, @Measure.count α ⊤ (t p) :=
    measure_iUnion (m0 := ⊤) (μ := @Measure.count α ⊤) ht fun _ ↦ trivial
  rw [@Measure.count_apply α ⊤ _ trivial] at h1
  simpa only [@Measure.count_apply α ⊤ _ trivial] using h1

/-- Measurable partition of an open domain `U` into countably many pieces `A p` on which an a.e.
approximately differentiable map `Φ` agrees with a `C¹` map having invertible derivative and is
injective, a singular set `U_sing` where `(approxDeriv Φ U x).det = 0` with
`volume (Φ '' U_sing) = 0`, and a Lebesgue-null remainder `Z`. -/
theorem exists_pairwise_disjoint_injOn_approxDiff {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict U))
    (hΦ_diff : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn Φ U x L) :
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin n))) (U_sing Z : Set (EuclideanSpace ℝ (Fin n))),
      Pairwise (Disjoint on A) ∧ (∀ p, MeasurableSet (A p)) ∧ (∀ p, A p ⊆ U) ∧
        (∀ p, InjOn Φ (A p)) ∧
        (∀ p, ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContDiff ℝ 1 g ∧ EqOn g Φ (A p) ∧
            ∀ x ∈ A p, fderiv ℝ g x = approxDeriv Φ U x) ∧
        (∀ p, ∀ x ∈ A p, (approxDeriv Φ U x).det ≠ 0) ∧
        MeasurableSet U_sing ∧ U_sing ⊆ U ∧
        (∀ x ∈ U_sing, (approxDeriv Φ U x).det = 0) ∧
        volume (Φ '' U_sing) = 0 ∧
        MeasurableSet Z ∧ Z ⊆ U ∧ volume Z = 0 ∧
        U = (⋃ p, A p) ∪ U_sing ∪ Z ∧
        Disjoint (⋃ p, A p) U_sing ∧ Disjoint (⋃ p, A p) Z ∧ Disjoint U_sing Z := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let U_m : ℕ → Set E := fun m ↦ U ∩ ball 0 (m + 1 : ℝ)
  have hU_m_open : ∀ m, IsOpen (U_m m) := fun m ↦ hU.inter isOpen_ball
  have hU_m_fin : ∀ m, volume (U_m m) < ⊤ := fun m ↦
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have hU_m_cov : U = ⋃ m : ℕ, U_m m := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨m, hx, mem_ball_zero_iff.2 (hm.trans (by linarith))⟩
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      exact hm.1
  have hpiece : ∀ m k : ℕ, ∃ K ⊆ U_m m, IsCompact K ∧
      volume (U_m m \ K) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) ∧
      ∃ g : E → E, ContDiff ℝ 1 g ∧ EqOn g Φ K ∧
        ∀ x ∈ K, fderiv ℝ g x = approxDeriv Φ U x := fun m k ↦ by
    have hΦ_m : ∀ᵐ x ∂(volume.restrict (U_m m)), ∃ L, HasApproxDiffAtOn Φ (U_m m) x L := by
      have hsub := ae_mono (Measure.restrict_mono (show U_m m ⊆ U from inter_subset_left) le_rfl)
        hΦ_diff
      have hmem := ae_restrict_mem (μ := volume) (hU_m_open m).measurableSet
      filter_upwards [hsub, hmem] with x ⟨L, hL⟩ hx
      exact ⟨L, (hasApproxDiffAtOn_of_subset_isOpen_iff (hU_m_open m) inter_subset_left hx).2 hL⟩
    obtain ⟨K, hKU, hK_comp, hvol, g, hgcd, hgf, hgfderiv⟩ :=
      exists_isCompact_contDiff_eqOn_of_ae_hasApproxDiffAtOn (hU_m_open m) (hU_m_fin m)
        (hΦ_meas.mono_measure
          (Measure.restrict_mono (show U_m m ⊆ U from inter_subset_left) le_rfl))
        hΦ_m (ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)) (k + 1))
    refine ⟨K, hKU, hK_comp, hvol, g, hgcd, hgf, fun x hxK ↦ ?_⟩
    rw [hgfderiv x hxK, approxDeriv_eq_of_subset_isOpen (hU_m_open m) inter_subset_left (hKU hxK)]
  choose K_mk hK_sub_m hK_comp_mk hK_vol_mk g_mk hg_cd_mk hg_eq_mk hg_fd_mk using hpiece
  let K : ℕ → Set E := fun i ↦ K_mk (Nat.unpair i).1 (Nat.unpair i).2
  let g : ℕ → E → E := fun i ↦ g_mk (Nat.unpair i).1 (Nat.unpair i).2
  have hK_sub : ∀ i, K i ⊆ U := fun i ↦
    (hK_sub_m _ _).trans inter_subset_left
  have hK_comp : ∀ i, IsCompact (K i) := fun i ↦ hK_comp_mk _ _
  have hg_cd : ∀ i, ContDiff ℝ 1 (g i) := fun i ↦ hg_cd_mk _ _
  have hg_eq : ∀ i, EqOn (g i) Φ (K i) := fun i ↦ hg_eq_mk _ _
  have hg_fd : ∀ i, ∀ x ∈ K i, fderiv ℝ (g i) x = approxDeriv Φ U x := fun i ↦ hg_fd_mk _ _
  let K_sing : ℕ → Set E := fun i ↦ {x ∈ K i | (fderiv ℝ (g i) x).det = 0}
  have hK_sing_meas : ∀ i, MeasurableSet (K_sing i) := fun i ↦
    (hK_comp i).measurableSet.inter
      ((isClosed_singleton.preimage (ContinuousLinearMap.continuous_det.comp
        ((hg_cd i).continuous_fderiv one_ne_zero))).measurableSet)
  let U_sing : Set E := ⋃ i : ℕ, K_sing i
  have hU_sing_meas : MeasurableSet U_sing := .iUnion hK_sing_meas
  have hU_sing_sub : U_sing ⊆ U := iUnion_subset fun i ↦ sep_subset _ _ |>.trans (hK_sub i)
  have hU_sing_det : ∀ x ∈ U_sing, (approxDeriv Φ U x).det = 0 := fun x hx ↦ by
    obtain ⟨i, hxK, hdet⟩ := mem_iUnion.1 hx
    rw [← hg_fd i x hxK, hdet]
  have hU_sing_vol : volume (Φ '' U_sing) = 0 := by
    have hpiece0 : ∀ i : ℕ, volume (Φ '' K_sing i) = 0 := fun i ↦ by
      rw [← ((hg_eq i).mono (sep_subset _ _)).image_eq]
      exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (fun x _ ↦ ((hg_cd i).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        (fun _ hx ↦ hx.2)
    rw [show Φ '' U_sing = ⋃ i : ℕ, Φ '' K_sing i by exact image_iUnion]
    exact measure_iUnion_null hpiece0
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let dec : ℕ → ℕ × ℕ × ℕ := fun p ↦
    ((Nat.unpair p).1, (Nat.unpair (Nat.unpair p).2).1, (Nat.unpair (Nat.unpair p).2).2)
  let P : ℕ → Set E := fun p ↦
    let i := (dec p).1; let j := (dec p).2.1; let q := (dec p).2.2
    if InjOn (g i) (ball (d j) (1 / (q + 1 : ℝ))) then
      (K i ∩ ball (d j) (1 / (q + 1 : ℝ))) \ U_sing
    else ∅
  have hP_meas : ∀ p, MeasurableSet (P p) := fun p ↦ by
    dsimp [P]; split_ifs
    · exact ((hK_comp _).measurableSet.inter measurableSet_ball).diff hU_sing_meas
    · exact MeasurableSet.empty
  let A : ℕ → Set E := disjointed P
  have hA_disj : Pairwise (Disjoint on A) := disjoint_disjointed P
  have hA_meas : ∀ p, MeasurableSet (A p) := MeasurableSet.disjointed hP_meas
  have hA_sub_P : ∀ p, A p ⊆ P p := fun p ↦ disjointed_subset P p
  have hA_sub : ∀ p, A p ⊆ U := fun p x hx ↦ by
    have hxp := hA_sub_P p hx
    dsimp [P] at hxp; split_ifs at hxp
    · exact hK_sub _ hxp.1.1
    · exact hxp.elim
  have hA_inj : ∀ p, InjOn Φ (A p) := fun p x hx y hy hxy ↦ by
    have hxp := hA_sub_P p hx
    have hyp := hA_sub_P p hy
    dsimp [P] at hxp hyp; split_ifs at hxp hyp with hinj
    · have hgx := (hg_eq _ hxp.1.1).trans hxy
      have hgy := (hg_eq _ hyp.1.1).symm
      exact hinj hxp.1.2 hyp.1.2 (hgx.trans hgy)
    · exact hxp.elim
  have hA_cd : ∀ p, ∃ h : E → E, ContDiff ℝ 1 h ∧ EqOn h Φ (A p) ∧
      ∀ x ∈ A p, fderiv ℝ h x = approxDeriv Φ U x := fun p ↦ by
    refine ⟨g (dec p).1, hg_cd _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hxp := hA_sub_P p hx; dsimp [P] at hxp; split_ifs at hxp
      · exact hg_eq _ hxp.1.1
      · exact hxp.elim
    · have hxp := hA_sub_P p hx; dsimp [P] at hxp; split_ifs at hxp
      · exact hg_fd _ x hxp.1.1
      · exact hxp.elim
  have hUnion_P : ⋃ p : ℕ, P p = (⋃ i : ℕ, K i) \ U_sing := by
    ext x; refine ⟨fun hx ↦ ?_, fun ⟨hxK, hxS⟩ ↦ ?_⟩
    · obtain ⟨p, hxp⟩ := mem_iUnion.1 hx
      dsimp [P] at hxp; split_ifs at hxp
      · exact ⟨mem_iUnion.2 ⟨_, hxp.1.1⟩, hxp.2⟩
      · exact hxp.elim
    · obtain ⟨i, hxKi⟩ := mem_iUnion.1 hxK
      have hdet : (fderiv ℝ (g i) x).det ≠ 0 := fun h0 ↦ hxS (mem_iUnion.2 ⟨i, hxKi, h0⟩)
      let e : E ≃L[ℝ] E :=
        ((fderiv ℝ (g i) x : E →ₗ[ℝ] E).equivOfDetNeZero hdet).toContinuousLinearEquiv
      have he_coe : (e : E →L[ℝ] E) = fderiv ℝ (g i) x := by ext v; rfl
      have hstrict : HasStrictFDerivAt (g i) (e : E →L[ℝ] E) x :=
        he_coe ▸ (hg_cd i).hasStrictFDerivAt one_ne_zero
      let ψ := hstrict.toOpenPartialHomeomorph (g i)
      obtain ⟨r, hr, hr_sub⟩ :=
        Metric.isOpen_iff.1 ψ.open_source x hstrict.mem_toOpenPartialHomeomorph_source
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt (half_pos hr)
      obtain ⟨j, hj⟩ := Metric.denseRange_iff.1 hd x (1 / (q + 1 : ℝ)) (by positivity)
      let p := Nat.pair i (Nat.pair j q)
      have hdec : dec p = (i, j, q) := by simp [dec, p]
      have hball_sub : ball (d j) (1 / (q + 1 : ℝ)) ⊆ ψ.source := fun y hy ↦ hr_sub (by
        rw [mem_ball] at hy ⊢
        calc dist y x ≤ dist y (d j) + dist (d j) x := dist_triangle _ _ _
          _ < 1 / (q + 1 : ℝ) + 1 / (q + 1 : ℝ) := by
              rw [dist_comm (d j) x]; exact add_lt_add hy hj
          _ < r / 2 + r / 2 := add_lt_add hq hq
          _ = r := add_halves r)
      have hinj : InjOn (g i) (ball (d j) (1 / (q + 1 : ℝ))) := ψ.injOn.mono hball_sub
      refine mem_iUnion.2 ⟨p, ?_⟩
      dsimp [P]; rw [hdec]; dsimp
      split_ifs
      exact ⟨⟨hxKi, mem_ball.2 hj⟩, hxS⟩
  have hUnion_A : ⋃ p : ℕ, A p = (⋃ i : ℕ, K i) \ U_sing := by
    rw [iUnion_disjointed, hUnion_P]
  let Z : Set E := U \ ⋃ i : ℕ, K i
  have hZ_meas : MeasurableSet Z :=
    hU.measurableSet.diff (.iUnion fun i ↦ (hK_comp i).measurableSet)
  have hZ_vol : volume Z = 0 := by
    have hZ_sub : Z ⊆ ⋃ m : ℕ, U_m m \ ⋃ k : ℕ, K_mk m k := fun x ⟨hxU, hxK⟩ ↦ by
      rw [hU_m_cov] at hxU
      obtain ⟨m, hxm⟩ := mem_iUnion.1 hxU
      refine mem_iUnion.2 ⟨m, hxm, fun hxk ↦ hxK ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hxk
      exact mem_iUnion.2 ⟨Nat.pair m k, by simpa [K] using hk⟩
    have hm_vol : ∀ m : ℕ, volume (U_m m \ ⋃ k : ℕ, K_mk m k) = 0 := fun m ↦ by
      rw [← nonpos_iff_eq_zero]
      have hle : ∀ k : ℕ, volume (U_m m \ ⋃ k' : ℕ, K_mk m k') ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
        fun k ↦ (measure_mono (sdiff_subset_sdiff_right (subset_iUnion (K_mk m) k))).trans
          (hK_vol_mk m k).le
      exact ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) |>.comp
        (tendsto_add_atTop_nat 1)) (Eventually.of_forall hle)
    exact measure_mono_null hZ_sub (measure_iUnion_null hm_vol)
  have hU_eq : U = (⋃ p, A p) ∪ U_sing ∪ Z := by
    rw [hUnion_A]
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · by_cases hxK : x ∈ ⋃ i, K i
      · by_cases hxS : x ∈ U_sing
        · exact Or.inl (Or.inr hxS)
        · exact Or.inl (Or.inl ⟨hxK, hxS⟩)
      · exact Or.inr ⟨hx, hxK⟩
    · rcases hx with (⟨hxK, _⟩ | hxS) | hxZ
      · obtain ⟨i, hxi⟩ := mem_iUnion.1 hxK; exact hK_sub i hxi
      · exact hU_sing_sub hxS
      · exact hxZ.1
  have hA_det : ∀ p, ∀ x ∈ A p, (approxDeriv Φ U x).det ≠ 0 := fun p x hx hdet ↦ by
    have hxp := hA_sub_P p hx
    dsimp [P] at hxp; split_ifs at hxp
    · exact hxp.2 (mem_iUnion.2 ⟨(dec p).1, hxp.1.1, by rw [hg_fd _ x hxp.1.1, hdet]⟩)
    · exact hxp.elim
  refine ⟨A, U_sing, Z, hA_disj, hA_meas, hA_sub, hA_inj, hA_cd, hA_det, hU_sing_meas, hU_sing_sub,
    hU_sing_det, hU_sing_vol, hZ_meas, sdiff_subset, hZ_vol, hU_eq, ?_, ?_, ?_⟩
  · rw [hUnion_A]; exact disjoint_sdiff_self_left
  · rw [hUnion_A]; exact disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1
  · exact disjoint_left.2 fun _ h1 h2 ↦ h2.2 (mem_iUnion.2 (by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h1; exact ⟨i, hi.1⟩))

private lemma lintegral_abs_det_approxDeriv_eq_sum_pieces {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin n))} {U_sing Z : Set (EuclideanSpace ℝ (Fin n))}
    (hA_disj : Pairwise (Disjoint on A)) (hA_meas : ∀ p, MeasurableSet (A p))
    (hA_inj : ∀ p, InjOn Φ (A p))
    (hA_cd : ∀ p, ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ 1 g ∧ EqOn g Φ (A p) ∧ ∀ x ∈ A p, fderiv ℝ g x = approxDeriv Φ U x)
    (hU_sing_meas : MeasurableSet U_sing)
    (hU_sing_det : ∀ x ∈ U_sing, (approxDeriv Φ U x).det = 0)
    (hZ_meas : MeasurableSet Z) (hZ_vol : volume Z = 0)
    (hU_eq : U = (⋃ p, A p) ∪ U_sing ∪ Z)
    (hdisj1 : Disjoint (⋃ p, A p) U_sing) (hdisj2 : Disjoint (⋃ p, A p) Z)
    (hdisj3 : Disjoint U_sing Z) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x in U, f (Φ x) * ENNReal.ofReal |(approxDeriv Φ U x).det| =
      ∑' p : ℕ, ∫⁻ y in Φ '' A p, f y := by
  have hUnion_meas : MeasurableSet (⋃ p, A p) := .iUnion hA_meas
  have hlhs_split :
      ∫⁻ x in U, f (Φ x) * ENNReal.ofReal |(approxDeriv Φ U x).det| =
        (∫⁻ x in ⋃ p, A p, f (Φ x) * ENNReal.ofReal |(approxDeriv Φ U x).det|) +
          (∫⁻ x in U_sing, f (Φ x) * ENNReal.ofReal |(approxDeriv Φ U x).det|) +
          ∫⁻ x in Z, f (Φ x) * ENNReal.ofReal |(approxDeriv Φ U x).det| := by
    rw [hU_eq, lintegral_union hZ_meas (hdisj2.union_left hdisj3),
      lintegral_union hU_sing_meas hdisj1]
  have hsing0 : ∫⁻ x in U_sing, f (Φ x) * ENNReal.ofReal |(approxDeriv Φ U x).det| = 0 := by
    have hae : ∀ᵐ x ∂(volume.restrict U_sing),
        f (Φ x) * ENNReal.ofReal |(approxDeriv Φ U x).det| = 0 := by
      filter_upwards [ae_restrict_mem hU_sing_meas] with x hx
      simp [hU_sing_det x hx]
    rw [lintegral_congr_ae hae, lintegral_zero]
  have hZ0 : ∫⁻ x in Z, f (Φ x) * ENNReal.ofReal |(approxDeriv Φ U x).det| = 0 := by
    simp [Measure.restrict_eq_zero.2 hZ_vol]
  rw [hlhs_split, hsing0, hZ0, add_zero, add_zero, lintegral_iUnion hA_meas hA_disj]
  refine tsum_congr fun p ↦ ?_
  obtain ⟨g, hg_cd, hg_eq, hg_fd⟩ := hA_cd p
  have h_eq_integrand :
      (∫⁻ x in A p, f (Φ x) * ENNReal.ofReal |(approxDeriv Φ U x).det|) =
        ∫⁻ x in A p, ENNReal.ofReal |(fderiv ℝ g x).det| * f (g x) := by
    refine setLIntegral_congr_fun (hA_meas p) fun x hx ↦ ?_
    rw [hg_eq hx, hg_fd x hx, mul_comm]
  rw [h_eq_integrand, ← hg_eq.image_eq]
  exact (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hA_meas p)
    (fun x _ ↦ (hg_cd.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    (hg_eq.injOn_iff.2 (hA_inj p)) f).symm

private lemma image_approxDiff_ae_eq {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin n))} {U_sing Z : Set (EuclideanSpace ℝ (Fin n))}
    (hA_meas : ∀ p, MeasurableSet (A p)) (hA_sub : ∀ p, A p ⊆ U)
    (hA_inj : ∀ p, InjOn Φ (A p))
    (hA_cd : ∀ p, ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ 1 g ∧ EqOn g Φ (A p) ∧ ∀ x ∈ A p, fderiv ℝ g x = approxDeriv Φ U x)
    (hU_sing_vol : volume (Φ '' U_sing) = 0)
    (hZ_sub : Z ⊆ U) (hZ_vol : volume Z = 0)
    (hU_eq : U = (⋃ p, A p) ∪ U_sing ∪ Z) (hN : SatisfiesLusinN Φ U) :
    (∀ p, MeasurableSet (Φ '' A p)) ∧
      volume (Φ '' U_sing ∪ Φ '' Z) = 0 ∧
      Φ '' U =ᵐ[volume] ⋃ p, Φ '' A p := by
  have hB_meas : ∀ p, MeasurableSet (Φ '' A p) := fun p ↦ by
    obtain ⟨g, hg_cd, hg_eq, _⟩ := hA_cd p
    rw [← hg_eq.image_eq]
    exact measurable_image_of_fderivWithin (hA_meas p)
      (fun x _ ↦ (hg_cd.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (hg_eq.injOn_iff.2 (hA_inj p))
  have hM_bad_vol : volume (Φ '' U_sing ∪ Φ '' Z) = 0 :=
    measure_union_null hU_sing_vol (hN.image_eq_zero hZ_sub hZ_vol)
  have himg_eq : Φ '' U = (⋃ p, Φ '' A p) ∪ (Φ '' U_sing ∪ Φ '' Z) := by
    rw [hU_eq, image_union, image_union, image_iUnion, union_assoc]
  refine ⟨hB_meas, hM_bad_vol, ae_eq_set.2 ⟨?_, ?_⟩⟩
  · refine measure_mono_null (fun y hy ↦ ?_) hM_bad_vol
    rw [himg_eq] at hy
    rcases hy.1 with hB | hM
    · exact (hy.2 hB).elim
    · exact hM
  · rw [sdiff_eq_empty.2 (iUnion_subset fun p ↦ image_mono (hA_sub p)), measure_empty]

private lemma encard_fiber_eq_tsum_indicator {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin n))} {U_sing Z : Set (EuclideanSpace ℝ (Fin n))}
    (hA_disj : Pairwise (Disjoint on A)) (hA_sub : ∀ p, A p ⊆ U)
    (hA_inj : ∀ p, InjOn Φ (A p)) (hU_eq : U = (⋃ p, A p) ∪ U_sing ∪ Z)
    {y : EuclideanSpace ℝ (Fin n)} (hyM : y ∉ Φ '' U_sing ∪ Φ '' Z) :
    ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞) = ∑' p : ℕ, (Φ '' A p).indicator 1 y := by
  have hfib_eq : Φ ⁻¹' {y} ∩ U = ⋃ p : ℕ, (Φ ⁻¹' {y} ∩ A p) := by
    ext x; refine ⟨fun ⟨hxΦ, hxU⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [hU_eq] at hxU
      rcases hxU with (hxA | hxS) | hxZ
      · obtain ⟨p, hxp⟩ := mem_iUnion.1 hxA; exact mem_iUnion.2 ⟨p, hxΦ, hxp⟩
      · exact (hyM (Or.inl ⟨x, hxS, hxΦ⟩)).elim
      · exact (hyM (Or.inr ⟨x, hxZ, hxΦ⟩)).elim
    · obtain ⟨p, hxΦ, hxp⟩ := mem_iUnion.1 hx; exact ⟨hxΦ, hA_sub p hxp⟩
  have hfib_disj : Pairwise (Disjoint on fun p ↦ Φ ⁻¹' {y} ∩ A p) :=
    hA_disj.mono fun p q hpq ↦ hpq.mono inter_subset_right inter_subset_right
  have henc_piece : ∀ p : ℕ, ((Φ ⁻¹' {y} ∩ A p).encard : ℝ≥0∞) = (Φ '' A p).indicator 1 y :=
    fun p ↦ by
    by_cases hyB : y ∈ Φ '' A p
    · obtain ⟨x₀, hx₀A, rfl⟩ := hyB
      have hsing : Φ ⁻¹' {Φ x₀} ∩ A p = {x₀} := by
        ext x; refine ⟨fun ⟨hxΦ, hxA⟩ ↦ ?_, fun hx ↦ ?_⟩
        · rw [mem_singleton_iff]; exact hA_inj p hxA hx₀A hxΦ
        · rw [mem_singleton_iff] at hx; subst hx; exact ⟨rfl, hx₀A⟩
      have hyB' : Φ x₀ ∈ Φ '' A p := ⟨x₀, hx₀A, rfl⟩
      simp [hsing, indicator_of_mem hyB']
    · have hemp : Φ ⁻¹' {y} ∩ A p = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨hxΦ, hxA⟩ ↦
        hyB ⟨x, hxA, hxΦ⟩
      simp [hemp, indicator_of_notMem hyB]
  rw [hfib_eq, coe_encard_iUnion_eq_tsum _ hfib_disj]
  exact tsum_congr henc_piece

/-- **Federer's Area / Change-of-Variables Formula (`ℝ≥0∞` version).**
For an open set `U ⊆ EuclideanSpace ℝ (Fin n)`, an a.e. strongly measurable and a.e.
approximately differentiable map `Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`
satisfying Lusin's condition (N) on `U`, and a measurable `f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞`,
`∫⁻ x in U, f (Φ x) * ENNReal.ofReal |(approxDeriv Φ U x).det| =
  ∫⁻ y in Φ '' U, f y * ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞)`. -/
theorem lintegral_comp_mul_abs_det_approxDeriv_eq_lintegral_mul_encard {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict U))
    (hΦ_diff : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn Φ U x L)
    (hN : SatisfiesLusinN Φ U) {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in U, f (Φ x) * ENNReal.ofReal |(approxDeriv Φ U x).det| =
      ∫⁻ y in Φ '' U, f y * ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞) := by
  obtain ⟨A, U_sing, Z, hA_disj, hA_meas, hA_sub, hA_inj, hA_cd, _, hU_sing_meas, _,
    hU_sing_det, hU_sing_vol, hZ_meas, hZ_sub, hZ_vol, hU_eq, hdisj1, hdisj2, hdisj3⟩ :=
    exists_pairwise_disjoint_injOn_approxDiff hU hΦ_meas hΦ_diff
  have hlhs := lintegral_abs_det_approxDeriv_eq_sum_pieces hA_disj hA_meas hA_inj hA_cd
    hU_sing_meas hU_sing_det hZ_meas hZ_vol hU_eq hdisj1 hdisj2 hdisj3 f
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun p ↦ Φ '' A p
  obtain ⟨hB_meas, hM_bad_vol, himg_ae⟩ := image_approxDiff_ae_eq hA_meas hA_sub hA_inj hA_cd
    hU_sing_vol hZ_sub hZ_vol hU_eq hN
  have hmult_ae : ∀ᵐ y ∂(volume.restrict (⋃ p, B p)),
      f y * ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞) = ∑' p : ℕ, (B p).indicator f y := by
    filter_upwards [ae_mono Measure.restrict_le_self (measure_eq_zero_iff_ae_notMem.1 hM_bad_vol)]
      with y hyM
    rw [encard_fiber_eq_tsum_indicator hA_disj hA_sub hA_inj hU_eq hyM, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    by_cases hyB : y ∈ B p
    · rw [indicator_of_mem hyB, indicator_of_mem hyB, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hyB, indicator_of_notMem hyB, mul_zero]
  rw [hlhs, setLIntegral_congr himg_ae, lintegral_congr_ae hmult_ae,
    lintegral_tsum fun p ↦ (hf.indicator (hB_meas p)).aemeasurable]
  refine tsum_congr fun p ↦ ?_
  rw [setLIntegral_indicator (hB_meas p), inter_eq_left.2 (subset_iUnion B p)]

/-- **Integrability criterion in Federer's Area Formula (Bochner version).**
For a normed-space-valued integrand `f : EuclideanSpace ℝ (Fin n) → G`,
`x ↦ |(approxDeriv Φ U x).det| • f (Φ x)` is integrable on `U` iff `f y = 0` or the fiber
`Φ ⁻¹' {y} ∩ U` is finite for a.e. `y ∈ Φ '' U`, and
`y ↦ ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal • f y` is integrable on `Φ '' U`. -/
theorem integrableOn_abs_det_approxDeriv_smul_iff {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict U))
    (hΦ_diff : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn Φ U x L)
    (hN : SatisfiesLusinN Φ U) (f : EuclideanSpace ℝ (Fin n) → G) :
    IntegrableOn (fun x ↦ |(approxDeriv Φ U x).det| • f (Φ x)) U ↔
      (∀ᵐ y ∂(volume.restrict (Φ '' U)), f y = 0 ∨ (Φ ⁻¹' {y} ∩ U).Finite) ∧
        IntegrableOn (fun y ↦ ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal • f y) (Φ '' U) := by
  obtain ⟨A, U_sing, Z, hA_disj, hA_meas, hA_sub, hA_inj, hA_cd, hA_det, hU_sing_meas, hU_sing_sub,
    hU_sing_det, hU_sing_vol, hZ_meas, hZ_sub, hZ_vol, hU_eq, hdisj1, hdisj2, hdisj3⟩ :=
    exists_pairwise_disjoint_injOn_approxDiff hU hΦ_meas hΦ_diff
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun p ↦ Φ '' A p
  obtain ⟨hB_meas, hM_bad_vol, himg_ae⟩ := image_approxDiff_ae_eq hA_meas hA_sub hA_inj hA_cd
    hU_sing_vol hZ_sub hZ_vol hU_eq hN
  have henc_ae : ∀ᵐ y ∂(volume.restrict (Φ '' U)),
      ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞) = ∑' p : ℕ, (B p).indicator 1 y := by
    filter_upwards [ae_mono Measure.restrict_le_self (measure_eq_zero_iff_ae_notMem.1 hM_bad_vol)]
      with y hyM
    exact encard_fiber_eq_tsum_indicator hA_disj hA_sub hA_inj hU_eq hyM
  have henc_aem : AEMeasurable (fun y ↦ ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞))
      (volume.restrict (Φ '' U)) :=
    (Measurable.tsum fun p ↦
      (measurable_const : Measurable (fun _ : EuclideanSpace ℝ (Fin n) ↦
        (1 : ℝ≥0∞))).indicator (hB_meas p)).aemeasurable.congr (EventuallyEq.symm henc_ae)
  have hpiece_iff : ∀ p : ℕ,
      IntegrableOn (fun x ↦ |(approxDeriv Φ U x).det| • f (Φ x)) (A p) ↔
        IntegrableOn f (B p) := fun p ↦ by
    obtain ⟨g, hg_cd, hg_eq, hg_fd⟩ := hA_cd p
    have heq_f : IntegrableOn (fun x ↦ |(approxDeriv Φ U x).det| • f (Φ x)) (A p) ↔
        IntegrableOn (fun x ↦ |(fderiv ℝ g x).det| • f (g x)) (A p) :=
      integrableOn_congr_fun (fun x hx ↦ by rw [hg_eq hx, hg_fd x hx]) (hA_meas p)
    rw [heq_f]
    dsimp [B]; rw [← hg_eq.image_eq]
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hA_meas p)
      (fun x _ ↦ (hg_cd.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (hg_eq.injOn_iff.2 (hA_inj p)) f).symm
  have haesm_f_iff : AEStronglyMeasurable f (volume.restrict (Φ '' U)) ↔
      ∀ p, AEStronglyMeasurable f (volume.restrict (B p)) := by
    have hrest : volume.restrict (Φ '' U) = volume.restrict (⋃ p, B p) :=
      Measure.restrict_congr_set himg_ae
    rw [hrest, aestronglyMeasurable_iUnion_iff]
  have hmk_pullback : ∀ (hf_aesm : AEStronglyMeasurable f (volume.restrict (Φ '' U))),
      ∀ᵐ x ∂(volume.restrict U),
        |(approxDeriv Φ U x).det| • f (Φ x) =
          |(approxDeriv Φ U x).det| • (hf_aesm.mk f) (Φ x) := fun hf_aesm ↦ by
    let fmk := hf_aesm.mk f
    have himg_nm : NullMeasurableSet (Φ '' U) volume :=
      (NullMeasurableSet.iUnion fun p ↦ (hB_meas p).nullMeasurableSet).congr himg_ae.symm
    have hdiff_zero : volume {y ∈ Φ '' U | f y ≠ fmk y} = 0 := by
      have hae : volume.restrict (Φ '' U) {y | f y ≠ fmk y} = 0 := ae_iff.1 hf_aesm.ae_eq_mk
      have heq : {y ∈ Φ '' U | f y ≠ fmk y} = {y | f y ≠ fmk y} ∩ Φ '' U := by
        ext y; simp [and_comm]
      rw [heq, ← Measure.restrict_apply₀' himg_nm]
      exact hae
    let T : Set (EuclideanSpace ℝ (Fin n)) := toMeasurable volume {y ∈ Φ '' U | f y ≠ fmk y}
    have hT_meas : MeasurableSet T := measurableSet_toMeasurable _ _
    have hT_sub : {y ∈ Φ '' U | f y ≠ fmk y} ⊆ T := subset_toMeasurable _ _
    have hT_vol : volume T = 0 := by rw [measure_toMeasurable]; exact hdiff_zero
    have hpre_piece : ∀ p : ℕ, ∀ᵐ x ∂(volume.restrict (A p)), f (Φ x) = fmk (Φ x) := fun p ↦ by
      obtain ⟨g, hg_cd, hg_eq, hg_fd⟩ := hA_cd p
      have hlin0 :
          ∫⁻ x in A p, ENNReal.ofReal |(fderiv ℝ g x).det| *
            T.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (g x) = 0 := by
        rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hA_meas p)
          (fun x _ ↦ (hg_cd.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
          (hg_eq.injOn_iff.2 (hA_inj p))
          (T.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)), hg_eq.image_eq]
        refine le_antisymm ?_ zero_le
        calc ∫⁻ y in B p, T.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y
            ≤ ∫⁻ y, T.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y :=
              lintegral_mono' Measure.restrict_le_self le_rfl
          _ = volume T := by
              rw [lintegral_indicator hT_meas]; simp
          _ = 0 := hT_vol
      have hmeas_int : Measurable fun x ↦
          ENNReal.ofReal |(fderiv ℝ g x).det| *
            T.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (g x) :=
        (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
          (ContinuousLinearMap.continuous_det.measurable.comp
            ((hg_cd.continuous_fderiv one_ne_zero).measurable)))).mul
          ((measurable_const.indicator hT_meas).comp (hg_cd.continuous.measurable))
      have hae0 := (lintegral_eq_zero_iff hmeas_int).1 hlin0
      filter_upwards [hae0, ae_restrict_mem (hA_meas p)] with x hx0 hxA
      have hdet_ne : ENNReal.ofReal |(fderiv ℝ g x).det| ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos, hg_fd x hxA]
        exact hA_det p x hxA
      have hind0 : T.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (g x) = 0 :=
        (mul_eq_zero.1 hx0).resolve_left hdet_ne
      rw [hg_eq hxA] at hind0
      by_contra hne
      have hxT : Φ x ∈ T := hT_sub ⟨⟨x, hA_sub p hxA, rfl⟩, hne⟩
      simp [hxT] at hind0
    have hpre_union : ∀ᵐ x ∂(volume.restrict (⋃ p, A p)), f (Φ x) = fmk (Φ x) := by
      rw [Measure.restrict_iUnion hA_disj hA_meas, ae_sum_iff]
      exact hpre_piece
    have hpre_sing : ∀ᵐ x ∂(volume.restrict U_sing),
        |(approxDeriv Φ U x).det| • f (Φ x) = |(approxDeriv Φ U x).det| • fmk (Φ x) := by
      filter_upwards [ae_restrict_mem hU_sing_meas] with x hxS
      simp [hU_sing_det x hxS]
    have hpre_Z : ∀ᵐ x ∂(volume.restrict Z),
        |(approxDeriv Φ U x).det| • f (Φ x) = |(approxDeriv Φ U x).det| • fmk (Φ x) := by
      simp [Measure.restrict_eq_zero.2 hZ_vol]
    have hU_restrict : volume.restrict U =
        (volume.restrict (⋃ p, A p) + volume.restrict U_sing) + volume.restrict Z := by
      conv_lhs => rw [hU_eq, Measure.restrict_union (hdisj2.union_left hdisj3) hZ_meas,
        Measure.restrict_union hdisj1 hU_sing_meas]
    rw [hU_restrict]
    exact ae_add_measure_iff.2 ⟨ae_add_measure_iff.2 ⟨hpre_union.mono fun x hx ↦ by rw [hx],
      hpre_sing⟩, hpre_Z⟩
  constructor
  · intro hLHS
    have hpiece_int : ∀ p, IntegrableOn f (B p) := fun p ↦
      (hpiece_iff p).1 (hLHS.mono_set (hA_sub p))
    have hf_aesm : AEStronglyMeasurable f (volume.restrict (Φ '' U)) :=
      haesm_f_iff.2 fun p ↦ (hpiece_int p).aestronglyMeasurable
    let fmk := hf_aesm.mk f
    have hfmk_enorm_meas : Measurable (fun y ↦ ‖fmk y‖ₑ) := hf_aesm.stronglyMeasurable_mk.eNorm
    have hLHS_mk : IntegrableOn (fun x ↦ |(approxDeriv Φ U x).det| • fmk (Φ x)) U :=
      hLHS.congr_fun_ae (hmk_pullback hf_aesm)
    have hlin_lt : ∫⁻ y in Φ '' U, ‖fmk y‖ₑ * ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞) < ⊤ := by
      rw [← lintegral_comp_mul_abs_det_approxDeriv_eq_lintegral_mul_encard hU hΦ_meas hΦ_diff hN
        hfmk_enorm_meas]
      calc ∫⁻ x in U, ‖fmk (Φ x)‖ₑ * ENNReal.ofReal |(approxDeriv Φ U x).det|
          = ∫⁻ x in U, ‖|(approxDeriv Φ U x).det| • fmk (Φ x)‖ₑ := by
            refine lintegral_congr fun x ↦ ?_
            rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_abs, mul_comm]
        _ < ⊤ := hLHS_mk.hasFiniteIntegral
    have hmul_lt : ∀ᵐ y ∂(volume.restrict (Φ '' U)),
        ‖fmk y‖ₑ * ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞) < ⊤ :=
      ae_lt_top' (hfmk_enorm_meas.aemeasurable.mul henc_aem) hlin_lt.ne
    have hfin : ∀ᵐ y ∂(volume.restrict (Φ '' U)), f y = 0 ∨ (Φ ⁻¹' {y} ∩ U).Finite := by
      filter_upwards [hmul_lt, hf_aesm.ae_eq_mk] with y hy_lt hy_eq
      by_cases hfy : f y = 0
      · exact Or.inl hfy
      · refine Or.inr (Set.encard_lt_top_iff.1 ?_)
        have hnz : ‖fmk y‖ₑ ≠ 0 := by
          change ‖hf_aesm.mk f y‖ₑ ≠ 0
          rw [← hy_eq, ne_eq, eNorm_eq_zero]; exact hfy
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        simp [htop, ENNReal.mul_top hnz] at hy_lt
    refine ⟨hfin, ?_, ?_⟩
    · exact (henc_aem.ennreal_toReal.aestronglyMeasurable).smul hf_aesm
    · rw [HasFiniteIntegral]
      calc ∫⁻ y in Φ '' U, ‖((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal • f y‖ₑ
          = ∫⁻ y in Φ '' U, ‖((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal • fmk y‖ₑ := by
            refine lintegral_congr_ae ?_
            filter_upwards [hf_aesm.ae_eq_mk] with y hy
            rw [hy]
        _ ≤ ∫⁻ y in Φ '' U, ‖fmk y‖ₑ * ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞) := by
            refine lintegral_mono fun y ↦ ?_
            rw [eNorm_smul, Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
            exact mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le zero_le
        _ < ⊤ := hlin_lt
  · rintro ⟨hfin, hRHS⟩
    have himg_nm : NullMeasurableSet (Φ '' U) volume :=
      (NullMeasurableSet.iUnion fun p ↦ (hB_meas p).nullMeasurableSet).congr himg_ae.symm
    have hrec_ae : f =ᵐ[volume.restrict (Φ '' U)]
        fun y ↦ (((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal)⁻¹ •
          (((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal • f y) := by
      filter_upwards [hfin, ae_restrict_mem₀ himg_nm] with y hy_fin hy_img
      rcases hy_fin with hfy | hy_finite
      · simp [hfy]
      · obtain ⟨x₀, hx₀U, hx₀Φ⟩ := hy_img
        have hne_emp : (Φ ⁻¹' {y} ∩ U).Nonempty := ⟨x₀, hx₀Φ, hx₀U⟩
        have hc_pos : 0 < ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal :=
          ENNReal.toReal_pos (by simp [hne_emp.encard_pos.ne'])
            (by simpa using (Set.encard_lt_top_iff.2 hy_finite).ne)
        rw [inv_smul_smul₀ hc_pos.ne']
    have hf_aesm : AEStronglyMeasurable f (volume.restrict (Φ '' U)) :=
      ((henc_aem.ennreal_toReal.inv.aestronglyMeasurable).smul
        hRHS.aestronglyMeasurable).congr hrec_ae.symm
    let fmk := hf_aesm.mk f
    have hfmk_enorm_meas : Measurable (fun y ↦ ‖fmk y‖ₑ) := hf_aesm.stronglyMeasurable_mk.eNorm
    have hdet_aesm : AEStronglyMeasurable (fun x ↦ |(approxDeriv Φ U x).det|)
        (volume.restrict U) :=
      ((continuous_abs.comp ContinuousLinearMap.continuous_det).comp_aestronglyMeasurable
        (aestronglyMeasurable_approxDeriv hU hΦ_meas hΦ_diff))
    have hLHS_aesm : AEStronglyMeasurable
        (fun x ↦ |(approxDeriv Φ U x).det| • f (Φ x)) (volume.restrict U) := by
      have hfmk_comp : AEStronglyMeasurable (fmk ∘ Φ) (volume.restrict U) :=
        ⟨fmk ∘ hΦ_meas.aemeasurable.mk Φ,
          hf_aesm.stronglyMeasurable_mk.comp_measurable hΦ_meas.aemeasurable.measurable_mk,
          hΦ_meas.aemeasurable.ae_eq_mk.fun_comp fmk⟩
      exact (hdet_aesm.smul hfmk_comp).congr (EventuallyEq.symm (hmk_pullback hf_aesm))
    refine ⟨hLHS_aesm, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x in U, ‖|(approxDeriv Φ U x).det| • f (Φ x)‖ₑ
        = ∫⁻ x in U, ‖|(approxDeriv Φ U x).det| • fmk (Φ x)‖ₑ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hmk_pullback hf_aesm] with x hx
          rw [hx]
      _ = ∫⁻ x in U, ‖fmk (Φ x)‖ₑ * ENNReal.ofReal |(approxDeriv Φ U x).det| := by
          refine lintegral_congr fun x ↦ ?_
          rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_abs, mul_comm]
      _ = ∫⁻ y in Φ '' U, ‖fmk y‖ₑ * ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞) :=
          lintegral_comp_mul_abs_det_approxDeriv_eq_lintegral_mul_encard hU hΦ_meas hΦ_diff hN
            hfmk_enorm_meas
      _ = ∫⁻ y in Φ '' U, ‖((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal • f y‖ₑ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hfin, hf_aesm.ae_eq_mk] with y hy_fin hy_eq
          change ‖hf_aesm.mk f y‖ₑ * _ = _
          rw [← hy_eq, eNorm_smul, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
          rcases hy_fin with hfy | hy_finite
          · simp [hfy]
          · rw [ENNReal.ofReal_toReal (by simpa using (Set.encard_lt_top_iff.2 hy_finite).ne)]
      _ < ⊤ := hRHS.hasFiniteIntegral

/-- **Federer's Area / Change-of-Variables Formula (Bochner version).**
For an integrable `x ↦ |(approxDeriv Φ U x).det| • f (Φ x)` on `U`,
`∫ x in U, |(approxDeriv Φ U x).det| • f (Φ x) =
  ∫ y in Φ '' U, ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal • f y`. -/
theorem integral_comp_abs_det_approxDeriv_smul_eq_integral_encard_toReal_smul {n : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict U))
    (hΦ_diff : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn Φ U x L)
    (hN : SatisfiesLusinN Φ U) {f : EuclideanSpace ℝ (Fin n) → G}
    (hf_int : IntegrableOn (fun x ↦ |(approxDeriv Φ U x).det| • f (Φ x)) U) :
    ∫ x in U, |(approxDeriv Φ U x).det| • f (Φ x) =
      ∫ y in Φ '' U, ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal • f y := by
  by_cases hG : CompleteSpace G; swap
  · simp [integral_of_not_completeSpace hG]
  obtain ⟨A, U_sing, Z, hA_disj, hA_meas, hA_sub, hA_inj, hA_cd, _, hU_sing_meas, hU_sing_sub,
    hU_sing_det, hU_sing_vol, hZ_meas, hZ_sub, hZ_vol, hU_eq, hdisj1, hdisj2, hdisj3⟩ :=
    exists_pairwise_disjoint_injOn_approxDiff hU hΦ_meas hΦ_diff
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun p ↦ Φ '' A p
  obtain ⟨hB_meas, hM_bad_vol, himg_ae⟩ := image_approxDiff_ae_eq hA_meas hA_sub hA_inj hA_cd
    hU_sing_vol hZ_sub hZ_vol hU_eq hN
  have hU_union_sub : (⋃ p, A p) ⊆ U := iUnion_subset hA_sub
  have hlhs_split :
      ∫ x in U, |(approxDeriv Φ U x).det| • f (Φ x) =
        ∑' p : ℕ, ∫ y in B p, f y := by
    have h_union_eq : ∫ x in U, |(approxDeriv Φ U x).det| • f (Φ x) =
        ∫ x in ⋃ p, A p, |(approxDeriv Φ U x).det| • f (Φ x) := by
      nth_rw 1 [hU_eq]
      rw [setIntegral_union (hdisj2.union_left hdisj3) hZ_meas
        (hf_int.mono_set (union_subset hU_union_sub hU_sing_sub)) (hf_int.mono_set hZ_sub),
        setIntegral_union hdisj1 hU_sing_meas (hf_int.mono_set hU_union_sub)
        (hf_int.mono_set hU_sing_sub)]
      have hsing0 : ∫ x in U_sing, |(approxDeriv Φ U x).det| • f (Φ x) = 0 :=
        setIntegral_eq_zero_of_ae_eq_zero
          (ae_of_all _ fun x hxS ↦ by simp [hU_sing_det x hxS])
      have hZ0 : ∫ x in Z, |(approxDeriv Φ U x).det| • f (Φ x) = 0 := by
        simp [Measure.restrict_eq_zero.2 hZ_vol]
      rw [hsing0, hZ0, add_zero, add_zero]
    rw [h_union_eq, integral_iUnion hA_meas hA_disj (hf_int.mono_set hU_union_sub)]
    refine tsum_congr fun p ↦ ?_
    obtain ⟨g, hg_cd, hg_eq, hg_fd⟩ := hA_cd p
    have hcongr : ∫ x in A p, |(approxDeriv Φ U x).det| • f (Φ x) =
        ∫ x in A p, |(fderiv ℝ g x).det| • f (g x) :=
      setIntegral_congr_fun (hA_meas p) fun x hx ↦ by rw [hg_eq hx, hg_fd x hx]
    rw [hcongr]
    dsimp [B]; rw [← hg_eq.image_eq]
    exact (integral_image_eq_integral_abs_det_fderiv_smul volume (hA_meas p)
      (fun x _ ↦ (hg_cd.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (hg_eq.injOn_iff.2 (hA_inj p)) f).symm
  have hrhs_cond :=
    (integrableOn_abs_det_approxDeriv_smul_iff hU hΦ_meas hΦ_diff hN f).1 hf_int
  have hfin := hrhs_cond.1
  have hpiece_int : ∀ p : ℕ, IntegrableOn f (B p) := fun p ↦ by
    obtain ⟨g, hg_cd, hg_eq, hg_fd⟩ := hA_cd p
    have hint_Ap : IntegrableOn (fun x ↦ |(fderiv ℝ g x).det| • f (g x)) (A p) :=
      (hf_int.mono_set (hA_sub p)).congr_fun
        (fun x hx ↦ by rw [hg_eq hx, hg_fd x hx]) (hA_meas p)
    dsimp [B]; rw [← hg_eq.image_eq]
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hA_meas p)
      (fun x _ ↦ (hg_cd.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (hg_eq.injOn_iff.2 (hA_inj p)) f).2 hint_Ap
  have hf_aesm : AEStronglyMeasurable f (volume.restrict (Φ '' U)) := by
    rw [Measure.restrict_congr_set himg_ae, aestronglyMeasurable_iUnion_iff]
    exact fun p ↦ (hpiece_int p).aestronglyMeasurable
  let fmk := hf_aesm.mk f
  have hfmk_enorm_meas : Measurable (fun y ↦ ‖fmk y‖ₑ) := hf_aesm.stronglyMeasurable_mk.eNorm
  have hpiece_aesm : ∀ p : ℕ, AEStronglyMeasurable ((B p).indicator f)
      (volume.restrict (⋃ q, B q)) := fun p ↦
    ((hpiece_int p).integrable_indicator (hB_meas p)).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  have hsum_enorm_ne_top :
      ∑' p : ℕ, ∫⁻ y in ⋃ q, B q, ‖(B p).indicator f y‖ₑ ≠ ⊤ := by
    have hpiece_norm : ∀ p : ℕ,
        ∫⁻ y in ⋃ q, B q, ‖(B p).indicator f y‖ₑ = ∫⁻ y in B p, ‖fmk y‖ₑ := fun p ↦ by
      have heq_ind : (fun y ↦ ‖(B p).indicator f y‖ₑ) = (B p).indicator (fun y ↦ ‖f y‖ₑ) :=
        funext fun y ↦ by by_cases hy : y ∈ B p <;> simp [hy]
      rw [heq_ind, lintegral_indicator (hB_meas p),
        Measure.restrict_restrict_of_subset (subset_iUnion B p)]
      refine lintegral_congr_ae ?_
      have hae_Bp : f =ᵐ[volume.restrict (B p)] fmk := by
        have h1 : f =ᵐ[volume.restrict (⋃ q, B q)] fmk := by
          rw [← Measure.restrict_congr_set himg_ae]; exact hf_aesm.ae_eq_mk
        exact ae_mono (Measure.restrict_mono (subset_iUnion B p) le_rfl) h1
      filter_upwards [hae_Bp] with y hy
      rw [hy]
    simp_rw [hpiece_norm]
    have htot : ∑' p : ℕ, ∫⁻ y in B p, ‖fmk y‖ₑ =
        ∫⁻ x in U, ‖fmk (Φ x)‖ₑ * ENNReal.ofReal |(approxDeriv Φ U x).det| :=
      (lintegral_abs_det_approxDeriv_eq_sum_pieces hA_disj hA_meas hA_inj hA_cd
        hU_sing_meas hU_sing_det hZ_meas hZ_vol hU_eq hdisj1 hdisj2 hdisj3
        (fun y ↦ ‖fmk y‖ₑ)).symm
    rw [htot]
    have hlin_lt : ∫⁻ y in Φ '' U, ‖((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal • f y‖ₑ < ⊤ :=
      hrhs_cond.2.hasFiniteIntegral
    have heq_lin :
        ∫⁻ x in U, ‖fmk (Φ x)‖ₑ * ENNReal.ofReal |(approxDeriv Φ U x).det| =
          ∫⁻ y in Φ '' U, ‖fmk y‖ₑ * ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞) :=
      lintegral_comp_mul_abs_det_approxDeriv_eq_lintegral_mul_encard hU hΦ_meas hΦ_diff hN
        hfmk_enorm_meas
    have heq_rhs :
        ∫⁻ y in Φ '' U, ‖fmk y‖ₑ * ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞) =
          ∫⁻ y in Φ '' U, ‖((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal • f y‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfin, hf_aesm.ae_eq_mk] with y hy_fin hy_eq
      change ‖hf_aesm.mk f y‖ₑ * _ = _
      rw [← hy_eq, eNorm_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      rcases hy_fin with hfy | hy_finite
      · simp [hfy]
      · rw [ENNReal.ofReal_toReal (by simpa using (Set.encard_lt_top_iff.2 hy_finite).ne)]
    rw [heq_lin, heq_rhs]
    exact hlin_lt.ne
  have hrhs_eq_sum :
      ∫ y in Φ '' U, ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal • f y =
        ∑' p : ℕ, ∫ y in B p, f y := by
    rw [setIntegral_congr_set himg_ae]
    have hfin_union :
        ∀ᵐ y ∂(volume.restrict (⋃ p, B p)), f y = 0 ∨ (Φ ⁻¹' {y} ∩ U).Finite := by
      rw [← Measure.restrict_congr_set himg_ae]; exact hfin
    have hbad_union :
        ∀ᵐ y ∂(volume.restrict (⋃ p, B p)), y ∉ Φ '' U_sing ∪ Φ '' Z :=
      ae_mono Measure.restrict_le_self (measure_eq_zero_iff_ae_notMem.1 hM_bad_vol)
    have hmult_ae : ∀ᵐ y ∂(volume.restrict (⋃ q, B q)),
        ((Φ ⁻¹' {y} ∩ U).encard : ℝ≥0∞).toReal • f y =
          ∑' p : ℕ, (B p).indicator f y := by
      filter_upwards [hfin_union, hbad_union] with y hy_fin hyM
      rcases hy_fin with hfy | hy_finite
      · have h0 : ∀ p : ℕ, (B p).indicator f y = 0 := fun p ↦ by
          by_cases hyB : y ∈ B p <;> simp [hyB, hfy]
        simp [hfy, h0]
      let P_y : Set ℕ := {p : ℕ | y ∈ B p}
      have hPy_fin : P_y.Finite := by
        choose g_x hg_xA hg_xΦ using fun p : P_y ↦ p.property
        have hg_inj : Injective (fun p : P_y ↦ (⟨g_x p, hg_xΦ p, hA_sub p.val (hg_xA p)⟩ :
            ↥(Φ ⁻¹' {y} ∩ U))) := fun p q hpq ↦ by
          have hgx_eq : g_x p = g_x q := congrArg Subtype.val hpq
          apply Subtype.ext
          by_contra hpq_ne
          exact (hA_disj hpq_ne).le_bot ⟨hg_xA p, hgx_eq ▸ hg_xA q⟩
        have : Finite (↥(Φ ⁻¹' {y} ∩ U)) := hy_finite.to_subtype
        have : Finite P_y := Finite.of_injective _ hg_inj
        exact Set.toFinite P_y
      let S : Finset ℕ := hPy_fin.toFinset
      have hmem_S : ∀ p : ℕ, p ∈ S ↔ y ∈ B p := fun p ↦ hPy_fin.mem_toFinset
      have henc_val : (Φ ⁻¹' {y} ∩ U).encard = (S.card : ℝ≥0∞) := by
        rw [encard_fiber_eq_tsum_indicator hA_disj hA_sub hA_inj hU_eq hyM]
        rw [tsum_eq_sum (s := S) fun p hp ↦ by
          rw [hmem_S] at hp; exact indicator_of_notMem hp _]
        rw [Finset.sum_congr rfl fun p hp ↦ indicator_of_mem ((hmem_S p).1 hp) 1]
        simp
      have htsum_ind : ∑' p : ℕ, (B p).indicator f y = (S.card : ℝ) • f y := by
        rw [tsum_eq_sum (s := S) fun p hp ↦ by
          rw [hmem_S] at hp; exact indicator_of_notMem hp _]
        rw [Finset.sum_congr rfl fun p hp ↦ indicator_of_mem ((hmem_S p).1 hp) f]
        rw [Finset.sum_const, Nat.cast_smul_eq_nsmul ℝ S.card (f y)]
      rw [henc_val, ENNReal.toReal_natCast, htsum_ind]
    rw [setIntegral_congr_ae (MeasurableSet.iUnion hB_meas)
        ((ae_restrict_iff' (MeasurableSet.iUnion hB_meas)).1 hmult_ae),
      integral_tsum hpiece_aesm hsum_enorm_ne_top]
    refine tsum_congr fun p ↦ ?_
    rw [setIntegral_indicator (hB_meas p), inter_eq_right.2 (subset_iUnion B p)]
  rw [hlhs_split, hrhs_eq_sum]

/-- Without Lusin's condition (N), an a.e. approximately differentiable map `Φ` on an open set `U`
can be redefined on a Lebesgue-null set `Z ⊆ U` to yield a map `Ψ` satisfying Lusin's condition (N)
on `U` and preserving approximate differentiability and `approxDeriv` a.e. on `U`. -/
theorem exists_null_redefine_satisfiesLusinN {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict U))
    (hΦ_diff : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn Φ U x L) :
    ∃ Z ⊆ U, MeasurableSet Z ∧ volume Z = 0 ∧
      ∃ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        EqOn Φ Ψ (U \ Z) ∧ SatisfiesLusinN Ψ U ∧
          (∀ᵐ x ∂(volume.restrict U), ∀ L, HasApproxDiffAtOn Φ U x L ↔
            HasApproxDiffAtOn Ψ U x L) ∧
          (∀ᵐ x ∂(volume.restrict U), approxDeriv Ψ U x = approxDeriv Φ U x) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, empty_subset U, MeasurableSet.empty, measure_empty, Φ, eqOn_refl _ _, ?_,
      Eventually.of_forall fun _ _ ↦ Iff.rfl, Eventually.of_forall fun _ ↦ rfl⟩
    intro S _ hS0
    have hS_emp : S = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro x hxS
      have hpos : (0 : ℝ≥0∞) < volume (univ : Set (EuclideanSpace ℝ (Fin 0))) :=
        isOpen_univ.measure_pos volume univ_nonempty
      have huniv : (univ : Set (EuclideanSpace ℝ (Fin 0))) = {x} := by
        ext y; simp [Subsingleton.elim y x]
      rw [huniv] at hpos
      exact hpos.ne' (le_antisymm ((measure_mono (singleton_subset_iff.2 hxS)).trans_eq hS0)
        zero_le)
    rw [hS_emp, image_empty, measure_empty]
  obtain ⟨A, U_sing, Z, _, _, hA_sub, _, hA_cd, _, _, hU_sing_sub, _, hU_sing_vol,
    hZ_meas, hZ_sub, hZ_vol, hU_eq, _, _, _⟩ :=
    exists_pairwise_disjoint_injOn_approxDiff hU hΦ_meas hΦ_diff
  let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ if x ∈ Z then 0 else Φ x
  have h0_vol : volume ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
    have hne : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≠ ⊤ := by
      intro hbot
      have hv : (EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩ : EuclideanSpace ℝ (Fin n)) ∈
          (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
        rw [hbot]; trivial
      rw [Submodule.mem_bot] at hv
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) hv
      simp at h1
    simpa using Measure.addHaar_submodule volume (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) hne
  have hEq : EqOn Φ Ψ (U \ Z) := fun x hx ↦ by simp [Ψ, hx.2]
  have hN : SatisfiesLusinN Ψ U := fun S hSU hS0 ↦ by
    have hS_split : Ψ '' S ⊆ (⋃ p : ℕ, Φ '' (S ∩ A p)) ∪ (Φ '' U_sing) ∪ {0} := by
      rintro y ⟨x, hxS, rfl⟩
      by_cases hxZ : x ∈ Z
      · exact Or.inr (by simp [Ψ, hxZ])
      · have hxU := hSU hxS
        rw [hU_eq] at hxU
        rcases hxU with (hxA | hxS_sing) | hxZ'
        · obtain ⟨p, hxp⟩ := mem_iUnion.1 hxA
          refine Or.inl (Or.inl (mem_iUnion.2 ⟨p, x, ⟨hxS, hxp⟩, ?_⟩))
          simp [Ψ, hxZ]
        · refine Or.inl (Or.inr ⟨x, hxS_sing, ?_⟩)
          simp [Ψ, hxZ]
        · exact (hxZ hxZ').elim
    refine measure_mono_null hS_split
      (measure_union_null (measure_union_null ?_ hU_sing_vol) h0_vol)
    refine measure_iUnion_null fun p ↦ ?_
    obtain ⟨g, hg_cd, hg_eq, _⟩ := hA_cd p
    have heq_img : Φ '' (S ∩ A p) = g '' (S ∩ A p) :=
      (hg_eq.mono inter_subset_right).image_eq.symm
    rw [heq_img]
    exact (hg_cd.differentiable one_ne_zero).differentiableOn.satisfiesLusinN
      (S ∩ A p) (subset_univ _) (measure_mono_null inter_subset_left hS0)
  have hdiff_iff : ∀ᵐ x ∂(volume.restrict U),
      ∀ L, HasApproxDiffAtOn Φ U x L ↔ HasApproxDiffAtOn Ψ U x L := by
    have hZ_ae : ∀ᵐ x ∂(volume.restrict U), x ∉ Z :=
      ae_mono Measure.restrict_le_self (measure_eq_zero_iff_ae_notMem.1 hZ_vol)
    have hZ_not : ∀ᵐ y ∂volume, y ∉ Z := measure_eq_zero_iff_ae_notMem.1 hZ_vol
    filter_upwards [hZ_ae, ae_restrict_mem hU.measurableSet] with x hxZ hxU L
    have hx_eq : Φ x = Ψ x := hEq ⟨hxU, hxZ⟩
    refine forall₂_congr fun ε _ ↦ ?_
    have hae_set : {y ∈ U | ‖Φ y - Φ x - L (y - x)‖ ≤ ε * ‖y - x‖} =ᵐ[volume]
        {y ∈ U | ‖Ψ y - Ψ x - L (y - x)‖ ≤ ε * ‖y - x‖} := by
      refine hZ_not.mono fun y hyZ ↦ ?_
      simp only [mem_ofPred_eq]
      by_cases hyU : y ∈ U
      · simp [hyU, hEq ⟨hyU, hyZ⟩, hx_eq]
      · simp [hyU]
    rw [TauCeti.essentialInterior_congr_ae hae_set]
  refine ⟨Z, hZ_sub, hZ_meas, hZ_vol, Ψ, hEq, hN, hdiff_iff, ?_⟩
  filter_upwards [hdiff_iff] with x hx
  exact approxDeriv_congr_iff fun L ↦ (hx L).symm

end FedererAreaFormula

end MeasureTheory
