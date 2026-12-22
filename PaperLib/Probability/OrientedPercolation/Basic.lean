module

public import PaperLib.Probability.ContactProcessPhaseTransition.OrientedContour
public import PaperLib.Probability.OrientedPercolation.Defs

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Oriented Percolation: Quadrant Correspondence, Box Symmetries, Base Cases, and Sharpness

Standard-axiom structural theory, symmetry laws, base cases, and hypothesis-sharpness
counterexamples for oriented site and bond percolation on $\widetilde{\mathbb{Z}}^2_+$, proved in
Lean with standard axioms:

1. **$\pi / 4$-rotation correspondence and critical probability equivalence**: the injective
   cone embedding `ProbabilityTheory.quadToEvenSite` sending $(a, b) \in \mathbb{N}^2$ to
   $(a - b, a + b) \in \widetilde{\mathbb{Z}}^2_+$, the survival identity
   `ProbabilityTheory.orientedTheta_eq_mul_orientedSiteHomTheta`
   ($\theta_{\mathrm{op}}(p) = p\,\widetilde{\theta}_{\mathrm{site}}(p)$), equality of critical
   probabilities `ProbabilityTheory.orientedSiteCritProb_eq_orientedCritProb`, critical unit
   parameter `ProbabilityTheory.orientedSiteCritUnit`, and subcritical/supercritical
   characterization.
2. **Parallelogram boxes and crossing events**: unconditional finiteness
   `ProbabilityTheory.finite_parallelogramBox`, cylinder measurability and `IsUpperSet`
   monotonicity of crossing events, integer-height slice characterization, spatial reflection
   duality swapping `leftCrossEvent` and `rightCrossEvent`, and `shiftEvenSite` translation
   invariance.
3. **Base cases, König ray characterization, and hypothesis-sharpness counterexamples**:
   - Measurability of infinite bond-ray events and of the quenched survival functional
     $\zeta \mapsto \mathbb{P}_p^\zeta(0 \to \infty)$;
   - **Base case 1** (`ProbabilityTheory.quenchedDefectBondMeasure_zero_pos_of_sq_gt_crit`,
     `ProbabilityTheory.quenchedDefectBondMeasure_zero_pos_of_le`): positive bond survival for
     $\zeta \equiv 0$ when $p^2 > \widetilde{p}_c^{\mathrm{site}}$ (in particular
     $p \ge 2047 / 2048$);
   - **Sharpness 1** (`ProbabilityTheory.quenchedDefectBondMeasure_real_ray_eq_zero_of_lt_half`):
     vanishing quenched bond survival for every $p < 1 / 2$ and every environment $\zeta$,
     certifying that large-$p$ cannot be dropped in geometric-defect bond survival;
   - **Base case 2**
     (`ProbabilityTheory.bernoulliHomMeasure_one_vertCrossEvent_parallelogramBox_eq_one`): unit
     vertical crossing probability at $p = 1$ for every box of width $a \ge 2$ and integer height
     $c \ge 1$;
   - **Sharpness 2**
     (`ProbabilityTheory.tendsto_bernoulliHomMeasure_vertCrossEvent_zero_of_lt_half`): exponential
     decay to $0$ of $n \times 3n$ vertical crossing probabilities whenever $p < 1 / 2$,
     certifying that criticality $p = \widetilde{p}_c^{\mathrm{site}}$ cannot be dropped in
     critical box-crossing lower bounds.

## Main declarations

- `ProbabilityTheory.quadToEvenSite`, `ProbabilityTheory.EvenForwardCone`,
  `ProbabilityTheory.orientedTheta_eq_mul_orientedSiteHomTheta`,
  `ProbabilityTheory.orientedSiteCritProb_eq_orientedCritProb`,
  `ProbabilityTheory.half_le_orientedSiteCritProb`,
  `ProbabilityTheory.orientedSiteCritProb_lt_one`, `ProbabilityTheory.orientedSiteCritUnit`,
  `ProbabilityTheory.orientedSiteHomTheta_eq_zero_of_lt`,
  `ProbabilityTheory.orientedSiteHomTheta_pos_of_gt`.
- `ProbabilityTheory.finite_parallelogramBox`,
  `ProbabilityTheory.measurableSet_boxCrossEvent_of_finite`,
  `ProbabilityTheory.isUpperSet_boxCrossEvent`,
  `ProbabilityTheory.image_reflectEvenSite_parallelogramBox`,
  `ProbabilityTheory.image_shiftEvenSite_parallelogramBox`,
  `ProbabilityTheory.bernoulliHomMeasure_real_leftCrossEvent_reflectEvenSite`,
  `ProbabilityTheory.bernoulliHomMeasure_real_vertCrossEvent_shiftEvenSite`.
- `ProbabilityTheory.measurableSet_hasInfiniteOrientedBondRay`,
  `ProbabilityTheory.measurable_quenchedDefectBondMeasure_real_ray`,
  `ProbabilityTheory.quenchedDefectBondMeasure_zero_pos_of_sq_gt_crit`,
  `ProbabilityTheory.quenchedDefectBondMeasure_zero_pos_of_le`,
  `ProbabilityTheory.quenchedDefectBondMeasure_real_ray_eq_zero_of_lt_half`,
  `ProbabilityTheory.bernoulliHomMeasure_one_vertCrossEvent_parallelogramBox_eq_one`,
  `ProbabilityTheory.tendsto_bernoulliHomMeasure_vertCrossEvent_zero_of_lt_half`.

## References

* Lucas Leproult, Maria Eulália Vares, *Critical oriented percolation enhanced along random
  supercritical horizontal lines*, arXiv:2610.18312 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory
open scoped ENNReal Topology

/-! ### Section 1: $\pi / 4$-Rotation Correspondence and Critical Probability Equivalence -/

section QuadrantCorrespondence

/-- Forward $\pi / 4$-rotation embedding $(a, b) \mapsto (a - b, a + b)$ of $\mathbb{N}^2$ into
$\widetilde{\mathbb{Z}}^2_+$. -/
def quadToEvenSite (u : ℕ × ℕ) : EvenLatticeSite :=
  ⟨((u.1 : ℤ) - (u.2 : ℤ), u.1 + u.2), ⟨u.1, by push_cast; omega⟩⟩

/-- Underlying coordinates of `quadToEvenSite u`. -/
@[simp, grind =]
theorem quadToEvenSite_val (u : ℕ × ℕ) :
    (quadToEvenSite u).val = ((u.1 : ℤ) - (u.2 : ℤ), u.1 + u.2) := rfl

/-- `quadToEvenSite` sends `(0, 0)` to `originEvenSite`. -/
@[simp, grind =]
theorem quadToEvenSite_zero : quadToEvenSite (0, 0) = originEvenSite := by ext <;> simp

/-- Injectivity of `quadToEvenSite`. -/
theorem quadToEvenSite_injective : Function.Injective quadToEvenSite := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 := congrArg (fun z : EvenLatticeSite ↦ z.val.1) h
  have h2 := congrArg (fun z : EvenLatticeSite ↦ z.val.2) h
  dsimp at h1 h2; exact Prod.ext (by omega) (by omega)

/-- Forward light cone $\{z \in \widetilde{\mathbb{Z}}^2_+ \mid |z_1| \le z_2\}$ of the origin. -/
def EvenForwardCone : Set EvenLatticeSite :=
  {z : EvenLatticeSite | |z.val.1| ≤ (z.val.2 : ℤ)}

/-- Membership characterization for `EvenForwardCone`. -/
@[simp, grind =]
theorem mem_evenForwardCone_iff {z : EvenLatticeSite} :
    z ∈ EvenForwardCone ↔ |z.val.1| ≤ (z.val.2 : ℤ) := Iff.rfl

/-- Bijection between $\mathbb{N}^2$ and `EvenForwardCone` induced by `quadToEvenSite`. -/
def quadEvenConeEquiv : (ℕ × ℕ) ≃ EvenForwardCone where
  toFun u := ⟨quadToEvenSite u, by rw [mem_evenForwardCone_iff, abs_le]; dsimp; omega⟩
  invFun z := (((z.val.val.2 : ℤ) +
      z.val.val.1).toNat / 2, ((z.val.val.2 : ℤ) - z.val.val.1).toNat / 2)
  left_inv := fun ⟨a, b⟩ ↦ by dsimp; ext <;> omega
  right_inv := fun ⟨z, hz⟩ ↦ by
    rw [mem_evenForwardCone_iff, abs_le] at hz
    obtain ⟨k, hk⟩ := z.property
    ext <;> dsimp <;> omega

/-- The range of `quadToEvenSite` is the forward cone `EvenForwardCone`. -/
theorem range_quadToEvenSite : Set.range quadToEvenSite = EvenForwardCone := by
  ext z
  exact ⟨fun ⟨u, h⟩ ↦ h ▸ (quadEvenConeEquiv u).property,
    fun hz ↦ ⟨quadEvenConeEquiv.symm ⟨z, hz⟩, congrArg Subtype.val
      (quadEvenConeEquiv.apply_symm_apply ⟨z, hz⟩)⟩⟩

/-- Every `EvenOrientedStep` out of `quadToEvenSite u` lands at `quadToEvenSite v` for a unique
`OrientedQuadStep u v`. -/
theorem evenOrientedStep_quadToEvenSite_iff {u : ℕ × ℕ} {z : EvenLatticeSite} :
    EvenOrientedStep (quadToEvenSite u) z ↔
      ∃ v : ℕ × ℕ, OrientedQuadStep u v ∧ z = quadToEvenSite v := by
  refine ⟨fun ⟨h2, h1⟩ ↦ ?_, fun ⟨v, hs, hzv⟩ ↦ ?_⟩
  · dsimp at h1 h2
    rcases h1 with h1 | h1
    · exact ⟨(u.1 + 1, u.2), .inl rfl, EvenLatticeSite.ext (by dsimp; omega) (by dsimp; omega)⟩
    · exact ⟨(u.1, u.2 + 1), .inr rfl, EvenLatticeSite.ext (by dsimp; omega) (by dsimp; omega)⟩
  · subst hzv; rcases hs with rfl | rfl <;> simp [evenOrientedStep_iff] <;> omega

/-- `OrientedQuadStep` corresponds to `EvenOrientedStep` under `quadToEvenSite`. -/
theorem orientedQuadStep_iff_evenOrientedStep {u v : ℕ × ℕ} :
    OrientedQuadStep u v ↔ EvenOrientedStep (quadToEvenSite u) (quadToEvenSite v) := by
  rw [evenOrientedStep_quadToEvenSite_iff]
  exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨w, hw, heq⟩ ↦ quadToEvenSite_injective heq ▸ hw⟩

private lemma exists_quad_of_hasOrientedSitePath {η : EvenLatticeSite → Bool}
    {z w : EvenLatticeSite} (h : HasOrientedSitePath η z w) (u : ℕ × ℕ)
    (hzu : z = quadToEvenSite u) : ∃ v : ℕ × ℕ, w = quadToEvenSite v := by
  induction h generalizing u with
  | refl _ => exact ⟨u, hzu⟩
  | step hs _ _ ih =>
    subst hzu
    obtain ⟨u', _, rfl⟩ := evenOrientedStep_quadToEvenSite_iff.mp hs
    exact ih u' rfl

private lemma hasOpenOrientedPath_of_hasOrientedSitePath {η : EvenLatticeSite → Bool}
    {z w : EvenLatticeSite} (h : HasOrientedSitePath η z w) (u v : ℕ × ℕ)
    (hzu : z = quadToEvenSite u) (hwv : w = quadToEvenSite v)
    (hu : η (quadToEvenSite u) = true) :
    HasOpenOrientedPath (fun q ↦ η (quadToEvenSite q)) u v := by
  induction h generalizing u v with
  | refl _ =>
    subst hzu
    obtain rfl := quadToEvenSite_injective hwv
    exact .refl hu
  | step hs hw_open _ ih =>
    subst hzu
    obtain ⟨u', hstep, rfl⟩ := evenOrientedStep_quadToEvenSite_iff.mp hs
    exact .step hu hstep (ih u' v rfl hwv hw_open)

/-- Exact path correspondence between `HasOpenOrientedPath` on $\mathbb{N}^2$ and
`HasOrientedSitePath` on $\widetilde{\mathbb{Z}}^2_+$. -/
theorem hasOpenOrientedPath_quadToEvenSite_iff (η : EvenLatticeSite → Bool) (u v : ℕ × ℕ) :
    HasOpenOrientedPath (fun q ↦ η (quadToEvenSite q)) u v ↔
      η (quadToEvenSite u) = true ∧
        HasOrientedSitePath η (quadToEvenSite u) (quadToEvenSite v) := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hp⟩ ↦ hasOpenOrientedPath_of_hasOrientedSitePath hp u v rfl rfl hu⟩
  induction h with
  | refl hu => exact ⟨hu, .refl _⟩
  | step hu hs _ ih => exact ⟨hu, .step (orientedQuadStep_iff_evenOrientedStep.mp hs) ih.1 ih.2⟩

/-- Modifying the configuration at `originEvenSite` does not alter `HasOrientedSitePath`, because
no oriented step has time coordinate $0$. -/
@[simp]
theorem hasOrientedSitePath_setCoord_origin_iff (η : EvenLatticeSite → Bool) (b : Bool)
    {z w : EvenLatticeSite} :
    HasOrientedSitePath (setCoord η originEvenSite b) z w ↔ HasOrientedSitePath η z w := by
  have haux : ∀ (ξ : EvenLatticeSite → Bool) (c : Bool) {x y : EvenLatticeSite},
      HasOrientedSitePath ξ x y → HasOrientedSitePath (setCoord ξ originEvenSite c) x y := by
    intro ξ c x y h
    induction h with
    | refl x => exact .refl x
    | @step x u y hs hu _ ih =>
      have hne : u ≠ originEvenSite := fun heq ↦ by
        have := hs.snd_eq; rw [heq] at this; simp at this
      exact .step hs (by rwa [setCoord_of_ne ξ c hne]) ih
  exact ⟨fun h ↦ by simpa using haux (setCoord η originEvenSite b) (η originEvenSite) h, haux η b⟩

/-- Modifying the configuration at `originEvenSite` leaves every `orientedSiteCluster` unchanged.
-/
@[simp]
theorem orientedSiteCluster_setCoord_origin (η : EvenLatticeSite → Bool) (b : Bool)
    (z : EvenLatticeSite) :
    orientedSiteCluster (setCoord η originEvenSite b) z = orientedSiteCluster η z := by
  ext w; exact hasOrientedSitePath_setCoord_origin_iff η b

/-- When `η originEvenSite = true`, `orientedSiteCluster η originEvenSite` is the image of
`orientedWetCluster (fun q ↦ η (quadToEvenSite q))` under `quadToEvenSite`. -/
theorem orientedSiteCluster_origin_eq_image_of_true {η : EvenLatticeSite → Bool}
    (h0 : η originEvenSite = true) :
    orientedSiteCluster η originEvenSite =
      quadToEvenSite '' orientedWetCluster (fun q ↦ η (quadToEvenSite q)) := by
  ext z
  simp only [mem_orientedSiteCluster_iff, Set.mem_image, mem_orientedWetCluster_iff,
    hasOpenOrientedPath_quadToEvenSite_iff, quadToEvenSite_zero, h0, true_and]
  refine ⟨fun hz ↦ ?_, fun ⟨v, hv, hzv⟩ ↦ hzv ▸ hv⟩
  obtain ⟨v, rfl⟩ := exists_quad_of_hasOrientedSitePath hz (0, 0) quadToEvenSite_zero.symm
  exact ⟨v, hz, rfl⟩

/-- The infinite-cluster event `{η | (orientedSiteCluster η originEvenSite).Infinite}` is an upper
set. -/
theorem isUpperSet_orientedSiteInfEvent :
    IsUpperSet {η : EvenLatticeSite → Bool | (orientedSiteCluster η originEvenSite).Infinite} :=
  fun _ _ hle hinf ↦ hinf.mono fun _ hw ↦ HasOrientedSitePath.mono hle hw

private lemma preimage_quadProj_orientedInfEvent :
    (fun (η : EvenLatticeSite → Bool) (q : ℕ × ℕ) ↦ η (quadToEvenSite q)) ⁻¹' orientedInfEvent =
      {η | η originEvenSite = true} ∩
        {η | (orientedSiteCluster η originEvenSite).Infinite} := by
  ext η
  simp only [Set.mem_preimage, mem_orientedInfEvent_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun hinf ↦ ?_, fun ⟨h0, hinf⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hinf.nonempty
    have h0 : η originEvenSite = true := by simpa using hv.start_true
    exact ⟨h0, (orientedSiteCluster_origin_eq_image_of_true h0).symm ▸
      hinf.image quadToEvenSite_injective.injOn⟩
  · rw [orientedSiteCluster_origin_eq_image_of_true h0,
      Set.infinite_image_iff quadToEvenSite_injective.injOn] at hinf
    exact hinf

/-- Measurability of `{η | (orientedSiteCluster η originEvenSite).Infinite}`. -/
theorem measurableSet_orientedSiteInfEvent :
    MeasurableSet {η : EvenLatticeSite → Bool | (orientedSiteCluster η originEvenSite).Infinite} :=
  by
  have hΦ : Measurable (fun (η : EvenLatticeSite → Bool) (q : ℕ × ℕ) ↦ η (quadToEvenSite q)) :=
    Measurable.of_eval fun q ↦ measurable_pi_apply (quadToEvenSite q)
  have heq : {η : EvenLatticeSite → Bool | (orientedSiteCluster η originEvenSite).Infinite} =
      (fun η ↦ setCoord η originEvenSite true) ⁻¹'
        ((fun (η : EvenLatticeSite → Bool) (q : ℕ × ℕ) ↦ η (quadToEvenSite q)) ⁻¹'
          orientedInfEvent) := by
    ext η; simp [preimage_quadProj_orientedInfEvent]
  rw [heq]
  exact (measurableSet_orientedInfEvent.preimage hΦ).preimage
    (measurable_setCoord originEvenSite true)

/-- **Quadrant-to-even-lattice survival identity**: for every $p \in [0, 1]$,
$\theta_{\mathrm{op}}(p) = p\,\widetilde{\theta}_{\mathrm{site}}(p)$ because `orientedWetCluster`
requires the origin to be open whereas `orientedSiteCluster` does not. -/
theorem orientedTheta_eq_mul_orientedSiteHomTheta (p : unitInterval) :
    orientedTheta p = (p : ℝ) * orientedSiteHomTheta p := by
  let μ := bernoulliHomMeasure EvenLatticeSite p
  let Φ : (EvenLatticeSite → Bool) → (ℕ × ℕ → Bool) := fun η q ↦ η (quadToEvenSite q)
  have hΦ : Measurable Φ := Measurable.of_eval fun q ↦ measurable_pi_apply (quadToEvenSite q)
  have hmap : μ.map Φ = orientedQuadMeasure p := by
    dsimp [μ, Φ]
    rw [orientedQuadMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
      bernoulliProdMeasure_def, bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj quadToEvenSite_injective
  have hpull : orientedTheta p =
      μ.real ({η | η originEvenSite = true} ∩
        {η | (orientedSiteCluster η originEvenSite).Infinite}) := by
    rw [orientedTheta_def, ← hmap, map_measureReal_apply hΦ measurableSet_orientedInfEvent,
      preimage_quadProj_orientedInfEvent]
  let S : Set EvenLatticeSite := {originEvenSite}
  let s₀ : S := ⟨originEvenSite, rfl⟩
  let A₀ : Set (S → Bool) := {x | x s₀ = true}
  let extTrue : ((Sᶜ : Set EvenLatticeSite) → Bool) → (EvenLatticeSite → Bool) :=
    fun τ ↦ (splitSetMeasurableEquiv S).symm (fun _ ↦ true, τ)
  let Einf : Set (EvenLatticeSite → Bool) :=
    {η | (orientedSiteCluster η originEvenSite).Infinite}
  let B₀ : Set ((Sᶜ : Set EvenLatticeSite) → Bool) := extTrue ⁻¹' Einf
  have hA₀_meas : MeasurableSet A₀ :=
    (measurableSet_singleton true).preimage (measurable_pi_apply s₀)
  have hext_meas : Measurable extTrue :=
    (splitSetMeasurableEquiv S).symm.measurable.comp (measurable_const.prodMk measurable_id)
  have hB₀_meas : MeasurableSet B₀ := measurableSet_orientedSiteInfEvent.preimage hext_meas
  have hpreA : S.domRestrict ⁻¹' A₀ =
      {η : EvenLatticeSite → Bool | η originEvenSite = true} := by ext η; rfl
  have hpreB : (Sᶜ : Set EvenLatticeSite).domRestrict ⁻¹' B₀ = Einf := by
    ext η
    have hset : extTrue ((Sᶜ : Set EvenLatticeSite).domRestrict η) =
        setCoord η originEvenSite true := by
      ext z
      by_cases hz : z = originEvenSite
      · subst hz; simp [extTrue, S]
      · have hzS : z ∉ S := by simpa [S] using hz
        rw [setCoord_of_ne η true hz]
        exact splitSetMeasurableEquiv_symm_apply_of_notMem S _ hzS
    simp only [Set.mem_preimage, B₀, Einf, Set.mem_ofPred_eq, hset,
      orientedSiteCluster_setCoord_origin]
  have hind : IndepFun S.domRestrict (Sᶜ : Set EvenLatticeSite).domRestrict μ := by
    dsimp [μ]
    rw [bernoulliHomMeasure_def]
    exact indepFun_domRestrict_bernoulliProdMeasure (fun _ ↦ p) disjoint_compl_right
  dsimp [Einf] at hpreB
  rw [hpull, ← hpreA, ← hpreB, measureReal_def,
    hind.measure_inter_preimage_eq_mul _ _ hA₀_meas hB₀_meas, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, hpreA, hpreB]
  dsimp [μ]
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true, ← bernoulliHomMeasure_def,
    ← orientedSiteHomTheta_def]

/-- At $p = 0$, the homogeneous oriented site survival probability vanishes. -/
@[simp]
theorem orientedSiteHomTheta_zero : orientedSiteHomTheta 0 = 0 := by
  have hcl : orientedSiteCluster (fun _ ↦ false) originEvenSite = {originEvenSite} := by
    ext w
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [Set.mem_singleton_iff.mp h]; exact .refl _⟩
    cases h with
    | refl _ => rfl
    | step _ hu _ => simp at hu
  rw [orientedSiteHomTheta_def, bernoulliHomMeasure_zero, measureReal_def,
    Measure.dirac_apply' _ measurableSet_orientedSiteInfEvent]
  have hnot : (fun _ : EvenLatticeSite ↦ false) ∉
      {η : EvenLatticeSite → Bool | (orientedSiteCluster η originEvenSite).Infinite} := by
    simp [hcl]
  simp [hnot]

/-- Monotonicity of `orientedSiteHomTheta` in $p \in [0, 1]$. -/
theorem orientedSiteHomTheta_mono : Monotone orientedSiteHomTheta := fun _ _ hpq ↦
  bernoulliHomMeasure_real_mono_of_isUpperSet hpq isUpperSet_orientedSiteInfEvent
    measurableSet_orientedSiteInfEvent

/-- Equivalence of subcritical vanishing $\widetilde{\theta}_{\mathrm{site}}(p) = 0 \iff
\theta_{\mathrm{op}}(p) = 0$ for all $p \in [0, 1]$. -/
theorem orientedSiteHomTheta_eq_zero_iff (p : unitInterval) :
    orientedSiteHomTheta p = 0 ↔ orientedTheta p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hp_ne : (p : ℝ) ≠ 0 := fun h ↦ hp0 (Subtype.ext h)
    rw [orientedTheta_eq_mul_orientedSiteHomTheta, mul_eq_zero]
    simp [hp_ne]

/-- **Critical probability equivalence**: the critical probability on $\widetilde{\mathbb{Z}}^2_+$
equals `orientedCritProb` on $\mathbb{N}^2$. -/
theorem orientedSiteCritProb_eq_orientedCritProb :
    orientedSiteCritProb = orientedCritProb := by
  rw [orientedSiteCritProb_def, orientedCritProb_def]
  simp_rw [orientedSiteHomTheta_eq_zero_iff]

/-- Lower bound $1 / 2 \le \widetilde{p}_c^{\mathrm{site}}$. -/
theorem half_le_orientedSiteCritProb : (1 : ℝ) / 2 ≤ orientedSiteCritProb :=
  orientedSiteCritProb_eq_orientedCritProb ▸ half_le_orientedCritProb

/-- Peierls upper bound $\widetilde{p}_c^{\mathrm{site}} \le 1023 / 1024$. -/
theorem orientedSiteCritProb_le : orientedSiteCritProb ≤ 1023 / 1024 :=
  orientedSiteCritProb_eq_orientedCritProb ▸ orientedCritProb_le

/-- Strict nontriviality $\widetilde{p}_c^{\mathrm{site}} < 1$. -/
theorem orientedSiteCritProb_lt_one : orientedSiteCritProb < 1 :=
  orientedSiteCritProb_eq_orientedCritProb ▸ orientedCritProb_lt_one

/-- Critical oriented site percolation parameter bundled as an element of `unitInterval`. -/
noncomputable def orientedSiteCritUnit : unitInterval :=
  ⟨orientedSiteCritProb, le_trans (by norm_num) half_le_orientedSiteCritProb,
    orientedSiteCritProb_lt_one.le⟩

/-- Coercion of `orientedSiteCritUnit` to `ℝ`. -/
@[simp, grind =]
theorem coe_orientedSiteCritUnit : (orientedSiteCritUnit : ℝ) = orientedSiteCritProb := rfl

private lemma bddAbove_orientedSiteSubcritSet :
    BddAbove
      ((Subtype.val : unitInterval → ℝ) '' {p : unitInterval | orientedSiteHomTheta p = 0}) :=
  ⟨1, by rintro _ ⟨q, _, rfl⟩; exact q.property.2⟩

/-- For every subcritical parameter $p < \widetilde{p}_c^{\mathrm{site}}$,
$\widetilde{\theta}_{\mathrm{site}}(p) = 0$. -/
theorem orientedSiteHomTheta_eq_zero_of_lt {p : unitInterval}
    (hp : (p : ℝ) < orientedSiteCritProb) :
    orientedSiteHomTheta p = 0 := by
  rw [orientedSiteCritProb_def] at hp
  obtain ⟨_, ⟨q, hq0, rfl⟩, hpq⟩ :=
    (lt_csSup_iff bddAbove_orientedSiteSubcritSet ⟨0, 0, orientedSiteHomTheta_zero, rfl⟩).mp hp
  exact le_antisymm
    ((orientedSiteHomTheta_mono (Subtype.mk_le_mk.mpr hpq.le)).trans_eq hq0)
    measureReal_nonneg

/-- For every supercritical parameter $p > \widetilde{p}_c^{\mathrm{site}}$,
$0 < \widetilde{\theta}_{\mathrm{site}}(p)$. -/
theorem orientedSiteHomTheta_pos_of_gt {p : unitInterval}
    (hp : orientedSiteCritProb < (p : ℝ)) :
    0 < orientedSiteHomTheta p := by
  refine lt_of_le_of_ne measureReal_nonneg fun hzero ↦ ?_
  have hle : (p : ℝ) ≤ orientedSiteCritProb :=
    orientedSiteCritProb_def ▸ le_csSup bddAbove_orientedSiteSubcritSet ⟨p, hzero.symm, rfl⟩
  linarith

end QuadrantCorrespondence

/-! ### Section 2: Parallelogram Boxes, Crossing Events, and Symmetries -/

section BoxPropertiesAndSymmetries

/-- Every `parallelogramBox z u v` is a finite subset of `EvenLatticeSite`. -/
theorem finite_parallelogramBox (z u v : ℝ × ℝ) : (parallelogramBox z u v).Finite := by
  let M : ℕ := Nat.ceil (|z.1| + |u.1| + |v.1|) + 1
  let N : ℕ := Nat.ceil (|z.2| + |v.2|) + 1
  have hfin_prod : (Set.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Set.Iic N).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Iic N)
  refine (hfin_prod.preimage Subtype.val_injective.injOn).subset fun w hw ↦ ?_
  obtain ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, hw1, hw2⟩ := hw
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs1 : |(w.val.1 : ℝ)| ≤ |z.1| + |u.1| + |v.1| := by
    rw [hw1]
    calc
      |z.1 + s * u.1 + t * v.1| ≤ |z.1| + |s * u.1| + |t * v.1| := by
          linarith [abs_add_le (z.1 + s * u.1) (t * v.1), abs_add_le z.1 (s * u.1)]
      _ = |z.1| + |s| * |u.1| + |t| * |v.1| := by rw [abs_mul, abs_mul]
      _ ≤ |z.1| + 1 * |u.1| + 1 * |v.1| := by gcongr
      _ = |z.1| + |u.1| + |v.1| := by ring
  have hM : |(w.val.1 : ℝ)| ≤ (M : ℝ) :=
    habs1.trans ((Nat.le_ceil _).trans (by dsimp [M]; push_cast; linarith))
  have hN : ((w.val.2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    have hw2' : ((w.val.2 : ℕ) : ℝ) ≤ |z.2| + |v.2| := by
      rw [hw2]
      calc
        z.2 + t * v.2 ≤ |z.2| + |t * v.2| :=
            (le_abs_self _).trans (abs_add_le z.2 (t * v.2))
        _ = |z.2| + |t| * |v.2| := by rw [abs_mul]
        _ ≤ |z.2| + 1 * |v.2| := by gcongr
        _ = |z.2| + |v.2| := by ring
    exact hw2'.trans ((Nat.le_ceil _).trans (by dsimp [N]; push_cast; linarith))
  rw [← Int.cast_abs] at hM
  exact ⟨abs_le.mp (Int.cast_le.mp hM), Nat.cast_le.mp hN⟩

/-- Every `boxCrossEvent A B C` is an increasing event (`IsUpperSet`). -/
theorem isUpperSet_boxCrossEvent (A B C : Set EvenLatticeSite) :
    IsUpperSet (boxCrossEvent A B C) :=
  fun _ _ hle ⟨a, ha, c, hc, hp⟩ ↦ ⟨a, ha, c, hc, hp.mono_config hle⟩

/-- `vertCrossEvent R` is an increasing event. -/
theorem isUpperSet_vertCrossEvent (R : Set EvenLatticeSite) : IsUpperSet (vertCrossEvent R) :=
  isUpperSet_boxCrossEvent _ _ _

/-- `rightCrossEvent R` is an increasing event. -/
theorem isUpperSet_rightCrossEvent (R : Set EvenLatticeSite) : IsUpperSet (rightCrossEvent R) :=
  isUpperSet_boxCrossEvent _ _ _

/-- `leftCrossEvent R` is an increasing event. -/
theorem isUpperSet_leftCrossEvent (R : Set EvenLatticeSite) : IsUpperSet (leftCrossEvent R) :=
  isUpperSet_boxCrossEvent _ _ _

private lemma hasOrientedSitePathIn_congr {η₁ η₂ : EvenLatticeSite → Bool}
    {B : Set EvenLatticeSite} (heq : ∀ u ∈ B, η₁ u = η₂ u) {a c : EvenLatticeSite} :
    HasOrientedSitePathIn η₁ B a c ↔ HasOrientedSitePathIn η₂ B a c := by
  have hdir : ∀ {ξ₁ ξ₂ : EvenLatticeSite → Bool}, (∀ u ∈ B, ξ₁ u = ξ₂ u) →
      ∀ {x y : EvenLatticeSite}, HasOrientedSitePathIn ξ₁ B x y →
        HasOrientedSitePathIn ξ₂ B x y := by
    intro ξ₁ ξ₂ h x y hp
    induction hp with
    | refl hz => exact .refl hz
    | step hz hs hu hr ih => exact .step hz hs (h _ hr.start_mem ▸ hu) ih
  exact ⟨hdir heq, hdir fun u hu ↦ (heq u hu).symm⟩

/-- Whenever the ambient region $B$ is finite, `boxCrossEvent A B C` is cylinder measurable. -/
theorem measurableSet_boxCrossEvent_of_finite {B : Set EvenLatticeSite} (hB : B.Finite)
    (A C : Set EvenLatticeSite) :
    MeasurableSet (boxCrossEvent A B C) := by
  classical
  let _ : Finite B := hB.to_subtype
  let extendB : (B → Bool) → (EvenLatticeSite → Bool) :=
    fun x u ↦ if hu : u ∈ B then x ⟨u, hu⟩ else false
  let Efin : Set (B → Bool) :=
    {x | ∃ a ∈ A, ∃ c ∈ C, HasOrientedSitePathIn (extendB x) B a c}
  have hEfin : MeasurableSet Efin := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hproj : Measurable (B.domRestrict : (EvenLatticeSite → Bool) → (B → Bool)) :=
    Measurable.of_eval fun i : B ↦ measurable_pi_apply i.val
  have hpre : B.domRestrict ⁻¹' Efin = boxCrossEvent A B C := by
    ext η
    simp only [Set.mem_preimage, Efin, Set.mem_ofPred_eq, mem_boxCrossEvent_iff]
    refine exists_congr fun a ↦ and_congr_right fun _ ↦ exists_congr fun c ↦
      and_congr_right fun _ ↦ hasOrientedSitePathIn_congr fun u hu ↦ ?_
    simp [extendB, hu]
  rw [← hpre]; exact hEfin.preimage hproj

/-- Measurability of `vertCrossEvent (parallelogramBox z u v)`. -/
theorem measurableSet_vertCrossEvent_parallelogramBox (z u v : ℝ × ℝ) :
    MeasurableSet (vertCrossEvent (parallelogramBox z u v)) :=
  measurableSet_boxCrossEvent_of_finite (finite_parallelogramBox z u v) _ _

/-- Measurability of `rightCrossEvent (parallelogramBox z u v)`. -/
theorem measurableSet_rightCrossEvent_parallelogramBox (z u v : ℝ × ℝ) :
    MeasurableSet (rightCrossEvent (parallelogramBox z u v)) :=
  measurableSet_boxCrossEvent_of_finite (finite_parallelogramBox z u v) _ _

/-- Measurability of `leftCrossEvent (parallelogramBox z u v)`. -/
theorem measurableSet_leftCrossEvent_parallelogramBox (z u v : ℝ × ℝ) :
    MeasurableSet (leftCrossEvent (parallelogramBox z u v)) :=
  measurableSet_boxCrossEvent_of_finite (finite_parallelogramBox z u v) _ _

/-- Exact integer-height characterization of $t \in [0, 1)$ satisfying $h = z_2 + t c$ for
$z_2 \ge 0$ and integer height $c \ge 1$. -/
theorem exists_mem_Ico_natCast_eq_iff {z₂ : ℝ} (hz : 0 ≤ z₂) {c : ℕ} (hc : 1 ≤ c) (h : ℕ) :
    (∃ t ∈ Set.Ico (0 : ℝ) 1, (h : ℝ) = z₂ + t * (c : ℝ)) ↔
      ⌈z₂⌉₊ ≤ h ∧ h ≤ ⌈z₂⌉₊ + c - 1 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hceil_le : z₂ ≤ (⌈z₂⌉₊ : ℝ) := Nat.le_ceil z₂
  have hceil_lt : (⌈z₂⌉₊ : ℝ) < z₂ + 1 := Nat.ceil_lt_add_one hz
  refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htc⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have h1 : z₂ ≤ (h : ℝ) := by nlinarith
    have h2 : (h : ℝ) < z₂ + (c : ℝ) := by nlinarith
    have hlt_nat : (h : ℝ) < ((⌈z₂⌉₊ + c : ℕ) : ℝ) := by push_cast; linarith
    have hlt' : h < ⌈z₂⌉₊ + c := Nat.cast_lt.mp hlt_nat
    exact ⟨Nat.ceil_le.mpr h1, by omega⟩
  · have h1 : z₂ ≤ (h : ℝ) := Nat.ceil_le.mp hlo
    have hle_real : (h : ℝ) ≤ (⌈z₂⌉₊ : ℝ) + (c : ℝ) - 1 := by
      have : (h : ℝ) ≤ ((⌈z₂⌉₊ + c - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hhi
      have hcast : ((⌈z₂⌉₊ + c - 1 : ℕ) : ℝ) = (⌈z₂⌉₊ : ℝ) + (c : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith
    refine ⟨((h : ℝ) - z₂) / (c : ℝ), ⟨div_nonneg (by linarith) hc_pos.le,
      (div_lt_one hc_pos).mpr (by linarith)⟩, ?_⟩
    field_simp [hc_pos.ne']; ring

/-- Every site in `parallelogramBox z u (b, c)` with $z_2 \ge 0$ and integer $c \ge 1$ has time
coordinate in $[\lceil z_2 \rceil_+, \lceil z_2 \rceil_+ + c - 1]$. -/
theorem snd_mem_Icc_of_mem_parallelogramBox_int_height {z u : ℝ × ℝ} {b : ℝ} {c : ℕ}
    (hz : 0 ≤ z.2) (hc : 1 ≤ c) {w : EvenLatticeSite}
    (hw : w ∈ parallelogramBox z u (b, (c : ℝ))) :
    ⌈z.2⌉₊ ≤ w.val.2 ∧ w.val.2 ≤ ⌈z.2⌉₊ + c - 1 := by
  obtain ⟨_, _, t, ht, _, hw2⟩ := hw
  exact (exists_mem_Ico_natCast_eq_iff hz hc w.val.2).mp ⟨t, ht, hw2⟩

/-- When $a \ge 2$, $z_2 \ge 0$, and integer $c \ge 1$, every height
$h \in [\lceil z_2 \rceil_+, \lceil z_2 \rceil_+ + c - 1]$ is inhabited in
`parallelogramBox z (a, 0) (b, c)`. -/
theorem image_snd_parallelogramBox_int_height {z : ℝ × ℝ} (hz : 0 ≤ z.2) {a b : ℝ}
    (ha : 2 ≤ a) {c : ℕ} (hc : 1 ≤ c) :
    (fun w : EvenLatticeSite ↦ w.val.2) '' parallelogramBox z (a, 0) (b, (c : ℝ)) =
      {h : ℕ | ⌈z.2⌉₊ ≤ h ∧ h ≤ ⌈z.2⌉₊ + c - 1} := by
  ext h
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, fun hh ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact snd_mem_Icc_of_mem_parallelogramBox_int_height hz hc hw
  obtain ⟨t, ht, hth⟩ := (exists_mem_Ico_natCast_eq_iff hz hc h).mpr hh
  let x₀ : ℝ := z.1 + t * b
  let m : ℤ := ⌈x₀⌉
  let x : ℤ := if Even (m + (h : ℤ)) then m else m + 1
  have heven : Even (x + (h : ℤ)) := by
    dsimp [x]; split_ifs with hm
    · exact hm
    · rw [Int.not_even_iff_odd] at hm; obtain ⟨k, hk⟩ := hm; exact ⟨k + 1, by omega⟩
  let w₀ : EvenLatticeSite := ⟨(x, h), heven⟩
  have hm_ge : x₀ ≤ (m : ℝ) := Int.le_ceil x₀
  have hm_lt : (m : ℝ) < x₀ + 1 := Int.ceil_lt_add_one x₀
  have hx_ge : x₀ ≤ (x : ℝ) := by dsimp [x]; split_ifs <;> push_cast <;> linarith
  have hx_lt : (x : ℝ) < x₀ + a := by dsimp [x]; split_ifs <;> push_cast <;> linarith
  have ha_pos : 0 < a := by linarith
  refine ⟨w₀, ⟨((x : ℝ) - x₀) / a, ⟨div_nonneg (by linarith) ha_pos.le,
    (div_lt_one ha_pos).mpr (by linarith)⟩, t, ht, ?_, hth⟩, rfl⟩
  change (x : ℝ) = z.1 + ((x : ℝ) - x₀) / a * a + t * b
  dsimp [x₀]; field_simp [ha_pos.ne']; ring

/-- Spatial reflection maps `parallelogramBox z u v` onto
`parallelogramBox (-z.1, z.2) (-u.1, u.2) (-v.1, v.2)`. -/
theorem image_reflectEvenSite_parallelogramBox (z u v : ℝ × ℝ) :
    reflectEvenSite '' parallelogramBox z u v =
      parallelogramBox (-z.1, z.2) (-u.1, u.2) (-v.1, v.2) := by
  ext w
  simp only [Set.mem_image, mem_parallelogramBox_iff]
  refine ⟨fun ⟨w', ⟨s, hs, t, ht, hw1, hw2⟩, hw⟩ ↦ ?_, fun ⟨s, hs, t, ht, hw1, hw2⟩ ↦ ?_⟩
  · subst hw
    exact ⟨s, hs, t, ht, by simp only [reflectEvenSite_fst, Int.cast_neg]; linarith,
      by simpa using hw2⟩
  · exact ⟨reflectEvenSite w, ⟨s, hs, t, ht,
      by simp only [reflectEvenSite_fst, Int.cast_neg]; linarith, by simpa using hw2⟩,
      reflectEvenSite_reflectEvenSite w⟩

private lemma image_bottomBoundary_of_snd_iff {f : EvenLatticeSite → EvenLatticeSite}
    (hsnd : ∀ u v, (f u).val.2 ≤ (f v).val.2 ↔ u.val.2 ≤ v.val.2) (R : Set EvenLatticeSite) :
    f '' bottomBoundary R = bottomBoundary (f '' R) := by
  ext w; simp only [Set.mem_image, mem_bottomBoundary_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨huR, hmin⟩, rfl⟩
    exact ⟨⟨u, huR, rfl⟩, by rintro _ ⟨u', hu'R, rfl⟩; exact (hsnd u u').mpr (hmin u' hu'R)⟩
  · rintro ⟨⟨u, huR, rfl⟩, hmin⟩
    exact ⟨u, ⟨huR, fun u' hu'R ↦ (hsnd u u').mp (hmin (f u') ⟨u', hu'R, rfl⟩)⟩, rfl⟩

private lemma image_topBoundary_of_snd_iff {f : EvenLatticeSite → EvenLatticeSite}
    (hsnd : ∀ u v, (f u).val.2 ≤ (f v).val.2 ↔ u.val.2 ≤ v.val.2) (R : Set EvenLatticeSite) :
    f '' topBoundary R = topBoundary (f '' R) := by
  ext w; simp only [Set.mem_image, mem_topBoundary_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨huR, hmax⟩, rfl⟩
    exact ⟨⟨u, huR, rfl⟩, by rintro _ ⟨u', hu'R, rfl⟩; exact (hsnd u' u).mpr (hmax u' hu'R)⟩
  · rintro ⟨⟨u, huR, rfl⟩, hmax⟩
    exact ⟨u, ⟨huR, fun u' hu'R ↦ (hsnd u' u).mp (hmax (f u') ⟨u', hu'R, rfl⟩)⟩, rfl⟩

private lemma image_leftBoundary_of_mono {f : EvenLatticeSite → EvenLatticeSite}
    (hsnd : ∀ u v, (f u).val.2 = (f v).val.2 ↔ u.val.2 = v.val.2)
    (hfst : ∀ u v, (f u).val.1 ≤ (f v).val.1 ↔ u.val.1 ≤ v.val.1) (R : Set EvenLatticeSite) :
    f '' leftBoundary R = leftBoundary (f '' R) := by
  ext w; simp only [Set.mem_image, mem_leftBoundary_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨huR, hl⟩, rfl⟩
    refine ⟨⟨u, huR, rfl⟩, ?_⟩
    rintro _ ⟨u', hu'R, rfl⟩ hh
    exact (hfst u u').mpr (hl u' hu'R ((hsnd u' u).mp hh))
  · rintro ⟨⟨u, huR, rfl⟩, hl⟩
    exact ⟨u, ⟨huR, fun u' hu'R hh ↦
      (hfst u u').mp (hl (f u') ⟨u', hu'R, rfl⟩ ((hsnd u' u).mpr hh))⟩, rfl⟩

private lemma image_rightBoundary_of_mono {f : EvenLatticeSite → EvenLatticeSite}
    (hsnd : ∀ u v, (f u).val.2 = (f v).val.2 ↔ u.val.2 = v.val.2)
    (hfst : ∀ u v, (f u).val.1 ≤ (f v).val.1 ↔ u.val.1 ≤ v.val.1) (R : Set EvenLatticeSite) :
    f '' rightBoundary R = rightBoundary (f '' R) := by
  ext w; simp only [Set.mem_image, mem_rightBoundary_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨huR, hr⟩, rfl⟩
    refine ⟨⟨u, huR, rfl⟩, ?_⟩
    rintro _ ⟨u', hu'R, rfl⟩ hh
    exact (hfst u' u).mpr (hr u' hu'R ((hsnd u' u).mp hh))
  · rintro ⟨⟨u, huR, rfl⟩, hr⟩
    exact ⟨u, ⟨huR, fun u' hu'R hh ↦
      (hfst u' u).mp (hr (f u') ⟨u', hu'R, rfl⟩ ((hsnd u' u).mpr hh))⟩, rfl⟩

/-- Spatial reflection commutes with `bottomBoundary`. -/
theorem image_reflectEvenSite_bottomBoundary (R : Set EvenLatticeSite) :
    reflectEvenSite '' bottomBoundary R = bottomBoundary (reflectEvenSite '' R) :=
  image_bottomBoundary_of_snd_iff (f := reflectEvenSite) (fun _ _ ↦ Iff.rfl) R

/-- Spatial reflection commutes with `topBoundary`. -/
theorem image_reflectEvenSite_topBoundary (R : Set EvenLatticeSite) :
    reflectEvenSite '' topBoundary R = topBoundary (reflectEvenSite '' R) :=
  image_topBoundary_of_snd_iff (f := reflectEvenSite) (fun _ _ ↦ Iff.rfl) R

/-- Spatial reflection sends `leftBoundary R` to `rightBoundary (reflectEvenSite '' R)`. -/
theorem image_reflectEvenSite_leftBoundary (R : Set EvenLatticeSite) :
    reflectEvenSite '' leftBoundary R = rightBoundary (reflectEvenSite '' R) := by
  ext w; simp only [Set.mem_image, mem_leftBoundary_iff, mem_rightBoundary_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨huR, hl⟩, rfl⟩
    refine ⟨⟨u, huR, rfl⟩, ?_⟩
    rintro _ ⟨u', hu'R, rfl⟩ hh
    exact neg_le_neg (hl u' hu'R hh)
  · rintro ⟨⟨u, huR, rfl⟩, hr⟩
    exact ⟨u, ⟨huR, fun u' hu'R hh ↦
      neg_le_neg_iff.mp (hr (reflectEvenSite u') ⟨u', hu'R, rfl⟩ hh)⟩, rfl⟩

/-- Spatial reflection sends `rightBoundary R` to `leftBoundary (reflectEvenSite '' R)`. -/
theorem image_reflectEvenSite_rightBoundary (R : Set EvenLatticeSite) :
    reflectEvenSite '' rightBoundary R = leftBoundary (reflectEvenSite '' R) := by
  ext w; simp only [Set.mem_image, mem_rightBoundary_iff, mem_leftBoundary_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨huR, hr⟩, rfl⟩
    refine ⟨⟨u, huR, rfl⟩, ?_⟩
    rintro _ ⟨u', hu'R, rfl⟩ hh
    exact neg_le_neg (hr u' hu'R hh)
  · rintro ⟨⟨u, huR, rfl⟩, hl⟩
    exact ⟨u, ⟨huR, fun u' hu'R hh ↦
      neg_le_neg_iff.mp (hl (reflectEvenSite u') ⟨u', hu'R, rfl⟩ hh)⟩, rfl⟩

private lemma hasOrientedSitePathIn_image_of_injective {f : EvenLatticeSite → EvenLatticeSite}
    (hf : Function.Injective f) (hstep : ∀ z w, EvenOrientedStep (f z) (f w) ↔ EvenOrientedStep z w)
    (η : EvenLatticeSite → Bool) (R : Set EvenLatticeSite) {a c : EvenLatticeSite} :
    HasOrientedSitePathIn η (f '' R) (f a) (f c) ↔
      HasOrientedSitePathIn (η ∘ f) R a c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · generalize hfa : f a = fa, hfc : f c = fc at h
    induction h generalizing a c with
    | refl hz =>
      obtain ⟨r, hrR, hfr⟩ := hz
      have hra := hf (hfr.trans hfa.symm)
      have hac := hf (hfa.trans hfc.symm)
      rw [← hac, ← hra]
      exact .refl hrR
    | @step _ u _ hz hs hu hr ih =>
      obtain ⟨r, hrR, hfr⟩ := hz
      have hra := hf (hfr.trans hfa.symm)
      obtain ⟨u₀, _, rfl⟩ := hr.start_mem
      rw [← hfr] at hs
      rw [← hra]
      exact .step hrR ((hstep r u₀).mp hs) hu (ih rfl hfc)
  · induction h with
    | refl hz => exact .refl ⟨_, hz, rfl⟩
    | step hz hs hu _ ih => exact .step ⟨_, hz, rfl⟩ ((hstep _ _).mpr hs) hu ih

private lemma preimage_comp_boxCrossEvent_image {f : EvenLatticeSite → EvenLatticeSite}
    (hf : Function.Injective f) (hstep : ∀ z w, EvenOrientedStep (f z) (f w) ↔ EvenOrientedStep z w)
    (A B C : Set EvenLatticeSite) :
    (fun η : EvenLatticeSite → Bool ↦ η ∘ f) ⁻¹' boxCrossEvent A B C =
      boxCrossEvent (f '' A) (f '' B) (f '' C) := by
  ext η; simp only [Set.mem_preimage, mem_boxCrossEvent_iff, Set.mem_image]
  exact ⟨fun ⟨a, ha, c, hc, hp⟩ ↦ ⟨f a, ⟨a, ha, rfl⟩, f c, ⟨c, hc, rfl⟩,
      (hasOrientedSitePathIn_image_of_injective hf hstep η B).mpr hp⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, hp⟩ ↦
      ⟨a, ha, c, hc, (hasOrientedSitePathIn_image_of_injective hf hstep η B).mp hp⟩⟩

private lemma bernoulliHomMeasure_real_comp_inj (p : unitInterval)
    {f : EvenLatticeSite → EvenLatticeSite} (hf : Function.Injective f)
    {E : Set (EvenLatticeSite → Bool)} (hE : MeasurableSet E) :
    (bernoulliHomMeasure EvenLatticeSite p).real ((fun η ↦ η ∘ f) ⁻¹' E) =
      (bernoulliHomMeasure EvenLatticeSite p).real E := by
  have hm : Measurable (fun η : EvenLatticeSite → Bool ↦ η ∘ f) :=
    Measurable.of_eval fun z ↦ measurable_pi_apply (f z)
  have hmap : (bernoulliHomMeasure EvenLatticeSite p).map (fun η ↦ η ∘ f) =
      bernoulliHomMeasure EvenLatticeSite p := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj hf
  rw [← map_measureReal_apply hm hE, hmap]

/-- Reflection invariance of `vertCrossEvent` probabilities for any finite region $R$. -/
theorem bernoulliHomMeasure_real_vertCrossEvent_reflectEvenSite (p : unitInterval)
    {R : Set EvenLatticeSite} (hR : R.Finite) :
    (bernoulliHomMeasure EvenLatticeSite p).real (vertCrossEvent (reflectEvenSite '' R)) =
      (bernoulliHomMeasure EvenLatticeSite p).real (vertCrossEvent R) := by
  rw [vertCrossEvent_def, ← image_reflectEvenSite_bottomBoundary,
    ← image_reflectEvenSite_topBoundary,
    ← preimage_comp_boxCrossEvent_image reflectEvenSite_involutive.injective
      (fun _ _ ↦ evenOrientedStep_reflectEvenSite_iff), ← vertCrossEvent_def]
  exact bernoulliHomMeasure_real_comp_inj p reflectEvenSite_involutive.injective
    (measurableSet_boxCrossEvent_of_finite hR _ _)

/-- Reflection duality between `leftCrossEvent (reflectEvenSite '' R)` and `rightCrossEvent R`. -/
theorem bernoulliHomMeasure_real_leftCrossEvent_reflectEvenSite (p : unitInterval)
    {R : Set EvenLatticeSite} (hR : R.Finite) :
    (bernoulliHomMeasure EvenLatticeSite p).real (leftCrossEvent (reflectEvenSite '' R)) =
      (bernoulliHomMeasure EvenLatticeSite p).real (rightCrossEvent R) := by
  rw [leftCrossEvent_def, ← image_reflectEvenSite_leftBoundary,
    ← image_reflectEvenSite_rightBoundary,
    ← preimage_comp_boxCrossEvent_image reflectEvenSite_involutive.injective
      (fun _ _ ↦ evenOrientedStep_reflectEvenSite_iff), ← rightCrossEvent_def]
  exact bernoulliHomMeasure_real_comp_inj p reflectEvenSite_involutive.injective
    (measurableSet_boxCrossEvent_of_finite hR _ _)

/-- Reflection duality between `rightCrossEvent (reflectEvenSite '' R)` and `leftCrossEvent R`. -/
theorem bernoulliHomMeasure_real_rightCrossEvent_reflectEvenSite (p : unitInterval)
    {R : Set EvenLatticeSite} (hR : R.Finite) :
    (bernoulliHomMeasure EvenLatticeSite p).real (rightCrossEvent (reflectEvenSite '' R)) =
      (bernoulliHomMeasure EvenLatticeSite p).real (leftCrossEvent R) := by
  rw [rightCrossEvent_def, ← image_reflectEvenSite_rightBoundary,
    ← image_reflectEvenSite_leftBoundary,
    ← preimage_comp_boxCrossEvent_image reflectEvenSite_involutive.injective
      (fun _ _ ↦ evenOrientedStep_reflectEvenSite_iff), ← leftCrossEvent_def]
  exact bernoulliHomMeasure_real_comp_inj p reflectEvenSite_involutive.injective
    (measurableSet_boxCrossEvent_of_finite hR _ _)

/-- Preimage of a shifted `parallelogramBox` under `shiftEvenSite b m hb`. -/
theorem preimage_shiftEvenSite_parallelogramBox (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ)))
    (z u v : ℝ × ℝ) :
    shiftEvenSite b m hb ⁻¹' parallelogramBox (z.1 + (b : ℝ), z.2 + (m : ℝ)) u v =
      parallelogramBox z u v := by
  ext w
  simp only [Set.mem_preimage, mem_parallelogramBox_iff, shiftEvenSite_fst, shiftEvenSite_snd,
    Int.cast_add, Nat.cast_add]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ exists_congr fun t ↦
    and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- When $z_2 \ge 0$ and $v_2 \ge 0$, `shiftEvenSite b m hb` maps `parallelogramBox z u v` onto
`parallelogramBox (z.1 + b, z.2 + m) u v`. -/
theorem image_shiftEvenSite_parallelogramBox (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ)))
    {z : ℝ × ℝ} (hz : 0 ≤ z.2) (u : ℝ × ℝ) {v : ℝ × ℝ} (hv : 0 ≤ v.2) :
    shiftEvenSite b m hb '' parallelogramBox z u v =
      parallelogramBox (z.1 + (b : ℝ), z.2 + (m : ℝ)) u v := by
  ext w
  simp only [Set.mem_image, mem_parallelogramBox_iff]
  refine ⟨fun ⟨w', ⟨s, hs, t, ht, hw1, hw2⟩, hw⟩ ↦ ?_, fun ⟨s, hs, t, ht, hw1, hw2⟩ ↦ ?_⟩
  · subst hw; refine ⟨s, hs, t, ht, ?_, ?_⟩ <;> simp [hw1, hw2] <;> ring
  · have hm_le_real : (m : ℝ) ≤ (w.val.2 : ℝ) := by linarith [mul_nonneg ht.1 hv]
    have hm_le : m ≤ w.val.2 := Nat.cast_le.mp hm_le_real
    have hev : Even ((w.val.1 - b) + ((w.val.2 - m : ℕ) : ℤ)) := by
      obtain ⟨k₁, hk₁⟩ := w.property; obtain ⟨k₂, hk₂⟩ := hb; exact ⟨k₁ - k₂, by omega⟩
    let w₀ : EvenLatticeSite := ⟨(w.val.1 - b, w.val.2 - m), hev⟩
    refine ⟨w₀, ⟨s, hs, t, ht, ?_, ?_⟩, EvenLatticeSite.ext
      (by change w.val.1 - b + b = w.val.1; omega) (by change w.val.2 - m + m = w.val.2; omega)⟩
    · change ((w.val.1 - b : ℤ) : ℝ) = z.1 + s * u.1 + t * v.1; push_cast; linarith
    · change ((w.val.2 - m : ℕ) : ℝ) = z.2 + t * v.2; rw [Nat.cast_sub hm_le]; linarith

/-- Space-time shift invariance of `vertCrossEvent` probabilities for any finite region $R$. -/
theorem bernoulliHomMeasure_real_vertCrossEvent_shiftEvenSite (p : unitInterval)
    (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) {R : Set EvenLatticeSite} (hR : R.Finite) :
    (bernoulliHomMeasure EvenLatticeSite p).real (vertCrossEvent (shiftEvenSite b m hb '' R)) =
      (bernoulliHomMeasure EvenLatticeSite p).real (vertCrossEvent R) := by
  rw [vertCrossEvent_def,
    ← image_bottomBoundary_of_snd_iff (f := shiftEvenSite b m hb) (fun _ _ ↦ by simp),
    ← image_topBoundary_of_snd_iff (f := shiftEvenSite b m hb) (fun _ _ ↦ by simp),
    ← preimage_comp_boxCrossEvent_image (shiftEvenSite_injective b m hb)
      (fun _ _ ↦ evenOrientedStep_shiftEvenSite_iff b m hb), ← vertCrossEvent_def]
  exact bernoulliHomMeasure_real_comp_inj p (shiftEvenSite_injective b m hb)
    (measurableSet_boxCrossEvent_of_finite hR _ _)

/-- Space-time shift invariance of `rightCrossEvent` probabilities for any finite region $R$. -/
theorem bernoulliHomMeasure_real_rightCrossEvent_shiftEvenSite (p : unitInterval)
    (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) {R : Set EvenLatticeSite} (hR : R.Finite) :
    (bernoulliHomMeasure EvenLatticeSite p).real (rightCrossEvent (shiftEvenSite b m hb '' R)) =
      (bernoulliHomMeasure EvenLatticeSite p).real (rightCrossEvent R) := by
  rw [rightCrossEvent_def,
    ← image_leftBoundary_of_mono (f := shiftEvenSite b m hb) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp),
    ← image_rightBoundary_of_mono (f := shiftEvenSite b m hb) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp),
    ← preimage_comp_boxCrossEvent_image (shiftEvenSite_injective b m hb)
      (fun _ _ ↦ evenOrientedStep_shiftEvenSite_iff b m hb), ← rightCrossEvent_def]
  exact bernoulliHomMeasure_real_comp_inj p (shiftEvenSite_injective b m hb)
    (measurableSet_boxCrossEvent_of_finite hR _ _)

/-- Space-time shift invariance of `leftCrossEvent` probabilities for any finite region $R$. -/
theorem bernoulliHomMeasure_real_leftCrossEvent_shiftEvenSite (p : unitInterval)
    (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) {R : Set EvenLatticeSite} (hR : R.Finite) :
    (bernoulliHomMeasure EvenLatticeSite p).real (leftCrossEvent (shiftEvenSite b m hb '' R)) =
      (bernoulliHomMeasure EvenLatticeSite p).real (leftCrossEvent R) := by
  rw [leftCrossEvent_def,
    ← image_rightBoundary_of_mono (f := shiftEvenSite b m hb) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp),
    ← image_leftBoundary_of_mono (f := shiftEvenSite b m hb) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp),
    ← preimage_comp_boxCrossEvent_image (shiftEvenSite_injective b m hb)
      (fun _ _ ↦ evenOrientedStep_shiftEvenSite_iff b m hb), ← leftCrossEvent_def]
  exact bernoulliHomMeasure_real_comp_inj p (shiftEvenSite_injective b m hb)
    (measurableSet_boxCrossEvent_of_finite hR _ _)

end BoxPropertiesAndSymmetries

/-! ### Section 3: König Ray Measurability, Base Cases, and Sharpness Counterexamples -/

section BaseCasesAndSharpness

private lemma bernoulliHomMeasure_real_forall_true {ι : Type*} (p : unitInterval) (S : Finset ι) :
    (bernoulliHomMeasure ι p).real {ω | ∀ i ∈ S, ω i = true} = (p : ℝ) ^ S.card := by
  let Sset : Set ι := (S : Set ι)
  let _ : Fintype Sset := S.fintypeCoeSort
  have hm : Measurable (Sset.domRestrict : (ι → Bool) → (Sset → Bool)) :=
    Measurable.of_eval fun i : Sset ↦ measurable_pi_apply i.val
  have hpre : {ω : ι → Bool | ∀ i ∈ S, ω i = true} =
      Sset.domRestrict ⁻¹' ({fun _ : Sset ↦ true} : Set (Sset → Bool)) := by
    ext ω; simp [Sset, funext_iff]
  rw [hpre, ← map_measureReal_apply hm (measurableSet_singleton _),
    bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
    bernoulliProdMeasure_real_singleton]
  simp [Sset]

private def bondWordEdges : EvenLatticeSite → List Bool → Finset (EvenLatticeSite × Bool)
  | _, [] => ∅
  | z, d :: ds => insert (z, d) (bondWordEdges (stepTarget z d) ds)

private lemma snd_lt_of_mem_bondWordEdges :
    ∀ (ds : List Bool) (z : EvenLatticeSite) (e : EvenLatticeSite × Bool),
      e ∈ bondWordEdges z ds → z.val.2 ≤ e.1.val.2
  | [], _, _, he => by simp [bondWordEdges] at he
  | d :: ds, z, e, he => by
    rcases Finset.mem_insert.mp he with rfl | hrest
    · exact le_rfl
    · have hrec := snd_lt_of_mem_bondWordEdges ds (stepTarget z d) e hrest
      rw [stepTarget_snd] at hrec; omega

private lemma card_bondWordEdges :
    ∀ (ds : List Bool) (z : EvenLatticeSite), (bondWordEdges z ds).card = ds.length
  | [], _ => rfl
  | d :: ds, z => by
    rw [bondWordEdges, Finset.card_insert_of_notMem fun hmem ↦ ?_, card_bondWordEdges ds]
    · rfl
    · have hle := snd_lt_of_mem_bondWordEdges ds (stepTarget z d) (z, d) hmem
      rw [stepTarget_snd] at hle; dsimp at hle; omega

private def bondLevelEvent (z₀ : EvenLatticeSite) (n : ℕ) :
    Set (EvenLatticeSite × Bool → Bool) :=
  ⋃ w : Fin n → Bool, {ω | ∀ e ∈ bondWordEdges z₀ (List.ofFn w), ω e = true}

private lemma bondLevelEvent_antitone (z₀ : EvenLatticeSite) (n : ℕ) :
    bondLevelEvent z₀ (n + 1) ⊆ bondLevelEvent z₀ n := by
  rintro ω hω
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hω
  refine Set.mem_iUnion.mpr ⟨Fin.init w, fun e he ↦ hw e ?_⟩
  have hpref : ∀ (m : ℕ) (z : EvenLatticeSite) (u : Fin (m + 1) → Bool),
      bondWordEdges z (List.ofFn (Fin.init u)) ⊆ bondWordEdges z (List.ofFn u) := by
    intro m; induction m with
    | zero => intro z u; simp [bondWordEdges]
    | succ m ih =>
      intro z u; rw [List.ofFn_succ, List.ofFn_succ, Fin.init_def]
      exact Finset.insert_subset_insert _ (ih (stepTarget z (u 0)) (Fin.tail u))
  exact hpref n z₀ w he

private lemma measurableSet_bondLevelEvent (z₀ : EvenLatticeSite) (n : ℕ) :
    MeasurableSet (bondLevelEvent z₀ n) := by
  refine MeasurableSet.iUnion fun w ↦ ?_
  have heq : {ω : EvenLatticeSite × Bool → Bool |
      ∀ e ∈ bondWordEdges z₀ (List.ofFn w), ω e = true} =
      ⋂ e ∈ bondWordEdges z₀ (List.ofFn w), {ω | ω e = true} := by ext ω; simp
  rw [heq]
  exact MeasurableSet.biInter (Finset.countable_toSet _) fun e _ ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply e)

private lemma hasInfiniteOrientedBondRay_eq_iInter (z₀ : EvenLatticeSite) :
    {ω | HasInfiniteOrientedBondRay ω z₀} = ⋂ n : ℕ, bondLevelEvent z₀ n := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, bondLevelEvent, Set.mem_iUnion]
  refine ⟨fun ⟨γ, h0, hstep⟩ n ↦ ?_, fun hall ↦ ?_⟩
  · choose d hd_eq hd_open using hstep
    have haux : ∀ (m : ℕ) (k : ℕ),
        ∀ e ∈ bondWordEdges (γ k) (List.ofFn (fun i : Fin m ↦ d (k + i.val))), ω e = true := by
      intro m; induction m with
      | zero => intro k; simp [bondWordEdges]
      | succ m ih =>
        intro k e he; rw [List.ofFn_succ] at he
        rcases Finset.mem_insert.mp he with rfl | hrest
        · simpa using hd_open k
        · rw [Fin.val_zero, add_zero, ← hd_eq k] at hrest
          refine ih (k + 1) e ?_
          convert hrest using 2; ext i; simp [Nat.add_assoc, Nat.add_comm 1]
    exact ⟨fun i : Fin n ↦ d i.val, by simpa [h0] using haux n 0⟩
  · classical
    let R : EvenLatticeSite → Prop := fun z ↦
      ∀ m : ℕ, ∃ w : Fin m → Bool, ∀ e ∈ bondWordEdges z (List.ofFn w), ω e = true
    have hstepR : ∀ z : EvenLatticeSite, R z →
        ∃ d : Bool, ω (z, d) = true ∧ R (stepTarget z d) := by
      intro z hz; by_contra hnone; push Not at hnone
      have hex : ∀ d : Bool, ∃ m : ℕ, ¬ (ω (z, d) = true ∧
          ∃ w : Fin m → Bool, ∀ e ∈ bondWordEdges (stepTarget z d) (List.ofFn w), ω e = true) := by
        intro d; by_cases hd : ω (z, d) = true
        · obtain ⟨m, hm⟩ := not_forall.mp (hnone d hd); exact ⟨m, fun h ↦ hm h.2⟩
        · exact ⟨0, fun h ↦ hd h.1⟩
      obtain ⟨m₁, hm₁⟩ := hex true; obtain ⟨m₂, hm₂⟩ := hex false
      let M := max m₁ m₂
      obtain ⟨w, hw⟩ := hz (M + 1)
      rw [List.ofFn_succ, bondWordEdges] at hw
      have hhead : ω (z, w 0) = true := hw _ (Finset.mem_insert_self _ _)
      have htail : ∀ e ∈ bondWordEdges (stepTarget z (w 0)) (List.ofFn (Fin.tail w)),
          ω e = true := fun e he ↦ hw e (Finset.mem_insert_of_mem he)
      have htail_sub : ∀ {k : ℕ} (hle : k ≤ M),
          ∃ u : Fin k → Bool, ∀ e ∈ bondWordEdges (stepTarget z (w 0)) (List.ofFn u),
            ω e = true := fun hle ↦
        Set.mem_iUnion.mp (antitone_nat_of_succ_le
          (bondLevelEvent_antitone (stepTarget z (w 0))) hle
          (Set.mem_iUnion.mpr ⟨Fin.tail w, htail⟩))
      cases hw0 : w 0
      · rw [hw0] at hhead htail_sub; exact hm₂ ⟨hhead, htail_sub (le_max_right m₁ m₂)⟩
      · rw [hw0] at hhead htail_sub; exact hm₁ ⟨hhead, htail_sub (le_max_left m₁ m₂)⟩
    let nextZ : {z : EvenLatticeSite // R z} → {z : EvenLatticeSite // R z} := fun ⟨z, hz⟩ ↦
      ⟨stepTarget z (Classical.choose (hstepR z hz)), (Classical.choose_spec (hstepR z hz)).2⟩
    let seq : ℕ → {z : EvenLatticeSite // R z} := fun n ↦ nextZ^[n] ⟨z₀, hall⟩
    refine ⟨fun n ↦ (seq n).val, rfl, fun n ↦ ?_⟩
    let d := Classical.choose (hstepR (seq n).val (seq n).property)
    refine ⟨d, ?_, (Classical.choose_spec (hstepR (seq n).val (seq n).property)).1⟩
    change (nextZ^[n + 1] ⟨z₀, hall⟩).val = stepTarget (seq n).val d
    rw [Function.iterate_succ_apply']

/-- Cylinder measurability of `{ω | HasInfiniteOrientedBondRay ω z₀}`. -/
theorem measurableSet_hasInfiniteOrientedBondRay (z₀ : EvenLatticeSite) :
    MeasurableSet {ω | HasInfiniteOrientedBondRay ω z₀} := by
  rw [hasInfiniteOrientedBondRay_eq_iInter z₀]
  exact MeasurableSet.iInter (measurableSet_bondLevelEvent z₀)

/-- `{ω | HasInfiniteOrientedBondRay ω z₀}` is an increasing event (`IsUpperSet`). -/
theorem isUpperSet_hasInfiniteOrientedBondRay (z₀ : EvenLatticeSite) :
    IsUpperSet {ω | HasInfiniteOrientedBondRay ω z₀} :=
  fun _ _ hle hray ↦ hray.mono hle

/-- Measurability of the quenched infinite-ray survival probability functional
$\zeta \mapsto \mathbb{P}_p^\zeta(z_0 \to \infty)$ on $\mathbb{N} \to \mathbb{N}$. -/
theorem measurable_quenchedDefectBondMeasure_real_ray (p : unitInterval) (z₀ : EvenLatticeSite) :
    Measurable (fun ζ : ℕ → ℕ ↦
      (quenchedDefectBondMeasure p ζ).real {ω | HasInfiniteOrientedBondRay ω z₀}) := by
  classical
  have hfn_meas : ∀ n : ℕ,
      Measurable (fun ζ : ℕ → ℕ ↦ (quenchedDefectBondMeasure p ζ).real (bondLevelEvent z₀ n)) := by
    intro n
    let S : Finset (EvenLatticeSite × Bool) :=
      Finset.univ.biUnion fun w : Fin n → Bool ↦ bondWordEdges z₀ (List.ofFn w)
    let Sset : Set (EvenLatticeSite × Bool) := (S : Set (EvenLatticeSite × Bool))
    let _ : Fintype Sset := S.fintypeCoeSort
    let Afin : Set (Sset → Bool) :=
      {x | ∃ w : Fin n → Bool, ∀ e : Sset, e.val ∈ bondWordEdges z₀ (List.ofFn w) → x e = true}
    have hAfin_meas : MeasurableSet Afin := by rw [measurableSpace_pi_bool_eq_top]; trivial
    have hproj : Measurable (Sset.domRestrict : (EvenLatticeSite × Bool → Bool) → (Sset → Bool)) :=
      Measurable.of_eval fun e : Sset ↦ measurable_pi_apply e.val
    have hpre : Sset.domRestrict ⁻¹' Afin = bondLevelEvent z₀ n := by
      ext ω
      simp only [Set.mem_preimage, Afin, Set.mem_ofPred_eq, bondLevelEvent, Set.mem_iUnion]
      refine exists_congr fun w ↦ ⟨fun h e he ↦ ?_, fun h e he ↦ h e.val he⟩
      have heS : e ∈ Sset := Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, he⟩)
      exact h ⟨e, heS⟩ he
    have heq_fn : (fun ζ : ℕ → ℕ ↦ (quenchedDefectBondMeasure p ζ).real (bondLevelEvent z₀ n)) =
        fun ζ : ℕ → ℕ ↦ ∑ x : (Sset → Bool), Afin.indicator
          (fun x ↦ ∏ e : Sset,
            if x e then (p : ℝ) ^ (1 + ζ e.val.1.val.2) else 1 - (p : ℝ) ^ (1 +
                ζ e.val.1.val.2)) x := by
      ext ζ
      rw [← hpre, ← map_measureReal_apply hproj hAfin_meas, quenchedDefectBondMeasure_def,
        map_domRestrict_bernoulliProdMeasure, bernoulliProdMeasure_real_apply, tsum_fintype]
    rw [heq_fn]
    refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
    by_cases hx : x ∈ Afin
    · simp only [Set.indicator_of_mem hx]
      refine Finset.measurable_prod Finset.univ fun e _ ↦ ?_
      have hcoord : Measurable (fun ζ : ℕ → ℕ ↦ (p : ℝ) ^ (1 + ζ e.val.1.val.2)) :=
        (measurable_of_countable (fun k : ℕ ↦ (p : ℝ) ^ (1 + k))).comp
          (measurable_pi_apply e.val.1.val.2)
      cases x e
      · exact measurable_const.sub hcoord
      · exact hcoord
    · simp [hx, measurable_const]
  refine measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr fun ζ ↦ ?_)
  rw [hasInfiniteOrientedBondRay_eq_iInter z₀, measureReal_def]
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
    (tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_bondLevelEvent z₀ n).nullMeasurableSet)
      (antitone_nat_of_succ_le (bondLevelEvent_antitone z₀)) ⟨0, measure_ne_top _ _⟩)

private lemma map_bothBonds_bernoulliHomMeasure (p : unitInterval) :
    (bernoulliHomMeasure (EvenLatticeSite × Bool) p).map
        (fun (ω : EvenLatticeSite × Bool → Bool) (u : ℕ × ℕ) ↦
          ω (quadToEvenSite u, true) && ω (quadToEvenSite u, false)) =
      orientedQuadMeasure ⟨(p : ℝ) ^ 2, sq_nonneg
          (p : ℝ), pow_le_one₀ p.property.1 p.property.2⟩ := by
  let pSq : unitInterval := ⟨(p : ℝ) ^ 2, sq_nonneg (p : ℝ), pow_le_one₀ p.property.1 p.property.2⟩
  let fInj : ((q : ℕ × ℕ) × Bool) → EvenLatticeSite × Bool := fun x ↦ (quadToEvenSite x.1, x.2)
  have hfInj : Function.Injective fInj := by
    rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ h
    obtain ⟨hq, hb⟩ := Prod.mk.inj h
    obtain rfl := quadToEvenSite_injective hq; subst hb; rfl
  let g1 : (EvenLatticeSite × Bool → Bool) → ((q : ℕ × ℕ) × Bool → Bool) := fun ω x ↦ ω (fInj x)
  let eCurry := MeasurableEquiv.piCurry (fun (_ : ℕ × ℕ) (_ : Bool) ↦ Bool)
  let g3 : (ℕ × ℕ → Bool → Bool) → (ℕ × ℕ → Bool) := fun z u ↦ z u true && z u false
  have hg1 : Measurable g1 := Measurable.of_eval fun x ↦ measurable_pi_apply (fInj x)
  have hg2 : Measurable eCurry := eCurry.measurable
  have hg3 : Measurable g3 :=
    Measurable.of_eval fun u ↦ (measurable_of_countable (fun x : Bool → Bool ↦ x true && x false)
      ).comp (measurable_pi_apply u)
  have hcomp : (fun (ω : EvenLatticeSite × Bool → Bool) (u : ℕ × ℕ) ↦
      ω (quadToEvenSite u, true) && ω (quadToEvenSite u, false)) = g3 ∘ eCurry ∘ g1 := rfl
  rw [hcomp, ← Measure.map_map hg3 (hg2.comp hg1), ← Measure.map_map hg2 hg1]
  have hmap1 : (bernoulliHomMeasure (EvenLatticeSite × Bool) p).map g1 =
      Measure.infinitePi (fun _ : (q : ℕ × ℕ) × Bool ↦ bernoulliMeasure true false p) := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj hfInj
  have hmap2 : (Measure.infinitePi
      (fun _ : (q : ℕ × ℕ) × Bool ↦ bernoulliMeasure true false p)).map eCurry =
      Measure.infinitePi (fun _ : ℕ × ℕ ↦
        Measure.infinitePi (fun _ : Bool ↦ bernoulliMeasure true false p)) :=
    Measure.infinitePi_map_piCurry
      (fun (_ : ℕ × ℕ) (_ : Bool) ↦ bernoulliMeasure true false p)
  rw [hmap1, hmap2,
    Measure.infinitePi_map_pi _ (f := fun _ : ℕ × ℕ ↦ fun x : Bool → Bool ↦ x true && x false)
      (fun _ ↦ measurable_of_countable _),
    orientedQuadMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  have hp_mul : (unitInterval.toNNReal p : ℝ≥0∞) * (unitInterval.toNNReal p : ℝ≥0∞) =
      (unitInterval.toNNReal pSq : ℝ≥0∞) := by
    simp [ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, ← ENNReal.ofReal_mul p.property.1,
        pSq, sq]
  have htrue_mass : (bernoulliHomMeasure Bool p).map
      (fun x : Bool → Bool ↦ x true && x false) {true} = (unitInterval.toNNReal pSq : ℝ≥0∞) := by
    have hset : (fun x : Bool → Bool ↦ x true && x false) ⁻¹' ({true} : Set Bool) =
        {fun _ ↦ true} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Bool.forall_bool]
      cases x true <;> cases x false <;> simp
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton true), hset,
      bernoulliHomMeasure_def, bernoulliProdMeasure_singleton, Fintype.prod_bool]
    simpa using hp_mul
  have hpair : (bernoulliHomMeasure Bool p).map (fun x : Bool → Bool ↦ x true && x false) =
      bernoulliMeasure true false pSq := by
    refine eq_bernoulliMeasure (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
      (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
    · have hsub : (Set.univ : Set (Bool → Bool)) ⊆
          (fun x : Bool → Bool ↦ x true && x false) ⁻¹' s := fun x _ ↦ by
        change (x true && x false) ∈ s
        cases x true && x false <;> assumption
      rw [Measure.map_apply (measurable_of_countable _) hs, Set.eq_univ_of_univ_subset hsub,
        measure_univ]
    · have hs_eq : s = {true} := by ext b; cases b <;> simp [ht, hf]
      rw [hs_eq, htrue_mass]
    · have hcompl : sᶜ = {true} := by ext b; cases b <;> simp [ht, hf]
      have hprob : IsProbabilityMeasure
          ((bernoulliHomMeasure Bool p).map (fun x : Bool → Bool ↦ x true && x false)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
          inferInstance
      rw [← compl_compl s, prob_compl_eq_one_sub hs.compl, hcompl, htrue_mass]
      simp [ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
        ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 pSq.property.1]
    · have hempty : s = ∅ := by ext b; cases b <;> simp [ht, hf]
      simp [hempty]
  congr 1; funext _; exact hpair

private lemma hasInfiniteOrientedBondRay_of_bothBonds_infEvent {ω : EvenLatticeSite × Bool → Bool}
    (hinf : (fun u : ℕ × ℕ ↦ ω (quadToEvenSite u, true) && ω (quadToEvenSite u, false)) ∈
      orientedInfEvent) :
    HasInfiniteOrientedBondRay ω originEvenSite := by
  classical
  let ω' : ℕ × ℕ → Bool := fun u ↦ ω (quadToEvenSite u, true) && ω (quadToEvenSite u, false)
  let R : ℕ × ℕ → Prop := fun u ↦ {v : ℕ × ℕ | HasOpenOrientedPath ω' u v}.Infinite
  have h0 : R (0, 0) := hinf
  have hstep : ∀ u : ℕ × ℕ, R u →
      ω' u = true ∧ (R (u.1 + 1, u.2) ∨ R (u.1, u.2 + 1)) := by
    intro u hu
    obtain ⟨v₀, hv₀⟩ := hu.nonempty
    refine ⟨hv₀.start_true, ?_⟩
    have hsub : {v : ℕ × ℕ | HasOpenOrientedPath ω' u v} ⊆
        {u} ∪ ({v | HasOpenOrientedPath ω' (u.1 + 1, u.2) v} ∪
          {v | HasOpenOrientedPath ω' (u.1, u.2 + 1) v}) := by
      intro v hv; cases hv with
      | refl _ => exact .inl rfl
      | step _ hs hr => rcases hs with rfl | rfl; exacts [.inr (.inl hr), .inr (.inr hr)]
    by_contra hnot; rw [not_or] at hnot
    exact hu (((Set.finite_singleton u).union
      ((Set.not_infinite.mp hnot.1).union (Set.not_infinite.mp hnot.2))).subset hsub)
  let nextU : {u : ℕ × ℕ // R u} → {u : ℕ × ℕ // R u} × Bool := fun ⟨u, hu⟩ ↦
    if h1 : R (u.1 + 1, u.2) then (⟨(u.1 + 1, u.2), h1⟩, true)
    else (⟨(u.1, u.2 + 1), (hstep u hu).2.resolve_left h1⟩, false)
  let seq : ℕ → {u : ℕ × ℕ // R u} := fun n ↦ (fun s ↦ (nextU s).1)^[n] ⟨(0, 0), h0⟩
  refine ⟨fun n ↦ quadToEvenSite (seq n).val, quadToEvenSite_zero, fun n ↦ ?_⟩
  have hopen : ω' (seq n).val = true := (hstep (seq n).val (seq n).property).1
  have hboth := Bool.and_eq_true_iff.mp hopen
  refine ⟨(nextU (seq n)).2, ?_, by cases (nextU (seq n)).2; exacts [hboth.2, hboth.1]⟩
  have hiter : seq (n + 1) = (nextU (seq n)).1 := Function.iterate_succ_apply' _ n _
  change quadToEvenSite (seq (n + 1)).val =
      stepTarget (quadToEvenSite (seq n).val) (nextU (seq n)).2
  rw [hiter]
  generalize seq n = sn
  rcases sn with ⟨⟨a, b⟩, hab⟩
  dsimp [nextU]
  split_ifs
  · ext <;> dsimp <;> omega
  · ext <;> dsimp <;> omega

/-- **Base case 1 (sharp form)**: in the zero-defect environment $\zeta \equiv 0$, whenever
$p^2 > \widetilde{p}_c^{\mathrm{site}}$, the quenched oriented bond survival probability from
`originEvenSite` is strictly positive. -/
theorem quenchedDefectBondMeasure_zero_pos_of_sq_gt_crit {p : unitInterval}
    (hp : orientedSiteCritProb < (p : ℝ) ^ 2) :
    0 < (quenchedDefectBondMeasure p (fun _ ↦ 0)).real
      {ω | HasInfiniteOrientedBondRay ω originEvenSite} := by
  let pSq : unitInterval := ⟨(p : ℝ) ^ 2, sq_nonneg (p : ℝ), pow_le_one₀ p.property.1 p.property.2⟩
  have hpSq_pos : 0 < (pSq : ℝ) := lt_of_le_of_lt
    (le_trans (by norm_num) half_le_orientedSiteCritProb) hp
  have htheta_pos : 0 < orientedTheta pSq := by
    rw [orientedTheta_eq_mul_orientedSiteHomTheta]
    exact mul_pos hpSq_pos (orientedSiteHomTheta_pos_of_gt hp)
  let Ψ : (EvenLatticeSite × Bool → Bool) → (ℕ × ℕ → Bool) :=
    fun ω u ↦ ω (quadToEvenSite u, true) && ω (quadToEvenSite u, false)
  have hΨ : Measurable Ψ :=
    Measurable.of_eval fun u ↦ by
      change Measurable ((fun q : Bool × Bool ↦ q.1 && q.2) ∘
        fun ω : EvenLatticeSite × Bool → Bool ↦
          (ω (quadToEvenSite u, true), ω (quadToEvenSite u, false)))
      exact (measurable_of_countable _).comp
        ((measurable_pi_apply (quadToEvenSite u, true)).prodMk
          (measurable_pi_apply (quadToEvenSite u, false)))
  have hpull : orientedTheta pSq =
      (bernoulliHomMeasure (EvenLatticeSite × Bool) p).real (Ψ ⁻¹' orientedInfEvent) := by
    rw [orientedTheta_def, ← map_bothBonds_bernoulliHomMeasure p,
      map_measureReal_apply hΨ measurableSet_orientedInfEvent]
  rw [quenchedDefectBondMeasure_zero_defect]
  exact lt_of_lt_of_le (hpull ▸ htheta_pos)
    (measureReal_mono (fun _ h ↦ hasInfiniteOrientedBondRay_of_bothBonds_infEvent h)
      (measure_ne_top _ _))

/-- **Base case 1 (explicit rational threshold)**: for $\zeta \equiv 0$ and any $p \in [0, 1]$ with
$2047 / 2048 \le p$, the oriented bond survival probability from `originEvenSite` is strictly
positive. -/
theorem quenchedDefectBondMeasure_zero_pos_of_le {p : unitInterval}
    (hp : (2047 : ℝ) / 2048 ≤ (p : ℝ)) :
    0 < (quenchedDefectBondMeasure p (fun _ ↦ 0)).real
      {ω | HasInfiniteOrientedBondRay ω originEvenSite} := by
  refine quenchedDefectBondMeasure_zero_pos_of_sq_gt_crit ?_
  have hcrit := orientedSiteCritProb_le
  nlinarith

/-- **Sharpness counterexample 1** (refuting omission of large-$p$ in geometric-defect oriented bond
percolation): for any $p \in [0, 1 / 2)$ and *every* defect environment $\zeta : \mathbb{N} \to
\mathbb{N}$, the quenched probability of an infinite oriented bond ray from `originEvenSite` is
$0$. -/
theorem quenchedDefectBondMeasure_real_ray_eq_zero_of_lt_half {p : unitInterval}
    (hp : (p : ℝ) < 1 / 2) (ζ : ℕ → ℕ) :
    (quenchedDefectBondMeasure p ζ).real {ω | HasInfiniteOrientedBondRay ω originEvenSite} = 0 := by
  have hdom : (fun e : EvenLatticeSite × Bool ↦
      (⟨(p : ℝ) ^ (1 +
          ζ e.1.val.2), pow_nonneg p.property.1 _, pow_le_one₀ p.property.1 p.property.2⟩ :
              unitInterval)) ≤
      fun _ ↦ p := fun e ↦
    Subtype.mk_le_mk.mpr ((pow_le_pow_of_le_one p.property.1 p.property.2 (by omega : 1 ≤
        1 + ζ e.1.val.2)).trans_eq
      (pow_one _))
  have hmono : (quenchedDefectBondMeasure p ζ).real
      {ω | HasInfiniteOrientedBondRay ω originEvenSite} ≤
      (bernoulliHomMeasure (EvenLatticeSite × Bool) p).real
        {ω | HasInfiniteOrientedBondRay ω originEvenSite} := by
    rw [quenchedDefectBondMeasure_def, bernoulliHomMeasure_def]
    exact bernoulliProdMeasure_real_mono_of_isUpperSet hdom
      (isUpperSet_hasInfiniteOrientedBondRay originEvenSite)
      (measurableSet_hasInfiniteOrientedBondRay originEvenSite)
  have hbound_n : ∀ n : ℕ,
      (bernoulliHomMeasure (EvenLatticeSite × Bool) p).real
        {ω | HasInfiniteOrientedBondRay ω originEvenSite} ≤ (2 * (p : ℝ)) ^ n := by
    intro n
    have hsub : {ω | HasInfiniteOrientedBondRay ω originEvenSite} ⊆
        ⋃ w ∈ (Finset.univ : Finset (Fin n → Bool)),
          {ω | ∀ e ∈ bondWordEdges originEvenSite (List.ofFn w), ω e = true} := by
      rw [hasInfiniteOrientedBondRay_eq_iInter]
      refine (Set.iInter_subset _ n).trans fun ω hω ↦ ?_
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hω
      exact Set.mem_biUnion (Finset.mem_univ w) hw
    calc
      (bernoulliHomMeasure (EvenLatticeSite × Bool) p).real
          {ω | HasInfiniteOrientedBondRay ω originEvenSite}
        ≤ ∑ w ∈ (Finset.univ : Finset (Fin n → Bool)),
            (bernoulliHomMeasure (EvenLatticeSite × Bool) p).real
              {ω | ∀ e ∈ bondWordEdges originEvenSite (List.ofFn w), ω e = true} :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ = (2 : ℝ) ^ n * (p : ℝ) ^ n := by
          simp_rw [bernoulliHomMeasure_real_forall_true, card_bondWordEdges]
          simp
      _ = (2 * (p : ℝ)) ^ n := (mul_pow 2 (p : ℝ) n).symm
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [p.property.1])
    (by linarith : 2 * (p : ℝ) < 1)
  have hzero : (bernoulliHomMeasure (EvenLatticeSite × Bool) p).real
      {ω | HasInfiniteOrientedBondRay ω originEvenSite} ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound_n)
  exact le_antisymm (hmono.trans hzero) measureReal_nonneg

/-- **Base case 2**: at $p = 1$, every axis-aligned `parallelogramBox z (a, 0) (0, c)` with
$z_2 \ge 0$, horizontal width $a \ge 2$, and integer height $c \ge 1$ is crossed vertically with
probability $1$. -/
theorem bernoulliHomMeasure_one_vertCrossEvent_parallelogramBox_eq_one {z : ℝ × ℝ} (hz : 0 ≤ z.2)
    {a : ℝ} (ha : 2 ≤ a) {c : ℕ} (hc : 1 ≤ c) :
    (bernoulliHomMeasure EvenLatticeSite 1).real
      (vertCrossEvent (parallelogramBox z (a, 0) (0, (c : ℝ)))) = 1 := by
  let R := parallelogramBox z (a, 0) (0, (c : ℝ))
  let m : ℤ := ⌈z.1⌉
  let siteAt : ℕ → EvenLatticeSite := fun h ↦
    ⟨(if Even (m + (h : ℤ)) then m else m + 1, h), by
      split_ifs with hm
      · exact hm
      · rw [Int.not_even_iff_odd] at hm; obtain ⟨k, hk⟩ := hm; exact ⟨k + 1, by omega⟩⟩
  have hmemR : ∀ h : ℕ, ⌈z.2⌉₊ ≤ h → h ≤ ⌈z.2⌉₊ + c - 1 → siteAt h ∈ R := by
    intro h hlo hhi
    obtain ⟨t, ht, hth⟩ := (exists_mem_Ico_natCast_eq_iff hz hc h).mpr ⟨hlo, hhi⟩
    have hm_ge : z.1 ≤ (m : ℝ) := Int.le_ceil z.1
    have hm_lt : (m : ℝ) < z.1 + 1 := Int.ceil_lt_add_one z.1
    have hx_ge : z.1 ≤ ((siteAt h).val.1 : ℝ) := by
      dsimp [siteAt]; split_ifs <;> push_cast <;> linarith
    have hx_lt : ((siteAt h).val.1 : ℝ) < z.1 + a := by
      dsimp [siteAt]; split_ifs <;> push_cast <;> linarith
    have ha_pos : 0 < a := by linarith
    refine ⟨(((siteAt h).val.1 : ℝ) - z.1) / a, ⟨div_nonneg (by linarith) ha_pos.le,
      (div_lt_one ha_pos).mpr (by linarith)⟩, t, ht, ?_, hth⟩
    field_simp [ha_pos.ne']; ring
  have hstep_site : ∀ h : ℕ, EvenOrientedStep (siteAt h) (siteAt (h + 1)) := by
    intro h
    refine ⟨rfl, ?_⟩
    change (if Even (m + ((h + 1 : ℕ) : ℤ)) then m else m + 1) =
        (if Even (m + (h : ℤ)) then m else m + 1) + 1 ∨
      (if Even (m + ((h + 1 : ℕ) : ℤ)) then m else m + 1) =
        (if Even (m + (h : ℤ)) then m else m + 1) - 1
    by_cases hm : Even (m + (h : ℤ))
    · have hnot : ¬ Even (m + ((h + 1 : ℕ) : ℤ)) := by
        rw [Int.not_even_iff_odd]; obtain ⟨k, hk⟩ := hm; exact ⟨k, by push_cast; omega⟩
      simp only [hm, hnot, ↓reduceIte]; exact .inl trivial
    · have hev : Even (m + ((h + 1 : ℕ) : ℤ)) := by
        rw [Int.not_even_iff_odd] at hm; obtain ⟨k, hk⟩ := hm; exact ⟨k + 1, by push_cast; omega⟩
      simp only [hm, hev, ↓reduceIte]; exact .inr (by omega)
  have hpath : ∀ k : ℕ, k ≤ c - 1 →
      HasOrientedSitePathIn (fun _ ↦ true) R (siteAt ⌈z.2⌉₊) (siteAt (⌈z.2⌉₊ + k)) := by
    intro k; induction k with
    | zero => intro _; simpa using HasOrientedSitePathIn.refl (hmemR ⌈z.2⌉₊ le_rfl (by omega))
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : HasOrientedSitePathIn (fun _ ↦ true) R
          (siteAt (⌈z.2⌉₊ + k)) (siteAt (⌈z.2⌉₊ + k + 1)) :=
        .step (hmemR _ (by omega) (by omega)) (hstep_site (⌈z.2⌉₊ + k)) rfl
          (.refl (hmemR _ (by omega) (by omega)))
      simpa [Nat.add_assoc] using h1.trans h2
  have hall_cross : (fun _ : EvenLatticeSite ↦ true) ∈ vertCrossEvent R := by
    refine ⟨siteAt ⌈z.2⌉₊, ⟨hmemR ⌈z.2⌉₊ le_rfl (by omega), fun w' hw' ↦
      (snd_mem_Icc_of_mem_parallelogramBox_int_height hz hc hw').1⟩,
      siteAt (⌈z.2⌉₊ + c - 1), ⟨hmemR _ (by omega) (by omega), fun w' hw' ↦
        (snd_mem_Icc_of_mem_parallelogramBox_int_height hz hc hw').2⟩, ?_⟩
    have hp := hpath (c - 1) le_rfl
    rwa [show ⌈z.2⌉₊ + (c - 1) = ⌈z.2⌉₊ + c - 1 by omega] at hp
  rw [bernoulliHomMeasure_one, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_vertCrossEvent_parallelogramBox _ _ _)]
  simp [R, hall_cross]

private def siteWordVerts : EvenLatticeSite → List Bool → Finset EvenLatticeSite
  | _, [] => ∅
  | z, d :: ds => insert (stepTarget z d) (siteWordVerts (stepTarget z d) ds)

private lemma snd_gt_of_mem_siteWordVerts :
    ∀ (ds : List Bool) (z u : EvenLatticeSite), u ∈ siteWordVerts z ds → z.val.2 < u.val.2
  | [], _, _, hu => by simp [siteWordVerts] at hu
  | d :: ds, z, u, hu => by
    rcases Finset.mem_insert.mp hu with rfl | hrest
    · simp
    · have hrec := snd_gt_of_mem_siteWordVerts ds (stepTarget z d) u hrest
      rw [stepTarget_snd] at hrec; omega

private lemma card_siteWordVerts :
    ∀ (ds : List Bool) (z : EvenLatticeSite), (siteWordVerts z ds).card = ds.length
  | [], _ => rfl
  | d :: ds, z => by
    rw [siteWordVerts, Finset.card_insert_of_notMem fun hmem ↦ ?_, card_siteWordVerts ds]
    · rfl
    · exact (snd_gt_of_mem_siteWordVerts ds (stepTarget z d) (stepTarget z d) hmem).ne rfl

private lemma exists_list_of_hasOrientedSitePath {η : EvenLatticeSite → Bool}
    {a c : EvenLatticeSite} (h : HasOrientedSitePath η a c) :
    ∃ ds : List Bool, ds.length = c.val.2 - a.val.2 ∧ ∀ u ∈ siteWordVerts a ds, η u = true := by
  induction h with
  | refl _ => exact ⟨[], by simp, by simp [siteWordVerts]⟩
  | step hs hu hr ih =>
    obtain ⟨d, rfl⟩ := evenOrientedStep_iff_exists_stepTarget.mp hs
    obtain ⟨ds, hlen, hds⟩ := ih
    have hle := hr.snd_le
    refine ⟨d :: ds, by rw [List.length_cons, hlen]; rw [stepTarget_snd] at hle ⊢; omega, ?_⟩
    intro u hu_mem
    exact (Finset.mem_insert.mp hu_mem).elim (· ▸ hu) (hds u)

/-- **Sharpness counterexample 2** (refuting omission of criticality
$p = \widetilde{p}_c^{\mathrm{site}}$ in box-crossing lower bounds): for every subcritical
$p \in [0, 1 / 2)$, the vertical crossing probability of the $n \times 3n$ box
`parallelogramBox (0, 0) (n, 0) (0, 3 * n)` converges to $0$ as $n \to \infty$. -/
theorem tendsto_bernoulliHomMeasure_vertCrossEvent_zero_of_lt_half {p : unitInterval}
    (hp : (p : ℝ) < 1 / 2) :
    Tendsto (fun n : ℕ ↦
      (bernoulliHomMeasure EvenLatticeSite p).real
        (vertCrossEvent (parallelogramBox (0, 0) ((n : ℝ), 0) (0, 3 * (n : ℝ)))))
      atTop (𝓝 0) := by
  let r : ℝ := 2 * (p : ℝ)
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [p.property.1]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have htend_dom : Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n) atTop (𝓝 0) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.tendsto_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_dom
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  let R := parallelogramBox (0, 0) ((n : ℝ), 0) (0, ((3 * n : ℕ) : ℝ))
  have hR_eq : parallelogramBox (0, 0) ((n : ℝ), 0) (0, 3 * (n : ℝ)) = R := by simp [R]
  rw [hR_eq]
  have h0_mem : originEvenSite ∈ R :=
    ⟨0, ⟨le_rfl, zero_lt_one⟩, 0, ⟨le_rfl, zero_lt_one⟩, by simp, by simp⟩
  have htop_ex : ∃ w ∈ R, w.val.2 = 3 * n - 1 := by
    have himg := image_snd_parallelogramBox_int_height (z := (0, 0)) le_rfl (b := 0)
      (a := (n : ℝ)) (by exact_mod_cast hn) (c := 3 * n) (by omega)
    have hmem : 3 * n - 1 ∈ {h : ℕ | ⌈(0 : ℝ)⌉₊ ≤ h ∧ h ≤ ⌈(0 : ℝ)⌉₊ + 3 * n - 1} := by simp
    rw [← himg] at hmem; exact hmem
  have hR_fin : R.Finite := finite_parallelogramBox _ _ _
  let B₀ : Finset EvenLatticeSite := hR_fin.toFinset.filter fun a ↦ a.val.2 = 0
  have hcard_B₀ : B₀.card ≤ n := by
    have hmaps : Set.MapsTo (fun a : EvenLatticeSite ↦ a.val.1)
        (B₀ : Set EvenLatticeSite) (Finset.Ico (0 : ℤ) (n : ℤ) : Set ℤ) := by
      intro a ha
      obtain ⟨haR_mem, _⟩ := Finset.mem_filter.mp ha
      obtain ⟨s, ⟨hs0, hs1⟩, _, _, ha1, _⟩ := hR_fin.mem_toFinset.mp haR_mem
      dsimp at ha1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have ha1_lo : ((0 : ℤ) : ℝ) ≤ (a.val.1 : ℝ) := by rw [ha1, Int.cast_zero]; nlinarith
      have ha1_hi : (a.val.1 : ℝ) < ((n : ℤ) : ℝ) := by rw [ha1, Int.cast_natCast]; nlinarith
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Int.cast_le.mp ha1_lo, Int.cast_lt.mp ha1_hi⟩)
    have hinj : Set.InjOn (fun a : EvenLatticeSite ↦ a.val.1) (B₀ : Set EvenLatticeSite) :=
      fun a₁ ha₁ a₂ ha₂ heq ↦ EvenLatticeSite.ext heq
        ((Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm)
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (by simp)
  let L : ℕ := 3 * n - 1
  have hsub : vertCrossEvent R ⊆
      ⋃ a ∈ B₀, ⋃ w ∈ (Finset.univ : Finset (Fin L → Bool)),
        {η | ∀ u ∈ siteWordVerts a (List.ofFn w), η u = true} := by
    intro η ⟨a, ha_bot, c, hc_top, hp⟩
    have ha0 : a.val.2 = 0 := Nat.eq_zero_of_le_zero (ha_bot.2 originEvenSite h0_mem)
    obtain ⟨w_top, hw_topR, hw_top2⟩ := htop_ex
    have hc_hi : c.val.2 ≤ L := by
      have := (snd_mem_Icc_of_mem_parallelogramBox_int_height (z := (0, 0)) le_rfl
        (c := 3 * n) (by omega) hc_top.1).2
      simpa [L] using this
    have hc_lo : L ≤ c.val.2 := by have := hc_top.2 w_top hw_topR; dsimp [L]; omega
    have hcL : c.val.2 = L := le_antisymm hc_hi hc_lo
    have haB₀ : a ∈ B₀ := Finset.mem_filter.mpr ⟨hR_fin.mem_toFinset.mpr ha_bot.1, ha0⟩
    obtain ⟨ds, hlen, hds⟩ := exists_list_of_hasOrientedSitePath hp.toHasOrientedSitePath
    have hdsL : ds.length = L := by omega
    let w : Fin L → Bool := fun i ↦ ds[i.val]'(by omega)
    have hofFn : List.ofFn w = ds := List.ext_getElem (by simp [hdsL]) fun i _ _ ↦ by simp [w]
    exact Set.mem_biUnion haB₀ (Set.mem_biUnion (Finset.mem_univ w) (by rwa [hofFn]))
  calc
    (bernoulliHomMeasure EvenLatticeSite p).real (vertCrossEvent R)
      ≤ ∑ a ∈ B₀, (bernoulliHomMeasure EvenLatticeSite p).real
          (⋃ w ∈ (Finset.univ : Finset (Fin L → Bool)),
            {η | ∀ u ∈ siteWordVerts a (List.ofFn w), η u = true}) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _a ∈ B₀, ∑ w ∈ (Finset.univ : Finset (Fin L → Bool)),
          (bernoulliHomMeasure EvenLatticeSite p).real
            {η | ∀ u ∈ siteWordVerts _a (List.ofFn w), η u = true} :=
        Finset.sum_le_sum fun a _ ↦ measureReal_biUnion_finset_le _ _
    _ = (B₀.card : ℝ) * ((2 : ℝ) ^ L * (p : ℝ) ^ L) := by
        simp_rw [bernoulliHomMeasure_real_forall_true, card_siteWordVerts]
        simp
    _ = (B₀.card : ℝ) * r ^ L := by rw [← mul_pow]
    _ ≤ (n : ℝ) * r ^ L :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_B₀) (pow_nonneg hr0 L)
    _ ≤ (n : ℝ) * r ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le (by dsimp [L]; omega))
          (Nat.cast_nonneg n)

end BaseCasesAndSharpness

end ProbabilityTheory
