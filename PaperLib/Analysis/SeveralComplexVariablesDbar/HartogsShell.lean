module

public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicConvexity.Basic
public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicConvexity.CartanThullen
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import PaperLib.Analysis.SeveralComplexVariablesDbar.BargmannExtension

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The Hartogs Spherical Shell and Non-Exactness of the Bochner--Martinelli `(0, 1)`-Form

The Hartogs spherical shell
`Complex.hartogsShell r R = {z : Fin 2 → ℂ | r ^ 2 < ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 < R ^ 2}` (`0 < r < R`)
provides the canonical sharpness counterexample to pseudoconvexity hypotheses in several complex
variables and Hörmander's weighted `L²` `∂̄`-theory: every holomorphic function extends uniquely
across the inner ball, no continuous plurisubharmonic function has compact sublevels, the shell is
not holomorphically convex, and the smooth `∂̄`-closed Bochner--Martinelli `(0, 1)`-form lies in
every Bargmann--Fock weighted `L²` space yet admits neither a `C¹` nor a weighted-`L²`
distributional `∂̄`-primitive.

## Main declarations

* `Complex.hartogsShell`, `Complex.hartogsShell_def`, `Complex.mem_hartogsShell_iff`,
  `Complex.isOpen_hartogsShell`, `Complex.isBounded_hartogsShell`,
  `Complex.hartogsShell_nonempty`, `Complex.hartogsShell_eq_image_ball_sdiff_closedBall`,
  `Complex.isConnected_hartogsShell`.
* `Complex.existsUnique_differentiableOn_ball_of_hartogsShell`,
  `Complex.not_forall_isCompact_sublevel_of_isPlurisubharmonicOn_hartogsShell`,
  `Complex.not_isHolomorphicallyConvex_hartogsShell`.
* `Complex.bochnerMartinelliForm`, `Complex.bochnerMartinelliForm_def`,
  `Complex.bochnerMartinelliForm_zero`, `Complex.bochnerMartinelliForm_one`,
  `Complex.contDiffOn_bochnerMartinelliForm`, `Complex.isDelBarClosedOn_bochnerMartinelliForm`,
  `Complex.isWeakDelBarClosedOn_bochnerMartinelliForm`,
  `Complex.integrableOn_bochnerMartinelliForm_bargmannFock`,
  `Complex.not_exists_contDiffOn_conjWirtingerDeriv_eq_bochnerMartinelliForm`,
  `Complex.not_exists_l2_hasWeakDelBarOn_bochnerMartinelliForm`.
-/

@[expose] public section

open Bornology ComplexConjugate Filter Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Complex

open PaperLib.Analysis.SeveralComplexVariablesDbar

/-! ### The Hartogs Spherical Shell in `Fin 2 → ℂ` -/

section HartogsShell

/-- The **Hartogs spherical shell** of inner radius `r` and outer radius `R` in `Fin 2 → ℂ`:
the open Euclidean annulus `{z : Fin 2 → ℂ | r ^ 2 < ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 < R ^ 2}`. -/
def hartogsShell (r R : ℝ) : Set (Fin 2 → ℂ) :=
  {z | r ^ 2 < ∑ j : Fin 2, ‖z j‖ ^ 2 ∧ ∑ j : Fin 2, ‖z j‖ ^ 2 < R ^ 2}

/-- Explicit defining formula for `Complex.hartogsShell`. -/
theorem hartogsShell_def (r R : ℝ) :
    hartogsShell r R = {z | r ^ 2 < ∑ j : Fin 2, ‖z j‖ ^ 2 ∧ ∑ j : Fin 2, ‖z j‖ ^ 2 < R ^ 2} :=
  rfl

/-- Membership characterization for `Complex.hartogsShell`. -/
@[simp, grind =]
theorem mem_hartogsShell_iff {r R : ℝ} {z : Fin 2 → ℂ} :
    z ∈ hartogsShell r R ↔ r ^ 2 < ∑ j : Fin 2, ‖z j‖ ^ 2 ∧ ∑ j : Fin 2, ‖z j‖ ^ 2 < R ^ 2 :=
  Iff.rfl

private lemma continuous_sum_norm_sq :
    Continuous fun z : Fin 2 → ℂ ↦ ∑ j : Fin 2, ‖z j‖ ^ 2 := by fun_prop

private lemma sum_norm_sq_cons (a b : ℂ) :
    ∑ j : Fin 2, ‖(![a, b] : Fin 2 → ℂ) j‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp [Fin.sum_univ_two]

private lemma isBounded_of_sum_norm_sq_le {s : Set (Fin 2 → ℂ)} {R : ℝ}
    (hs : ∀ z ∈ s, ∑ j : Fin 2, ‖z j‖ ^ 2 ≤ R ^ 2) : Bornology.IsBounded s := by
  refine (isBounded_closedBall (x := (0 : Fin 2 → ℂ)) (r := |R|)).subset fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg R)]
  intro j
  have hle : ‖z j‖ ^ 2 ≤ ∑ k : Fin 2, ‖z k‖ ^ 2 :=
    single_le_sum (f := fun k : Fin 2 ↦ ‖z k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ j)
  have hsq : ‖z j‖ ^ 2 ≤ |R| ^ 2 := by simpa only [sq_abs] using hle.trans (hs z hz)
  nlinarith [norm_nonneg (z j), abs_nonneg R]

private lemma mem_euc_image_iff {s : Set (EuclideanSpace ℂ (Fin 2))} {z : Fin 2 → ℂ} :
    z ∈ (EuclideanSpace.equiv (Fin 2) ℂ) '' s ↔ (EuclideanSpace.equiv (Fin 2) ℂ).symm z ∈ s :=
  ⟨fun ⟨_, hx, hxz⟩ ↦ by simpa [← hxz] using hx,
    fun hz ↦ ⟨_, hz, (EuclideanSpace.equiv (Fin 2) ℂ).apply_symm_apply z⟩⟩

private lemma norm_sq_euc_symm (z : Fin 2 → ℂ) :
    ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm z‖ ^ 2 = ∑ j : Fin 2, ‖z j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

/-- The Hartogs spherical shell `Complex.hartogsShell r R` is open in `Fin 2 → ℂ`. -/
theorem isOpen_hartogsShell (r R : ℝ) : IsOpen (hartogsShell r R) :=
  (isOpen_lt continuous_const continuous_sum_norm_sq).inter
    (isOpen_lt continuous_sum_norm_sq continuous_const)

/-- The Hartogs spherical shell `Complex.hartogsShell r R` is bounded in `Fin 2 → ℂ`. -/
theorem isBounded_hartogsShell (r R : ℝ) : Bornology.IsBounded (hartogsShell r R) :=
  isBounded_of_sum_norm_sq_le fun _ hz ↦ hz.2.le

/-- When `0 ≤ r < R`, the Hartogs spherical shell `Complex.hartogsShell r R` is nonempty. -/
theorem hartogsShell_nonempty {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    (hartogsShell r R).Nonempty := by
  refine ⟨![(((r + R) / 2 : ℝ) : ℂ), 0], ?_⟩
  rw [mem_hartogsShell_iff, sum_norm_sq_cons, norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ (r + R) / 2), norm_zero, zero_pow two_ne_zero, add_zero]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Identification of `Complex.hartogsShell r R` (`0 ≤ r`, `0 ≤ R`) with the image of the
Euclidean annulus `Metric.ball 0 R \ Metric.closedBall 0 r` under
`EuclideanSpace.equiv (Fin 2) ℂ`. -/
theorem hartogsShell_eq_image_ball_sdiff_closedBall {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    hartogsShell r R =
      (EuclideanSpace.equiv (Fin 2) ℂ) ''
        (Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) R \ Metric.closedBall 0 r) := by
  ext z
  rw [mem_hartogsShell_iff, mem_euc_image_iff, Set.mem_sdiff, mem_ball_zero_iff,
    mem_closedBall_zero_iff, not_le, ← norm_sq_euc_symm z]
  have hn := norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℂ).symm z)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

private lemma isConnected_norm_mem_euc {I : Set ℝ} (hI : IsConnected I)
    (hI_pos : ∀ t ∈ I, 0 < t) : IsConnected {x : EuclideanSpace ℂ (Fin 2) | ‖x‖ ∈ I} := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℂ (Fin 2)) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
      rw [((EuclideanSpace.equiv (Fin 2) ℂ).toLinearEquiv.restrictScalars ℝ).finrank_eq,
        Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]
    rw [← Module.finrank_eq_rank, hfin]; norm_num
  have heq : {x : EuclideanSpace ℂ (Fin 2) | ‖x‖ ∈ I} =
      (fun p : ℝ × EuclideanSpace ℂ (Fin 2) ↦ p.1 • p.2) ''
        (I ×ˢ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
    ext x; constructor
    · intro hx
      have hnpos : 0 < ‖x‖ := hI_pos ‖x‖ hx
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnpos.ne']
      · dsimp only; rw [smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]
    · rintro ⟨⟨t, u⟩, ⟨htI, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu; change ‖t • u‖ ∈ I
      rwa [norm_smul, Real.norm_of_nonneg (hI_pos t htI).le, hu, mul_one]
  rw [heq]
  exact (hI.prod (isConnected_sphere hrank 0 zero_le_one)).image _
    (continuous_fst.smul continuous_snd).continuousOn

/-- When `0 ≤ r < R`, the Hartogs spherical shell `Complex.hartogsShell r R` is connected. -/
theorem isConnected_hartogsShell {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    IsConnected (hartogsShell r R) := by
  rw [hartogsShell_eq_image_ball_sdiff_closedBall hr (hr.trans hrR.le)]
  have hAnn : Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) R \ Metric.closedBall 0 r =
      {x : EuclideanSpace ℂ (Fin 2) | ‖x‖ ∈ Ioo r R} := by ext x; simp [and_comm]
  rw [hAnn]
  exact (isConnected_norm_mem_euc (isConnected_Ioo hrR) fun _ ht ↦ hr.trans_lt ht.1).image _
    (EuclideanSpace.equiv (Fin 2) ℂ).continuous.continuousOn

end HartogsShell

/-! ### Forced Analytic Continuation and Non-Pseudoconvexity of the Hartogs Shell -/

section ForcedExtensionAndConvexity

private lemma eucBall_eq_image {s : ℝ} (hs : 0 ≤ s) :
    {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 < s ^ 2} =
      (EuclideanSpace.equiv (Fin 2) ℂ) '' Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) s := by
  ext z; rw [mem_ofPred_eq, mem_euc_image_iff, mem_ball_zero_iff, ← norm_sq_euc_symm z]
  have hn := norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℂ).symm z)
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma eucSphere_eq_image {s : ℝ} (hs : 0 ≤ s) :
    {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 = s ^ 2} =
      (EuclideanSpace.equiv (Fin 2) ℂ) '' sphere (0 : EuclideanSpace ℂ (Fin 2)) s := by
  ext z; rw [mem_ofPred_eq, mem_euc_image_iff, mem_sphere_zero_iff_norm, ← norm_sq_euc_symm z]
  have hn := norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℂ).symm z)
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma isOpen_eucBall (s : ℝ) :
    IsOpen {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 < s ^ 2} :=
  isOpen_lt continuous_sum_norm_sq continuous_const

private lemma closure_eucBall {s : ℝ} (hs : 0 < s) :
    closure {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 < s ^ 2} =
      (EuclideanSpace.equiv (Fin 2) ℂ) '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) s := by
  let e := (EuclideanSpace.equiv (Fin 2) ℂ).toHomeomorph
  rw [eucBall_eq_image hs.le]
  change closure (e '' Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) s) = e '' Metric.closedBall 0 s
  rw [← e.image_closure, closure_ball (0 : EuclideanSpace ℂ (Fin 2)) hs.ne']

private lemma isConnected_compl_closure_eucBall {s : ℝ} (hs : 0 < s) :
    IsConnected (closure {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 < s ^ 2})ᶜ := by
  let e := (EuclideanSpace.equiv (Fin 2) ℂ).toHomeomorph
  rw [closure_eucBall hs]
  change IsConnected (e '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) s)ᶜ
  rw [← e.image_compl, show (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) s)ᶜ =
    {x : EuclideanSpace ℂ (Fin 2) | ‖x‖ ∈ Ioi s} by ext x; simp]
  exact (isConnected_norm_mem_euc isConnected_Ioi fun _ ht ↦ hs.trans ht).image _
    e.continuous.continuousOn

private lemma frontier_eucBall {s : ℝ} (hs : 0 < s) :
    frontier {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 < s ^ 2} =
      {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 = s ^ 2} := by
  rw [frontier, (isOpen_eucBall s).interior_eq, closure_eucBall hs, eucBall_eq_image hs.le,
    ← Set.image_sdiff (EuclideanSpace.equiv (Fin 2) ℂ).injective, closedBall_sdiff_ball,
    ← eucSphere_eq_image hs.le]

private lemma interior_closure_eucBall_subset {s : ℝ} (hs : 0 < s) :
    interior (closure {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 < s ^ 2}) ⊆
      {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 < s ^ 2} := by
  let e := (EuclideanSpace.equiv (Fin 2) ℂ).toHomeomorph
  rw [closure_eucBall hs, eucBall_eq_image hs.le]
  change interior (e '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) s) ⊆ e '' Metric.ball 0 s
  rw [← e.image_interior, interior_closedBall (0 : EuclideanSpace ℂ (Fin 2)) hs.ne']

/-- **Forced holomorphic continuation across the Hartogs spherical shell (`0 < r < R`)**:
every function complex differentiable on `Complex.hartogsShell r R` extends uniquely to a
function complex differentiable on the full Euclidean open ball
`{z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 < R ^ 2}`. -/
theorem existsUnique_differentiableOn_ball_of_hartogsShell {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {f : (Fin 2 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (hartogsShell r R)) :
    ∃ F : (Fin 2 → ℂ) → ℂ,
      DifferentiableOn ℂ F {z | ∑ j : Fin 2, ‖z j‖ ^ 2 < R ^ 2} ∧
        EqOn F f (hartogsShell r R) ∧
        ∀ G : (Fin 2 → ℂ) → ℂ,
          DifferentiableOn ℂ G {z | ∑ j : Fin 2, ‖z j‖ ^ 2 < R ^ 2} →
          EqOn G f (hartogsShell r R) →
          EqOn G F {z | ∑ j : Fin 2, ‖z j‖ ^ 2 < R ^ 2} := by
  let ρ : ℝ := (r + R) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hρ : 0 < ρ := hr.trans hrρ
  have hR : 0 < R := hr.trans hrR
  set Ω₀ : Set (Fin 2 → ℂ) := {z | ∑ j : Fin 2, ‖z j‖ ^ 2 < ρ ^ 2}
  set B : Set (Fin 2 → ℂ) := {z | ∑ j : Fin 2, ‖z j‖ ^ 2 < R ^ 2}
  have hΩ₀_bdd : Bornology.IsBounded Ω₀ := isBounded_of_sum_norm_sq_le fun _ hz ↦ le_of_lt hz
  have hfr_sub : frontier Ω₀ ⊆ hartogsShell r R := fun z hz ↦ by
    rw [frontier_eucBall hρ] at hz
    have hz' : ∑ j : Fin 2, ‖z j‖ ^ 2 = ρ ^ 2 := hz
    rw [mem_hartogsShell_iff, hz']; exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨W, hWU, hWo, hfrW, F_ext, hFd, hFW⟩ := hartogs_bochner_extension (by simp)
    (isOpen_eucBall ρ) hΩ₀_bdd (isConnected_compl_closure_eucBall hρ)
    (frontier_subset_closure_compl_closure_of_interior_closure_subset
      (interior_closure_eucBall_subset hρ))
    (isOpen_hartogsShell r R) hfr_sub hf
  have hInter_eq : Ω₀ ∩ hartogsShell r R = hartogsShell r ρ := by
    ext z; simp only [mem_inter_iff, Ω₀, mem_ofPred_eq, mem_hartogsShell_iff]
    exact ⟨fun ⟨hzρ, hzr, _⟩ ↦ ⟨hzr, hzρ⟩, fun ⟨hzr, hzρ⟩ ↦ ⟨hzρ, hzr, hzρ.trans (by nlinarith)⟩⟩
  have hEq_inter : EqOn F_ext f (Ω₀ ∩ hartogsShell r R) :=
    hartogs_bochner_extension_eqOn_of_isConnected (by simp) (isOpen_eucBall ρ) hΩ₀_bdd
      (isOpen_hartogsShell r R) hWo hWU hfrW (hInter_eq ▸ isConnected_hartogsShell hr.le hrρ)
      hf hFd hFW
  let F : (Fin 2 → ℂ) → ℂ := fun z ↦ if z ∈ Ω₀ then F_ext z else f z
  have hF_eq_shell : EqOn F f (hartogsShell r R) := fun z hz ↦ by
    dsimp [F]; split_ifs with hz₀
    · exact hEq_inter ⟨hz₀, hz⟩
    · rfl
  have hF_diff : DifferentiableOn ℂ F B := fun z hz ↦ by
    by_cases hz₀ : z ∈ Ω₀
    · exact (((hFd z (Or.inl hz₀)).differentiableAt (((isOpen_eucBall ρ).union hWo).mem_nhds
        (Or.inl hz₀))).congr_of_eventuallyEq (EqOn.eventuallyEq_of_mem (s := Ω₀)
          (fun w hw ↦ by simp [F, hw]) ((isOpen_eucBall ρ).mem_nhds hz₀))).differentiableWithinAt
    · have hz_shell : z ∈ hartogsShell r R :=
        ⟨by have hge : ρ ^ 2 ≤ ∑ j : Fin 2, ‖z j‖ ^ 2 := not_lt.mp hz₀; nlinarith, hz⟩
      exact (((hf z hz_shell).differentiableAt ((isOpen_hartogsShell r R).mem_nhds hz_shell)
        ).congr_of_eventuallyEq (hF_eq_shell.eventuallyEq_of_mem
          ((isOpen_hartogsShell r R).mem_nhds hz_shell))).differentiableWithinAt
  refine ⟨F, hF_diff, hF_eq_shell, fun G hGd hGf ↦ ?_⟩
  have hB_conn : IsConnected B := by
    rw [show B = _ from eucBall_eq_image hR.le]
    exact (isConnected_ball hR).image _ (EuclideanSpace.equiv (Fin 2) ℂ).continuous.continuousOn
  obtain ⟨z₀, hz₀⟩ := hartogsShell_nonempty hr.le hrR
  refine (hGd.analyticOnNhd_of_finiteDimensional (isOpen_eucBall R)
    ).eqOn_of_preconnected_of_eventuallyEq
      (hF_diff.analyticOnNhd_of_finiteDimensional (isOpen_eucBall R)) hB_conn.isPreconnected
      hz₀.2 ?_
  filter_upwards [(isOpen_hartogsShell r R).mem_nhds hz₀] with z hz
  exact (hGf hz).trans (hF_eq_shell hz).symm

private lemma hartogsShell_midSphere_compact_subset {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    IsCompact {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 = ((r + R) / 2) ^ 2} ∧
      {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 = ((r + R) / 2) ^ 2} ⊆ hartogsShell r R := by
  have hρ : 0 < (r + R) / 2 := by linarith
  constructor
  · rw [eucSphere_eq_image hρ.le]
    exact (isCompact_sphere _ _).image (EuclideanSpace.equiv (Fin 2) ℂ).continuous
  · intro z hz
    have hz' : ∑ j : Fin 2, ‖z j‖ ^ 2 = ((r + R) / 2) ^ 2 := hz
    rw [mem_hartogsShell_iff, hz']; exact ⟨by nlinarith, by nlinarith⟩

private lemma hartogsShell_ray_le_of_isPlurisubharmonicOn {r R s M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsr : r < s) (hsρ : s < (r + R) / 2) {u : (Fin 2 → ℂ) → ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (hartogsShell r R))
    (hM : ∀ z, ∑ j : Fin 2, ‖z j‖ ^ 2 = ((r + R) / 2) ^ 2 → u z ≤ M) :
    ![0, (s : ℂ)] ∈ hartogsShell r R ∧ u ![0, (s : ℂ)] ≤ M := by
  let ρ : ℝ := (r + R) / 2
  have hdiff : 0 < ρ ^ 2 - s ^ 2 := by dsimp [ρ]; nlinarith
  let v : Fin 2 → ℂ := ![((Real.sqrt (ρ ^ 2 - s ^ 2) : ℝ) : ℂ), 0]
  have hsum : ∀ ζ : ℂ, ∑ j : Fin 2, ‖(![0, (s : ℂ)] + ζ • v) j‖ ^ 2 =
      ‖ζ‖ ^ 2 * (ρ ^ 2 - s ^ 2) + s ^ 2 := fun ζ ↦ by
    rw [Fin.sum_univ_two]
    simp only [v, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_add, smul_eq_mul, mul_zero, add_zero, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (hr.trans hsr).le, mul_pow,
      Real.sq_sqrt hdiff.le]
  have hD : (fun ζ : ℂ ↦ ![0, (s : ℂ)] + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ hartogsShell r R := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have h1 := mem_closedBall_zero_iff.mp hζ
    have hζ_le : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
    rw [mem_hartogsShell_iff, hsum ζ]
    exact ⟨by nlinarith [sq_nonneg ‖ζ‖], by dsimp [ρ] at hdiff ⊢; nlinarith⟩
  have hzs_mem : ![0, (s : ℂ)] ∈ hartogsShell r R :=
    hD ⟨0, mem_closedBall_self zero_le_one, by simp⟩
  refine ⟨hzs_mem, EReal.coe_le_coe_iff.mp <| hu.le_of_forall_circle_le hzs_mem hD (M := M)
    fun θ _ ↦ EReal.coe_le_coe_iff.mpr <| hM _ ?_⟩
  rw [hsum]; simp [circleMap, ρ]

private lemma not_isClosed_of_mem_hartogsShell_ray {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {S : Set (Fin 2 → ℂ)} (hS_sub : S ⊆ hartogsShell r R)
    (hS_ray : ∀ s : ℝ, r < s → s < (r + R) / 2 → ![0, (s : ℂ)] ∈ S) : ¬ IsClosed S := by
  intro hS_closed
  let zr : Fin 2 → ℂ := ![0, (r : ℂ)]
  have hzr_cl : zr ∈ closure S := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    let m : ℝ := min (((r + R) / 2 - r) / 2) (ε / 2)
    have hm_pos : 0 < m := lt_min (by linarith) (by linarith)
    have hsr : r < r + m := by linarith
    have hsρ : r + m < (r + R) / 2 := by
      have hm_le : m ≤ ((r + R) / 2 - r) / 2 := min_le_left _ _
      linarith
    refine ⟨![0, ((r + m : ℝ) : ℂ)], hS_ray (r + m) hsr hsρ, ?_⟩
    rw [dist_comm, ← mem_ball, ball_pi zr hε]; intro j _; fin_cases j
    · simp [zr, hε]
    · simp only [Fin.mk_one, zr, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_ball,
        dist_eq_norm]
      rw [show ((r + m : ℝ) : ℂ) - (r : ℂ) = (m : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg hm_pos.le]
      linarith [min_le_right (((r + R) / 2 - r) / 2) (ε / 2)]
  have hzr_in : zr ∈ hartogsShell r R := hS_sub (hS_closed.closure_eq ▸ hzr_cl)
  rw [mem_hartogsShell_iff, sum_norm_sq_cons, norm_zero, zero_pow two_ne_zero, zero_add, norm_real,
    Real.norm_of_nonneg hr.le] at hzr_in
  exact lt_irrefl (r ^ 2) hzr_in.1

/-- **Failure of plurisubharmonic exhaustions on `Complex.hartogsShell r R` (`0 < r < R`)**:
no continuous real-valued plurisubharmonic function on `Complex.hartogsShell r R` has compact
sublevel sets `{z ∈ hartogsShell r R | u z ≤ c}` for every `c : ℝ`. -/
theorem not_forall_isCompact_sublevel_of_isPlurisubharmonicOn_hartogsShell {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) {u : (Fin 2 → ℂ) → ℝ} (hu_cont : ContinuousOn u (hartogsShell r R))
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (hartogsShell r R)) :
    ¬ ∀ c : ℝ, IsCompact {z ∈ hartogsShell r R | u z ≤ c} := by
  intro hcpt
  obtain ⟨hK_cpt, hK_sub⟩ := hartogsShell_midSphere_compact_subset hr hrR
  have hK_ne : {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 = ((r + R) / 2) ^ 2}.Nonempty :=
    ⟨![(((r + R) / 2 : ℝ) : ℂ), 0], by
      change ∑ j : Fin 2, ‖(![(((r + R) / 2 : ℝ) : ℂ), 0] : Fin 2 → ℂ) j‖ ^ 2 = ((r + R) / 2) ^ 2
      rw [sum_norm_sq_cons, norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ (r + R) / 2),
        norm_zero, zero_pow two_ne_zero, add_zero]⟩
  obtain ⟨zM, -, hzM⟩ := hK_cpt.exists_isMaxOn hK_ne (hu_cont.mono hK_sub)
  exact not_isClosed_of_mem_hartogsShell_ray hr hrR (S := {z ∈ hartogsShell r R | u z ≤ u zM})
    (fun _ hz ↦ hz.1)
    (fun s hsr hsρ ↦ hartogsShell_ray_le_of_isPlurisubharmonicOn hr hrR hsr hsρ hu_psh
      fun _ hz ↦ hzM hz) (hcpt (u zM)).isClosed

/-- **Non-holomorphic convexity of `Complex.hartogsShell r R` (`0 < r < R`)**:
the Hartogs spherical shell is not holomorphically convex. -/
theorem not_isHolomorphicallyConvex_hartogsShell {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ¬ IsHolomorphicallyConvex (hartogsShell r R) := by
  intro hhc
  obtain ⟨hK_cpt, hK_sub⟩ := hartogsShell_midSphere_compact_subset hr hrR
  refine not_isClosed_of_mem_hartogsShell_ray hr hrR (holomorphicHull_subset _ _)
    (fun s hsr hsρ ↦ mem_holomorphicHull_iff.mpr ⟨?_, fun f hf c hc ↦ ?_⟩)
    ((isHolomorphicallyConvex_iff.mp hhc) hK_sub hK_cpt).isClosed
  · exact (hartogsShell_ray_le_of_isPlurisubharmonicOn hr hrR hsr hsρ
      (isPlurisubharmonicOn_coe_const 0 _) (fun _ _ ↦ le_rfl)).1
  · simpa only [Real.rpow_one] using (hartogsShell_ray_le_of_isPlurisubharmonicOn hr hrR hsr hsρ
      (isPlurisubharmonicOn_norm_rpow (isOpen_hartogsShell r R) hf zero_lt_one)
      (fun z hz ↦ by simpa only [Real.rpow_one] using hc z hz)).2

end ForcedExtensionAndConvexity

/-! ### The Bochner--Martinelli `(0, 1)`-Form and Non-Exactness on the Hartogs Shell -/

section BochnerMartinelli

/-- The **Bochner--Martinelli `(0, 1)`-form** on `Fin 2 → ℂ`:
`ω_0(z) = conj (z 1) / (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) ^ 2` and
`ω_1(z) = -conj (z 0) / (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) ^ 2`. -/
noncomputable def bochnerMartinelliForm : Fin 2 → (Fin 2 → ℂ) → ℂ :=
  fun j z ↦
    if j = 0 then conj (z 1) / ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2
    else -conj (z 0) / ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2

/-- Explicit defining formula for `Complex.bochnerMartinelliForm`. -/
theorem bochnerMartinelliForm_def :
    bochnerMartinelliForm = fun j z ↦
      if j = 0 then conj (z 1) / ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2
      else -conj (z 0) / ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2 :=
  rfl

/-- First component (`j = 0`) of `Complex.bochnerMartinelliForm`. -/
@[simp, grind =]
theorem bochnerMartinelliForm_zero (z : Fin 2 → ℂ) :
    bochnerMartinelliForm 0 z = conj (z 1) / ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2 :=
  rfl

/-- Second component (`j = 1`) of `Complex.bochnerMartinelliForm`. -/
@[simp, grind =]
theorem bochnerMartinelliForm_one (z : Fin 2 → ℂ) :
    bochnerMartinelliForm 1 z = -conj (z 0) / ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2 :=
  rfl

private lemma normSqSum_eq_sum_mul_conj (z : Fin 2 → ℂ) :
    ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) = z 0 * conj (z 0) + z 1 * conj (z 1) := by
  rw [ofReal_add, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    ← Complex.mul_conj]

private lemma normSqSum_ne_zero_of_mem_hartogsShell {r R : ℝ} (hr : 0 < r) {z : Fin 2 → ℂ}
    (hz : z ∈ hartogsShell r R) : ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  have h1 := hz.1; rw [Fin.sum_univ_two] at h1
  exact ofReal_ne_zero.mpr ((sq_pos_of_pos hr).trans h1).ne'

private lemma contDiff_conj_coord_fin_two (k : Fin 2) :
    ContDiff ℝ ∞ (fun z : Fin 2 → ℂ ↦ conj (z k)) := by
  simpa only [Function.comp_def, funext Complex.conjCLE_apply] using
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℂ) k)

private lemma contDiff_normSqSum :
    ContDiff ℝ ∞ (fun z : Fin 2 → ℂ ↦ ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ)) := by
  rw [show (fun z : Fin 2 → ℂ ↦ ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ)) =
      fun z : Fin 2 → ℂ ↦ z 0 * conj (z 0) + z 1 * conj (z 1) from funext normSqSum_eq_sum_mul_conj]
  exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℂ) 0).mul (contDiff_conj_coord_fin_two 0)).add
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℂ) 1).mul (contDiff_conj_coord_fin_two 1))

private lemma contDiffOn_real_div_complex {f g : (Fin 2 → ℂ) → ℂ} {s : Set (Fin 2 → ℂ)}
    {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s)
    (hg0 : ∀ z ∈ s, g z ≠ 0) : ContDiffOn ℝ n (fun w ↦ f w / g w) s := by
  have hinv : ContDiffOn ℝ n (fun w ↦ (g w)⁻¹) s := fun z hz ↦
    (((contDiffAt_inv (𝕜 := ℂ) (hg0 z hz)).restrict_scalars ℝ).of_le le_top).comp_contDiffWithinAt
      z (hg z hz)
  simpa only [div_eq_mul_inv] using hf.mul hinv

private lemma conjWirtingerDeriv_conj_coord_fin_two (k j : Fin 2) (z : Fin 2 → ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : Fin 2 → ℂ ↦ conj (w k)) z (Pi.single j 1) =
      if j = k then 1 else 0 := by
  have hf : HasFDerivAt (fun w : Fin 2 → ℂ ↦ conj (w k))
      (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj k)) z := by
    simpa only [Function.comp_def, funext Complex.conjCLE_apply] using
      Complex.conjCLE.hasFDerivAt.comp z (hasFDerivAt_apply k z)
  rw [TauCeti.conjWirtingerDeriv_apply, hf.fderiv]
  by_cases hjk : j = k
  · subst hjk; simp [ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul]; norm_num
  · simp [hjk, ContinuousLinearMap.proj_apply]

private lemma conjWirtingerDeriv_normSqSum (j : Fin 2) (z : Fin 2 → ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : Fin 2 → ℂ ↦ ((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ)) z
        (Pi.single j 1) = z j := by
  rw [show (fun w : Fin 2 → ℂ ↦ ((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ)) =
      (fun w : Fin 2 → ℂ ↦ w 0 * conj (w 0)) + fun w : Fin 2 → ℂ ↦ w 1 * conj (w 1) from
    funext normSqSum_eq_sum_mul_conj]
  have hd_coord (k : Fin 2) : DifferentiableAt ℝ (fun w : Fin 2 → ℂ ↦ w k) z :=
    differentiableAt_apply k z
  have hd_conj (k : Fin 2) : DifferentiableAt ℝ (fun w : Fin 2 → ℂ ↦ conj (w k)) z :=
    (contDiff_conj_coord_fin_two k).differentiable (by simp) z
  have hd_mul (k : Fin 2) : DifferentiableAt ℝ (fun w : Fin 2 → ℂ ↦ w k * conj (w k)) z :=
    (hd_coord k).mul (hd_conj k)
  rw [TauCeti.conjWirtingerDeriv_add (hd_mul 0) (hd_mul 1), add_apply,
    TauCeti.conjWirtingerDeriv_fun_mul (hd_coord 0) (hd_conj 0),
    TauCeti.conjWirtingerDeriv_fun_mul (hd_coord 1) (hd_conj 1)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    (differentiableAt_apply (0 : Fin 2) z).conjWirtingerDeriv_eq_zero,
    (differentiableAt_apply (1 : Fin 2) z).conjWirtingerDeriv_eq_zero,
    zero_apply, mul_zero, add_zero, conjWirtingerDeriv_conj_coord_fin_two]
  fin_cases j <;> simp

private lemma conjWirtingerDeriv_fun_div {f g : (Fin 2 → ℂ) → ℂ} {z v : Fin 2 → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hg0 : g z ≠ 0) :
    TauCeti.conjWirtingerDeriv (fun w ↦ f w / g w) z v =
      (g z * TauCeti.conjWirtingerDeriv f z v - f z * TauCeti.conjWirtingerDeriv g z v) /
        g z ^ 2 := by
  have hdiv : DifferentiableAt ℝ (fun w ↦ f w / g w) z := by
    rw [show (fun w ↦ f w / g w) = f * (Inv.inv ∘ g) by ext w; exact div_eq_mul_inv (f w) (g w)]
    exact hf.mul (((differentiableAt_inv (𝕜 := ℂ) hg0).restrictScalars ℝ).comp z hg)
  have hev : (fun w ↦ (f w / g w) * g w) =ᶠ[𝓝 z] f :=
    (hg.continuousAt.eventually_ne hg0).mono fun w hw ↦ div_mul_cancel₀ (f w) hw
  have hmul := congrArg (fun L : (Fin 2 → ℂ) →L⋆[ℂ] ℂ ↦ L v) <|
    hev.conjWirtingerDeriv_eq.symm.trans (TauCeti.conjWirtingerDeriv_fun_mul hdiv hg)
  simp only [add_apply, smul_apply, smul_eq_mul] at hmul
  rw [eq_div_iff (pow_ne_zero 2 hg0)]
  have hmul' : g z * TauCeti.conjWirtingerDeriv f z v = f z * TauCeti.conjWirtingerDeriv g z v +
      g z ^ 2 * TauCeti.conjWirtingerDeriv (fun w ↦ f w / g w) z v := by
    rw [hmul]; field_simp [hg0]
  linear_combination -hmul'

/-- Each component of `Complex.bochnerMartinelliForm` is `C^∞` on `Complex.hartogsShell r R`
whenever `0 < r`. -/
theorem contDiffOn_bochnerMartinelliForm {r R : ℝ} (hr : 0 < r) (j : Fin 2) :
    ContDiffOn ℝ ∞ (bochnerMartinelliForm j) (hartogsShell r R) := by
  have hden : ContDiff ℝ ∞ (fun z : Fin 2 → ℂ ↦ ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2) :=
    contDiff_normSqSum.pow 2
  have hne : ∀ z ∈ hartogsShell r R, ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2 ≠ 0 := fun z hz ↦
    pow_ne_zero 2 (normSqSum_ne_zero_of_mem_hartogsShell hr hz)
  fin_cases j
  · exact contDiffOn_real_div_complex (contDiff_conj_coord_fin_two 1).contDiffOn hden.contDiffOn hne
  · exact contDiffOn_real_div_complex (contDiff_conj_coord_fin_two 0).neg.contDiffOn
      hden.contDiffOn hne

/-- The Bochner--Martinelli `(0, 1)`-form is classically `∂̄`-closed on `Complex.hartogsShell r R`
whenever `0 < r`. -/
theorem isDelBarClosedOn_bochnerMartinelliForm {r R : ℝ} (hr : 0 < r) :
    IsDelBarClosedOn bochnerMartinelliForm (hartogsShell r R) := by
  refine isDelBarClosedOn_iff.mpr fun z hz i j ↦ ?_
  have hS2_0 : ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (normSqSum_ne_zero_of_mem_hartogsShell hr hz)
  have hdS : DifferentiableAt ℝ (fun w : Fin 2 → ℂ ↦ ((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ)) z :=
    contDiff_normSqSum.differentiable (by simp) z
  have hdS2 : DifferentiableAt ℝ
      (fun w : Fin 2 → ℂ ↦ ((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ) ^ 2) z := hdS.pow 2
  have hd_conj (k : Fin 2) : DifferentiableAt ℝ (fun w : Fin 2 → ℂ ↦ conj (w k)) z :=
    (contDiff_conj_coord_fin_two k).differentiable (by simp) z
  have hS2_deriv (k : Fin 2) :
      TauCeti.conjWirtingerDeriv (fun w : Fin 2 → ℂ ↦ ((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ) ^ 2) z
          (Pi.single k 1) = 2 * ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) * z k := by
    rw [TauCeti.conjWirtingerDeriv_fun_pow hdS 2]
    simp only [smul_apply, smul_eq_mul, Nat.cast_ofNat, conjWirtingerDeriv_normSqSum]; norm_num
  have hcross :
      TauCeti.conjWirtingerDeriv (bochnerMartinelliForm 0) z (Pi.single 1 1) =
        TauCeti.conjWirtingerDeriv (bochnerMartinelliForm 1) z (Pi.single 0 1) := by
    rw [funext bochnerMartinelliForm_zero, funext bochnerMartinelliForm_one,
      conjWirtingerDeriv_fun_div (hd_conj 1) hdS2 hS2_0,
      conjWirtingerDeriv_fun_div (hd_conj 0).fun_neg hdS2 hS2_0,
      show (fun w : Fin 2 → ℂ ↦ -conj (w 0)) = (-1 : ℂ) • fun w : Fin 2 → ℂ ↦ conj (w 0) by
        ext w; simp,
      TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul,
      conjWirtingerDeriv_conj_coord_fin_two, conjWirtingerDeriv_conj_coord_fin_two,
      hS2_deriv 1, hS2_deriv 0]
    simp only [ite_true, mul_one, mul_neg]
    rw [normSqSum_eq_sum_mul_conj z]; ring
  fin_cases i <;> fin_cases j <;> first | rfl | exact hcross | exact hcross.symm

/-- The Bochner--Martinelli `(0, 1)`-form is distributionally `∂̄`-closed on
`Complex.hartogsShell r R` whenever `0 < r`. -/
theorem isWeakDelBarClosedOn_bochnerMartinelliForm {r R : ℝ} (hr : 0 < r) :
    IsWeakDelBarClosedOn volume (hartogsShell r R) bochnerMartinelliForm :=
  (isDelBarClosedOn_bochnerMartinelliForm hr).isWeakDelBarClosedOn (isOpen_hartogsShell r R)
    fun j ↦ (contDiffOn_bochnerMartinelliForm hr j).of_le (by simp)

/-- For every `0 < r` and every Bargmann--Fock parameter `κ : ℝ`, the Bochner--Martinelli
`(0, 1)`-form has finite Bargmann--Fock weighted `L²` norm on `Complex.hartogsShell r R`. -/
theorem integrableOn_bochnerMartinelliForm_bargmannFock {r R : ℝ} (hr : 0 < r) (κ : ℝ) :
    IntegrableOn
      (fun z ↦ (∑ j : Fin 2, ‖bochnerMartinelliForm j z‖ ^ 2) *
        Real.exp (-bargmannFockWeight κ z))
      (hartogsShell r R) volume := by
  let K : Set (Fin 2 → ℂ) :=
    {z | r ^ 2 ≤ ∑ j : Fin 2, ‖z j‖ ^ 2 ∧ ∑ j : Fin 2, ‖z j‖ ^ 2 ≤ R ^ 2}
  have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_sum_norm_sq).inter
      (isClosed_le continuous_sum_norm_sq continuous_const))
    (isBounded_of_sum_norm_sq_le fun _ hz ↦ hz.2)
  have hne : ∀ z ∈ K, ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2 ≠ 0 := fun z hz ↦ by
    have h1 := hz.1; rw [Fin.sum_univ_two] at h1
    exact pow_ne_zero 2 (ofReal_ne_zero.mpr ((sq_pos_of_pos hr).trans_le h1).ne')
  have hcont_j : ∀ j : Fin 2, ContinuousOn (bochnerMartinelliForm j) K := fun j ↦ by
    have hden : ContinuousOn (fun z : Fin 2 → ℂ ↦ ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2) K :=
      (contDiff_normSqSum.pow 2).continuous.continuousOn
    fin_cases j
    · exact (contDiff_conj_coord_fin_two 1).continuous.continuousOn.div hden hne
    · exact (contDiff_conj_coord_fin_two 0).neg.continuous.continuousOn.div hden hne
  have hsum_cont : ContinuousOn (fun z ↦ ∑ j : Fin 2, ‖bochnerMartinelliForm j z‖ ^ 2) K := by
    simp_rw [Fin.sum_univ_two]; exact ((hcont_j 0).norm.pow 2).add ((hcont_j 1).norm.pow 2)
  have hcont : ContinuousOn
      (fun z ↦ (∑ j : Fin 2, ‖bochnerMartinelliForm j z‖ ^ 2) *
        Real.exp (-bargmannFockWeight κ z)) K :=
    hsum_cont.mul (Real.continuous_exp.comp
      (contDiff_bargmannFockWeight (n := 0) κ).continuous.neg).continuousOn
  exact (hcont.integrableOn_compact hK_cpt).mono_set fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩

private lemma conjWirtingerDeriv_bmCorrection {r R : ℝ} (hr : 0 < r) {z : Fin 2 → ℂ}
    (hz : z ∈ hartogsShell r R) (j : Fin 2) :
    TauCeti.conjWirtingerDeriv
        (fun w : Fin 2 → ℂ ↦ conj (w 1) / ((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ)) z (Pi.single j 1) =
      -(z 0 * bochnerMartinelliForm j z) := by
  rw [conjWirtingerDeriv_fun_div ((contDiff_conj_coord_fin_two 1).differentiable (by simp) z)
    (contDiff_normSqSum.differentiable (by simp) z) (normSqSum_ne_zero_of_mem_hartogsShell hr hz),
    conjWirtingerDeriv_conj_coord_fin_two, conjWirtingerDeriv_normSqSum]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, zero_sub,
      bochnerMartinelliForm_zero]; ring
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, mul_one, bochnerMartinelliForm_one]
    rw [normSqSum_eq_sum_mul_conj z]; ring

private lemma false_of_exists_differentiableOn_ball_eq_inv {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {G : (Fin 2 → ℂ) → ℂ}
    (hG : DifferentiableOn ℂ G {z | ∑ j : Fin 2, ‖z j‖ ^ 2 < R ^ 2})
    (hinv : ∀ ζ : ℂ, r < ‖ζ‖ → ‖ζ‖ < R → G ![0, ζ] = ζ⁻¹) : False := by
  have hR : 0 < R := hr.trans hrR
  let ι : ℂ → Fin 2 → ℂ := fun ζ ↦ ![0, ζ]
  have hι_diff : Differentiable ℂ ι := by
    rw [show ι = fun ζ : ℂ ↦ ζ • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) by
      ext ζ j; fin_cases j <;> simp [ι]]
    exact differentiable_id.smul_const _
  let H : ℂ → ℂ := fun ζ ↦ ζ * G (ι ζ) - 1
  have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) R) := by
    refine (differentiableOn_id.mul (hG.comp hι_diff.differentiableOn fun ζ hζ ↦ ?_)).sub
      (differentiableOn_const 1)
    rw [mem_ball_zero_iff] at hζ; change ∑ j : Fin 2, ‖(![0, ζ] : Fin 2 → ℂ) j‖ ^ 2 < R ^ 2
    rw [sum_norm_sq_cons, norm_zero, zero_pow two_ne_zero, zero_add]
    nlinarith [norm_nonneg ζ]
  let ζ₀ : ℂ := (((r + R) / 2 : ℝ) : ℂ)
  have hnorm_ζ₀ : ‖ζ₀‖ = (r + R) / 2 := by
    dsimp [ζ₀]; rw [norm_real, Real.norm_of_nonneg (by linarith)]
  have hAo : IsOpen {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hH_ev : H =ᶠ[𝓝 ζ₀] 0 := by
    filter_upwards [hAo.mem_nhds ⟨by rw [hnorm_ζ₀]; linarith, by rw [hnorm_ζ₀]; linarith⟩]
      with ζ hζ
    simp only [H, ι, Pi.zero_apply, hinv ζ hζ.1 hζ.2,
      mul_inv_cancel₀ (norm_pos_iff.mp (hr.trans hζ.1)), sub_self]
  have hH0 : H 0 = 0 :=
    (hH_diff.analyticOnNhd_of_finiteDimensional isOpen_ball
      ).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) R).isPreconnected
      (by rw [mem_ball_zero_iff, hnorm_ζ₀]; linarith) hH_ev (mem_ball_self hR)
  simp [H] at hH0

private lemma hasWeakDelBarOn_coord_mul {Ω : Set (Fin 2 → ℂ)} (hΩo : IsOpen Ω)
    {u : (Fin 2 → ℂ) → ℂ} {f : Fin 2 → (Fin 2 → ℂ) → ℂ} (h : HasWeakDelBarOn volume Ω u f) :
    HasWeakDelBarOn volume Ω (fun z ↦ z 0 * u z) (fun j z ↦ z 0 * f j z) := by
  have hloc_mul : ∀ g : (Fin 2 → ℂ) → ℂ, LocallyIntegrableOn g Ω volume →
      LocallyIntegrableOn (fun z ↦ z 0 * g z) Ω volume := fun g hg z hz ↦ by
    obtain ⟨t, ht_nhds, hgt⟩ := hg z hz
    obtain ⟨U, hUo, hzU, hUt⟩ := mem_nhdsWithin.mp ht_nhds
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hUo.inter hΩo) z ⟨hzU, hz⟩
    have hgb : IntegrableOn g (Metric.ball z ε) volume := hgt.mono_set (hball.trans hUt)
    refine ⟨Metric.ball z ε, nhdsWithin_le_nhds (Metric.ball_mem_nhds z hε),
      (hgb.norm.const_mul (‖z‖ + ε)).mono'
        (((continuous_apply (0 : Fin 2)).aestronglyMeasurable).mul hgb.aestronglyMeasurable) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [norm_mul]
    have h1 : ‖w 0‖ ≤ ‖w‖ := norm_le_pi_norm w 0
    have h2 : ‖w‖ ≤ ‖z‖ + dist w z := by simpa only [dist_eq_norm] using norm_le_insert' w z
    exact mul_le_mul_of_nonneg_right (by linarith [mem_ball.mp hw]) (norm_nonneg (g w))
  refine ⟨hloc_mul u h.locallyIntegrableOn, fun j ↦ hloc_mul (f j) (h.locallyIntegrableOn_deriv j),
    fun ψ hψ hψc hψΩ j ↦ ?_⟩
  let ψ' : (Fin 2 → ℂ) → ℂ := fun z ↦ z 0 * ψ z
  have hψ' : ContDiff ℝ ∞ ψ' := (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℂ) 0).mul hψ
  have hderiv : ∀ z : Fin 2 → ℂ, TauCeti.conjWirtingerDeriv ψ' z (Pi.single j 1) =
      z 0 * TauCeti.conjWirtingerDeriv ψ z (Pi.single j 1) := fun z ↦ by
    rw [TauCeti.conjWirtingerDeriv_fun_mul (differentiableAt_apply 0 z)
        (hψ.differentiable (by simp) z),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      (differentiableAt_apply (0 : Fin 2) z).conjWirtingerDeriv_eq_zero,
      zero_apply, mul_zero, add_zero]
  have h1 := h.integral_mul_conjWirtingerDeriv_eq_neg hψ' hψc.mul_left
    ((tsupport_mul_subset_right (f := fun z : Fin 2 → ℂ ↦ z 0) (g := ψ)).trans hψΩ) j
  simp_rw [hderiv, ψ'] at h1
  simpa only [mul_assoc, mul_left_comm] using h1

private lemma dyadic_annulus_volume (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    volume (Metric.ball (0 : ℂ) (δ / 2 ^ k) \ Metric.ball (0 : ℂ) (δ / 2 ^ (k + 1))) =
      ENNReal.ofReal (3 / 4 * (δ / 2 ^ k) ^ 2) * NNReal.pi := by
  let rk : ℝ := δ / 2 ^ k
  have hrk_pos : 0 < rk := div_pos hδ (by positivity)
  rw [show δ / 2 ^ (k + 1) = rk / 2 by dsimp [rk]; rw [pow_succ]; ring]
  have hfin : volume (Metric.ball (0 : ℂ) (rk / 2)) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  rw [measure_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball.nullMeasurableSet
    hfin, Complex.volume_ball, Complex.volume_ball,
    ← ENNReal.sub_mul (fun _ _ ↦ ENNReal.coe_ne_top)]
  congr 1
  rw [← ENNReal.ofReal_pow hrk_pos.le, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_sub _ (sq_nonneg _)]
  congr 1; ring

private lemma false_of_hasFiniteIntegral_ge_inv_coord_sq {Ω : Set (Fin 2 → ℂ)} {ζ₀ : ℂ}
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) {F : (Fin 2 → ℂ) → ℝ}
    (hball_sub : Metric.ball (![0, ζ₀] : Fin 2 → ℂ) δ ⊆ Ω)
    (hF_fin : ∫⁻ z in Ω, ‖F z‖ₑ ∂volume < ⊤)
    (hF_ge : ∀ᵐ z ∂volume.restrict (Metric.ball (![0, ζ₀] : Fin 2 → ℂ) δ),
      z 0 ≠ 0 → C / ‖z 0‖ ^ 2 ≤ F z) : False := by
  let p₀ : Fin 2 → ℂ := ![0, ζ₀]
  let A : ℕ → Set ℂ := fun k ↦
    Metric.ball (0 : ℂ) (δ / 2 ^ k) \ Metric.ball (0 : ℂ) (δ / 2 ^ (k + 1))
  let S : ℕ → Set (Fin 2 → ℂ) := fun k ↦ univ.pi ![A k, Metric.ball ζ₀ δ]
  have hS_sub : ∀ k, S k ⊆ Metric.ball p₀ δ := fun k z hz ↦ by
    rw [ball_pi p₀ hδ]; intro j _; fin_cases j
    · simpa [p₀] using Metric.ball_subset_ball
        (div_le_self hδ.le (one_le_pow₀ (by norm_num))) (hz 0 trivial).1
    · simpa [p₀] using hz 1 trivial
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    MeasurableSet.univ_pi fun j ↦ by
      fin_cases j
      · exact measurableSet_ball.diff measurableSet_ball
      · exact measurableSet_ball
  have hS_disj : Pairwise fun k₁ k₂ ↦ Disjoint (S k₁) (S k₂) := fun k₁ k₂ hne ↦ by
    have hsep : ∀ a b : ℕ, a < b → ∀ z, z ∈ S a → z ∈ S b → False := fun a b hab z hza hzb ↦ by
      have ha : z 0 ∈ A a := hza 0 trivial; have hb : z 0 ∈ A b := hzb 0 trivial
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_ball_zero_iff, not_lt] at ha hb
      have hdiv : δ / 2 ^ b ≤ δ / 2 ^ (a + 1) := div_le_div_of_nonneg_left hδ.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hab))
      linarith
    dsimp only; rw [Set.disjoint_left]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsep k₁ k₂ hlt
    · exact fun z h1 h2 ↦ hsep k₂ k₁ hgt z h2 h1
  let K₀ : ℝ≥0∞ := ENNReal.ofReal (C * (3 / 4)) * NNReal.pi * volume (Metric.ball ζ₀ δ)
  have hK₀_pos : 0 < K₀ :=
    ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.coe_ne_zero.mpr (show (0 : ℝ≥0) < NNReal.pi by exact_mod_cast Real.pi_pos).ne')).ne'
      (isOpen_ball.measure_pos volume (nonempty_ball.mpr hδ)).ne'
  have hK₀_le : ∀ k, K₀ ≤ ∫⁻ z in S k, ‖F z‖ₑ ∂volume := fun k ↦ by
    have hae_Sk : ∀ᵐ z ∂volume.restrict (S k), ENNReal.ofReal (C / (δ / 2 ^ k) ^ 2) ≤ ‖F z‖ₑ := by
      filter_upwards [hF_ge.filter_mono (ae_mono (Measure.restrict_mono (hS_sub k) le_rfl)),
        ae_restrict_mem (hS_meas k)] with z hzge hzS
      have hz0A : z 0 ∈ A k := hzS 0 trivial
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_ball_zero_iff, not_lt] at hz0A
      have hz0_pos : 0 < ‖z 0‖ := lt_of_lt_of_le (div_pos hδ (by positivity)) hz0A.2
      have hge3 : C / (δ / 2 ^ k) ^ 2 ≤ F z :=
        (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hz0_pos)
          (pow_le_pow_left₀ hz0_pos.le hz0A.1.le 2)).trans (hzge (norm_pos_iff.mp hz0_pos))
      rw [Real.eNorm_eq_ofReal (le_trans (by positivity) hge3)]
      exact ENNReal.ofReal_le_ofReal hge3
    calc K₀
        = ENNReal.ofReal (C / (δ / 2 ^ k) ^ 2) *
            (ENNReal.ofReal (3 / 4 * (δ / 2 ^ k) ^ 2) * NNReal.pi * volume (Metric.ball ζ₀ δ)) := by
              have hrk_pos : 0 < δ / 2 ^ k := div_pos hδ (by positivity)
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              dsimp only [K₀]; congr 3; field_simp [hrk_pos.ne']
      _ = ENNReal.ofReal (C / (δ / 2 ^ k) ^ 2) * volume (S k) := by
            congr 1
            rw [show (volume : Measure (Fin 2 → ℂ)) = Measure.pi fun _ : Fin 2 ↦ volume from rfl,
              Measure.pi_pi, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, dyadic_annulus_volume δ hδ k]
      _ = ∫⁻ _ in S k, ENNReal.ofReal (C / (δ / 2 ^ k) ^ 2) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in S k, ‖F z‖ₑ ∂volume := lintegral_mono_ae hae_Sk
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hK₀_pos.ne' hF_fin.ne
  refine not_lt_of_ge ?_ hN
  calc (N : ℝ≥0∞) * K₀
      = ∑ _ ∈ Finset.range N, K₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range N, ∫⁻ z in S k, ‖F z‖ₑ ∂volume := Finset.sum_le_sum fun k _ ↦ hK₀_le k
    _ = ∫⁻ z in ⋃ k ∈ Finset.range N, S k, ‖F z‖ₑ ∂volume :=
          (lintegral_biUnion_finset (fun _ _ _ _ hne ↦ hS_disj hne) (fun k _ ↦ hS_meas k) _).symm
    _ ≤ ∫⁻ z in Ω, ‖F z‖ₑ ∂volume :=
          lintegral_mono_set (iUnion₂_subset fun k _ ↦ (hS_sub k).trans hball_sub)

/-- **Weighted `L²` distributional non-exactness of `Complex.bochnerMartinelliForm` on
`Complex.hartogsShell r R`** (`0 < r < R`): for every real weight `φ` continuous on
`Complex.hartogsShell r R`, there is no distributional solution `u` of `∂̄u = bochnerMartinelliForm`
on `Complex.hartogsShell r R` with finite weighted `L²` integral
`∫ z in hartogsShell r R, ‖u z‖ ^ 2 * Real.exp (-φ z) < ∞`. -/
theorem not_exists_l2_hasWeakDelBarOn_bochnerMartinelliForm {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {φ : (Fin 2 → ℂ) → ℝ} (hφ : ContinuousOn φ (hartogsShell r R)) :
    ¬ ∃ u : (Fin 2 → ℂ) → ℂ,
      HasWeakDelBarOn volume (hartogsShell r R) u bochnerMartinelliForm ∧
        IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) (hartogsShell r R) volume := by
  rintro ⟨u, hu_weak, hu_l2⟩
  set Ω : Set (Fin 2 → ℂ) := hartogsShell r R
  have hΩo : IsOpen Ω := isOpen_hartogsShell r R
  let h : (Fin 2 → ℂ) → ℂ := fun z ↦ conj (z 1) / ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ)
  let g : (Fin 2 → ℂ) → ℂ := fun z ↦ z 0 * u z + h z
  have hh_c1 : ContDiffOn ℝ 1 h Ω :=
    contDiffOn_real_div_complex ((contDiff_conj_coord_fin_two 1).of_le (by simp)).contDiffOn
      (contDiff_normSqSum.of_le (by simp)).contDiffOn
      fun z hz ↦ normSqSum_ne_zero_of_mem_hartogsShell hr hz
  have hh_weak : HasWeakDelBarOn volume Ω h (fun j z ↦ -(z 0 * bochnerMartinelliForm j z)) :=
    (hasWeakDelBarOn_of_contDiffOn hΩo hh_c1).congr_ae_deriv hΩo fun j ↦
      (ae_restrict_iff' hΩo.measurableSet).mpr (ae_of_all _ fun z hz ↦
        conjWirtingerDeriv_bmCorrection hr hz j)
  have hg_weak : HasWeakDelBarOn volume Ω g 0 :=
    ((hasWeakDelBarOn_coord_mul hΩo hu_weak).add hh_weak).congr_ae_deriv hΩo fun j ↦
      ae_of_all _ fun z ↦ by simp [Pi.add_apply]
  obtain ⟨f, hf_diff, hg_ae_f⟩ := hg_weak.exists_differentiableOn_ae_eq hΩo
  obtain ⟨G, hG_diff, hGf, -⟩ := existsUnique_differentiableOn_ball_of_hartogsShell hr hrR hf_diff
  have hg_ae_G : g =ᵐ[volume.restrict Ω] G :=
    hg_ae_f.trans ((ae_restrict_iff' hΩo.measurableSet).mpr (ae_of_all _ fun z hz ↦ (hGf hz).symm))
  refine false_of_exists_differentiableOn_ball_eq_inv hr hrR hG_diff fun ζ₀ hζr hζR ↦ ?_
  by_contra hne
  let p₀ : Fin 2 → ℂ := ![0, ζ₀]
  have hp₀_mem : p₀ ∈ Ω := by
    rw [mem_hartogsShell_iff, sum_norm_sq_cons, norm_zero, zero_pow two_ne_zero, zero_add]
    exact ⟨by nlinarith [norm_nonneg ζ₀], by nlinarith [norm_nonneg ζ₀]⟩
  let E : (Fin 2 → ℂ) → ℂ := fun z ↦ G z - h z
  have hE_p₀ : E p₀ = G ![0, ζ₀] - ζ₀⁻¹ := by
    have hζ0 : ζ₀ ≠ 0 := norm_pos_iff.mp (hr.trans hζr)
    have hconj0 : conj ζ₀ ≠ 0 := (map_ne_zero _).mpr hζ0
    simp only [E, h, p₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_zero, zero_pow two_ne_zero, zero_add]
    rw [show ((‖ζ₀‖ ^ 2 : ℝ) : ℂ) = ζ₀ * conj ζ₀ by rw [Complex.mul_conj, normSq_eq_norm_sq]]
    congr 1; field_simp [hζ0, hconj0]
  have hc_pos : 0 < ‖E p₀‖ := by rw [hE_p₀]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hE_cont : ContinuousAt E p₀ :=
    ((hG_diff.continuousOn.mono fun _ (hz : _ ∈ Ω) ↦ hz.2).sub hh_c1.continuousOn).continuousAt
      (hΩo.mem_nhds hp₀_mem)
  have hexp_cont : ContinuousAt (fun z ↦ Real.exp (-φ z)) p₀ :=
    Real.continuous_exp.continuousAt.comp (hφ.continuousAt (hΩo.mem_nhds hp₀_mem)).neg
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (hΩo.mem_nhds hp₀_mem) <|
      Filter.inter_mem (hE_cont.norm.eventually (lt_mem_nhds (half_lt_self hc_pos)))
        (hexp_cont.eventually (lt_mem_nhds (half_lt_self (Real.exp_pos _))))
  refine false_of_hasFiniteIntegral_ge_inv_coord_sq hδ_pos
    (by positivity : 0 < (‖E p₀‖ / 2) ^ 2 * (Real.exp (-φ p₀) / 2))
    (fun _ hz ↦ (hδ_sub hz).1) hu_l2.2 ?_
  filter_upwards [hg_ae_G.filter_mono (ae_mono (Measure.restrict_mono (fun _ hz ↦ (hδ_sub hz).1)
      le_rfl)), ae_restrict_mem measurableSet_ball] with z hzg hzB hz0
  have hzu : z 0 * u z = E z := by dsimp [E, g] at hzg ⊢; linear_combination hzg
  have hnorm_u : (‖E p₀‖ / 2) / ‖z 0‖ ≤ ‖u z‖ :=
    (div_le_iff₀' (norm_pos_iff.mpr hz0)).mpr (by rw [← norm_mul, hzu]; exact (hδ_sub hzB).2.1.le)
  have hmul := mul_le_mul (pow_le_pow_left₀ (by positivity) hnorm_u 2) (hδ_sub hzB).2.2.le
    (half_pos (Real.exp_pos _)).le (sq_nonneg _)
  rwa [div_pow, div_mul_eq_mul_div] at hmul

/-- **Classical non-exactness of `Complex.bochnerMartinelliForm` on `Complex.hartogsShell r R`**
(`0 < r < R`): there is no `C¹` function `u` on `Complex.hartogsShell r R` solving
`∂u / ∂(conj z_j) = bochnerMartinelliForm j` pointwise on `Complex.hartogsShell r R`. -/
theorem not_exists_contDiffOn_conjWirtingerDeriv_eq_bochnerMartinelliForm {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) :
    ¬ ∃ u : (Fin 2 → ℂ) → ℂ,
      ContDiffOn ℝ 1 u (hartogsShell r R) ∧
        ∀ z ∈ hartogsShell r R, ∀ j : Fin 2,
          TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = bochnerMartinelliForm j z := by
  rintro ⟨u, hu_c1, hu_eq⟩
  have hΩo : IsOpen (hartogsShell r R) := isOpen_hartogsShell r R
  have hφ : ContinuousOn (fun z ↦ ‖u z‖ ^ 2) (hartogsShell r R) := hu_c1.continuousOn.norm.pow 2
  refine not_exists_l2_hasWeakDelBarOn_bochnerMartinelliForm hr hrR hφ ⟨u, ?_, ?_⟩
  · exact (hasWeakDelBarOn_of_contDiffOn hΩo hu_c1).congr_ae_deriv hΩo fun j ↦
      (ae_restrict_iff' hΩo.measurableSet).mpr (ae_of_all _ fun z hz ↦ hu_eq z hz j)
  · refine (integrableOn_const (C := (1 : ℝ))
      (hs := (isBounded_hartogsShell r R).measure_lt_top.ne)).mono'
      ((hφ.mul (Real.continuous_exp.comp_continuousOn hφ.neg)).aestronglyMeasurable
        hΩo.measurableSet) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), Real.exp_neg,
      mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    linarith [Real.add_one_le_exp (‖u z‖ ^ 2)]

end BochnerMartinelli

end Complex
