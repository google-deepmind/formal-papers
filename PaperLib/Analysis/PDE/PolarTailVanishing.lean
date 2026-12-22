/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Polar Tail Vanishing and Hyperplane Disk Radial Divergence Identities

Establishes asymptotic radial shell decay at infinity for integrable nonnegative functions in
finite-dimensional real inner product spaces, joint radial shell decay along a single sequence of
radii $R_n \to \infty$ for a bulk half-space integrand together with a boundary hyperplane
integrand, and the tangential radial divergence identity on codimension-one hyperplane disks.

## Main declarations

* `EllipticPDE.exists_seq_tendsto_atTop_mul_sphere_integral_tendsto_zero`: existence of a strictly
  monotone sequence of radii $R_n \to \infty$ along which $R_n \int_{S(0, R_n) \cap S} g \,
  d\mathcal{H}^{n-1}_{\mathrm{E}} \to 0$ for any nonnegative integrable $g \in L^1(S)$.
* `EllipticPDE.exists_seq_tendsto_atTop_joint_halfSpace_hyperplane_tail_tendsto_zero`: existence of
  a common strictly monotone sequence of radii $R_n \to \infty$ simultaneously annihilating the
  weighted sphere tails of an integrable nonnegative function $g_1$ on $\{x \mid \langle x, \nu
  \rangle > 0\}$ and an integrable nonnegative function $g_2$ on $S_2 \subseteq \{x \mid \langle x,
  \nu \rangle = 0\}$.
* `EllipticPDE.integral_inner_self_gradient_hyperplaneBall`,
  `EllipticPDE.integral_inner_self_gradient_hyperplaneBall_of_isOpen`: radial divergence identity
  for $\langle x, \nabla g(x) \rangle$ on the $(n - 1)$-dimensional hyperplane disk
  $B(0, R) \cap \{x \mid \langle x, \nu \rangle = 0\}$ for $n \ge 3$.
* `EllipticPDE.exists_seq_tendsto_atTop_mul_sphere_integral_tendsto_zero_unitBall_witness`,
  `EllipticPDE.integral_inner_self_gradient_hyperplaneBall_const_one_witness`: three-dimensional
  non-vacuity witnesses.

## References

* Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi, *On the Classification of Stable Solutions of some
  elliptic equations in half-space*, arXiv:2107.04999 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

namespace EllipticPDE

/-! ### 1. One-Dimensional Dyadic Shell Selection -/

section OneDimPolarTail

/-- If $\Phi \colon (0, \infty) \to [0, \infty)$ is integrable on $(0, \infty)$ and
$\int_a^{2a} \Phi(r)\,dr < \varepsilon / 2$ for some $a > 0$ and $\varepsilon > 0$, then there
exists $r \in (a, 2a]$ such that $r\,\Phi(r) < \varepsilon$. -/
private lemma exists_mem_Ioc_mul_lt_of_integral_lt {Φ : ℝ → ℝ}
    (hΦ_int : IntegrableOn Φ (Ioi 0)) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hlt : ∫ r in Ioc a (2 * a), Φ r < ε / 2) :
    ∃ r ∈ Ioc a (2 * a), r * Φ r < ε := by
  by_contra! hall
  have hsub : Ioc a (2 * a) ⊆ Ioi 0 := fun r hr ↦ lt_trans ha hr.1
  have hlow : ∀ r ∈ Ioc a (2 * a), ε / (2 * a) ≤ Φ r := by
    intro r hr
    have hr0 : 0 < r := lt_trans ha hr.1
    have hdiv1 : ε / r ≤ Φ r := (div_le_iff₀' hr0).mpr (hall r hr)
    have hdiv2 : ε / (2 * a) ≤ ε / r := div_le_div_of_nonneg_left hε.le hr0 hr.2
    exact hdiv2.trans hdiv1
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ ε / (2 * a)) (Ioc a (2 * a)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmono := setIntegral_mono_on hconst_int (hΦ_int.mono_set hsub) measurableSet_Ioc hlow
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)] at hmono
  have hval : (2 * a - a) * (ε / (2 * a)) = ε / 2 := by
    have ha2 : 2 * a ≠ 0 := by linarith
    field_simp [ha2]
    ring
  linarith

/-- Any nonnegative function $\Phi$ integrable on $(0, \infty)$ admits a strictly monotone sequence
$R_n \to \infty$ of positive radii with $R_n\,\Phi(R_n) \to 0$. -/
private lemma exists_seq_strictMono_tendsto_atTop_mul_tendsto_zero {Φ : ℝ → ℝ}
    (hΦ_nonneg : ∀ r, 0 < r → 0 ≤ Φ r) (hΦ_int : IntegrableOn Φ (Ioi 0)) :
    ∃ R : ℕ → ℝ, StrictMono R ∧ (∀ n, 0 < R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ R n * Φ (R n)) atTop (𝓝 0) := by
  let J : ℕ → Set ℝ := fun m ↦ Ioc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))
  have hJ_meas : ∀ m : ℕ, MeasurableSet (J m) := fun _ ↦ measurableSet_Ioc
  have hJ_sub : ∀ m : ℕ, J m ⊆ Ioi (0 : ℝ) := fun m r hr ↦
    lt_of_lt_of_le (pow_pos zero_lt_two m) hr.1.le
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := by
    intro m k hmk
    change Disjoint (J m) (J k)
    wlog hlt : m < k generalizing m k
    · exact (this hmk.symm (lt_of_le_of_ne (not_lt.mp hlt) hmk.symm)).symm
    rw [Set.disjoint_left]
    intro r hrm hrk
    have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
    linarith [hrm.2, hrk.1]
  have hsum : Summable (fun m : ℕ ↦ ∫ r in J m, Φ r) := by
    refine summable_of_sum_le (c := ∫ r in Ioi (0 : ℝ), Φ r)
      (fun m ↦ setIntegral_nonneg (hJ_meas m) fun r hr ↦ hΦ_nonneg r (hJ_sub m hr)) fun s ↦ ?_
    rw [← integral_biUnion_finset s (fun m _ ↦ hJ_meas m) (fun m _ k _ hmk ↦ hJ_disj hmk)
      (fun m _ ↦ hΦ_int.mono_set (hJ_sub m))]
    refine setIntegral_mono_set hΦ_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ hΦ_nonneg r hr)
      (Eventually.of_forall fun _ hr ↦ iUnion₂_subset (fun m _ ↦ hJ_sub m) hr)
  have hJ_tendsto : Tendsto (fun m : ℕ ↦ ∫ r in J m, Φ r) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hpow_top : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hstep : ∀ (B : ℝ) (n : ℕ), ∃ r : ℝ, B < r ∧ 0 < r ∧ r * Φ r < 1 / ((n : ℝ) + 1) := by
    intro B n
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hε2 : 0 < (1 / ((n : ℝ) + 1)) / 2 := half_pos hε
    have hev1 : ∀ᶠ m : ℕ in atTop, max B 1 < (2 : ℝ) ^ m :=
      hpow_top.eventually_gt_atTop (max B 1)
    have hev2 : ∀ᶠ m : ℕ in atTop, ∫ r in J m, Φ r < (1 / ((n : ℝ) + 1)) / 2 :=
      (tendsto_order.mp hJ_tendsto).2 _ hε2
    obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
    have ha : 0 < (2 : ℝ) ^ m := pow_pos zero_lt_two m
    have hJ_eq : J m = Ioc ((2 : ℝ) ^ m) (2 * (2 : ℝ) ^ m) := by
      simp [J, pow_succ']
    rw [hJ_eq] at hm2
    obtain ⟨r, hr_mem, hr_lt⟩ := exists_mem_Ioc_mul_lt_of_integral_lt hΦ_int ha hε hm2
    have hB : B < r := lt_of_le_of_lt (le_max_left B 1) (lt_trans hm1 hr_mem.1)
    exact ⟨r, hB, lt_trans ha hr_mem.1, hr_lt⟩
  let R : ℕ → ℝ := Nat.rec
    (Classical.choose (hstep 0 0))
    (fun n prev ↦ Classical.choose (hstep (max prev ((n : ℝ) + 1)) (n + 1)))
  have hR_zero : 0 < R 0 ∧ R 0 * Φ (R 0) < 1 / (((0 : ℕ) : ℝ) + 1) := by
    obtain ⟨_, hpos, hlt⟩ := Classical.choose_spec (hstep 0 0)
    exact ⟨hpos, hlt⟩
  have hR_succ : ∀ n : ℕ, max (R n) ((n : ℝ) + 1) < R (n + 1) ∧ 0 < R (n + 1) ∧
      R (n + 1) * Φ (R (n + 1)) < 1 / (((n + 1 : ℕ) : ℝ) + 1) := fun n ↦
    Classical.choose_spec (hstep (max (R n) ((n : ℝ) + 1)) (n + 1))
  have hmono : StrictMono R := strictMono_nat_of_lt_succ fun n ↦
    lt_of_le_of_lt (le_max_left _ _) (hR_succ n).1
  have hpos : ∀ n : ℕ, 0 < R n := by
    intro n
    cases n with
    | zero => exact hR_zero.1
    | succ m => exact (hR_succ m).2.1
  have hge_nat : ∀ n : ℕ, (n : ℝ) ≤ R n := by
    intro n
    cases n with
    | zero => rw [Nat.cast_zero]; exact (hpos 0).le
    | succ m =>
      have h := lt_of_le_of_lt (le_max_right (R m) ((m : ℝ) + 1)) (hR_succ m).1
      push_cast
      exact h.le
  have htop : Tendsto R atTop atTop :=
    tendsto_atTop_mono hge_nat tendsto_natCast_atTop_atTop
  have hbound : ∀ n : ℕ, R n * Φ (R n) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero => exact hR_zero.2.le
    | succ m => exact (hR_succ m).2.2.le
  have hnonneg : ∀ n : ℕ, 0 ≤ R n * Φ (R n) := fun n ↦
    mul_nonneg (hpos n).le (hΦ_nonneg (R n) (hpos n))
  have hlim_rhs : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨R, hmono, hpos, htop,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs hnonneg hbound⟩

end OneDimPolarTail

/-! ### 2. Polar Tail Vanishing on Spheres and Half-Space/Hyperplane Pairs -/

section PolarTailVanishing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Polar tail vanishing along a sequence of spheres**: if $E$ is a finite-dimensional real
inner product space of dimension $n \ge 2$, $S \subseteq E$ is measurable, and $g \colon E \to
[0, \infty)$ is measurable and integrable on $S$, then there exists a strictly monotone sequence
$R_n \to \infty$ of positive radii such that
$R_n \int_{S(0, R_n) \cap S} g \, d\mathcal{H}^{n-1}_{\mathrm{E}} \to 0$. -/
theorem exists_seq_tendsto_atTop_mul_sphere_integral_tendsto_zero
    (hdim : 2 ≤ Module.finrank ℝ E) {S : Set E} (hS : MeasurableSet S)
    {g : E → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : IntegrableOn g S) :
    ∃ R : ℕ → ℝ, StrictMono R ∧ (∀ n, 0 < R n) ∧ Tendsto R atTop atTop ∧
      Tendsto
        (fun n ↦ R n * ∫ x in Metric.sphere (0 : E) (R n) ∩ S,
          g x ∂μHE[Module.finrank ℝ E - 1])
        atTop (𝓝 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let f : E → ℝ := S.indicator g
  have hf_int : Integrable f :=
    ⟨(hg_meas.indicator hS).aestronglyMeasurable, ((integrable_indicator_iff hS).mpr hg_int).2⟩
  let Φ : ℝ → ℝ := fun r ↦ ∫ x in Metric.sphere (0 : E) r ∩ S, g x ∂μHE[Module.finrank ℝ E - 1]
  have hΦ_eq : ∀ r : ℝ, Φ r = ∫ x in Metric.sphere (0 : E) r, f x ∂μHE[Module.finrank ℝ E - 1] := by
    intro r
    dsimp only [Φ, f]
    rw [setIntegral_indicator hS]
  have hΦ_int : IntegrableOn Φ (Ioi 0) :=
    (TauCeti.integrableOn_Ioi_setIntegral_sphere (0 : E) hf_int).congr_fun
      (fun r _ ↦ (hΦ_eq r).symm) measurableSet_Ioi
  have hΦ_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ Φ r := fun r _ ↦
    setIntegral_nonneg (isClosed_sphere.measurableSet.inter hS) fun x _ ↦ hg_nonneg x
  exact exists_seq_strictMono_tendsto_atTop_mul_tendsto_zero hΦ_nonneg hΦ_int

/-- Transport of a nonnegative integrable function supported on a measurable subset $S_2$ of the
hyperplane $\{x \mid \langle x, \nu \rangle = 0\}$ to the orthogonal complement $H = (\mathbb{R}
\nu)^\perp$, showing integrability of its spherical integrals on $(0, \infty)$. -/
private lemma integrableOn_Ioi_setIntegral_sphere_hyperplane
    (hdim : 2 ≤ Module.finrank ℝ E) {ν : E} (hν : ‖ν‖ = 1)
    {S₂ : Set E} (hS₂_meas : MeasurableSet S₂) (hS₂_sub : S₂ ⊆ {x : E | ⟪x, ν⟫ = 0})
    {g₂ : E → ℝ} (hg₂_meas : Measurable g₂)
    (hg₂_int : IntegrableOn g₂ S₂ μHE[Module.finrank ℝ E - 1]) :
    IntegrableOn
      (fun r ↦ ∫ x in Metric.sphere (0 : E) r ∩ S₂, g₂ x ∂μHE[Module.finrank ℝ E - 1 - 1])
      (Ioi 0) := by
  let H := (ℝ ∙ ν)ᗮ
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.mp (hν ▸ one_ne_zero)
  have : Fact (Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1) :=
    ⟨(Nat.sub_add_cancel (by omega)).symm⟩
  have hfinH : Module.finrank ℝ H = Module.finrank ℝ E - 1 :=
    Submodule.finrank_orthogonal_span_singleton (n := Module.finrank ℝ E - 1) hν0
  let emb : H → E := Subtype.val
  have hemb_meas : MeasurableEmbedding emb :=
    H.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hemb_range : range emb = {x : E | ⟪x, ν⟫ = 0} := by
    ext x
    simp [emb, H, Submodule.mem_orthogonal_singleton_iff_inner_left]
  let T₂ : Set H := emb ⁻¹' S₂
  have hT₂_meas : MeasurableSet T₂ := hS₂_meas.preimage hemb_meas.measurable
  let h₂ : H → ℝ := fun y ↦ g₂ (emb y)
  have hh₂_int : IntegrableOn h₂ T₂ volume := by
    have hrestrict : (μHE[Module.finrank ℝ E - 1] : Measure E).restrict S₂ =
        ((volume : Measure H).map emb).restrict S₂ := by
      rw [← Measure.restrict_restrict_of_subset hS₂_sub,
        TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν 0]
      simp [emb]
      rfl
    rw [IntegrableOn, hrestrict, hemb_meas.restrict_map, hemb_meas.integrable_map_iff] at hg₂_int
    exact hg₂_int
  let f₂ : H → ℝ := T₂.indicator h₂
  have hf₂_int : Integrable f₂ :=
    ⟨((hg₂_meas.comp hemb_meas.measurable).indicator hT₂_meas).aestronglyMeasurable,
      ((integrable_indicator_iff hT₂_meas).mpr hh₂_int).2⟩
  have hslice_eq : ∀ r : ℝ,
      (∫ x in Metric.sphere (0 : E) r ∩ S₂, g₂ x ∂μHE[Module.finrank ℝ E - 1 - 1]) =
        ∫ y in Metric.sphere (0 : H) r, f₂ y ∂μHE[Module.finrank ℝ H - 1] := by
    intro r
    have hpre_ball : emb ⁻¹' (Metric.sphere (0 : E) r ∩ S₂) = Metric.sphere (0 : H) r ∩ T₂ := by
      ext y
      simp [emb, T₂]
    have hsub_range : Metric.sphere (0 : E) r ∩ S₂ ⊆ range emb :=
      inter_subset_right.trans (hS₂_sub.trans hemb_range.symm.subset)
    have hmapH : (μHE[Module.finrank ℝ H - 1] : Measure H).map emb =
        (μHE[Module.finrank ℝ E - 1 - 1] : Measure E).restrict (range emb) := by
      rw [hfinH, isometry_subtypeVal.map_euclideanHausdorffMeasure]
    have hres_eq : (μHE[Module.finrank ℝ E - 1 - 1] : Measure E).restrict
        (Metric.sphere (0 : E) r ∩ S₂) =
        ((μHE[Module.finrank ℝ H - 1] : Measure H).map emb).restrict
          (Metric.sphere (0 : E) r ∩ S₂) := by
      rw [hmapH, Measure.restrict_restrict_of_subset hsub_range]
    rw [hres_eq, hemb_meas.restrict_map, hpre_ball,
      hemb_meas.integral_map, setIntegral_indicator hT₂_meas]
  exact (TauCeti.integrableOn_Ioi_setIntegral_sphere (0 : H) hf₂_int).congr_fun
    (fun r _ ↦ (hslice_eq r).symm) measurableSet_Ioi

/-- **Joint half-space and hyperplane polar tail vanishing**: in a finite-dimensional real inner
product space $E$ of dimension $n \ge 2$ with unit vector $\nu$, if $g_1 \colon E \to [0, \infty)$
is measurable and integrable on $\{x \mid \langle x, \nu \rangle > 0\}$ and $g_2 \colon E \to
[0, \infty)$ is measurable and $\mathcal{H}^{n-1}_{\mathrm{E}}$-integrable on a measurable subset
$S_2 \subseteq \{x \mid \langle x, \nu \rangle = 0\}$, then there exists a single strictly monotone
sequence $R_n \to \infty$ of positive radii such that both
$R_n \int_{S(0, R_n) \cap \{x \mid \langle x, \nu \rangle > 0\}} g_1 \,
d\mathcal{H}^{n-1}_{\mathrm{E}} \to 0$ and
$R_n \int_{S(0, R_n) \cap S_2} g_2 \, d\mathcal{H}^{n-2}_{\mathrm{E}} \to 0$ simultaneously. -/
theorem exists_seq_tendsto_atTop_joint_halfSpace_hyperplane_tail_tendsto_zero
    (hdim : 2 ≤ Module.finrank ℝ E) {ν : E} (hν : ‖ν‖ = 1)
    {g₁ : E → ℝ} (hg₁_meas : Measurable g₁) (hg₁_nonneg : ∀ x, 0 ≤ g₁ x)
    (hg₁_int : IntegrableOn g₁ {x : E | 0 < ⟪x, ν⟫})
    {S₂ : Set E} (hS₂_meas : MeasurableSet S₂) (hS₂_sub : S₂ ⊆ {x | ⟪x, ν⟫ = 0})
    {g₂ : E → ℝ} (hg₂_meas : Measurable g₂) (hg₂_nonneg : ∀ x, 0 ≤ g₂ x)
    (hg₂_int : IntegrableOn g₂ S₂ μHE[Module.finrank ℝ E - 1]) :
    ∃ R : ℕ → ℝ, StrictMono R ∧ (∀ n, 0 < R n) ∧ Tendsto R atTop atTop ∧
      Tendsto
        (fun n ↦ R n * ∫ x in Metric.sphere (0 : E) (R n) ∩ {x | 0 < ⟪x, ν⟫},
          g₁ x ∂μHE[Module.finrank ℝ E - 1])
        atTop (𝓝 0) ∧
      Tendsto
        (fun n ↦ R n * ∫ x in Metric.sphere (0 : E) (R n) ∩ S₂,
          g₂ x ∂μHE[Module.finrank ℝ E - 1 - 1])
        atTop (𝓝 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let Hpos : Set E := {x | 0 < ⟪x, ν⟫}
  have hHpos_meas : MeasurableSet Hpos :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const) |>.measurableSet
  let Φ₁ : ℝ → ℝ := fun r ↦
    ∫ x in Metric.sphere (0 : E) r ∩ Hpos, g₁ x ∂μHE[Module.finrank ℝ E - 1]
  let Φ₂ : ℝ → ℝ := fun r ↦
    ∫ x in Metric.sphere (0 : E) r ∩ S₂, g₂ x ∂μHE[Module.finrank ℝ E - 1 - 1]
  have hΦ₁_int : IntegrableOn Φ₁ (Ioi 0) := by
    have hf₁_int : Integrable (Hpos.indicator g₁) :=
      ⟨(hg₁_meas.indicator hHpos_meas).aestronglyMeasurable,
        ((integrable_indicator_iff hHpos_meas).mpr hg₁_int).2⟩
    exact (TauCeti.integrableOn_Ioi_setIntegral_sphere (0 : E) hf₁_int).congr_fun
      (fun r _ ↦ by dsimp only [Φ₁]; rw [setIntegral_indicator hHpos_meas]) measurableSet_Ioi
  have hΦ₂_int : IntegrableOn Φ₂ (Ioi 0) :=
    integrableOn_Ioi_setIntegral_sphere_hyperplane hdim hν hS₂_meas hS₂_sub hg₂_meas hg₂_int
  have hΦ₁_nonneg : ∀ r : ℝ, 0 ≤ Φ₁ r := fun r ↦
    setIntegral_nonneg (isClosed_sphere.measurableSet.inter hHpos_meas) fun x _ ↦ hg₁_nonneg x
  have hΦ₂_nonneg : ∀ r : ℝ, 0 ≤ Φ₂ r := fun r ↦
    setIntegral_nonneg (isClosed_sphere.measurableSet.inter hS₂_meas) fun x _ ↦ hg₂_nonneg x
  let Φ : ℝ → ℝ := fun r ↦ Φ₁ r + Φ₂ r
  have hΦ_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ Φ r := fun r _ ↦
    add_nonneg (hΦ₁_nonneg r) (hΦ₂_nonneg r)
  obtain ⟨R, hmono, hpos, htop, hlim⟩ :=
    exists_seq_strictMono_tendsto_atTop_mul_tendsto_zero hΦ_nonneg (hΦ₁_int.add hΦ₂_int)
  have hlim₁ : Tendsto (fun n ↦ R n * Φ₁ (R n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ mul_nonneg (hpos n).le (hΦ₁_nonneg (R n))) (fun n ↦ ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hΦ₂_nonneg (R n))) (hpos n).le
  have hlim₂ : Tendsto (fun n ↦ R n * Φ₂ (R n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ mul_nonneg (hpos n).le (hΦ₂_nonneg (R n))) (fun n ↦ ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hΦ₁_nonneg (R n))) (hpos n).le
  exact ⟨R, hmono, hpos, htop, hlim₁, hlim₂⟩

end PolarTailVanishing

/-! ### 3. Radial Divergence Identity on Hyperplane Disks -/

section HyperplaneDiskRadialDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Radial divergence identity on hyperplane disks**: in a finite-dimensional real inner product
space $E$ of dimension $n \ge 3$ with unit vector $\nu$, for $R > 0$ and $g \colon E \to \mathbb{R}$
of class $C^1$ on $\{x \mid \langle x, \nu \rangle = 0\}$ and Fréchet differentiable at every point
of $B(0, R) \cap \{x \mid \langle x, \nu \rangle = 0\}$,
$$
  \int_{B(0, R) \cap \{x \mid \langle x, \nu \rangle = 0\}} \langle x, \nabla g(x) \rangle
    \, d\mathcal{H}^{n-1}_{\mathrm{E}}(x)
  = -(n - 1) \int_{B(0, R) \cap \{x \mid \langle x, \nu \rangle = 0\}} g(x)
    \, d\mathcal{H}^{n-1}_{\mathrm{E}}(x)
  + R \int_{S(0, R) \cap \{x \mid \langle x, \nu \rangle = 0\}} g(x)
    \, d\mathcal{H}^{n-2}_{\mathrm{E}}(x).
$$ -/
theorem integral_inner_self_gradient_hyperplaneBall
    (hdim : 3 ≤ Module.finrank ℝ E) {ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    {g : E → ℝ} (hg : ContDiffOn ℝ 1 g {x | ⟪x, ν⟫ = 0})
    (hdiff : ∀ x ∈ Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}, DifferentiableAt ℝ g x) :
    ∫ x in Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0},
        ⟪x, gradient g x⟫ ∂μHE[Module.finrank ℝ E - 1] =
      -((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        (∫ x in Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0},
          g x ∂μHE[Module.finrank ℝ E - 1]) +
      R * (∫ x in Metric.sphere (0 : E) R ∩ {x | ⟪x, ν⟫ = 0},
        g x ∂μHE[Module.finrank ℝ E - 1 - 1]) := by
  let m := Module.finrank ℝ E - 1
  have hm : 1 ≤ m := by omega
  let H := (ℝ ∙ ν)ᗮ
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.mp (hν ▸ one_ne_zero)
  have : Fact (Module.finrank ℝ E = m + 1) := ⟨(Nat.sub_add_cancel (by omega)).symm⟩
  have hfinH : Module.finrank ℝ H = m :=
    Submodule.finrank_orthogonal_span_singleton (n := m) hν0
  let b : OrthonormalBasis (Fin m) ℝ H := (stdOrthonormalBasis ℝ H).reindex (finCongr hfinH)
  let e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := b.repr
  let ψ : EuclideanSpace ℝ (Fin m) → E := fun z ↦ (e.symm z : E)
  have hψ_clm : ψ = fun z ↦ H.subtypeL (e.symm.toContinuousLinearMap z) := rfl
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    rw [hψ_clm]
    exact H.subtypeL.contDiff.comp e.symm.toContinuousLinearMap.contDiff
  have hψ_mem : ∀ z : EuclideanSpace ℝ (Fin m), ψ z ∈ {x : E | ⟪x, ν⟫ = 0} := fun z ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e.symm z).property
  let gE : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ g (ψ z)
  have hgE : ContDiff ℝ 1 gE := hg.comp_contDiff (hψ_cd.of_le (by simp)) hψ_mem
  let F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun z ↦ gE z • z
  have hF : ContDiff ℝ 1 F := hgE.smul contDiff_id
  have hdiv_formula : ∀ z : EuclideanSpace ℝ (Fin m),
      MeasureTheory.fderivDivergence F z = fderiv ℝ gE z z + (m : ℝ) * gE z := by
    intro z
    rw [MeasureTheory.fderivDivergence_apply]
    have hterm : ∀ j : Fin m,
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin m) ↦ F w j) z (EuclideanSpace.single j 1) =
          fderiv ℝ gE z (EuclideanSpace.single j 1) * z j + gE z := by
      intro j
      let pj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hcoord : (fun w : EuclideanSpace ℝ (Fin m) ↦ F w j) = fun w ↦ gE w * pj w := rfl
      have hmul :=
        ((hgE.differentiable one_ne_zero z).hasFDerivAt).fun_mul (pj.hasFDerivAt (x := z))
      rw [hcoord, hmul.fderiv]
      simp [pj]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    have hsum_z : ∑ j : Fin m, z j • EuclideanSpace.single j (1 : ℝ) = z := by
      ext k
      simp [Pi.single_apply]
    have hlin : fderiv ℝ gE z (∑ j : Fin m, z j • EuclideanSpace.single j (1 : ℝ)) =
        ∑ j : Fin m, fderiv ℝ gE z (EuclideanSpace.single j 1) * z j := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [← hlin, hsum_z]
  have hdiv_cont : Continuous (MeasureTheory.fderivDivergence F) := by
    have heq : MeasureTheory.fderivDivergence F = fun z ↦ fderiv ℝ gE z z + (m : ℝ) * gE z :=
      funext hdiv_formula
    rw [heq]
    exact ((hgE.continuous_fderiv one_ne_zero).clm_apply continuous_id).add
      (continuous_const.mul hgE.continuous)
  have hdiv_int : IntegrableOn (MeasureTheory.fderivDivergence F)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R) volume :=
    (hdiv_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  have hgg := PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere hm 0 hR
    hF.continuous.continuousOn hF.contDiffOn hdiv_int
  simp only [sub_zero] at hgg
  have hgrad_pt : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R,
      fderiv ℝ gE z z = ⟪ψ z, gradient g (ψ z)⟫ := by
    intro z hz
    have hnorm_ψ : ‖ψ z‖ < R := by
      have hnz : ‖ψ z‖ = ‖z‖ := by
        dsimp only [ψ]
        rw [Submodule.norm_coe, e.symm.norm_map]
      rw [hnz]
      exact mem_ball_zero_iff.mp hz
    have hmem : ψ z ∈ Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0} :=
      ⟨mem_ball_zero_iff.mpr hnorm_ψ, hψ_mem z⟩
    have hchain : HasFDerivAt gE
        ((fderiv ℝ g (ψ z)).comp (H.subtypeL.comp e.symm.toContinuousLinearMap)) z :=
      (hdiff (ψ z) hmem).hasFDerivAt.comp z
        (H.subtypeL.comp e.symm.toContinuousLinearMap).hasFDerivAt
    have happ : fderiv ℝ gE z z = fderiv ℝ g (ψ z) (ψ z) := by
      rw [hchain.fderiv]
      rfl
    rw [happ, real_inner_comm, ← InnerProductSpace.toDual_symm_apply]
    rfl
  have hsphere_pt : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) R,
      ⟪F z, ‖z‖⁻¹ • z⟫ = R * gE z := by
    intro z hz
    have hnz : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    simp only [F]
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hnz, RCLike.conj_to_real]
    have hR0 : R ≠ 0 := hR.ne'
    field_simp [hR0]
  let embH : H → E := Subtype.val
  have hembH_meas : MeasurableEmbedding embH :=
    H.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hembH_range : range embH = {x : E | ⟪x, ν⟫ = 0} := by
    ext x
    simp [embH, H, Submodule.mem_orthogonal_singleton_iff_inner_left]
  have he_symm_meas : MeasurableEmbedding (e.symm : EuclideanSpace ℝ (Fin m) → H) :=
    e.symm.isometry.isClosedEmbedding.measurableEmbedding
  have hball_transport : ∀ φ : E → ℝ,
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, φ (ψ z)) =
        ∫ x in Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}, φ x ∂μHE[m] := by
    intro φ
    have hmp : MeasurePreserving e.symm volume volume := b.measurePreserving_repr_symm
    have hpre_e : e.symm ⁻¹' Metric.ball (0 : H) R =
        Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R := by
      ext z
      simp
    have hpre_H : embH ⁻¹' (Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}) =
        Metric.ball (0 : H) R := by
      ext y
      simp only [mem_preimage, mem_inter_iff, mem_ball_zero_iff, Submodule.norm_coe, mem_ofPred_eq,
        and_iff_left_iff_imp, embH]
      intro _
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    have hsub_H : Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0} ⊆ {x | ⟪x, ν⟫ = 0} :=
      inter_subset_right
    have hres_H : (μHE[m] : Measure E).restrict (Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}) =
        ((volume : Measure H).map embH).restrict (Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}) := by
      rw [← Measure.restrict_restrict_of_subset hsub_H,
        TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν 0]
      simp [embH]
      rfl
    rw [hres_H, hembH_meas.restrict_map, hpre_H, hembH_meas.integral_map,
      ← hpre_e, ← hmp.setIntegral_preimage_emb he_symm_meas]
  have hsphere_transport : ∀ φ : E → ℝ,
      (∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) R, φ (ψ z) ∂μHE[m - 1]) =
        ∫ x in Metric.sphere (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}, φ x ∂μHE[m - 1] := by
    intro φ
    have hiso_e : (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m))).map e.symm = μHE[m - 1] := by
      rw [e.symm.isometry.map_euclideanHausdorffMeasure, e.symm.range_eq_univ,
        Measure.restrict_univ]
    have hpre_e : e.symm ⁻¹' Metric.sphere (0 : H) R =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) R := by
      ext z
      simp
    have hpre_H : embH ⁻¹' (Metric.sphere (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}) =
        Metric.sphere (0 : H) R := by
      ext y
      simp only [mem_preimage, mem_inter_iff, mem_sphere_zero_iff_norm, Submodule.norm_coe,
        mem_ofPred_eq, and_iff_left_iff_imp, embH]
      intro _
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    have hsub_H : Metric.sphere (0 : E) R ∩ {x | ⟪x, ν⟫ = 0} ⊆ range embH :=
      inter_subset_right.trans hembH_range.symm.subset
    have hmap_H : (μHE[m - 1] : Measure H).map embH =
        (μHE[m - 1] : Measure E).restrict (range embH) := by
      rw [isometry_subtypeVal.map_euclideanHausdorffMeasure]
    have hres_H : (μHE[m - 1] : Measure E).restrict
        (Metric.sphere (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}) =
        ((μHE[m - 1] : Measure H).map embH).restrict
          (Metric.sphere (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}) := by
      rw [hmap_H, Measure.restrict_restrict_of_subset hsub_H]
    rw [hres_H, hembH_meas.restrict_map, hpre_H, hembH_meas.integral_map, ← hiso_e,
      he_symm_meas.restrict_map, hpre_e, he_symm_meas.integral_map]
  have hi_grad : IntegrableOn (fun z : EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ gE z z)
      (Metric.ball 0 R) volume :=
    (((hgE.continuous_fderiv one_ne_zero).clm_apply continuous_id).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hi_mass : IntegrableOn (fun z : EuclideanSpace ℝ (Fin m) ↦ (m : ℝ) * gE z)
      (Metric.ball 0 R) volume :=
    ((continuous_const.mul hgE.continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hlhs_eq :
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, MeasureTheory.fderivDivergence F z) =
        (∫ x in Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0},
          ⟪x, gradient g x⟫ ∂μHE[m]) +
        (m : ℝ) * (∫ x in Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}, g x ∂μHE[m]) := by
    rw [setIntegral_congr_fun measurableSet_ball fun z _ ↦ hdiv_formula z,
      integral_add hi_grad hi_mass,
      setIntegral_congr_fun measurableSet_ball hgrad_pt,
      integral_const_mul,
      hball_transport (fun x ↦ ⟪x, gradient g x⟫),
      hball_transport g]
  have hrhs_eq :
      (∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) R, ⟪F z, ‖z‖⁻¹ • z⟫ ∂μHE[m - 1]) =
        R * (∫ x in Metric.sphere (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}, g x ∂μHE[m - 1]) := by
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hsphere_pt,
      integral_const_mul, hsphere_transport g]
  have hcomb :
      (∫ x in Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0},
          ⟪x, gradient g x⟫ ∂μHE[m]) +
        (m : ℝ) * (∫ x in Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}, g x ∂μHE[m]) =
      R * (∫ x in Metric.sphere (0 : E) R ∩ {x | ⟪x, ν⟫ = 0}, g x ∂μHE[m - 1]) :=
    hlhs_eq.symm.trans (hgg.trans hrhs_eq)
  dsimp only [m] at hcomb
  linarith

/-- Corollary of `integral_inner_self_gradient_hyperplaneBall` when $g$ is $C^1$ on an open
neighborhood $W$ of $B(0, R) \cap \{x \mid \langle x, \nu \rangle = 0\}$ in $E$. -/
theorem integral_inner_self_gradient_hyperplaneBall_of_isOpen
    (hdim : 3 ≤ Module.finrank ℝ E) {ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    {W : Set E} (hW : IsOpen W) (hsub : {x : E | ⟪x, ν⟫ = 0} ⊆ W)
    {g : E → ℝ} (hg : ContDiffOn ℝ 1 g W) :
    ∫ x in Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0},
        ⟪x, gradient g x⟫ ∂μHE[Module.finrank ℝ E - 1] =
      -((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        (∫ x in Metric.ball (0 : E) R ∩ {x | ⟪x, ν⟫ = 0},
          g x ∂μHE[Module.finrank ℝ E - 1]) +
      R * (∫ x in Metric.sphere (0 : E) R ∩ {x | ⟪x, ν⟫ = 0},
        g x ∂μHE[Module.finrank ℝ E - 1 - 1]) :=
  integral_inner_self_gradient_hyperplaneBall hdim hν hR (hg.mono hsub)
    fun _ hx ↦ (hg.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hsub hx.2))

end HyperplaneDiskRadialDivergence

/-! ### 4. Three-Dimensional Non-Vacuity Witnesses -/

section Witnesses

/-- Three-dimensional non-vacuity witness for
`exists_seq_tendsto_atTop_mul_sphere_integral_tendsto_zero` using the indicator of the open unit
ball in $\mathbb{R}^3$. -/
theorem exists_seq_tendsto_atTop_mul_sphere_integral_tendsto_zero_unitBall_witness :
    ∃ R : ℕ → ℝ, StrictMono R ∧ (∀ n, 0 < R n) ∧ Tendsto R atTop atTop ∧
      Tendsto
        (fun n ↦ R n * ∫ _ in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (R n) ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (1 : ℝ) ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1])
        atTop (𝓝 0) :=
  exists_seq_tendsto_atTop_mul_sphere_integral_tendsto_zero
    (by simp) measurableSet_ball measurable_const (fun _ ↦ zero_le_one)
    (integrableOn_const (hs := measure_ball_lt_top.ne))

/-- Three-dimensional non-vacuity witness for `integral_inner_self_gradient_hyperplaneBall` on
the horizontal plane $\{x \in \mathbb{R}^3 \mid \langle x, e_2 \rangle = 0\}$ for the constant
function $g \equiv 1$, yielding $0 = -2 \int_{D_R} 1 \, d\mathcal{H}^2_{\mathrm{E}} + R
\int_{\partial D_R} 1 \, d\mathcal{H}^1_{\mathrm{E}}$. -/
theorem integral_inner_self_gradient_hyperplaneBall_const_one_witness {R : ℝ} (hR : 0 < R) :
    let ν : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    (0 : ℝ) =
      -((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 : ℕ) : ℝ) *
        (∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R ∩
            {x : EuclideanSpace ℝ (Fin 3) | ⟪x, ν⟫ = 0},
          (1 : ℝ) ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1]) +
      R * (∫ _ in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ∩ {x | ⟪x, ν⟫ = 0},
        (1 : ℝ) ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 - 1]) := by
  intro ν
  have hν : ‖ν‖ = 1 := by simp [ν, PiLp.norm_single]
  have hid := integral_inner_self_gradient_hyperplaneBall
    (E := EuclideanSpace ℝ (Fin 3)) (by simp) hν hR
    (contDiffOn_const (c := (1 : ℝ))) (fun _ _ ↦ differentiableAt_const (1 : ℝ))
  have hzero :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R ∩ {x | ⟪x, ν⟫ = 0},
        ⟪x, gradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) x⟫
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1]) = 0 := by
    have hgrad : ∀ x : EuclideanSpace ℝ (Fin 3),
        gradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) x = 0 := fun _ ↦ by
      simp [gradient]
    simp [hgrad]
  rw [hzero] at hid
  exact hid

end Witnesses

end EllipticPDE

end
