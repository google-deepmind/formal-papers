module

public import PaperLib.Dynamics.Meromorphic.OrderBounds
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Logarithmic Tracts, Subharmonic Growth Estimates, and Koebe Bounds in Class $\mathcal{B}$

This module constructs the Eremenko–Lyubich logarithmic coordinate model over an unbounded
pole-free logarithmic tract of a transcendental meromorphic function $f \in \mathcal{B}$ of finite
Nevanlinna order admitting $\infty$ as a meromorphic asymptotic value, and derives the two-sided
growth and Koebe distortion bounds required for escaping-set dimension estimates:

1. **Shifted maps and unbounded pole-free tracts**: translation invariance of pole multiplicities,
   normal-form evaluations at non-poles, singular sets, class $\mathcal{B}$, and asymptotic value
   $\infty$ under $h(z) = f(z) - z_{\mathrm{ref}}$, yielding an unbounded open connected pole-free
   component $T \subseteq W_h(R_1)$ disjoint from $B(z_{\mathrm{ref}}, \delta)$
   (`Dynamics.exists_unbounded_poleFree_tract`).
2. **Injective half-plane uniformization and logarithmic lift**: construction of an analytic
   right-half-plane parameterization $\varphi$ mapping $H_1 := \{\mathrm{Re}\,w > \log R_1\}$ into
   $T$ with $h_{\mathrm{nf}}(\varphi(w)) = \mathrm{e}^w$, injectivity via Riemann's removable
   singularity theorem, the open mapping theorem, and transcendence of $f$
   (`Dynamics.exists_injOn_halfPlane_tract_parametrization`), and holomorphic logarithmic lift
   $G$ with $z_{\mathrm{ref}} + \mathrm{e}^{G(w)} = \varphi(w)$ and $2\pi\mathrm{i}$-translate
   disjointness (`Dynamics.exists_logarithmicTract_lift`).
3. **Subharmonic Poisson growth lower bound**: global subharmonicity of the tract potential
   `Dynamics.subharmonicOn_log_norm_tract_indicator`, the planar Poisson average bound
   `Dynamics.le_mul_circleAverage_of_subharmonicOn_univ`, and the finite-order lower bound
   $\log(\mathrm{Re}\,w / C) / A \le \mathrm{Re}\,G(w)$
   (`Dynamics.exists_re_logarithmicTract_lower_bound`).
4. **Rescaled Koebe distortion and logarithmic-lift upper bounds**: rescaled Koebe $1/4$,
   derivative distortion, and growth bounds on arbitrary disks `Metric.ball c R`, the upper bound
   $\|G'(w)\| \le 4(\pi + 1) / (\mathrm{Re}\,w - \log R_1)$
   (`Dynamics.norm_deriv_le_of_two_pi_I_disjoint`), the real-ray upper bound
   (`Dynamics.re_le_add_log_of_norm_deriv_le`, `Dynamics.re_le_add_log_of_two_pi_I_disjoint`), and
   the combined coordinate theorem `Dynamics.exists_logarithmicTract_coordinates`.

## Main declarations

* `Dynamics.poleMultiplicity_sub_const`, `Dynamics.meroEval_sub_const`,
  `Dynamics.meromorphicCriticalPoints_sub_const`, `Dynamics.meromorphicCriticalValues_sub_const`,
  `Dynamics.finiteAsymptoticValues_sub_const`, `Dynamics.finiteSingularValues_sub_const`,
  `Dynamics.inClassB_sub_const`, `Dynamics.isMeromorphicAsymptoticValue_sub_const_infty`,
  `Dynamics.exists_poleMultiplicity_eq_zero`, `Dynamics.exists_unbounded_poleFree_tract`
* `Dynamics.exists_injOn_halfPlane_tract_parametrization`, `Dynamics.exists_logarithmicTract_lift`
* `Dynamics.subharmonicOn_log_norm_tract_indicator`,
  `Dynamics.le_mul_circleAverage_of_subharmonicOn_univ`,
  `Dynamics.exists_re_logarithmicTract_lower_bound`
* `Dynamics.ball_subset_image_ball_of_injOn`, `Dynamics.norm_deriv_bounds_on_ball_of_injOn`,
  `Dynamics.norm_deriv_bounds_on_concentric_ball_of_injOn`,
  `Dynamics.norm_sub_bounds_on_ball_of_injOn`, `Dynamics.norm_deriv_le_of_two_pi_I_disjoint`,
  `Dynamics.re_le_add_log_of_norm_deriv_le`, `Dynamics.re_le_add_log_of_two_pi_I_disjoint`,
  `Dynamics.exists_logarithmicTract_coordinates`

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace Dynamics

open Filter InnerProductSpace MeasureTheory Metric OnePoint Real Set Topology ValueDistribution

/-! ### Section 1: Shifted Meromorphic Maps and Unbounded Pole-Free Tracts -/

section ShiftedMapAndTract

private lemma meromorphicOn_sub_const {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (c : ℂ) :
    MeromorphicOn (fun z ↦ f z - c) Set.univ := fun z _ ↦
  (hf z (mem_univ z)).sub analyticAt_const.meromorphicAt

private lemma poleMultiplicity_eq_zero_iff_order_nonneg {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicOn f Set.univ) :
    poleMultiplicity f z = 0 ↔ 0 ≤ meromorphicOrderAt f z := by
  rw [poleMultiplicity_def, MeromorphicOn.divisor_apply hf (mem_univ z)]
  rcases eq_or_ne (meromorphicOrderAt f z) ⊤ with htop | hne
  · simp [htop]
  · lift meromorphicOrderAt f z to ℤ using hne with k hk
    simp only [WithTop.untop₀_coe, Int.toNat_eq_zero, WithTop.coe_nonneg]; omega

private lemma poleMultiplicity_pos_iff_order_neg {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicOn f Set.univ) :
    0 < poleMultiplicity f z ↔ meromorphicOrderAt f z < 0 := by
  rw [← not_le (a := (0 : WithTop ℤ)), ← poleMultiplicity_eq_zero_iff_order_nonneg hf]; omega

/-- Subtracting a constant preserves `poleMultiplicity` for meromorphic functions on `ℂ`. -/
theorem poleMultiplicity_sub_const {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (c z : ℂ) :
    poleMultiplicity (fun w ↦ f w - c) z = poleMultiplicity f z := by
  have hh := meromorphicOn_sub_const hf c
  rcases Nat.eq_zero_or_pos (poleMultiplicity f z) with hz0 | hzpos
  · have hev : (fun w ↦ f w - c) =ᶠ[𝓝[≠] z] fun w ↦ meroEval f w - c :=
      (hf.meroEval_eventuallyEq_nhdsNE z).symm.mono fun w hw ↦ by dsimp only; rw [hw]
    rw [hz0, poleMultiplicity_eq_zero_iff_order_nonneg hh, meromorphicOrderAt_congr hev]
    exact ((analyticAt_meroEval hz0).sub analyticAt_const).meromorphicOrderAt_nonneg
  · have hlt := (poleMultiplicity_pos_iff_order_neg hf).mp hzpos
    have hrew : (fun w ↦ f w - c) = f + fun _ : ℂ ↦ -c := by ext w; simp [sub_eq_add_neg]
    have hord : meromorphicOrderAt (fun w ↦ f w - c) z = meromorphicOrderAt f z := by
      rw [hrew]
      exact meromorphicOrderAt_add_eq_left_of_lt analyticAt_const.meromorphicAt
        (hlt.trans_le analyticAt_const.meromorphicOrderAt_nonneg)
    rw [poleMultiplicity_def, poleMultiplicity_def, MeromorphicOn.divisor_apply hh (mem_univ z),
      MeromorphicOn.divisor_apply hf (mem_univ z), hord]

/-- At every non-pole `z` of a meromorphic function `f` on `ℂ`,
`meroEval (fun w ↦ f w - c) z = meroEval f z - c`. -/
theorem meroEval_sub_const {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (c : ℂ) {z : ℂ}
    (hz : poleMultiplicity f z = 0) :
    meroEval (fun w ↦ f w - c) z = meroEval f z - c := by
  have hh := meromorphicOn_sub_const hf c
  have hhz : poleMultiplicity (fun w ↦ f w - c) z = 0 := by
    rw [poleMultiplicity_sub_const hf c z, hz]
  have h1 : Tendsto (meroEval (fun w ↦ f w - c)) (𝓝[≠] z)
      (𝓝 (meroEval (fun w ↦ f w - c) z)) :=
    (analyticAt_meroEval hhz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w ↦ meroEval f w - c) (𝓝[≠] z) (𝓝 (meroEval f z - c)) :=
    ((analyticAt_meroEval hz).continuousAt.sub continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds
  have hev : meroEval (fun w ↦ f w - c) =ᶠ[𝓝[≠] z] fun w ↦ meroEval f w - c := by
    filter_upwards [hh.meroEval_eventuallyEq_nhdsNE z, hf.meroEval_eventuallyEq_nhdsNE z] with w
      hw1 hw2
    rw [hw1, hw2]
  exact tendsto_nhds_unique (h1.congr' hev) h2

/-- Subtracting a constant leaves `meromorphicCriticalPoints` unchanged. -/
theorem meromorphicCriticalPoints_sub_const {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (c : ℂ) :
    meromorphicCriticalPoints (fun w ↦ f w - c) = meromorphicCriticalPoints f := by
  ext z
  simp only [mem_meromorphicCriticalPoints_iff, meromorphicOn_sub_const hf c, hf,
    poleMultiplicity_sub_const hf, true_and]
  refine and_congr_right fun hz0 ↦ ?_
  have hopen : IsOpen ({w : ℂ | poleMultiplicity f w = 0}) := by
    convert (isClosed_meromorphicPoles hf).isOpen_compl using 1
    ext w; simp [mem_meromorphicPoles_iff]
  have hev : meroEval (fun w ↦ f w - c) =ᶠ[𝓝 z] fun w ↦ meroEval f w - c :=
    Filter.eventually_of_mem (hopen.mem_nhds hz0) fun w hw ↦ meroEval_sub_const hf c hw
  rw [hev.deriv_eq, deriv_sub_const]

/-- Subtracting a constant shifts `meromorphicCriticalValues` by `-c`. -/
theorem meromorphicCriticalValues_sub_const {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (c : ℂ) :
    meromorphicCriticalValues (fun w ↦ f w - c) = (· - c) '' meromorphicCriticalValues f := by
  ext w
  simp only [mem_meromorphicCriticalValues_iff, mem_image,
    meromorphicCriticalPoints_sub_const hf c]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨meroEval f z, ⟨z, hz, rfl⟩,
      (meroEval_sub_const hf c (mem_meromorphicCriticalPoints_iff.mp hz).2.1).symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, meroEval_sub_const hf c (mem_meromorphicCriticalPoints_iff.mp hz).2.1⟩

/-- Subtracting a constant shifts `finiteAsymptoticValues` by `-c`. -/
theorem finiteAsymptoticValues_sub_const {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (c : ℂ) :
    finiteAsymptoticValues (fun w ↦ f w - c) = (· - c) '' finiteAsymptoticValues f := by
  ext w
  rw [mem_finiteAsymptoticValues_iff_exists_pole_free_curve (meromorphicOn_sub_const hf c),
    mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, hγc, hγ_inf, hγp, hγw⟩
    have hγp' : ∀ t, poleMultiplicity f (γ t) = 0 := fun t ↦ by
      simpa [poleMultiplicity_sub_const hf] using hγp t
    refine ⟨w + c, (mem_finiteAsymptoticValues_iff_exists_pole_free_curve hf).mpr
      ⟨γ, hγc, hγ_inf, hγp', ?_⟩, by ring⟩
    exact (hγw.add tendsto_const_nhds).congr fun t ↦ by
      rw [meroEval_sub_const hf c (hγp' t)]; ring
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨γ, hγc, hγ_inf, hγp, hγv⟩ :=
      (mem_finiteAsymptoticValues_iff_exists_pole_free_curve hf).mp hv
    exact ⟨γ, hγc, hγ_inf, fun t ↦ by rw [poleMultiplicity_sub_const hf]; exact hγp t,
      (hγv.sub tendsto_const_nhds).congr fun t ↦ (meroEval_sub_const hf c (hγp t)).symm⟩

/-- Subtracting a constant shifts `finiteSingularValues` by `-c`. -/
theorem finiteSingularValues_sub_const {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (c : ℂ) :
    finiteSingularValues (fun w ↦ f w - c) = (· - c) '' finiteSingularValues f := by
  rw [finiteSingularValues_def, finiteSingularValues_def, image_union,
    meromorphicCriticalValues_sub_const hf c, finiteAsymptoticValues_sub_const hf c]

/-- Subtracting a constant preserves membership in Eremenko–Lyubich class $\mathcal{B}$. -/
theorem inClassB_sub_const {f : ℂ → ℂ} (hfB : InClassB f) (c : ℂ) :
    InClassB (fun w ↦ f w - c) := by
  rw [inClassB_iff, finiteSingularValues_sub_const hfB.meromorphicOn c]
  refine ⟨meromorphicOn_sub_const hfB.meromorphicOn c, ?_⟩
  obtain ⟨R, hR⟩ := hfB.isBounded_finiteSingularValues.subset_ball (0 : ℂ)
  rw [Metric.isBounded_iff_subset_ball (0 : ℂ)]
  refine ⟨R + ‖c‖, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_ball_zero_iff]
  exact (norm_sub_le w c).trans_lt (by linarith [mem_ball_zero_iff.mp (hR hw)])

/-- Subtracting a constant preserves `∞` as a meromorphic asymptotic value. -/
theorem isMeromorphicAsymptoticValue_sub_const_infty {f : ℂ → ℂ}
    (hav : IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) (c : ℂ) :
    IsMeromorphicAsymptoticValue (fun w ↦ f w - c) (∞ : OnePoint ℂ) := by
  obtain ⟨hf, γ, hγc, hγ_inf, hγlim⟩ := isMeromorphicAsymptoticValue_iff.mp hav
  have hh := meromorphicOn_sub_const hf c
  refine isMeromorphicAsymptoticValue_iff.mpr ⟨hh, γ, hγc, hγ_inf, Filter.tendsto_def.mpr fun U hU ↦
    ?_⟩
  rw [OnePoint.nhds_infty_eq, Filter.mem_sup, Filter.mem_map, Filter.mem_pure] at hU
  rcases hU with ⟨hU_cocl, hinf_U⟩
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at hU_cocl
  obtain ⟨M, hM⟩ := (Bornology.isBounded_compl_iff.mpr hU_cocl).subset_closedBall (0 : ℂ)
  let R : ℝ := max M 0 + ‖c‖ + 1
  have hV_nhds : (((↑) '' Metric.closedBall (0 : ℂ) R : Set (OnePoint ℂ))ᶜ) ∈
      𝓝 (∞ : OnePoint ℂ) :=
    (((isCompact_closedBall (0 : ℂ) R).image
      OnePoint.continuous_coe).isClosed.isOpen_compl).mem_nhds OnePoint.infty_notMem_image_coe
  filter_upwards [hγlim hV_nhds] with t ht
  rcases Nat.eq_zero_or_pos (poleMultiplicity f (γ t)) with hnp | hp
  · have hnp' : poleMultiplicity (fun w ↦ f w - c) (γ t) = 0 := by
      rwa [poleMultiplicity_sub_const hf]
    rw [mem_preimage, sphereMap_eq_coe_meroEval hf hnp] at ht
    have hgt_R : R < ‖meroEval f (γ t)‖ := by
      by_contra hle; exact ht ⟨meroEval f (γ t), mem_closedBall_zero_iff.mpr (not_lt.mp hle), rfl⟩
    have hgt_M : M < ‖meroEval (fun w ↦ f w - c) (γ t)‖ := by
      rw [meroEval_sub_const hf c hnp]
      linarith [norm_sub_norm_le (meroEval f (γ t)) c, le_max_left M 0]
    rw [mem_preimage, sphereMap_eq_coe_meroEval hh hnp']
    by_contra hnot
    exact hgt_M.not_ge (mem_closedBall_zero_iff.mp (hM hnot))
  · have hp' : 0 < poleMultiplicity (fun w ↦ f w - c) (γ t) := by
      rwa [poleMultiplicity_sub_const hf]
    rw [mem_preimage, (sphereMap_eq_infty_iff_poleMultiplicity_pos hh (γ t)).mpr hp']
    exact hinf_U

/-- Every function `f : ℂ → ℂ` admits at least one non-pole point (`poleMultiplicity f z = 0`). -/
theorem exists_poleMultiplicity_eq_zero (f : ℂ → ℂ) :
    ∃ z : ℂ, poleMultiplicity f z = 0 := by
  let seq : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹
  have hseq_inj : Function.Injective seq := fun m n hmn ↦
    Nat.succ_injective (Nat.cast_injective (inv_injective hmn))
  have hseq_ball : Set.range seq ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro _ ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
  obtain ⟨z, hz_range, hz_not⟩ :=
    ((Set.infinite_range_of_injective hseq_inj).sdiff
      (finite_meromorphicPoles_inter_closedBall f 1)).nonempty
  refine ⟨z, by_contra fun hne ↦ hz_not ⟨mem_meromorphicPoles_iff.mpr (Nat.pos_of_ne_zero hne),
    hseq_ball hz_range⟩⟩

/-- **Existence of an unbounded pole-free logarithmic tract.** For every `f ∈ B` admitting `∞` as
a meromorphic asymptotic value, there exist a non-pole `z_ref : ℂ`, radii `0 < R' < R₀ < R₁` with
`2 < R₁`, an exclusion radius `δ > 0`, and an open connected unbounded component `T` of
`meroExteriorPreimage (fun z ↦ f z - z_ref) R₁` disjoint from `Metric.ball z_ref δ` and
containing no poles of `f` (or `h := fun z ↦ f z - z_ref`). -/
theorem exists_unbounded_poleFree_tract {f : ℂ → ℂ} (hfB : InClassB f)
    (hav : IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) :
    ∃ (z_ref : ℂ) (R' R₀ R₁ δ : ℝ) (T : Set ℂ),
      let h : ℂ → ℂ := fun z ↦ f z - z_ref
      poleMultiplicity f z_ref = 0 ∧
      0 < R' ∧ R' < R₀ ∧ R₀ < R₁ ∧ 2 < R₁ ∧ 0 < δ ∧
      (∀ w ∈ finiteSingularValues h, ‖w‖ ≤ R') ∧
      closure (finiteSingularValues h) ⊆ Metric.ball 0 R₀ ∧
      IsOpen T ∧ IsConnected T ∧ ¬ Bornology.IsBounded T ∧
      T ⊆ meroExteriorPreimage h R₁ ∧
      (∀ z ∈ T, connectedComponentIn (meroExteriorPreimage h R₁) z = T) ∧
      Disjoint (Metric.ball z_ref δ) (meroExteriorPreimage h R₁) ∧
      (∀ z ∈ T, poleMultiplicity f z = 0 ∧ poleMultiplicity h z = 0 ∧
        R₁ < ‖meroEval h z‖) := by
  obtain ⟨z_ref, hz_ref⟩ := exists_poleMultiplicity_eq_zero f
  let h : ℂ → ℂ := fun z ↦ f z - z_ref
  have hhB : InClassB h := inClassB_sub_const hfB z_ref
  have hh : MeromorphicOn h Set.univ := hhB.meromorphicOn
  obtain ⟨R₀, hR₀_pos, hS_half, hS_cl⟩ := hhB.exists_radius_finiteSingularValues_subset_ball
  let R' : ℝ := R₀ / 2
  let R₁ : ℝ := max (max R₀ 2) (‖meroEval h z_ref‖ + 1) + 1
  have hR₀_lt_R₁ : R₀ < R₁ := by
    dsimp [R₁]; linarith [le_max_left R₀ 2, le_max_left (max R₀ 2) (‖meroEval h z_ref‖ + 1)]
  have h2_lt_R₁ : 2 < R₁ := by
    dsimp [R₁]; linarith [le_max_right R₀ 2, le_max_left (max R₀ 2) (‖meroEval h z_ref‖ + 1)]
  have href_lt_R₁ : ‖meroEval h z_ref‖ < R₁ := by
    dsimp [R₁]; linarith [le_max_right (max R₀ 2) (‖meroEval h z_ref‖ + 1)]
  have hhz_ref : poleMultiplicity h z_ref = 0 := by
    dsimp [h]; rw [poleMultiplicity_sub_const hfB.meromorphicOn, hz_ref]
  have hnp_open : IsOpen ({z : ℂ | poleMultiplicity h z = 0}) := by
    convert (isClosed_meromorphicPoles hh).isOpen_compl using 1
    ext z; simp [mem_meromorphicPoles_iff]
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.inter_mem (hnp_open.mem_nhds hhz_ref)
      ((analyticAt_meroEval hhz_ref).continuousAt.norm (Iio_mem_nhds href_lt_R₁)))
  have hdisj : Disjoint (Metric.ball z_ref δ) (meroExteriorPreimage h R₁) :=
    Set.disjoint_left.mpr fun z hzB hzW ↦ by
      obtain ⟨hnp, hlt⟩ := hδ_prop z hzB
      change poleMultiplicity h z = 0 at hnp
      change ‖meroEval h z‖ < R₁ at hlt
      rcases mem_meroExteriorPreimage_iff.mp hzW with hp | hgt
      · omega
      · linarith
  obtain ⟨_, γ, hγc, hγ_inf, hγlim⟩ :=
    isMeromorphicAsymptoticValue_iff.mp (isMeromorphicAsymptoticValue_sub_const_infty hav z_ref)
  have hV_nhds : (((↑) '' Metric.closedBall (0 : ℂ) R₁ : Set (OnePoint ℂ))ᶜ) ∈
      𝓝 (∞ : OnePoint ℂ) :=
    (((isCompact_closedBall (0 : ℂ) R₁).image
      OnePoint.continuous_coe).isClosed.isOpen_compl).mem_nhds OnePoint.infty_notMem_image_coe
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp <|
    show ∀ᶠ t in atTop, γ t ∈ meroExteriorPreimage h R₁ by
      filter_upwards [hγlim hV_nhds] with t ht
      rw [meroExteriorPreimage_eq_preimage_sphereMap hh R₁, mem_preimage]
      rcases hp : TauCeti.RiemannSurface.sphereMap h (γ t) with _ | w
      · exact Or.inl rfl
      · right; exact ⟨w, by_contra fun hle ↦ ht ⟨w, mem_closedBall_zero_iff.mpr (not_lt.mp hle),
          hp.symm⟩, rfl⟩
  let T : Set ℂ := connectedComponentIn (meroExteriorPreimage h R₁) (γ t₀)
  have hT_comp : ∀ z ∈ T, connectedComponentIn (meroExteriorPreimage h R₁) z = T := fun z hz ↦
    (connectedComponentIn_eq hz).symm
  have hT_unbdd : ¬ Bornology.IsBounded T := by
    intro hbdd
    have hray_sub : γ '' Ici t₀ ⊆ T :=
      (isPreconnected_Ici.image γ hγc.continuousOn).subset_connectedComponentIn ⟨t₀, le_rfl, rfl⟩
        (by rintro _ ⟨t, ht, rfl⟩; exact ht₀ t ht)
    obtain ⟨M, hM⟩ := (hbdd.subset hray_sub).subset_closedBall (0 : ℂ)
    have hfar := (tendsto_norm_atTop_iff_cobounded.mpr hγ_inf) (Filter.Ioi_mem_atTop M)
    obtain ⟨t, ht_ge, ht_gt⟩ := Filter.nonempty_of_mem (Filter.inter_mem (Filter.Ici_mem_atTop t₀)
      hfar)
    exact ht_gt.not_ge (mem_closedBall_zero_iff.mp (hM ⟨t, ht_ge, rfl⟩))
  have hT_spec : ∀ z ∈ T,
      poleMultiplicity f z = 0 ∧ poleMultiplicity h z = 0 ∧ R₁ < ‖meroEval h z‖ := fun z hzT ↦ by
    have hzh : poleMultiplicity h z = 0 := by
      by_contra hne
      have hz_pole : z ∈ meromorphicPoles h := mem_meromorphicPoles_iff.mpr (Nat.pos_of_ne_zero hne)
      have heq_tract : T = poleTract h z R₁ := by rw [poleTract_def, hT_comp z hzT]
      exact hT_unbdd (heq_tract ▸ isBounded_poleTract hhB hR₀_pos hS_cl hz_pole hR₀_lt_R₁.le)
    have hzf : poleMultiplicity f z = 0 := by
      rwa [← poleMultiplicity_sub_const hfB.meromorphicOn z_ref z]
    have hgt : R₁ < ‖meroEval h z‖ :=
      (mem_meroExteriorPreimage_iff.mp (connectedComponentIn_subset _ _ hzT)).resolve_left
        (by omega)
    exact ⟨hzf, hzh, hgt⟩
  exact ⟨z_ref, R', R₀, R₁, δ, T, hz_ref, half_pos hR₀_pos, half_lt_self hR₀_pos, hR₀_lt_R₁,
    h2_lt_R₁, hδ_pos, fun w hw ↦ (mem_ball_zero_iff.mp (hS_half hw)).le, hS_cl,
    (isOpen_meroExteriorPreimage hh R₁).connectedComponentIn,
    ⟨⟨γ t₀, mem_connectedComponentIn (ht₀ t₀ le_rfl)⟩, isPreconnected_connectedComponentIn⟩,
    hT_unbdd, connectedComponentIn_subset _ _, hT_comp, hdisj, hT_spec⟩

end ShiftedMapAndTract

/-! ### Section 2: Half-Plane Uniformization and Holomorphic Logarithmic Lift -/

section HalfPlaneAndLift

private lemma analyticOnNhd_of_differentiableAt {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ z ∈ U, DifferentiableAt ℂ f z) : AnalyticOnNhd ℂ f U :=
  DifferentiableOn.analyticOnNhd (fun z hz ↦ (hf z hz).differentiableWithinAt) hU

private lemma eqOn_halfPlane_of_meroEval_eq_exp {h : ℂ → ℂ} (hh : MeromorphicOn h Set.univ)
    {R' : ℝ} (hR' : 0 < R') (hS : ∀ w ∈ finiteSingularValues h, ‖w‖ ≤ R')
    {φ₁ φ₂ : ℂ → ℂ} (hφ₁ : AnalyticOnNhd ℂ φ₁ {w : ℂ | Real.log R' < w.re})
    (hφ₂ : AnalyticOnNhd ℂ φ₂ {w : ℂ | Real.log R' < w.re})
    (hspec₁ : ∀ w : ℂ, Real.log R' < w.re →
      poleMultiplicity h (φ₁ w) = 0 ∧ meroEval h (φ₁ w) = Complex.exp w)
    (hspec₂ : ∀ w : ℂ, Real.log R' < w.re → meroEval h (φ₂ w) = Complex.exp w)
    {w₁ : ℂ} (hw₁ : Real.log R' < w₁.re) (heq : φ₁ w₁ = φ₂ w₁) :
    EqOn φ₁ φ₂ {w : ℂ | Real.log R' < w.re} := by
  have hgt : R' < ‖meroEval h (φ₁ w₁)‖ := by
    rw [(hspec₁ w₁ hw₁).2, Complex.norm_exp, ← Real.exp_log hR']
    exact Real.exp_lt_exp.mpr hw₁
  have hd_ne : deriv (meroEval h) (φ₁ w₁) ≠ 0 :=
    hh.deriv_meroEval_ne_zero (hspec₁ w₁ hw₁).1 fun hcv ↦
      hgt.not_ge (hS _ (mem_finiteSingularValues_iff.mpr (Or.inl hcv)))
  obtain ⟨W, hW_nhds, hinj_W⟩ :=
    (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (analyticAt_meroEval (hspec₁ w₁ hw₁).1)).mpr hd_ne
  have hgerm : φ₁ =ᶠ[𝓝 w₁] φ₂ := by
    filter_upwards [(hφ₁ w₁ hw₁).continuousAt hW_nhds,
      (hφ₂ w₁ hw₁).continuousAt (heq ▸ hW_nhds),
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw₁] with w hwW₁ hwW₂ hwH
    exact hinj_W hwW₁ hwW₂ ((hspec₁ w hwH).2.trans (hspec₂ w hwH).symm)
  exact hφ₁.eqOn_of_preconnected_of_eventuallyEq hφ₂
    (convex_halfSpace_re_gt (Real.log R')).isPreconnected hw₁ hgerm

private lemma differentiableOn_punctured_ball_of_periodic {φ : ℂ → ℂ} {R₁ : ℝ} (hR₁ : 0 < R₁)
    {m : ℕ} (hm : 0 < m) (hφ_an : AnalyticOnNhd ℂ φ {w : ℂ | Real.log R₁ < w.re})
    (hφ_per : ∀ (n : ℤ) (w : ℂ), Real.log R₁ < w.re →
      φ (w + (n : ℂ) * ((m : ℂ) * (2 * Real.pi * Complex.I))) = φ w) :
    let r₁ : ℝ := R₁ ^ (-1 / (m : ℝ))
    let ψ : ℂ → ℂ := fun u ↦ φ (-(m : ℂ) * Complex.log u)
    DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) r₁ \ {0}) ∧
      ∀ u ∈ Metric.ball (0 : ℂ) r₁ \ {0}, Real.log R₁ < (-(m : ℂ) * Complex.log u).re := by
  have hm_real : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let r₁ : ℝ := R₁ ^ (-1 / (m : ℝ))
  let ψ : ℂ → ℂ := fun u ↦ φ (-(m : ℂ) * Complex.log u)
  have hmem_H₁ : ∀ u ∈ Metric.ball (0 : ℂ) r₁ \ {0}, Real.log R₁ < (-(m : ℂ) * Complex.log u).re :=
    fun u ⟨hu_ball, hu_ne⟩ ↦ by
      have hlog_lt : Real.log ‖u‖ < -1 / (m : ℝ) * Real.log R₁ := by
        simpa [r₁, Real.log_rpow hR₁] using
          Real.log_lt_log (norm_pos_iff.mpr hu_ne) (mem_ball_zero_iff.mp hu_ball)
      have hre : (-(m : ℂ) * Complex.log u).re = -(m : ℝ) * Real.log ‖u‖ := by
        simp [Complex.log_re]
      have hmul := mul_lt_mul_of_pos_left hlog_lt hm_real
      have hsimp : (m : ℝ) * (-1 / (m : ℝ) * Real.log R₁) = -Real.log R₁ := by
        field_simp [hm_real.ne']
      linarith
  refine ⟨fun u₀ ⟨hu₀_ball, hu₀_ne⟩ ↦ ?_, hmem_H₁⟩
  by_cases hslit : u₀ ∈ Complex.slitPlane
  · exact ((hφ_an _ (hmem_H₁ u₀ ⟨hu₀_ball, hu₀_ne⟩)).differentiableAt.comp u₀
      ((differentiableAt_id.clog hslit).const_mul (-(m : ℂ)))).differentiableWithinAt
  · have hneg_slit : -u₀ ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hslit ⊢; push Not at hslit; left
      have hre_ne : u₀.re ≠ 0 := fun hr0 ↦ hu₀_ne (Complex.ext hr0 hslit.2)
      simp [lt_of_le_of_ne hslit.1 hre_ne]
    let W : Set ℂ := Metric.ball (0 : ℂ) r₁ ∩ (fun u : ℂ ↦ -u) ⁻¹' Complex.slitPlane
    have hW_open : IsOpen W := isOpen_ball.inter (Complex.isOpen_slitPlane.preimage continuous_neg)
    let g_neg : ℂ → ℂ := fun u ↦ φ (-(m : ℂ) * (Complex.log (-u) + Real.pi * Complex.I))
    have hg_H₁ : ∀ u ∈ W, Real.log R₁ < (-(m : ℂ) * (Complex.log (-u) + Real.pi * Complex.I)).re :=
      fun u huW ↦ by
        have hu_ne : u ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero huW.2)
        have hre_eq : (-(m : ℂ) * (Complex.log (-u) + Real.pi * Complex.I)).re =
            (-(m : ℂ) * Complex.log u).re := by simp [Complex.log_re]
        rw [hre_eq]; exact hmem_H₁ u ⟨huW.1, hu_ne⟩
    have hg_diff : DifferentiableAt ℂ g_neg u₀ :=
      (hφ_an _ (hg_H₁ u₀ ⟨hu₀_ball, hneg_slit⟩)).differentiableAt.comp u₀
        (((differentiableAt_id.neg.clog hneg_slit).add
          (differentiableAt_const _)).const_mul (-(m : ℂ)))
    have hcongr : ψ =ᶠ[𝓝 u₀] g_neg := by
      filter_upwards [hW_open.mem_nhds ⟨hu₀_ball, hneg_slit⟩] with u huW
      have hnu : -u ≠ 0 := Complex.slitPlane_ne_zero huW.2
      have hu_ne : u ≠ 0 := neg_ne_zero.mp hnu
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (show Complex.exp (Complex.log u) =
        Complex.exp (Complex.log (-u) + Real.pi * Complex.I) by
          rw [Complex.exp_log hu_ne, Complex.exp_add, Complex.exp_log hnu,
            Complex.exp_pi_mul_I]; ring)
      have hmul : -(m : ℂ) * Complex.log u = -(m : ℂ) * (Complex.log (-u) + Real.pi * Complex.I) +
          ((-k : ℤ) : ℂ) * ((m : ℂ) * (2 * Real.pi * Complex.I)) := by
        rw [hk]; push_cast; ring
      dsimp only [ψ, g_neg]; rw [hmul, hφ_per (-k) _ (hg_H₁ u huW)]
    exact (hg_diff.congr_of_eventuallyEq hcongr).differentiableWithinAt

private lemma false_of_periodic_g_zero_ne {h : ℂ → ℂ} (hhB : InClassB h)
    {R₀ R₁ r₁ : ℝ} (hR₀ : 0 < R₀) (hS_cl : closure (finiteSingularValues h) ⊆ Metric.ball 0 R₀)
    (hR₀_le : R₀ ≤ R₁) (hr₁ : 0 < r₁) {m : ℕ} (hm : 0 < m)
    {T : Set ℂ} (hT_unbdd : ¬ Bornology.IsBounded T)
    (hT_comp : ∀ z ∈ T, connectedComponentIn (meroExteriorPreimage h R₁) z = T)
    {z_ref : ℂ} {ψ g : ℂ → ℂ} (hg_cont : ContinuousAt g 0) (hg0_ne : g 0 ≠ 0)
    (hψ_maps : ∀ u ∈ Metric.ball (0 : ℂ) r₁ \ {0}, ψ u ∈ T)
    (hψ_spec : ∀ u ∈ Metric.ball (0 : ℂ) r₁ \ {0},
      poleMultiplicity h (ψ u) = 0 ∧ meroEval h (ψ u) = (u ^ m)⁻¹)
    (hg_eq : ∀ u ∈ Metric.ball (0 : ℂ) r₁ \ {0}, g u = (ψ u - z_ref)⁻¹) : False := by
  have hpunc : Metric.ball (0 : ℂ) r₁ \ {0} ∈ 𝓝[≠] (0 : ℂ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr₁)) self_mem_nhdsWithin
  let a : ℂ := z_ref + (g 0)⁻¹
  have hψ_lim : Tendsto ψ (𝓝[≠] (0 : ℂ)) (𝓝 a) :=
    (tendsto_const_nhds.add ((hg_cont.inv₀ hg0_ne).tendsto.mono_left nhdsWithin_le_nhds)).congr'
      (Filter.eventually_of_mem hpunc fun u hu ↦ by
        dsimp only [Pi.inv_apply]; rw [hg_eq u hu, inv_inv]; ring)
  have hsp_a :=
    ((continuous_sphereMap_of_meromorphicOn hhB.meromorphicOn).continuousAt.tendsto).comp hψ_lim
  have hsp_inf : Tendsto (fun u ↦ TauCeti.RiemannSurface.sphereMap h (ψ u))
      (𝓝[≠] (0 : ℂ)) (𝓝 (∞ : OnePoint ℂ)) := by
    have hpow0 : Tendsto (fun u : ℂ ↦ ‖u‖ ^ m) (𝓝[≠] (0 : ℂ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa [zero_pow hm.ne'] using
          ((continuous_norm.tendsto (0 : ℂ)).pow m).mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ pow_pos (norm_pos_iff.mpr hu) m⟩
    have hinv_inf : Tendsto (fun u : ℂ ↦ (((u ^ m)⁻¹ : ℂ) : OnePoint ℂ))
        (𝓝[≠] (0 : ℂ)) (𝓝 (∞ : OnePoint ℂ)) := by
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact.symm,
        ← tendsto_norm_atTop_iff_cobounded]
      exact (tendsto_inv_nhdsGT_zero.comp hpow0).congr fun u ↦ by simp [norm_inv, norm_pow]
    exact hinv_inf.congr' (Filter.eventually_of_mem hpunc fun u hu ↦ by
      dsimp only
      rw [sphereMap_eq_coe_meroEval hhB.meromorphicOn (hψ_spec u hu).1, (hψ_spec u hu).2])
  have ha_pole : a ∈ meromorphicPoles h := mem_meromorphicPoles_iff.mpr <|
    (sphereMap_eq_infty_iff_poleMultiplicity_pos hhB.meromorphicOn a).mp
      (tendsto_nhds_unique hsp_a hsp_inf)
  obtain ⟨u, hu_punc, hu_tract⟩ := Filter.nonempty_of_mem <| Filter.inter_mem hpunc <|
    hψ_lim ((isOpen_poleTract hhB.meromorphicOn a R₁).mem_nhds (self_mem_poleTract ha_pole R₁))
  change ψ u ∈ poleTract h a R₁ at hu_tract
  have heq : T = poleTract h a R₁ := by
    rw [← hT_comp (ψ u) (hψ_maps u hu_punc), poleTract_def]
    exact (connectedComponentIn_eq (mem_poleTract_iff.mp hu_tract)).symm
  exact hT_unbdd (heq ▸ isBounded_poleTract hhB hR₀ hS_cl ha_pole hR₀_le)

private lemma false_of_periodic_g_zero_eq {f : ℂ → ℂ} (hf_tr : ValueDistribution.IsTranscendental f)
    (hf : MeromorphicOn f Set.univ) {z_ref : ℂ} {r₁ : ℝ} (hr₁ : 0 < r₁) {m : ℕ} (hm : 0 < m)
    {ψ g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 r₁)) (hg0 : g 0 = 0)
    (hg_nc : ¬ ∀ᶠ u in 𝓝 (0 : ℂ), g u = g 0)
    (hψ_spec : ∀ u ∈ Metric.ball (0 : ℂ) r₁ \ {0},
      poleMultiplicity (fun z ↦ f z - z_ref) (ψ u) = 0 ∧
        meroEval (fun z ↦ f z - z_ref) (ψ u) = (u ^ m)⁻¹)
    (hg_eq : ∀ u ∈ Metric.ball (0 : ℂ) r₁ \ {0}, g u = (ψ u - z_ref)⁻¹) : False := by
  let h : ℂ → ℂ := fun z ↦ f z - z_ref
  have hg_an0 : AnalyticAt ℂ g 0 := hg_an 0 (mem_ball_self hr₁)
  obtain ⟨k, hk_ord⟩ := ENat.ne_top_iff_exists.mp fun htop ↦
    hg_nc ((analyticOrderAt_eq_top.mp htop).mono fun u hu ↦ hu.trans hg0.symm)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    subst hk_eq0
    exact hg_an0.analyticOrderAt_eq_zero.mp hk_ord.symm hg0
  obtain ⟨q, hq_an, hq0_ne, hq_ev⟩ := hg_an0.analyticOrderAt_eq_natCast.mp hk_ord.symm
  have hq0_pos : 0 < ‖q 0‖ := norm_pos_iff.mpr hq0_ne
  obtain ⟨r₂_raw, hr₂_raw, hr₂_prop⟩ := Metric.eventually_nhds_iff_ball.mp <|
    hq_ev.and (hq_an.continuousAt.norm.eventually (ge_mem_nhds (by linarith : ‖q 0‖ < 2 * ‖q 0‖)))
  let r₂ : ℝ := min (r₁ / 2) r₂_raw
  have hr₂_pos : 0 < r₂ := lt_min (half_pos hr₁) hr₂_raw
  have hr₂_lt : r₂ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hopen_map : 𝓝 (0 : ℂ) ≤ Filter.map g (𝓝 0) := by
    have h := hg_an0.eventually_constant_or_nhds_le_map_nhds.resolve_left hg_nc
    rwa [hg0] at h
  obtain ⟨ε, hε_pos, hε_sub⟩ :=
    Metric.mem_nhds_iff.mp (hopen_map (Filter.image_mem_map (Metric.ball_mem_nhds 0 hr₂_pos)))
  let M_rad : ℝ := ε⁻¹
  have hM_rad_pos : 0 < M_rad := inv_pos.mpr hε_pos
  have hfar_prop : ∀ z : ℂ, M_rad < ‖z - z_ref‖ →
      poleMultiplicity f z = 0 ∧ ‖meroEval h z‖ ≤ max 1 ((2 * ‖q 0‖ * ‖z - z_ref‖) ^ m) := by
    intro z hz
    have hzne : z - z_ref ≠ 0 := norm_ne_zero_iff.mp (hM_rad_pos.trans hz).ne'
    obtain ⟨u, hu_r₂, hgu⟩ := hε_sub (show (z - z_ref)⁻¹ ∈ Metric.ball (0 : ℂ) ε by
      rw [mem_ball_zero_iff, norm_inv]; exact (inv_lt_comm₀ (norm_pos_iff.mpr hzne) hε_pos).mpr hz)
    have hu_ne : u ≠ 0 := fun h0 ↦ inv_ne_zero hzne (hgu.symm.trans (h0 ▸ hg0))
    have hu_punc : u ∈ Metric.ball (0 : ℂ) r₁ \ {0} := ⟨ball_subset_ball hr₂_lt.le hu_r₂, hu_ne⟩
    have hψu_eq : ψ u = z := by
      have h1 := inv_injective ((hg_eq u hu_punc).symm.trans hgu); linear_combination h1
    have hnp_h : poleMultiplicity h z = 0 := hψu_eq ▸ (hψ_spec u hu_punc).1
    refine ⟨by rwa [← poleMultiplicity_sub_const hf z_ref z], ?_⟩
    obtain ⟨hgu_fac, hqu_le⟩ := hr₂_prop u (ball_subset_ball (min_le_right _ _) hu_r₂)
    have hgu_norm : ‖z - z_ref‖⁻¹ ≤ ‖u‖ ^ k * (2 * ‖q 0‖) := by
      have h1 : ‖(z - z_ref)⁻¹‖ = ‖u ^ k * q u‖ := by rw [← hgu, hgu_fac, sub_zero, smul_eq_mul]
      rw [norm_inv, norm_mul, norm_pow] at h1
      exact h1.le.trans (mul_le_mul_of_nonneg_left hqu_le (pow_nonneg (norm_nonneg u) k))
    have hprod_ge1 : 1 ≤ ‖u‖ ^ k * (2 * ‖q 0‖ * ‖z - z_ref‖) := by
      have hmul := mul_le_mul_of_nonneg_right hgu_norm (norm_nonneg (z - z_ref))
      rw [inv_mul_cancel₀ (norm_pos_iff.mpr hzne).ne'] at hmul; linarith
    have hpow_m : 1 ≤ (‖u‖ ^ m) ^ k * (2 * ‖q 0‖ * ‖z - z_ref‖) ^ m := by
      have h1 := pow_le_pow_left₀ zero_le_one hprod_ge1 m
      rwa [one_pow, mul_pow, ← pow_mul, mul_comm k m, pow_mul] at h1
    have hhz_pow : ‖meroEval h z‖ ^ k ≤ (2 * ‖q 0‖ * ‖z - z_ref‖) ^ m := by
      rw [show ‖meroEval h z‖ = (‖u‖ ^ m)⁻¹ by
            rw [← hψu_eq, (hψ_spec u hu_punc).2, norm_inv, norm_pow],
        inv_pow, inv_eq_one_div,
        div_le_iff₀ (pow_pos (pow_pos (norm_pos_iff.mpr hu_ne) m) k), mul_comm]
      exact hpow_m
    rcases le_or_gt ‖meroEval h z‖ 1 with hle1 | hgt1
    · exact hle1.trans (le_max_left _ _)
    · exact ((by simpa using pow_le_pow_right₀ hgt1.le hk_pos : ‖meroEval h z‖ ≤
        ‖meroEval h z‖ ^ k).trans hhz_pow).trans (le_max_right _ _)
  have hfin : (meromorphicPoles f).Finite :=
    (finite_meromorphicPoles_inter_closedBall f (‖z_ref‖ + M_rad)).subset fun z hz ↦
      ⟨hz, mem_closedBall_zero_iff.mpr <| by_contra fun hgt ↦
        (mem_meromorphicPoles_iff.mp hz).ne'
          (hfar_prop z (by linarith [norm_sub_norm_le z z_ref, not_le.mp hgt])).1⟩
  obtain ⟨C_p, hCp_nn, hCp_bdd⟩ :=
    unintegratedCounting_bdd_of_finite (by simpa [meromorphicPoles_def] using hfin)
  let B : ℝ := 1 + (4 * ‖q 0‖) ^ m + ‖z_ref‖
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]; linarith [pow_nonneg (by positivity : 0 ≤ 4 * ‖q 0‖) m, norm_nonneg z_ref]
  let r_big : ℝ := max (‖z_ref‖ + M_rad + 1) (max 2 ‖z_ref‖)
  have hm_eval : Meromorphic (meroEval f) := fun z ↦
    (meromorphicNFOn_meroEval f).meromorphicOn z (mem_univ z)
  have hprox_le : ∀ r : ℝ, r_big < r →
      proximity (meroEval f) ⊤ r ≤ Real.log B + (m : ℝ) * Real.log r := fun r hr ↦ by
    have hr_gt2 : 2 < r := ((le_max_left 2 ‖z_ref‖).trans (le_max_right _ _)).trans_lt hr
    have hr_pos : 0 < r := by linarith
    have h1_le_rm : 1 ≤ r ^ m := one_le_pow₀ (by linarith)
    rw [proximity_top]
    refine circleAverage_mono_on_of_le_circle hm_eval.meromorphicOn.circleIntegrable_posLog_norm
      fun z hz ↦ ?_
    have hz_norm : ‖z‖ = r := by simpa [abs_of_pos hr_pos] using hz
    have hsub_gt : M_rad < ‖z - z_ref‖ := by
      linarith [norm_sub_norm_le z z_ref, (le_max_left (‖z_ref‖ + M_rad + 1) _).trans_lt hr]
    have hsub_le : ‖z - z_ref‖ ≤ 2 * r := by
      linarith [norm_sub_le z z_ref,
        ((le_max_right 2 ‖z_ref‖).trans (le_max_right _ _)).trans hr.le]
    obtain ⟨hnp_f, hhz_le⟩ := hfar_prop z hsub_gt
    have hfz_eq : meroEval f z = meroEval h z + z_ref := by
      dsimp [h]; rw [meroEval_sub_const hf z_ref hnp_f]; ring
    have hfz_le : ‖meroEval f z‖ ≤ B * r ^ m := by
      have hpow : (2 * ‖q 0‖ * ‖z - z_ref‖) ^ m ≤ (4 * ‖q 0‖) ^ m * r ^ m := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg (z - z_ref)]) m
      have hterm_nn : 0 ≤ (4 * ‖q 0‖) ^ m * r ^ m := by positivity
      have hmax : max 1 ((2 * ‖q 0‖ * ‖z - z_ref‖) ^ m) ≤ 1 + (4 * ‖q 0‖) ^ m * r ^ m :=
        max_le (by linarith) (by linarith)
      have h1 : ‖meroEval f z‖ ≤ 1 + (4 * ‖q 0‖) ^ m * r ^ m + ‖z_ref‖ := by
        calc ‖meroEval f z‖ = ‖meroEval h z + z_ref‖ := by rw [hfz_eq]
          _ ≤ ‖meroEval h z‖ + ‖z_ref‖ := norm_add_le _ _
          _ ≤ 1 + (4 * ‖q 0‖) ^ m * r ^ m + ‖z_ref‖ := by linarith
      dsimp [B]; nlinarith [norm_nonneg z_ref]
    refine (posLog_le_posLog (by linarith [norm_nonneg (meroEval f z)]) hfz_le).trans_eq ?_
    rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; nlinarith),
      Real.log_mul (zero_lt_one.trans_le hB_ge1).ne' (pow_pos hr_pos m).ne', Real.log_pow]
  have hcod : f =ᶠ[Filter.codiscrete ℂ] meroEval f := by
    rw [meroEval_def]; exact toMeromorphicNFOn_eqOn_codiscrete hf
  let K : ℝ := |Real.log B + logCounting f ⊤ 1| + (m : ℝ) + C_p + 1
  have hK_pos : 0 < K := by positivity
  have hchar_le : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ r ≤ K * Real.log r := by
    filter_upwards [Filter.eventually_ge_atTop (max (r_big + 1) (Real.exp 1))] with r hr
    have hr_gt : r_big < r := by linarith [le_max_left (r_big + 1) (Real.exp 1)]
    have hr_ge_e : Real.exp 1 ≤ r := (le_max_right _ _).trans hr
    have hr_ge1 : 1 ≤ r := (Real.one_le_exp zero_le_one).trans hr_ge_e
    have hlog_ge1 : 1 ≤ Real.log r := by simpa using Real.log_le_log (Real.exp_pos 1) hr_ge_e
    have hchar_eq : characteristic f ⊤ r = proximity (meroEval f) ⊤ r + logCounting f ⊤ r := by
      rw [characteristic_congr_codiscrete hcod (zero_lt_one.trans_le hr_ge1).ne']
      change proximity (meroEval f) ⊤ r + logCounting (meroEval f) ⊤ r = _
      rw [logCounting_congr_codiscrete hcod]
    have hN_sub := logCounting_sub_le_unintegratedCounting_mul_log_div f one_pos hr_ge1
    rw [div_one] at hN_sub
    have hN_le : logCounting f ⊤ r ≤ logCounting f ⊤ 1 + C_p * Real.log r := by
      linarith [mul_le_mul_of_nonneg_right (hCp_bdd r) (by linarith : 0 ≤ Real.log r)]
    have hconst_le := (le_abs_self (Real.log B + logCounting f ⊤ 1)).trans
      (le_mul_of_one_le_right (abs_nonneg _) hlog_ge1)
    rw [hchar_eq]; dsimp [K]; nlinarith [hprox_le r hr_gt]
  have hev_low : ∀ᶠ r : ℝ in atTop, K⁻¹ ≤ Real.log r / characteristic f ⊤ r := by
    filter_upwards [(isTranscendental_def f).mp hf_tr |>.2.1, hchar_le] with r hT_pos hT_le
    rw [inv_eq_one_div, div_le_div_iff₀ hK_pos hT_pos, one_mul, mul_comm]; exact hT_le
  obtain ⟨r, hge, hlt⟩ := (hev_low.and (((isTranscendental_def f).mp hf_tr).2.2.eventually
    (gt_mem_nhds (inv_pos.mpr hK_pos)))).exists
  exact hlt.not_ge hge

/-- **Injective half-plane parameterization of an unbounded pole-free tract.** Under the
hypotheses of `exists_unbounded_poleFree_tract` together with `ValueDistribution.IsTranscendental
f`, there exists an analytic map `φ` on `{w : ℂ | Real.log R' < w.re}` that is injective on
`H₁ := {w : ℂ | Real.log R₁ < w.re}`, maps `H₁` into `T`, and satisfies
`meroEval (fun z ↦ f z - z_ref) (φ w) = Complex.exp w` (equivalently
`meroEval f (φ w) = z_ref + Complex.exp w` on `H₁`). -/
theorem exists_injOn_halfPlane_tract_parametrization {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f) (hfB : InClassB f)
    {z_ref : ℂ} {R' R₀ R₁ δ : ℝ} {T : Set ℂ}
    (hR'_pos : 0 < R') (hR'_lt : R' < R₀) (hR₀_lt : R₀ < R₁) (hδ_pos : 0 < δ)
    (hR'_S : ∀ w ∈ finiteSingularValues (fun z ↦ f z - z_ref), ‖w‖ ≤ R')
    (hS_cl : closure (finiteSingularValues (fun z ↦ f z - z_ref)) ⊆ Metric.ball 0 R₀)
    (hT_conn : IsConnected T) (hT_unbdd : ¬ Bornology.IsBounded T)
    (hT_comp : ∀ z ∈ T, connectedComponentIn (meroExteriorPreimage (fun z ↦ f z - z_ref) R₁) z = T)
    (hdisj : Disjoint (Metric.ball z_ref δ) (meroExteriorPreimage (fun z ↦ f z - z_ref) R₁))
    (hT_spec : ∀ z ∈ T, poleMultiplicity f z = 0 ∧
      poleMultiplicity (fun w ↦ f w - z_ref) z = 0 ∧
      R₁ < ‖meroEval (fun w ↦ f w - z_ref) z‖) :
    let h : ℂ → ℂ := fun z ↦ f z - z_ref
    ∃ φ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ {w : ℂ | Real.log R' < w.re} ∧
      InjOn φ {w : ℂ | Real.log R₁ < w.re} ∧
      MapsTo φ {w : ℂ | Real.log R₁ < w.re} T ∧
      (∀ w : ℂ, Real.log R' < w.re →
        poleMultiplicity h (φ w) = 0 ∧ meroEval h (φ w) = Complex.exp w) ∧
      (∀ w : ℂ, Real.log R₁ < w.re →
        poleMultiplicity f (φ w) = 0 ∧ meroEval f (φ w) = z_ref + Complex.exp w) := by
  let h : ℂ → ℂ := fun z ↦ f z - z_ref
  have hhB : InClassB h := inClassB_sub_const hfB z_ref
  have hh : MeromorphicOn h Set.univ := hhB.meromorphicOn
  have hR₀_pos : 0 < R₀ := hR'_pos.trans hR'_lt
  have hR₁_pos : 0 < R₁ := hR₀_pos.trans hR₀_lt
  obtain ⟨z₀, hz₀T⟩ := hT_conn.nonempty
  obtain ⟨_, hz₀_np, hz₀_gt⟩ := hT_spec z₀ hz₀T
  let w₀ : ℂ := Complex.log (meroEval h z₀)
  have hw₀_re : Real.log R₁ < w₀.re := by
    simp only [w₀, Complex.log_re]; exact Real.log_lt_log hR₁_pos hz₀_gt
  have hζ₀_re : (-w₀).re < -Real.log R' := by
    simp only [Complex.neg_re, neg_lt_neg_iff]
    exact (Real.log_lt_log hR'_pos (hR'_lt.trans hR₀_lt)).trans hw₀_re
  obtain ⟨F, hF_an, hF_z₀, hF_spec, _, _⟩ :=
    exists_analyticOnNhd_halfPlane_inverse hh hR'_pos hR'_S hζ₀_re hz₀_np
      (by simp only [w₀, neg_neg]
          exact (Complex.exp_log (norm_ne_zero_iff.mp (hR₁_pos.trans hz₀_gt).ne')).symm)
  let H_plus : Set ℂ := {w : ℂ | Real.log R' < w.re}
  let H₁ : Set ℂ := {w : ℂ | Real.log R₁ < w.re}
  have hH_plus_open : IsOpen H_plus := isOpen_lt continuous_const Complex.continuous_re
  have hH₁_sub : H₁ ⊆ H_plus := fun w hw ↦
    (Real.log_lt_log hR'_pos (hR'_lt.trans hR₀_lt)).trans hw
  let φ : ℂ → ℂ := fun w ↦ F (-w)
  have hφ_an : AnalyticOnNhd ℂ φ H_plus :=
    analyticOnNhd_of_differentiableAt hH_plus_open fun w hw ↦
      (hF_an (-w) (by simp only [mem_ofPred, Complex.neg_re]; linarith [show Real.log R' < w.re from
        hw])).differentiableAt.comp w differentiableAt_id.neg
  have hφ_spec : ∀ w : ℂ, Real.log R' < w.re →
      poleMultiplicity h (φ w) = 0 ∧ meroEval h (φ w) = Complex.exp w := fun w hw ↦ by
    simpa only [φ, neg_neg] using hF_spec (-w) (by simp only [Complex.neg_re]; linarith)
  have hφ_maps : MapsTo φ H₁ T := by
    have hsub_T : φ '' H₁ ⊆ T := by
      rw [← hT_comp z₀ hz₀T]
      refine ((convex_halfSpace_re_gt (Real.log R₁)).isPreconnected.image φ
        (hφ_an.mono hH₁_sub).continuousOn).subset_connectedComponentIn ⟨w₀, hw₀_re, hF_z₀⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_meroExteriorPreimage_iff]; right
      rw [(hφ_spec w (hH₁_sub hw)).2, Complex.norm_exp, ← Real.exp_log hR₁_pos]
      exact Real.exp_lt_exp.mpr hw
    exact fun w hw ↦ hsub_T ⟨w, hw, rfl⟩
  have hφ_inj : InjOn φ H₁ := by
    intro w₁ hw₁ w₂ hw₂ hφ_eq
    by_contra hne
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      ((hφ_spec w₁ (hH₁_sub hw₁)).2.symm.trans (hφ_eq ▸ (hφ_spec w₂ (hH₁_sub hw₂)).2))
    have hk_ne : k ≠ 0 := fun h0 ↦ hne (by simpa [h0] using hk)
    let m : ℕ := k.natAbs
    have hm_pos : 0 < m := Int.natAbs_pos.mpr hk_ne
    let P : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
    obtain ⟨u₁, hu₁, hφ_shift_u₁⟩ : ∃ u₁ ∈ H₁, φ (u₁ + P) = φ u₁ := by
      rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
      · refine ⟨w₁, hw₁, ?_⟩
        have hk' : (k : ℂ) = -(m : ℂ) := by exact_mod_cast (by omega : k = -(m : ℤ))
        have hw₂_eq : w₁ + P = w₂ := by rw [hk, hk']; dsimp [P]; ring
        rw [hw₂_eq, hφ_eq]
      · refine ⟨w₂, hw₂, ?_⟩
        have hk' : (k : ℂ) = (m : ℂ) := by exact_mod_cast (by omega : k = (m : ℤ))
        have hw₁_eq : w₂ + P = w₁ := by rw [hk, hk']
        rw [hw₁_eq, hφ_eq]
    have hshift_H : ∀ w ∈ H_plus, w + P ∈ H_plus := fun w hw ↦ by
      simpa [H_plus, P] using hw
    have hφ_shift_an : AnalyticOnNhd ℂ (fun w ↦ φ (w + P)) H_plus :=
      analyticOnNhd_of_differentiableAt hH_plus_open fun w hw ↦
        DifferentiableAt.comp (g := φ) w (hφ_an _ (hshift_H w hw)).differentiableAt
          (differentiableAt_id.add_const P)
    have hφ_shift_eq : EqOn (fun w ↦ φ (w + P)) φ H_plus :=
      eqOn_halfPlane_of_meroEval_eq_exp hh hR'_pos hR'_S hφ_shift_an hφ_an
        (fun w hw ↦ by
          obtain ⟨hnp, hmeq⟩ := hφ_spec (w + P) (hshift_H w hw)
          exact ⟨hnp, hmeq.trans (by dsimp [P]; rw [Complex.exp_add,
            Complex.exp_nat_mul_two_pi_mul_I, mul_one])⟩)
        (fun w hw ↦ (hφ_spec w hw).2) (hH₁_sub hu₁) hφ_shift_u₁
    have hφ_per : ∀ (n : ℤ) (w : ℂ), Real.log R₁ < w.re → φ (w + (n : ℂ) * P) = φ w := fun n ↦
      Int.induction_on n (fun _ _ ↦ by simp)
        (fun n ih w hw ↦ by
          have hmem : w + (n : ℂ) * P ∈ H_plus := hH₁_sub (by simpa [H₁, P] using hw)
          calc φ (w + ((n + 1 : ℤ) : ℂ) * P) = φ ((w + (n : ℂ) * P) + P) := by
                congr 1; push_cast; ring
            _ = φ (w + (n : ℂ) * P) := hφ_shift_eq hmem
            _ = φ w := ih w hw)
        (fun n ih w hw ↦ by
          have hmem : w + ((-n - 1 : ℤ) : ℂ) * P ∈ H_plus := hH₁_sub (by simpa [H₁, P] using hw)
          calc φ (w + ((-n - 1 : ℤ) : ℂ) * P) = φ ((w + ((-n - 1 : ℤ) : ℂ) * P) + P) :=
                (hφ_shift_eq hmem).symm
            _ = φ (w + ((-n : ℤ) : ℂ) * P) := by congr 1; push_cast; ring
            _ = φ w := ih w hw)
    let r₁ : ℝ := R₁ ^ (-1 / (m : ℝ))
    have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos hR₁_pos _
    let ψ : ℂ → ℂ := fun u ↦ φ (-(m : ℂ) * Complex.log u)
    obtain ⟨hψ_diff, hψ_H₁⟩ :=
      differentiableOn_punctured_ball_of_periodic hR₁_pos hm_pos (hφ_an.mono hH₁_sub) hφ_per
    have hψ_maps : ∀ u ∈ Metric.ball (0 : ℂ) r₁ \ {0}, ψ u ∈ T := fun u hu ↦ hφ_maps (hψ_H₁ u hu)
    have hψ_spec : ∀ u ∈ Metric.ball (0 : ℂ) r₁ \ {0},
        poleMultiplicity h (ψ u) = 0 ∧ meroEval h (ψ u) = (u ^ m)⁻¹ := fun u hu ↦ by
      obtain ⟨hnp, hmeq⟩ := hφ_spec _ (hH₁_sub (hψ_H₁ u hu))
      exact ⟨hnp, hmeq.trans (by rw [neg_mul, Complex.exp_neg, Complex.exp_natCast_mul,
        Complex.exp_log hu.2])⟩
    have hψ_dist : ∀ u ∈ Metric.ball (0 : ℂ) r₁ \ {0}, δ ≤ ‖ψ u - z_ref‖ := fun u hu ↦ by
      have hW : ψ u ∈ meroExteriorPreimage h R₁ := by
        have h1 : ψ u ∈ connectedComponentIn (meroExteriorPreimage h R₁) (ψ u) := by
          rw [hT_comp (ψ u) (hψ_maps u hu)]; exact hψ_maps u hu
        exact connectedComponentIn_subset _ _ h1
      simpa [Metric.mem_ball, dist_eq_norm] using Set.disjoint_right.mp hdisj hW
    let g₀ : ℂ → ℂ := fun u ↦ (ψ u - z_ref)⁻¹
    have hg₀_diff : DifferentiableOn ℂ g₀ (Metric.ball (0 : ℂ) r₁ \ {0}) := fun u hu ↦
      ((hψ_diff u hu).sub (differentiableWithinAt_const z_ref)).inv
        (norm_ne_zero_iff.mp (hδ_pos.trans_le (hψ_dist u hu)).ne')
    have hg₀_bdd : BddAbove (norm ∘ g₀ '' (Metric.ball (0 : ℂ) r₁ \ {0})) := by
      refine ⟨δ⁻¹, ?_⟩; rintro _ ⟨u, hu, rfl⟩
      dsimp [g₀]; rw [norm_inv]; exact inv_anti₀ hδ_pos (hψ_dist u hu)
    let g : ℂ → ℂ := Function.update g₀ 0 (limUnder (𝓝[≠] 0) g₀)
    have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) r₁) :=
      (Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hr₁_pos)
        hg₀_diff hg₀_bdd).analyticOnNhd isOpen_ball
    have hg_eq : ∀ u ∈ Metric.ball (0 : ℂ) r₁ \ {0}, g u = (ψ u - z_ref)⁻¹ := fun u hu ↦
      Function.update_of_ne hu.2 _ g₀
    have hg_nc : ¬ ∀ᶠ u in 𝓝 (0 : ℂ), g u = g 0 := fun hconst ↦ by
      have hconst_all := hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball (0 : ℂ) r₁).isPreconnected (mem_ball_self hr₁_pos) hconst
      have hua : ((r₁ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r₁ \ {0} :=
        ⟨by rw [mem_ball_zero_iff, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]; linarith,
          Complex.ofReal_ne_zero.mpr (by positivity)⟩
      have hub : ((r₁ / 4 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r₁ \ {0} :=
        ⟨by rw [mem_ball_zero_iff, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]; linarith,
          Complex.ofReal_ne_zero.mpr (by positivity)⟩
      have hga_gb := (hconst_all hua.1).trans (hconst_all hub.1).symm
      rw [hg_eq _ hua, hg_eq _ hub] at hga_gb
      have hψab : ψ ((r₁ / 2 : ℝ) : ℂ) = ψ ((r₁ / 4 : ℝ) : ℂ) := by
        linear_combination inv_injective hga_gb
      have hpow_eq := inv_injective ((hψ_spec _ hua).2.symm.trans (hψab ▸ (hψ_spec _ hub).2))
      have hnorm_eq : (r₁ / 2) ^ m = (r₁ / 4) ^ m := by
        simpa [norm_pow, Complex.norm_real, abs_of_pos hr₁_pos] using congrArg norm hpow_eq
      linarith [(pow_left_inj₀ (by positivity) (by positivity) hm_pos.ne').mp hnorm_eq]
    by_cases hg0 : g 0 = 0
    · exact false_of_periodic_g_zero_eq hf_tr hfB.meromorphicOn hr₁_pos hm_pos hg_an hg0 hg_nc
        hψ_spec hg_eq
    · exact false_of_periodic_g_zero_ne hhB hR₀_pos hS_cl hR₀_lt.le hr₁_pos hm_pos hT_unbdd
        hT_comp (hg_an 0 (mem_ball_self hr₁_pos)).continuousAt hg0 hψ_maps hψ_spec hg_eq
  refine ⟨φ, hφ_an, hφ_inj, hφ_maps, hφ_spec, fun w hw ↦ ?_⟩
  have hnp_f := (hT_spec (φ w) (hφ_maps hw)).1
  have h1 := (hφ_spec w (hH₁_sub hw)).2
  dsimp [h] at h1; rw [meroEval_sub_const hfB.meromorphicOn z_ref hnp_f] at h1
  exact ⟨hnp_f, by linear_combination h1⟩

/-- **Holomorphic logarithmic lift on a right half-plane.** Given an analytic injective map `φ` on
`H := {w : ℂ | a < w.re}` avoiding `Metric.ball z_ref δ` (`δ > 0`), there exists an analytic
injective map `G` on `H` satisfying `z_ref + Complex.exp (G w) = φ w`, `δ ≤ Real.exp (G w).re`,
and pairwise `2πi`-translate disjointness: `G w₁ = G w₂ + k * (2 * π * I) → w₁ = w₂ ∧ k = 0`. -/
theorem exists_logarithmicTract_lift {φ : ℂ → ℂ} {z_ref : ℂ} {a δ : ℝ}
    (hδ_pos : 0 < δ) (hφ_an : AnalyticOnNhd ℂ φ {w : ℂ | a < w.re})
    (hφ_inj : InjOn φ {w : ℂ | a < w.re})
    (hφ_dist : ∀ w : ℂ, a < w.re → δ ≤ ‖φ w - z_ref‖) :
    ∃ G : ℂ → ℂ,
      AnalyticOnNhd ℂ G {w : ℂ | a < w.re} ∧
      InjOn G {w : ℂ | a < w.re} ∧
      (∀ w : ℂ, a < w.re → z_ref + Complex.exp (G w) = φ w) ∧
      (∀ w : ℂ, a < w.re → δ ≤ Real.exp (G w).re) ∧
      (∀ w₁ w₂ : ℂ, a < w₁.re → a < w₂.re → ∀ k : ℤ,
        G w₁ = G w₂ + (k : ℂ) * (2 * Real.pi * Complex.I) → w₁ = w₂ ∧ k = 0) := by
  let H : Set ℂ := {w : ℂ | a < w.re}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_sc : IsSimplyConnected H := by
    have : ContractibleSpace H :=
      (convex_halfSpace_re_gt a).contractibleSpace ⟨((a + 1 : ℝ) : ℂ), by simp⟩
    exact SimplyConnectedSpace.ofContractible H
  have h0_notMem : (0 : ℂ) ∉ (fun w ↦ φ w - z_ref) '' H := by
    rintro ⟨w, hw, hw0⟩
    dsimp only at hw0
    have h1 := hφ_dist w hw; rw [hw0, norm_zero] at h1; linarith
  obtain ⟨G, hG_diff, hG_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hH_sc hH_open
    (hφ_an.differentiableOn.sub (differentiableOn_const z_ref)) h0_notMem
  have hG_φ : ∀ w : ℂ, a < w.re → z_ref + Complex.exp (G w) = φ w := fun w hw ↦ by
    have h1 : Complex.exp (G w) = φ w - z_ref := hG_exp hw; linear_combination h1
  have hG_disj : ∀ w₁ w₂ : ℂ, a < w₁.re → a < w₂.re → ∀ k : ℤ,
      G w₁ = G w₂ + (k : ℂ) * (2 * Real.pi * Complex.I) → w₁ = w₂ ∧ k = 0 := by
    intro w₁ w₂ hw₁ hw₂ k heq
    have hw_eq : w₁ = w₂ := hφ_inj hw₁ hw₂ <| by
      rw [← hG_φ w₁ hw₁, ← hG_φ w₂ hw₂, heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
        mul_one]
    subst hw_eq
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact ⟨rfl, Int.cast_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -heq)).resolve_right
      h2piI)⟩
  refine ⟨G, hG_diff.analyticOnNhd hH_open,
    fun w₁ hw₁ w₂ hw₂ heq ↦ (hG_disj w₁ w₂ hw₁ hw₂ 0 (by simpa using heq)).1,
    hG_φ, fun w hw ↦ ?_, hG_disj⟩
  have h1 := hφ_dist w hw
  rwa [← hG_φ w hw, add_sub_cancel_left, Complex.norm_exp] at h1

end HalfPlaneAndLift

/-! ### Section 3: Subharmonic Poisson Estimate and Finite-Order Growth Lower Bound -/

section SubharmonicPoissonGrowth

/-- **Global subharmonicity of the logarithmic tract potential.** Let `h` be meromorphic on `ℂ`,
`R₁ > 0`, and let `T` be an open pole-free connected component of `meroExteriorPreimage h R₁`.
Then `T.indicator (fun z ↦ Real.log (‖meroEval h z‖ / R₁))` is globally subharmonic and
nonnegative on `ℂ`. -/
theorem subharmonicOn_log_norm_tract_indicator {h : ℂ → ℂ} (hh : MeromorphicOn h Set.univ)
    {R₁ : ℝ} (hR₁ : 0 < R₁) {T : Set ℂ} (hT_open : IsOpen T)
    (hT_comp : ∀ z ∈ T, connectedComponentIn (meroExteriorPreimage h R₁) z = T)
    (hT_spec : ∀ z ∈ T, poleMultiplicity h z = 0 ∧ R₁ < ‖meroEval h z‖) :
    let u : ℂ → ℝ := T.indicator (fun z ↦ Real.log (‖meroEval h z‖ / R₁))
    TauCeti.SubharmonicOn u Set.univ ∧ ∀ z : ℂ, 0 ≤ u z := by
  let u : ℂ → ℝ := T.indicator (fun z ↦ Real.log (‖meroEval h z‖ / R₁))
  have hu_nn : ∀ z : ℂ, 0 ≤ u z := fun z ↦ Set.indicator_nonneg
    (fun z hzT ↦ Real.log_nonneg ((one_le_div hR₁).mpr (hT_spec z hzT).2.le)) z
  have hcl_inter_W : closure T ∩ meroExteriorPreimage h R₁ ⊆ T := by
    rintro z ⟨hz_cl, hz_W⟩
    obtain ⟨ε, hε_pos, hε_W⟩ := Metric.isOpen_iff.mp (isOpen_meroExteriorPreimage hh R₁) z hz_W
    obtain ⟨y, hy_T, hy_dist⟩ := Metric.mem_closure_iff.mp hz_cl ε hε_pos
    have hball_sub : Metric.ball z ε ⊆ T := by
      rw [← hT_comp y hy_T]
      exact (convex_ball z ε).isPreconnected.subset_connectedComponentIn
        (by simpa [Metric.mem_ball, dist_comm] using hy_dist) hε_W
    exact hball_sub (mem_ball_self hε_pos)
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun z ↦ by
    by_cases hzT : z ∈ T
    · exact ((((analyticAt_meroEval (hT_spec z hzT).1).continuousAt.norm).div_const R₁).log
        (div_pos (hR₁.trans (hT_spec z hzT).2) hR₁).ne').congr
        (Filter.eventually_of_mem (hT_open.mem_nhds hzT) fun w hw ↦
          (Set.indicator_of_mem hw (fun y ↦ Real.log (‖meroEval h y‖ / R₁))).symm)
    · by_cases hzcl : z ∈ closure T
      · have hz_notW : z ∉ meroExteriorPreimage h R₁ := fun hzW ↦ hzT (hcl_inter_W ⟨hzcl, hzW⟩)
        have hnp_z : poleMultiplicity h z = 0 := by_contra fun hne ↦
          hz_notW (mem_meroExteriorPreimage_iff.mpr (Or.inl (Nat.pos_of_ne_zero hne)))
        have hle_R₁ : ‖meroEval h z‖ ≤ R₁ :=
          not_lt.mp fun hgt ↦ hz_notW (mem_meroExteriorPreimage_iff.mpr (Or.inr hgt))
        have hge_R₁ : R₁ ≤ ‖meroEval h z‖ := by_contra fun hlt ↦ by
          obtain ⟨ε, hε_pos, hε_lt⟩ := Metric.eventually_nhds_iff_ball.mp
            ((analyticAt_meroEval hnp_z).continuousAt.norm (Iio_mem_nhds (not_le.mp hlt)))
          obtain ⟨y, hy_T, hy_dist⟩ := Metric.mem_closure_iff.mp hzcl ε hε_pos
          exact (hT_spec y hy_T).2.not_gt
            (hε_lt y (by simpa [Metric.mem_ball, dist_comm] using hy_dist))
        have hnorm_eq : ‖meroEval h z‖ = R₁ := le_antisymm hle_R₁ hge_R₁
        have hlog_cont : ContinuousAt (fun w ↦ Real.log (‖meroEval h w‖ / R₁)) z :=
          (((analyticAt_meroEval hnp_z).continuousAt.norm).div_const R₁).log
            (by rw [hnorm_eq, div_self hR₁.ne']; exact one_ne_zero)
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hlog_cont ε hε
        refine ⟨δ, hδ_pos, fun w hw ↦ ?_⟩
        have hdist_log : |Real.log (‖meroEval h w‖ / R₁)| < ε := by
          simpa [Real.dist_eq, hnorm_eq, div_self hR₁.ne'] using hδ hw
        rw [Real.dist_eq, show u z = 0 from Set.indicator_of_notMem hzT _, sub_zero]
        by_cases hwT : w ∈ T
        · rwa [show u w = Real.log (‖meroEval h w‖ / R₁) from Set.indicator_of_mem hwT _]
        · simpa [show u w = 0 from Set.indicator_of_notMem hwT _] using hε
      · exact continuousAt_const.congr
          (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hzcl) fun w hw ↦
            (Set.indicator_of_notMem (fun hwT ↦ hw (subset_closure hwT)) _).symm)
  have hu_harm_T : HarmonicOnNhd u T := fun z hzT ↦ by
    have hlog_harm : HarmonicAt (fun w ↦ Real.log ‖meroEval h w‖ - Real.log R₁) z :=
      ((analyticAt_meroEval (hT_spec z hzT).1).harmonicAt_log_norm
        (norm_ne_zero_iff.mp (hR₁.trans (hT_spec z hzT).2).ne')).sub (harmonicAt_const _)
    exact (harmonicAt_congr_nhds (Filter.eventually_of_mem (hT_open.mem_nhds hzT) fun w hw ↦ by
      dsimp [u]
      rw [Set.indicator_of_mem hw, Real.log_div (hR₁.trans (hT_spec w hw).2).ne' hR₁.ne'])).mpr
      hlog_harm
  refine ⟨⟨hu_cont.continuousOn, fun z _ ↦ ?_⟩, hu_nn⟩
  by_cases hzT : z ∈ T
  · exact hu_harm_T.subharmonicOn.frequently_le_setAverage z hzT
  · exact Filter.Eventually.frequently <| Filter.eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ by
      rw [Set.indicator_of_notMem hzT]
      exact MeasureTheory.average_nonneg hu_nn

/-- **Planar Poisson upper bound for global nonnegative subharmonic functions.** If `u : ℂ → ℝ` is
globally subharmonic and nonnegative on `ℂ`, then for every `z : ℂ` and every `R > ‖z‖`,
`u z ≤ ((R + ‖z‖) / (R - ‖z‖)) * Real.circleAverage u 0 R`. -/
theorem le_mul_circleAverage_of_subharmonicOn_univ {u : ℂ → ℝ}
    (hu : TauCeti.SubharmonicOn u Set.univ) (hu_nn : ∀ z : ℂ, 0 ≤ u z) {z : ℂ} {R : ℝ}
    (hzR : ‖z‖ < R) :
    u z ≤ (R + ‖z‖) / (R - ‖z‖) * Real.circleAverage u 0 R := by
  classical
  have hR_pos : 0 < R := (norm_nonneg z).trans_lt hzR
  have habsR : |R| = R := abs_of_pos hR_pos
  have hu_cont : Continuous u := continuousOn_univ.mp hu.continuousOn
  have hu_int : CircleIntegrable u 0 R := hu_cont.continuousOn.circleIntegrable'
  let H : ℂ → ℝ := fun w ↦ if w ∈ Metric.ball (0 : ℂ) R then
    TauCeti.planarPoissonIntegral u 0 R w else u w
  have hH_harm : HarmonicOnNhd H (Metric.ball 0 R) := fun w hw ↦ by
    have hh_poi := TauCeti.harmonicOnNhd_planarPoissonIntegral hu_int w
      (by rw [habsR]; exact Set.disjoint_right.mp sphere_disjoint_ball hw)
    exact (harmonicAt_congr_nhds
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun y hy ↦ by
        simp only [H, hy, ↓reduceIte])).mpr hh_poi
  have hH_cont : ContinuousOn H (Metric.closedBall 0 R) := fun w hw ↦ by
    rcases (mem_closedBall_zero_iff.mp hw).lt_or_eq with hlt | heq
    · exact (hH_harm w (mem_ball_zero_iff.mpr hlt)).1.continuousAt.continuousWithinAt
    · have hwS : w ∈ Metric.sphere (0 : ℂ) R := mem_sphere_zero_iff_norm.mpr heq
      have hw_notB : w ∉ Metric.ball (0 : ℂ) R := Set.disjoint_left.mp sphere_disjoint_ball hwS
      have hHw : H w = u w := by simp only [H, hw_notB, ↓reduceIte]
      have hunion : Metric.closedBall (0 : ℂ) R = Metric.ball 0 R ∪ Metric.sphere 0 R := by
        ext y
        simp only [mem_closedBall_zero_iff, mem_union, mem_ball_zero_iff, mem_sphere_zero_iff_norm,
          le_iff_lt_or_eq]
      rw [hunion, continuousWithinAt_union]
      refine ⟨?_, ?_⟩
      · have ht := TauCeti.tendsto_planarPoissonIntegral (c := (0 : ℂ)) (R := R)
          hu_cont.continuousOn (by rwa [habsR])
        rw [habsR] at ht; rw [ContinuousWithinAt, hHw]
        exact ht.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
          simp only [H, hy, ↓reduceIte])
      · rw [ContinuousWithinAt, hHw]
        exact (hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
            have hy_notB : y ∉ Metric.ball (0 : ℂ) R := Set.disjoint_left.mp sphere_disjoint_ball hy
            simp only [H, hy_notB, ↓reduceIte])
  have hzB : z ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr hzR
  have huz_le_H : u z ≤ TauCeti.planarPoissonIntegral u 0 R z := by
    have h1 := (hu.mono (subset_univ _)).le_of_le_sphere hu_cont.continuousOn hH_harm hH_cont
      (fun x hx ↦ by
        have hx_notB : x ∉ Metric.ball (0 : ℂ) R := Set.disjoint_left.mp sphere_disjoint_ball hx
        simp only [H, hx_notB, ↓reduceIte]; exact le_rfl)
      z (ball_subset_closedBall hzB)
    simp only [H, hzB, ↓reduceIte] at h1
    exact h1
  have hsmul_int : CircleIntegrable (poissonKernel 0 z • u) 0 R :=
    hu_int.continuousOn_smul (TauCeti.continuousOn_poissonKernel
      (by rw [habsR]; exact Set.disjoint_right.mp sphere_disjoint_ball hzB))
  have havg_smul : Real.circleAverage (fun y ↦ (R + ‖z‖) / (R - ‖z‖) * u y) 0 R =
      (R + ‖z‖) / (R - ‖z‖) * Real.circleAverage u 0 R := by
    simpa [smul_eq_mul] using
      Real.circleAverage_fun_smul (a := (R + ‖z‖) / (R - ‖z‖)) (f := u) (c := 0) (R := R)
  refine huz_le_H.trans ?_
  rw [TauCeti.planarPoissonIntegral_def, ← havg_smul]
  refine Real.circleAverage_mono hsmul_int (hu_int.const_mul _) fun y hy ↦ ?_
  have hK_le : poissonKernel 0 z y ≤ (R + ‖z‖) / (R - ‖z‖) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    simpa [herglotzRieszKernel_def] using re_herglotzRieszKernel_le (by rwa [habsR] at hy) hzB
  exact mul_le_mul_of_nonneg_right hK_le (hu_nn y)

/-- **Finite-order subharmonic growth lower bound on the logarithmic lift.** For `f ∈ B` of finite
Nevanlinna order and a logarithmic lift `G` mapping `H₁ = {w | Real.log R₁ < w.re}` (`R₁ > 2`)
into a pole-free open connected component `T` of `meroExteriorPreimage (fun z ↦ f z - z_ref) R₁`
with `δ ≤ Real.exp (G w).re`, there exist `A ≥ 1`, `C > 0`, and `W₀ > max (Real.log R₁) 1` such
that `Real.log (w.re / C) / A ≤ (G w).re` for all `w` with `W₀ ≤ w.re`. -/
theorem exists_re_logarithmicTract_lower_bound {f : ℂ → ℂ}
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f) (hfB : InClassB f)
    {z_ref : ℂ} {R₁ δ : ℝ} {T : Set ℂ} {G : ℂ → ℂ}
    (hR₁_gt2 : 2 < R₁) (hδ_pos : 0 < δ) (hT_open : IsOpen T)
    (hT_comp : ∀ z ∈ T, connectedComponentIn (meroExteriorPreimage (fun z ↦ f z - z_ref) R₁) z = T)
    (hT_spec : ∀ z ∈ T, poleMultiplicity f z = 0 ∧
      poleMultiplicity (fun w ↦ f w - z_ref) z = 0 ∧
      R₁ < ‖meroEval (fun w ↦ f w - z_ref) z‖)
    (hG_maps : ∀ w : ℂ, Real.log R₁ < w.re → z_ref + Complex.exp (G w) ∈ T)
    (hG_eq : ∀ w : ℂ, Real.log R₁ < w.re →
      meroEval f (z_ref + Complex.exp (G w)) = z_ref + Complex.exp w)
    (hG_delta : ∀ w : ℂ, Real.log R₁ < w.re → δ ≤ Real.exp (G w).re) :
    ∃ (A C W₀ : ℝ), 1 ≤ A ∧ 0 < C ∧ max (Real.log R₁) 1 < W₀ ∧
      ∀ w : ℂ, W₀ ≤ w.re → Real.log (w.re / C) / A ≤ (G w).re := by
  let h : ℂ → ℂ := fun z ↦ f z - z_ref
  have hh := meromorphicOn_sub_const hfB.meromorphicOn z_ref
  have hR₁_pos : 0 < R₁ := by linarith
  have hR₁_gt1 : 1 < R₁ := by linarith
  obtain ⟨σ, hσ_nn, hσ_ord⟩ := (isFiniteNevanlinnaOrder_def f).mp hf_ord
  let A : ℝ := σ + 1
  have hA_ge1 : 1 ≤ A := by dsimp [A]; linarith
  have hA_pos : 0 < A := by linarith
  obtain ⟨M, hM_pos, hM_bigO⟩ := (hasOrderLE_iff.mp hσ_ord A (by dsimp [A]; linarith)).exists_pos
  obtain ⟨R_raw, hR_raw⟩ := Filter.eventually_atTop.mp hM_bigO.bound
  let R_ord : ℝ := max 1 R_raw
  have hR_ord_ge1 : 1 ≤ R_ord := le_max_left _ _
  have hchar_bdd : ∀ r : ℝ, R_ord ≤ r → characteristic f ⊤ r ≤ M * r ^ A := fun r hr ↦ by
    have hr1 : 1 ≤ r := hR_ord_ge1.trans hr
    have hb := hR_raw r ((le_max_right 1 R_raw).trans hr)
    rwa [Real.norm_of_nonneg (characteristic_nonneg hr1),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hr1).le A)] at hb
  let u : ℂ → ℝ := T.indicator (fun z ↦ Real.log (‖meroEval h z‖ / R₁))
  obtain ⟨hu_sub, hu_nn⟩ := subharmonicOn_log_norm_tract_indicator hh hR₁_pos hT_open hT_comp
    (fun z hz ↦ ⟨(hT_spec z hz).2.1, (hT_spec z hz).2.2⟩)
  let c_ref : ℝ := Real.log 2 + posLog ‖z_ref‖
  have hcref_nn : 0 ≤ c_ref := add_nonneg (Real.log_nonneg one_le_two) posLog_nonneg
  have hu_le_posLog : ∀ y : ℂ, u y ≤ posLog ‖meroEval f y‖ + c_ref := fun y ↦ by
    by_cases hyT : y ∈ T
    · rw [show u y = Real.log (‖meroEval h y‖ / R₁) from Set.indicator_of_mem hyT _]
      obtain ⟨hnp_f, _, hgt_R₁⟩ := hT_spec y hyT
      have hdiv_le : ‖meroEval h y‖ / R₁ ≤ ‖meroEval f y‖ + ‖z_ref‖ :=
        (div_le_self (norm_nonneg _) hR₁_gt1.le).trans <| by
          dsimp [h]; rw [meroEval_sub_const hfB.meromorphicOn z_ref hnp_f]; exact norm_sub_le _ _
      have hgt1 : 1 < ‖meroEval h y‖ / R₁ := (one_lt_div hR₁_pos).mpr hgt_R₁
      have hlog_le : Real.log (‖meroEval h y‖ / R₁) ≤ posLog (‖meroEval f y‖ + ‖z_ref‖) := by
        rw [← posLog_eq_log (by rw [abs_of_pos (zero_lt_one.trans hgt1)]; exact hgt1.le)]
        exact posLog_le_posLog (by linarith) hdiv_le
      dsimp [c_ref]; linarith [Real.posLog_add (x := ‖meroEval f y‖) (y := ‖z_ref‖)]
    · rw [show u y = 0 from Set.indicator_of_notMem hyT _]
      linarith [posLog_nonneg (x := ‖meroEval f y‖)]
  have hcod : f =ᶠ[Filter.codiscrete ℂ] meroEval f := by
    rw [meroEval_def]; exact toMeromorphicNFOn_eqOn_codiscrete hfB.meromorphicOn
  have havg_le_char : ∀ r : ℝ, 1 ≤ r →
      Real.circleAverage u 0 r ≤ characteristic f ⊤ r + c_ref := fun r hr1 ↦ by
    have hu_int : CircleIntegrable u 0 r :=
      (continuousOn_univ.mp hu_sub.continuousOn).continuousOn.circleIntegrable'
    have hm_eval : Meromorphic (meroEval f) := fun z ↦
      (meromorphicNFOn_meroEval f).meromorphicOn z (mem_univ z)
    have hf_int : CircleIntegrable (fun y ↦ posLog ‖meroEval f y‖) 0 r :=
      hm_eval.meromorphicOn.circleIntegrable_posLog_norm
    have hmono := Real.circleAverage_mono hu_int (hf_int.add continuousOn_const.circleIntegrable')
      fun y _ ↦ hu_le_posLog y
    rw [Real.circleAverage_add hf_int continuousOn_const.circleIntegrable',
      Real.circleAverage_const] at hmono
    have hchar_eq : characteristic f ⊤ r = proximity (meroEval f) ⊤ r + logCounting f ⊤ r := by
      rw [characteristic_congr_codiscrete hcod (zero_lt_one.trans_le hr1).ne']
      change proximity (meroEval f) ⊤ r + logCounting (meroEval f) ⊤ r = _
      rw [logCounting_congr_codiscrete hcod]
    rw [← proximity_top] at hmono
    linarith [logCounting_nonneg (f := f) (e := ⊤) hr1]
  let M₁ : ℝ := 3 * (M + c_ref)
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; linarith
  let K₀ : ℝ := 2 * ((‖z_ref‖ + R_ord) / δ + 1)
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  let C : ℝ := 2 * M₁ * K₀ ^ A
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let W₀ : ℝ := max (2 * Real.log R₁) 2
  have hlogR₁_pos : 0 < Real.log R₁ := Real.log_pos hR₁_gt1
  have hW₀_gt : max (Real.log R₁) 1 < W₀ := by
    dsimp [W₀]; rw [max_lt_iff]
    exact ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
      lt_of_lt_of_le one_lt_two (le_max_right _ _)⟩
  refine ⟨A, C, W₀, hA_ge1, hC_pos, hW₀_gt, fun w hw ↦ ?_⟩
  have hw_H₁ : Real.log R₁ < w.re := ((le_max_left _ _).trans_lt hW₀_gt).trans_le hw
  let z : ℂ := z_ref + Complex.exp (G w)
  have hzT : z ∈ T := hG_maps w hw_H₁
  have hhz_eq : meroEval h z = Complex.exp w := by
    dsimp [h]
    rw [meroEval_sub_const hfB.meromorphicOn z_ref (hT_spec z hzT).1, hG_eq w hw_H₁]; ring
  have huz_eq : u z = w.re - Real.log R₁ := by
    dsimp [u]; rw [Set.indicator_of_mem hzT, hhz_eq, Complex.norm_exp,
      Real.log_div (Real.exp_pos _).ne' hR₁_pos.ne', Real.log_exp]
  let R : ℝ := 2 * (‖z_ref‖ + Real.exp (G w).re + R_ord)
  have hR_ge_ord : R_ord ≤ R := by dsimp [R]; linarith [norm_nonneg z_ref, Real.exp_pos (G w).re]
  have hR_ge1 : 1 ≤ R := hR_ord_ge1.trans hR_ge_ord
  have hz_lt_half : ‖z‖ < R / 2 := by
    have htri : ‖z‖ ≤ ‖z_ref‖ + Real.exp (G w).re := by
      dsimp [z]; simpa [Complex.norm_exp] using norm_add_le z_ref (Complex.exp (G w))
    dsimp [R]; linarith
  have huz_le_M₁ : w.re - Real.log R₁ ≤ M₁ * R ^ A := by
    have hpoi := le_mul_circleAverage_of_subharmonicOn_univ hu_sub hu_nn (by linarith : ‖z‖ < R)
    have hfac : (R + ‖z‖) / (R - ‖z‖) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have havg_nn : 0 ≤ Real.circleAverage u 0 R :=
      Real.circleAverage_nonneg_of_nonneg fun y _ ↦ hu_nn y
    have h3 : u z ≤ 3 * (characteristic f ⊤ R + c_ref) :=
      hpoi.trans ((mul_le_mul_of_nonneg_right hfac havg_nn).trans
        (mul_le_mul_of_nonneg_left (havg_le_char R hR_ge1) (by norm_num)))
    rw [← huz_eq]; dsimp [M₁]
    nlinarith [hchar_bdd R hR_ge_ord, Real.one_le_rpow hR_ge1 hA_pos.le]
  have hR_le_K₀ : R ≤ K₀ * Real.exp (G w).re := by
    have hterm : ‖z_ref‖ + R_ord ≤ (‖z_ref‖ + R_ord) / δ * Real.exp (G w).re := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
      exact mul_le_mul_of_nonneg_left (hG_delta w hw_H₁) (by positivity)
    dsimp [R, K₀]; linarith
  have hRA_le : R ^ A ≤ K₀ ^ A * Real.exp (A * (G w).re) := by
    calc R ^ A ≤ (K₀ * Real.exp (G w).re) ^ A :=
          Real.rpow_le_rpow (zero_lt_one.trans_le hR_ge1).le hR_le_K₀ hA_pos.le
      _ = K₀ ^ A * (Real.exp (G w).re) ^ A := Real.mul_rpow hK₀_pos.le (Real.exp_pos _).le
      _ = K₀ ^ A * Real.exp (A * (G w).re) := by rw [← Real.exp_mul, mul_comm (G w).re A]
  have hquot_le : w.re / C ≤ Real.exp (A * (G w).re) := by
    rw [div_le_iff₀ hC_pos]
    have hhalf : w.re / 2 ≤ w.re - Real.log R₁ := by linarith [(le_max_left _ _).trans hw]
    have h1 := hhalf.trans (huz_le_M₁.trans (mul_le_mul_of_nonneg_left hRA_le hM₁_pos.le))
    dsimp [C]; linarith
  have hlog_le : Real.log (w.re / C) ≤ A * (G w).re := by
    simpa [Real.log_exp] using Real.log_le_log (div_pos (hlogR₁_pos.trans hw_H₁) hC_pos) hquot_le
  exact (div_le_iff₀' hA_pos).mpr hlog_le

end SubharmonicPoissonGrowth

/-! ### Section 4: Rescaled Koebe Distortion and Upper Bounds on the Logarithmic Lift -/

section KoebeBounds

private lemma isSchlicht_rescaled_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball c R)) (hf_inj : InjOn f (Metric.ball c R)) :
    Complex.IsSchlicht (fun ξ ↦ (f (c + (R : ℂ) * ξ) - f c) / ((R : ℂ) * deriv f c)) := by
  have hd_ne := TauCeti.deriv_ne_zero_of_injOn hf_diff isOpen_ball hf_inj (mem_ball_self hR)
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let α : ℂ := (R : ℂ) * deriv f c
  have hα_ne : α ≠ 0 := mul_ne_zero hR_ne hd_ne
  have hmaps : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, c + (R : ℂ) * ξ ∈ Metric.ball c R := fun ξ hξ ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    nlinarith [mem_ball_zero_iff.mp hξ]
  have hhd0 : HasDerivAt (fun ξ : ℂ ↦ (f (c + (R : ℂ) * ξ) - f c) / α) 1 0 := by
    have hd_in : HasDerivAt (fun ξ : ℂ ↦ c + (R : ℂ) * ξ) (R : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)).const_add c
    have hd_f : HasDerivAt f (deriv f c) (c + (R : ℂ) * 0) := by
      rw [mul_zero, add_zero]
      exact (hf_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt
    exact (((hd_f.comp 0 hd_in).sub_const (f c)).div_const α).congr_deriv
      (by dsimp [α]; rw [mul_comm (deriv f c)]; exact div_self hα_ne)
  refine Complex.isSchlicht_iff.mpr ⟨fun ξ hξ ↦ ?_, fun ξ₁ hξ₁ ξ₂ hξ₂ heq ↦ ?_, by simp, hhd0.deriv⟩
  · exact (((hf_diff.differentiableAt (isOpen_ball.mem_nhds (hmaps ξ hξ))).comp ξ
      ((differentiableAt_id.const_mul (R : ℂ)).const_add c)).sub_const (f c)).div_const
      α |>.differentiableWithinAt
  · exact mul_left_cancel₀ hR_ne (add_left_cancel (hf_inj (hmaps ξ₁ hξ₁) (hmaps ξ₂ hξ₂)
      (sub_left_inj.mp ((div_left_inj₀ hα_ne).mp heq))))

/-- **Rescaled Koebe One-Quarter Theorem on `Metric.ball c R`.** If `f` is complex differentiable
and injective on `Metric.ball c R` (`R > 0`), then
`Metric.ball (f c) (R * ‖deriv f c‖ / 4) ⊆ f '' Metric.ball c R`. -/
theorem ball_subset_image_ball_of_injOn {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball c R)) (hf_inj : InjOn f (Metric.ball c R)) :
    Metric.ball (f c) (R * ‖deriv f c‖ / 4) ⊆ f '' Metric.ball c R := by
  have hd_ne := TauCeti.deriv_ne_zero_of_injOn hf_diff isOpen_ball hf_inj (mem_ball_self hR)
  let α : ℂ := (R : ℂ) * deriv f c
  have hα_norm : ‖α‖ = R * ‖deriv f c‖ := by
    dsimp [α]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hα_pos : 0 < ‖α‖ := hα_norm ▸ mul_pos hR (norm_pos_iff.mpr hd_ne)
  intro w hw
  have hw_ball : (w - f c) / α ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    rw [mem_ball_zero_iff, norm_div, hα_norm, div_lt_iff₀ (hα_norm ▸ hα_pos)]
    have hwc : ‖w - f c‖ < R * ‖deriv f c‖ / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    linarith
  obtain ⟨ξ, hξ, hξ_eq⟩ := Complex.ball_one_fourth_subset_image_of_isSchlicht
    (isSchlicht_rescaled_ball hR hf_diff hf_inj) hw_ball
  refine ⟨c + (R : ℂ) * ξ, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    nlinarith [mem_ball_zero_iff.mp hξ]
  · have h1 := (div_left_inj₀ (norm_ne_zero_iff.mp hα_pos.ne')).mp hξ_eq; linear_combination h1

/-- **Rescaled Koebe Derivative Distortion Theorem on `Metric.ball c R`.** For `f` complex
differentiable and injective on `Metric.ball c R` (`R > 0`) and any `z ∈ Metric.ball c R`, setting
`ρ := ‖z - c‖ / R`, one has
`(1 - ρ) / (1 + ρ) ^ 3 * ‖deriv f c‖ ≤ ‖deriv f z‖ ≤ (1 + ρ) / (1 - ρ) ^ 3 * ‖deriv f c‖`. -/
theorem norm_deriv_bounds_on_ball_of_injOn {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball c R)) (hf_inj : InjOn f (Metric.ball c R))
    {z : ℂ} (hz : z ∈ Metric.ball c R) :
    let ρ := ‖z - c‖ / R
    (1 - ρ) / (1 + ρ) ^ 3 * ‖deriv f c‖ ≤ ‖deriv f z‖ ∧
      ‖deriv f z‖ ≤ (1 + ρ) / (1 - ρ) ^ 3 * ‖deriv f c‖ := by
  have hd_ne := TauCeti.deriv_ne_zero_of_injOn hf_diff isOpen_ball hf_inj (mem_ball_self hR)
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let ξ : ℂ := (z - c) / (R : ℂ)
  have hξ_norm : ‖ξ‖ = ‖z - c‖ / R := by
    dsimp [ξ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hξ_ball : ξ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hξ_norm, div_lt_one hR]
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hmul : c + (R : ℂ) * ξ = z := by dsimp [ξ]; rw [mul_div_cancel₀ _ hR_ne, add_sub_cancel]
  let g : ℂ → ℂ := fun w ↦ (f (c + (R : ℂ) * w) - f c) / ((R : ℂ) * deriv f c)
  have hdg : deriv g ξ = deriv f z / deriv f c := by
    have hd_in : HasDerivAt (fun w : ℂ ↦ c + (R : ℂ) * w) (R : ℂ) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul (R : ℂ)).const_add c
    have hd_f : HasDerivAt f (deriv f z) (c + (R : ℂ) * ξ) := by
      rw [hmul]; exact (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd_tot : HasDerivAt g (deriv f z * (R : ℂ) / ((R : ℂ) * deriv f c)) ξ :=
      ((hd_f.comp ξ hd_in).sub_const (f c)).div_const ((R : ℂ) * deriv f c)
    rw [hd_tot.deriv]; field_simp [hR_ne, hd_ne]
  have hbounds := Complex.norm_deriv_bounds_of_isSchlicht
    (isSchlicht_rescaled_ball hR hf_diff hf_inj) hξ_ball
  change (1 - ‖ξ‖) / (1 + ‖ξ‖) ^ 3 ≤ ‖deriv g ξ‖ ∧
    ‖deriv g ξ‖ ≤ (1 + ‖ξ‖) / (1 - ‖ξ‖) ^ 3 at hbounds
  rw [hξ_norm, hdg, norm_div] at hbounds
  have hdc_pos : 0 < ‖deriv f c‖ := norm_pos_iff.mpr hd_ne
  exact ⟨(le_div_iff₀ hdc_pos).mp hbounds.1, (div_le_iff₀ hdc_pos).mp hbounds.2⟩

/-- **Uniform Koebe derivative distortion on a concentric disk `ball c r ⊆ ball c R`.** For
`0 ≤ r < R`, `f` complex differentiable and injective on `Metric.ball c R`, and
`z ∈ Metric.ball c r`, `(1 - r / R) / (1 + r / R) ^ 3 * ‖deriv f c‖ ≤ ‖deriv f z‖` and
`‖deriv f z‖ ≤ (1 + r / R) / (1 - r / R) ^ 3 * ‖deriv f c‖`. -/
theorem norm_deriv_bounds_on_concentric_ball_of_injOn {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hf_diff : DifferentiableOn ℂ f (Metric.ball c R))
    (hf_inj : InjOn f (Metric.ball c R)) {z : ℂ} (hz : z ∈ Metric.ball c r) :
    (1 - r / R) / (1 + r / R) ^ 3 * ‖deriv f c‖ ≤ ‖deriv f z‖ ∧
      ‖deriv f z‖ ≤ (1 + r / R) / (1 - r / R) ^ 3 * ‖deriv f c‖ := by
  have hR_pos : 0 < R := hr.trans_lt hrR
  obtain ⟨hlow, hhigh⟩ :=
    norm_deriv_bounds_on_ball_of_injOn hR_pos hf_diff hf_inj (ball_subset_ball hrR.le hz)
  have hz_le : ‖z - c‖ ≤ r :=
    (show ‖z - c‖ < r by simpa [Metric.mem_ball, dist_eq_norm] using hz).le
  have hρ_le_θ : ‖z - c‖ / R ≤ r / R := div_le_div_of_nonneg_right hz_le hR_pos.le
  have hθ_lt1 : r / R < 1 := (div_lt_one hR_pos).mpr hrR
  have hρ_nn : 0 ≤ ‖z - c‖ / R := div_nonneg (norm_nonneg _) hR_pos.le
  have hlow_mono : (1 - r / R) / (1 + r / R) ^ 3 ≤ (1 - ‖z - c‖ / R) / (1 + ‖z - c‖ / R) ^ 3 :=
    div_le_div₀ (by linarith) (by linarith) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 3)
  have hhigh_mono : (1 + ‖z - c‖ / R) / (1 - ‖z - c‖ / R) ^ 3 ≤ (1 + r / R) / (1 - r / R) ^ 3 :=
    div_le_div₀ (by positivity) (by linarith) (by positivity)
      (pow_le_pow_left₀ (by linarith) (by linarith) 3)
  exact ⟨(mul_le_mul_of_nonneg_right hlow_mono (norm_nonneg _)).trans hlow,
    hhigh.trans (mul_le_mul_of_nonneg_right hhigh_mono (norm_nonneg _))⟩

/-- **Rescaled Koebe Growth Theorem on `Metric.ball c R`.** For `f` complex differentiable and
injective on `Metric.ball c R` (`R > 0`) and `z ∈ Metric.ball c R`, setting `ρ := ‖z - c‖ / R`,
`ρ / (1 + ρ) ^ 2 * (R * ‖deriv f c‖) ≤ ‖f z - f c‖ ≤ ρ / (1 - ρ) ^ 2 * (R * ‖deriv f c‖)`. -/
theorem norm_sub_bounds_on_ball_of_injOn {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball c R)) (hf_inj : InjOn f (Metric.ball c R))
    {z : ℂ} (hz : z ∈ Metric.ball c R) :
    let ρ := ‖z - c‖ / R
    ρ / (1 + ρ) ^ 2 * (R * ‖deriv f c‖) ≤ ‖f z - f c‖ ∧
      ‖f z - f c‖ ≤ ρ / (1 - ρ) ^ 2 * (R * ‖deriv f c‖) := by
  have hd_ne := TauCeti.deriv_ne_zero_of_injOn hf_diff isOpen_ball hf_inj (mem_ball_self hR)
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let ξ : ℂ := (z - c) / (R : ℂ)
  have hξ_norm : ‖ξ‖ = ‖z - c‖ / R := by
    dsimp [ξ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hξ_ball : ξ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hξ_norm, div_lt_one hR]
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hmul : c + (R : ℂ) * ξ = z := by dsimp [ξ]; rw [mul_div_cancel₀ _ hR_ne, add_sub_cancel]
  have hbounds := Complex.norm_bounds_of_isSchlicht
    (isSchlicht_rescaled_ball hR hf_diff hf_inj) hξ_ball
  change ‖ξ‖ / (1 + ‖ξ‖) ^ 2 ≤ ‖(f (c + (R : ℂ) * ξ) - f c) / ((R : ℂ) * deriv f c)‖ ∧
    ‖(f (c + (R : ℂ) * ξ) - f c) / ((R : ℂ) * deriv f c)‖ ≤ ‖ξ‖ / (1 - ‖ξ‖) ^ 2 at hbounds
  rw [hξ_norm, hmul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le] at hbounds
  have hden_pos : 0 < R * ‖deriv f c‖ := mul_pos hR (norm_pos_iff.mpr hd_ne)
  exact ⟨(le_div_iff₀ hden_pos).mp hbounds.1, (div_le_iff₀ hden_pos).mp hbounds.2⟩

/-- **Koebe $1/4$ derivative upper bound for half-plane maps with disjoint $2\pi\mathrm{i}$
translates.** If `G` is analytic on `{w : ℂ | a < w.re}` and satisfies
`G w₁ = G w₂ + k * (2 * π * I) → w₁ = w₂ ∧ k = 0` on that half-plane, then
`‖deriv G w‖ ≤ 4 * (Real.pi + 1) / (w.re - a)` for every `w` with `a < w.re`. -/
theorem norm_deriv_le_of_two_pi_I_disjoint {G : ℂ → ℂ} {a : ℝ}
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hG_disj : ∀ w₁ w₂ : ℂ, a < w₁.re → a < w₂.re → ∀ k : ℤ,
      G w₁ = G w₂ + (k : ℂ) * (2 * Real.pi * Complex.I) → w₁ = w₂ ∧ k = 0)
    {w : ℂ} (hw : a < w.re) :
    ‖deriv G w‖ ≤ 4 * (Real.pi + 1) / (w.re - a) := by
  let r : ℝ := w.re - a
  have hr_pos : 0 < r := sub_pos.mpr hw
  have hball_sub : Metric.ball w r ⊆ {z : ℂ | a < z.re} := fun z hz ↦ by
    have hre : |z.re - w.re| ≤ ‖z - w‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w)
    have hdist : ‖z - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    change a < z.re; linarith [(abs_lt.mp (hre.trans_lt hdist)).1]
  have hG_inj : InjOn G (Metric.ball w r) := fun w₁ hw₁ w₂ hw₂ heq ↦
    (hG_disj w₁ w₂ (hball_sub hw₁) (hball_sub hw₂) 0 (by simpa using heq)).1
  have hkoebe := ball_subset_image_ball_of_injOn hr_pos
    (hG_an.mono hball_sub).differentiableOn hG_inj
  by_contra hgt
  have hrad_gt : Real.pi + 1 < r * ‖deriv G w‖ / 4 := by
    linarith [(div_lt_iff₀ hr_pos).mp (not_le.mp hgt)]
  have hpi_norm : ‖(Real.pi : ℂ) * Complex.I‖ = Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  obtain ⟨w₁, hw₁, hw₁_eq⟩ := hkoebe (show G w + (Real.pi : ℂ) * Complex.I ∈
    Metric.ball (G w) (r * ‖deriv G w‖ / 4) by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hpi_norm]; linarith)
  obtain ⟨w₂, hw₂, hw₂_eq⟩ := hkoebe (show G w - (Real.pi : ℂ) * Complex.I ∈
    Metric.ball (G w) (r * ‖deriv G w‖ / 4) by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hpi_norm]; linarith)
  have hshift : G w₁ = G w₂ + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hw₁_eq, hw₂_eq]; push_cast; ring
  exact one_ne_zero (hG_disj w₁ w₂ (hball_sub hw₁) (hball_sub hw₂) 1 hshift).2

/-- **Real-ray logarithmic upper bound from an inverse-distance derivative bound.** If `G` is
analytic on `{w : ℂ | a < w.re}` and satisfies `‖deriv G (s : ℂ)‖ ≤ C₀ / (s - a)` for all `s > a`,
then for `a < t₀ ≤ t`,
`(G (t : ℂ)).re ≤ (G (t₀ : ℂ)).re + C₀ * (Real.log (t - a) - Real.log (t₀ - a))`. -/
theorem re_le_add_log_of_norm_deriv_le {G : ℂ → ℂ} {a C₀ t₀ t : ℝ}
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hderiv : ∀ s : ℝ, a < s → ‖deriv G (s : ℂ)‖ ≤ C₀ / (s - a))
    (ht₀ : a < t₀) (ht : t₀ ≤ t) :
    (G (t : ℂ)).re ≤ (G (t₀ : ℂ)).re + C₀ * (Real.log (t - a) - Real.log (t₀ - a)) := by
  let g₁ : ℝ → ℝ := fun s ↦ (G (s : ℂ)).re
  let g₂ : ℝ → ℝ := fun s ↦ (G (t₀ : ℂ)).re + C₀ * (Real.log (s - a) - Real.log (t₀ - a))
  have hg₁_deriv : ∀ s ∈ Icc t₀ t, HasDerivAt g₁ (deriv G (s : ℂ)).re s := fun s hs ↦
    ((hG_an (s : ℂ) (by simpa using ht₀.trans_le hs.1)).differentiableAt.hasDerivAt).real_of_complex
  have hg₂_deriv : ∀ s ∈ Icc t₀ t, HasDerivAt g₂ (C₀ / (s - a)) s := fun s hs ↦ by
    have dlog : HasDerivAt (fun x : ℝ ↦ Real.log (x - a)) (1 / (s - a)) s := by
      simpa using ((hasDerivAt_id s).sub_const a).log (sub_ne_zero.mpr (ht₀.trans_le hs.1).ne')
    exact ((dlog.sub_const _).const_mul C₀).const_add _ |>.congr_deriv (by ring)
  exact image_le_of_deriv_right_le_deriv_boundary
    (fun s hs ↦ (hg₁_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hg₁_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (by simp [g₁, g₂])
    (fun s hs ↦ (hg₂_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hg₂_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (fun s hs ↦ (Complex.re_le_norm (deriv G (s : ℂ))).trans (hderiv s (ht₀.trans_le hs.1)))
    (right_mem_Icc.mpr ht)

/-- **Real-ray logarithmic upper bound for maps with disjoint $2\pi\mathrm{i}$ translates.** If
`G` is analytic on `{w : ℂ | a < w.re}` with disjoint `2πi`-translates, then for every
`a + 1 ≤ t₀ ≤ t`, `(G (t : ℂ)).re ≤ (G (t₀ : ℂ)).re + 4 * (Real.pi + 1) * Real.log (t - a)`. -/
theorem re_le_add_log_of_two_pi_I_disjoint {G : ℂ → ℂ} {a t₀ t : ℝ}
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hG_disj : ∀ w₁ w₂ : ℂ, a < w₁.re → a < w₂.re → ∀ k : ℤ,
      G w₁ = G w₂ + (k : ℂ) * (2 * Real.pi * Complex.I) → w₁ = w₂ ∧ k = 0)
    (ht₀ : a + 1 ≤ t₀) (ht : t₀ ≤ t) :
    (G (t : ℂ)).re ≤ (G (t₀ : ℂ)).re + 4 * (Real.pi + 1) * Real.log (t - a) := by
  have hbound := re_le_add_log_of_norm_deriv_le hG_an
    (fun s hs ↦ by simpa using norm_deriv_le_of_two_pi_I_disjoint hG_an hG_disj (w := (s : ℂ)) hs)
    (by linarith) ht
  nlinarith [Real.pi_pos, Real.log_nonneg (show 1 ≤ t₀ - a by linarith)]

/-- **Logarithmic tract coordinates for finite-order class $\mathcal{B}$ maps with asymptotic value
`∞`.** Every transcendental meromorphic function `f ∈ B` of finite Nevanlinna order admitting `∞`
as a meromorphic asymptotic value admits `z_ref : ℂ`, constants `R₁ > 2`, `A ≥ 1`, `C > 0`,
`W₀ > max (Real.log R₁) 1`, and a holomorphic injective map `G` on
`H₁ := {w : ℂ | Real.log R₁ < w.re}` satisfying the logarithmic intertwiner
`meroEval f (z_ref + exp (G w)) = z_ref + exp w`, `2πi`-translate disjointness, the finite-order
subharmonic lower bound, the Koebe $1/4$ derivative bound, and the real-ray upper bound. -/
theorem exists_logarithmicTract_coordinates {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f)
    (hav : IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) :
    ∃ (z_ref : ℂ) (R₁ A C W₀ : ℝ) (G : ℂ → ℂ),
      2 < R₁ ∧ 1 ≤ A ∧ 0 < C ∧ max (Real.log R₁) 1 < W₀ ∧
      AnalyticOnNhd ℂ G {w : ℂ | Real.log R₁ < w.re} ∧
      InjOn G {w : ℂ | Real.log R₁ < w.re} ∧
      (∀ w : ℂ, Real.log R₁ < w.re →
        poleMultiplicity f (z_ref + Complex.exp (G w)) = 0 ∧
        meroEval f (z_ref + Complex.exp (G w)) = z_ref + Complex.exp w) ∧
      (∀ w₁ w₂ : ℂ, Real.log R₁ < w₁.re → Real.log R₁ < w₂.re → ∀ k : ℤ,
        G w₁ = G w₂ + (k : ℂ) * (2 * Real.pi * Complex.I) → w₁ = w₂ ∧ k = 0) ∧
      (∀ w : ℂ, W₀ ≤ w.re → Real.log (w.re / C) / A ≤ (G w).re) ∧
      (∀ w : ℂ, Real.log R₁ < w.re →
        ‖deriv G w‖ ≤ 4 * (Real.pi + 1) / (w.re - Real.log R₁)) ∧
      (∀ t₀ t : ℝ, Real.log R₁ + 1 ≤ t₀ → t₀ ≤ t →
        (G (t : ℂ)).re ≤ (G (t₀ : ℂ)).re + 4 * (Real.pi + 1) * Real.log (t - Real.log R₁)) := by
  obtain ⟨z_ref, R', R₀, R₁, δ, T, _, hR'_pos, hR'_lt, hR₀_lt, hR₁_gt2, hδ_pos, hR'_S, hS_cl,
    hT_open, hT_conn, hT_unbdd, hT_sub, hT_comp, hdisj, hT_spec⟩ :=
    exists_unbounded_poleFree_tract hfB hav
  obtain ⟨φ, hφ_an, hφ_inj, hφ_maps, _, hφ_f⟩ :=
    exists_injOn_halfPlane_tract_parametrization hf_tr hfB hR'_pos hR'_lt hR₀_lt hδ_pos
      hR'_S hS_cl hT_conn hT_unbdd hT_comp hdisj hT_spec
  have hH₁_sub : {w : ℂ | Real.log R₁ < w.re} ⊆ {w : ℂ | Real.log R' < w.re} := fun w hw ↦
    (Real.log_lt_log hR'_pos (hR'_lt.trans hR₀_lt)).trans hw
  obtain ⟨G, hG_an, hG_inj, hG_φ, hG_delta, hG_disj⟩ :=
    exists_logarithmicTract_lift hδ_pos (hφ_an.mono hH₁_sub) hφ_inj fun w hw ↦ by
      simpa [Metric.mem_ball, dist_eq_norm] using Set.disjoint_right.mp hdisj (hT_sub (hφ_maps hw))
  obtain ⟨A, C, W₀, hA_ge1, hC_pos, hW₀_gt, hG_low⟩ :=
    exists_re_logarithmicTract_lower_bound hf_ord hfB hR₁_gt2 hδ_pos hT_open hT_comp hT_spec
      (fun w hw ↦ (hG_φ w hw).symm ▸ hφ_maps hw)
      (fun w hw ↦ (hG_φ w hw).symm ▸ (hφ_f w hw).2) hG_delta
  exact ⟨z_ref, R₁, A, C, W₀, G, hR₁_gt2, hA_ge1, hC_pos, hW₀_gt, hG_an, hG_inj,
    fun w hw ↦ (hG_φ w hw).symm ▸ hφ_f w hw, hG_disj, hG_low,
    fun w hw ↦ norm_deriv_le_of_two_pi_I_disjoint hG_an hG_disj hw,
    fun t₀ t ht₀ ht ↦ re_le_add_log_of_two_pi_I_disjoint hG_an hG_disj ht₀ ht⟩

end KoebeBounds

end Dynamics
