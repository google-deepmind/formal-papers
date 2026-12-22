module

public import PaperLib.Analysis.PDE.KineticVariational.ThreeStageReduction
public import PaperLib.Analysis.Viscosity.HamiltonJacobi

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Continuity, Relaxed Initial Layer, and Viscosity Solution Properties of `seqHopfLax`

Establishes joint space-time-velocity continuity of `PDE.seqHopfLax` on `(0, ∞) × E × E`, locally
uniform convergence on compact subsets of `E × E` to the parabolic-obstacle relaxed initial trace
as `t → 0⁺`, and all subsolution and supersolution viscosity inequalities for the constrained
nonlocal kinetic Hamilton–Jacobi system $(\mathcal{P}^0)$ on finite-dimensional real inner product
spaces.

## References

* Hélène Hivert, Tino Laidin, *Numerical analysis of the large deviation regime of a kinetic
  equation with a nonlocal Hamilton-Jacobi limit*, arXiv:2509.10323 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped BigOperators Gradient

namespace PDE

universe u

private lemma continuous_sInf_compact {X : Type*} {Y : Type*}
    [MetricSpace X] [MetricSpace Y] {K : Set Y}
    (hK : IsCompact K) (hne : K.Nonempty) {F : X → Y → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x : X ↦ sInf ((F x) '' K)) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hcov : ∀ y : Y, ∃ r > 0, ∀ p : X × Y,
      dist p (x₀, y) < r → dist (F p.1 p.2) (F x₀ y) < ε / 4 := by
    intro y
    exact Metric.continuousAt_iff.mp hF.continuousAt (ε / 4) (by linarith)
  choose r hr_pos hr_ball using hcov
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover
    (fun y : K ↦ Metric.ball (y : Y) (r y / 2))
    (fun y ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos y))⟩)
  have hne' := hne
  rcases hne' with ⟨y₀, hy₀⟩
  have hs_ne : s.Nonempty := by
    have hmem := hs_cov hy₀
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  let δ := s.inf' hs_ne (fun i : K ↦ r i / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ half_pos (hr_pos i)
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hpoint : ∀ y ∈ K, |F x y - F x₀ y| ≤ ε / 2 := by
    intro y hy
    have hmem := hs_cov hy
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨i, hi_s, hy_ball⟩
    rw [Metric.mem_ball] at hy_ball
    have hx_lt : dist x x₀ < r i / 2 := lt_of_lt_of_le hx (Finset.inf'_le _ hi_s)
    have hd1 : dist (x, y) (x₀, (i : Y)) < r i := by
      rw [Prod.dist_eq]
      exact max_lt (hx_lt.trans (half_lt_self (hr_pos i)))
        (hy_ball.trans (half_lt_self (hr_pos i)))
    have hd2 : dist (x₀, y) (x₀, (i : Y)) < r i := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt (hr_pos i) (hy_ball.trans (half_lt_self (hr_pos i)))
    have h1 := hr_ball i (x, y) hd1
    have h2 := hr_ball i (x₀, y) hd2
    rw [Real.dist_eq] at h1 h2
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2],
      by linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]⟩
  have hFx_bdd : BddBelow ((F x) '' K) :=
    (hK.image (hF.comp (continuous_const.prodMk continuous_id))).bddBelow
  have hFx0_bdd : BddBelow ((F x₀) '' K) :=
    (hK.image (hF.comp (continuous_const.prodMk continuous_id))).bddBelow
  have hle1 : sInf ((F x₀) '' K) - ε / 2 ≤ sInf ((F x) '' K) := by
    refine le_csInf (hne.image (F x)) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hlo := csInf_le hFx0_bdd (Set.mem_image_of_mem (F x₀) hy)
    have hp := (abs_le.mp (hpoint y hy)).1
    linarith
  have hle2 : sInf ((F x) '' K) - ε / 2 ≤ sInf ((F x₀) '' K) := by
    refine le_csInf (hne.image (F x₀)) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hlo := csInf_le hFx_bdd (Set.mem_image_of_mem (F x) hy)
    have hp := (abs_le.mp (hpoint y hy)).2
    linarith
  rw [Real.dist_eq]
  have habs : |sInf ((F x) '' K) - sInf ((F x₀) '' K)| ≤ ε / 2 :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  linarith

private def extHopfLax {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) (M V : ℝ) (T : ℝ) (x v : E) : ℝ :=
  let R := Real.sqrt (4 * max M 0 + V ^ 2 + 2)
  let K : Set ((ℝ × ℝ × ℝ) × E × E) :=
    unitSimplex3 ×ˢ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R
  min (φ_in (x - T • v) v + T)
    (sInf ((fun q : (ℝ × ℝ × ℝ) × E × E ↦
      threeStageObjective φ_in x v (T * q.1.1) (T * q.1.2.1) (T * q.1.2.2) q.2.1 q.2.2) '' K))

private lemma continuous_extHopfLax {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    (M V : ℝ) :
    Continuous (fun p : ℝ × E × E ↦ extHopfLax φ_in M V p.1 p.2.1 p.2.2) := by
  let R := Real.sqrt (4 * max M 0 + V ^ 2 + 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  let K : Set ((ℝ × ℝ × ℝ) × E × E) :=
    unitSimplex3 ×ˢ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R
  have hK_comp : IsCompact K :=
    isCompact_unitSimplex3.prod
      ((isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : E) R))
  have hK_ne : K.Nonempty :=
    ⟨(((0 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : E), (0 : E)),
      zero_mem_unitSimplex3, by simp [hR_nn], by simp [hR_nn]⟩
  let F : (ℝ × E × E) → ((ℝ × ℝ × ℝ) × E × E) → ℝ := fun p q ↦
    threeStageObjective φ_in p.2.1 p.2.2
      (p.1 * q.1.1) (p.1 * q.1.2.1) (p.1 * q.1.2.2) q.2.1 q.2.2
  have hF_cont : Continuous (Function.uncurry F) := by
    dsimp only [Function.uncurry, F]
    simp only [threeStageObjective_apply]
    have hc_T : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦ z.1.1) :=
      continuous_fst.comp continuous_fst
    have hc_x : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦ z.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_fst)
    have hc_v : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦ z.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_fst)
    have hc_a0 : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦ z.2.1.1) :=
      continuous_fst.comp (continuous_fst.comp continuous_snd)
    have hc_a1 : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦ z.2.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
    have hc_a2 : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦ z.2.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
    have hc_w0 : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦ z.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hc_w1 : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦ z.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hs0 : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦ z.1.1 * z.2.1.1) :=
      hc_T.mul hc_a0
    have hs1 : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦ z.1.1 * z.2.1.2.1) :=
      hc_T.mul hc_a1
    have hs2 : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦ z.1.1 * z.2.1.2.2) :=
      hc_T.mul hc_a2
    have hpos : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦
        z.1.2.1 - ((z.1.1 * z.2.1.1) • z.2.2.1 + (z.1.1 * z.2.1.2.1) • z.2.2.2 +
          (z.1.1 * z.2.1.2.2) • z.1.2.2)) :=
      hc_x.sub (((hs0.smul hc_w0).add (hs1.smul hc_w1)).add (hs2.smul hc_v))
    have hphi : Continuous (fun z : (ℝ × E × E) × ((ℝ × ℝ × ℝ) × E × E) ↦
        φ_in (z.1.2.1 - ((z.1.1 * z.2.1.1) • z.2.2.1 + (z.1.1 * z.2.1.2.1) • z.2.2.2 +
          (z.1.1 * z.2.1.2.2) • z.1.2.2)) z.2.2.1) :=
      hcont.comp (hpos.prodMk hc_w0)
    exact (((((hphi.add (((continuous_norm.comp hc_w1).pow 2).div_const 2)).add
      (((continuous_norm.comp hc_v).pow 2).div_const 2)).add hs0).add hs1).add hs2)
  have hsInf_cont : Continuous (fun p : ℝ × E × E ↦ sInf ((F p) '' K)) :=
    continuous_sInf_compact hK_comp hK_ne hF_cont
  have hfree_cont : Continuous (fun p : ℝ × E × E ↦ φ_in (p.2.1 - p.1 • p.2.2) p.2.2 + p.1) := by
    have hp1 : Continuous (fun p : ℝ × E × E ↦ p.2.1 - p.1 • p.2.2) :=
      (continuous_fst.comp continuous_snd).sub
        (continuous_fst.smul (continuous_snd.comp continuous_snd))
    exact (hcont.comp (hp1.prodMk (continuous_snd.comp continuous_snd))).add continuous_fst
  exact hfree_cont.min hsInf_cont

private lemma seqHopfLax_eq_extHopfLax {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    {M T V : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (hT : 0 < T) (x : E) {v : E} (hv : ‖v‖ ≤ V) (hV : 0 ≤ V) :
    seqHopfLax φ_in T x v = extHopfLax φ_in M V T x v := by
  rw [seqHopfLax_eq_min_free_and_threeStage hcont hφ hT x v,
    sInf_threeStage_eq_sInf_unitSimplex3 hφ hT x hv hV]
  rfl

private lemma extHopfLax_zero_time {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M V : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (x v : E) (hV : 0 ≤ V) :
    extHopfLax φ_in M V 0 x v = min (φ_in x v) ((⨅ w : E, φ_in x w) + ‖v‖ ^ 2 / 2) := by
  dsimp only [extHopfLax]
  rw [sInf_unitSimplex3_zero_time hφ x v hV, zero_smul, sub_zero, add_zero]

/-- Continuity of the parabolic-obstacle relaxed initial trace
`(x, v) ↦ min (φ_in x v) ((⨅ w, φ_in x w) + ‖v‖ ^ 2 / 2)` on `E × E` when `E` is finite-dimensional
and `φ_in` is continuous and quadratically bounded. -/
theorem continuous_relaxedInit_of_continuous {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    {M : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M) :
    Continuous (fun p : E × E ↦ min (φ_in p.1 p.2) ((⨅ w : E, φ_in p.1 w) + ‖p.2‖ ^ 2 / 2)) := by
  have hc0 : Continuous (fun p : E × E ↦ ((0 : ℝ), p)) :=
    continuous_const.prodMk continuous_id
  have hc := (continuous_extHopfLax hcont M 0).comp hc0
  refine hc.congr fun p ↦ ?_
  exact extHopfLax_zero_time hφ p.1 p.2 le_rfl

/-- Joint continuity of `seqHopfLax φ_in` on `(0, ∞) × E × E`. -/
theorem continuousOn_seqHopfLax {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    {M : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M) :
    ContinuousOn (fun p : ℝ × E × E ↦ seqHopfLax φ_in p.1 p.2.1 p.2.2)
      (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ) := by
  refine continuousOn_of_forall_continuousAt fun p hp ↦ ?_
  rcases p with ⟨t₀, x₀, v₀⟩
  have ht₀ : 0 < t₀ := hp.1
  let V := ‖v₀‖ + 1
  have hV : 0 ≤ V := by positivity
  let U : Set (ℝ × E × E) := Set.Ioi 0 ×ˢ Set.univ ×ˢ Metric.ball (0 : E) V
  have hU_open : IsOpen U := isOpen_Ioi.prod (isOpen_univ.prod Metric.isOpen_ball)
  have hpU : (t₀, x₀, v₀) ∈ U := by
    refine ⟨ht₀, Set.mem_univ x₀, ?_⟩
    simp only [Metric.mem_ball, dist_zero_right, V]
    linarith
  have heq : (fun q : ℝ × E × E ↦ extHopfLax φ_in M V q.1 q.2.1 q.2.2) =ᶠ[𝓝 (t₀, x₀, v₀)]
      (fun q : ℝ × E × E ↦ seqHopfLax φ_in q.1 q.2.1 q.2.2) := by
    filter_upwards [hU_open.mem_nhds hpU] with q hq
    have hqv : ‖q.2.2‖ ≤ V := by
      have hb : q.2.2 ∈ Metric.ball (0 : E) V := hq.2.2
      rw [Metric.mem_ball, dist_zero_right] at hb
      exact hb.le
    exact (seqHopfLax_eq_extHopfLax hcont hφ hq.1 q.2.1 hqv hV).symm
  exact ((continuous_extHopfLax hcont M V).continuousAt).congr heq

/-- Locally uniform convergence on compact subsets of `E × E` of `seqHopfLax φ_in t` as `t → 0⁺`
to the relaxed initial trace `min (φ_in x v) ((⨅ w, φ_in x w) + ‖v‖ ^ 2 / 2)`. -/
theorem seqHopfLax_tendsto_relaxedInit_on_compact {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    {M : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (K : Set (E × E)) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, ∀ p ∈ K,
      |seqHopfLax φ_in t p.1 p.2 -
        min (φ_in p.1 p.2) ((⨅ w : E, φ_in p.1 w) + ‖p.2‖ ^ 2 / 2)| < ε := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ _ _ hp ↦ False.elim hp⟩
  obtain ⟨p_max, _, hp_max⟩ :=
    hK.exists_isMaxOn hK_ne (continuous_norm.comp continuous_snd).continuousOn
  let V := max ‖p_max.2‖ 0
  have hV : 0 ≤ V := le_max_right _ 0
  have hK_V : ∀ p ∈ K, ‖p.2‖ ≤ V := fun p hp ↦ (hp_max hp).trans (le_max_left _ 0)
  have hQK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  have huc : UniformContinuousOn
      (fun q : ℝ × E × E ↦ extHopfLax φ_in M V q.1 q.2.1 q.2.2) (Set.Icc 0 1 ×ˢ K) :=
    hQK.uniformContinuousOn_of_continuous (continuous_extHopfLax hcont M V).continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  let δ := min 1 δ₁
  have hδ_pos : 0 < δ := lt_min zero_lt_one hδ₁_pos
  refine ⟨δ, hδ_pos, fun t ht p hp ↦ ?_⟩
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (min_le_left 1 δ₁)⟩
  have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdist : dist (t, p) ((0 : ℝ), p) < δ₁ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact max_lt (ht.2.trans_le (min_le_right 1 δ₁)) hδ₁_pos
  have hlt := hδ₁ (t, p) ⟨ht_Icc, hp⟩ (0, p) ⟨h0_Icc, hp⟩ hdist
  rw [Real.dist_eq, ← seqHopfLax_eq_extHopfLax hcont hφ ht.1 p.1 (hK_V p hp) hV,
    extHopfLax_zero_time hφ p.1 p.2 hV] at hlt
  exact hlt

private lemma nonneg_of_hasDerivAt_right {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' 0) (hg0 : g 0 = 0) (hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ g h) :
    0 ≤ g' := by
  by_contra hnot
  have hlt : g' < 0 := not_le.mp hnot
  have hlim := hg.tendsto_slope_zero_right
  have hev := hlim.eventually (isOpen_Iio.mem_nhds hlt)
  have hself : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨h, hh_neg, hh_pos, hh_ge⟩ := (hev.and (hself.and hpos)).exists
  simp only [Set.mem_Ioi, zero_add, hg0, sub_zero, smul_eq_mul] at hh_neg hh_pos hh_ge
  have hnn : 0 ≤ h⁻¹ * g h := mul_nonneg (inv_nonneg.mpr hh_pos.le) hh_ge
  linarith

private lemma hasDerivAt_backward_char {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (v : E)
    (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀)) :
    HasDerivAt (fun h : ℝ ↦ ψ (t₀ - h) (x₀ - h • v))
      (-(deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ)) 0 := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry ψ) (t₀, x₀) :=
    hψ.differentiableAt one_ne_zero
  let L : ℝ × E →L[ℝ] ℝ := fderiv ℝ (Function.uncurry ψ) (t₀, x₀)
  have hfderiv : HasFDerivAt (Function.uncurry ψ) L (t₀, x₀) := hdiff.hasFDerivAt
  have ht_der : deriv (fun t ↦ ψ t x₀) t₀ = L (1, 0) := by
    have hcurve_t : HasDerivAt (fun t : ℝ ↦ (t, x₀)) (1, (0 : E)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    exact (hfderiv.comp_hasDerivAt t₀ hcurve_t).deriv
  have hx_fder : HasFDerivAt (ψ t₀) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ := by
    have hcurve_x : HasFDerivAt (fun x : E ↦ (t₀, x)) (ContinuousLinearMap.inr ℝ ℝ E) x₀ :=
      (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
    exact hfderiv.comp x₀ hcurve_x
  have hx_grad : ⟪v, gradient (ψ t₀) x₀⟫_ℝ = L (0, v) := by
    rw [real_inner_comm, inner_gradient_left, hx_fder.fderiv]
    rfl
  have hc1 : HasDerivAt (fun h : ℝ ↦ t₀ - h) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub t₀
  have hc2 : HasDerivAt (fun h : ℝ ↦ x₀ - h • v) (-v) 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_sub x₀
  have hcurve : HasDerivAt (fun h : ℝ ↦ (t₀ - h, x₀ - h • v)) (-1, -v) 0 := hc1.prodMk hc2
  have hpt : (t₀, x₀) = (t₀ - (0 : ℝ), x₀ - (0 : ℝ) • v) := by simp
  have hfderiv0 : HasFDerivAt (Function.uncurry ψ) L (t₀ - (0 : ℝ), x₀ - (0 : ℝ) • v) := by
    rw [← hpt]
    exact hfderiv
  have hcomp : HasDerivAt
      ((Function.uncurry ψ) ∘ fun h : ℝ ↦ (t₀ - h, x₀ - h • v)) (L (-1, -v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun h : ℝ ↦ (t₀ - h, x₀ - h • v)) (0 : ℝ) hfderiv0 hcurve
  have hL_eq : L (-1, -v) = -(deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ) := by
    rw [ht_der, hx_grad, ← L.map_add, ← L.map_neg]
    congr 1
    ext
    · simp
    · simp
  exact hL_eq ▸ hcomp

/-- Subsolution transport viscosity inequality for `seqHopfLax φ_in`. -/
theorem seqHopfLax_subsolution_transport {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ_in : E → E → ℝ} {M : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (v : E) (t₀ : ℝ) (x₀ : E) (ψ : ℝ → E → ℝ)
    (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀))
    (htouch : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioi 0) Set.univ
      (fun t x ↦ seqHopfLax φ_in t x v) ψ t₀ x₀) :
    deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1 ≤ 0 := by
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at htouch
  rcases htouch with ⟨ht₀, hx₀, heq, hle⟩
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) := isOpen_Ioi.prod isOpen_univ
  rw [nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨ht₀, hx₀⟩)] at hle
  have hcont_c : Continuous (fun h : ℝ ↦ (t₀ - h, x₀ - h • v)) :=
    (continuous_const.sub continuous_id).prodMk
      (continuous_const.sub (continuous_id.smul continuous_const))
  have hpt : (t₀ - (0 : ℝ), x₀ - (0 : ℝ) • v) = (t₀, x₀) := by simp
  have hev_le : ∀ᶠ h : ℝ in 𝓝 0,
      seqHopfLax φ_in (t₀ - h) (x₀ - h • v) v ≤ ψ (t₀ - h) (x₀ - h • v) :=
    (hcont_c.continuousAt.tendsto.mono_right (by rw [hpt])).eventually hle
  let g : ℝ → ℝ := fun h ↦ ψ (t₀ - h) (x₀ - h • v) + h - ψ t₀ x₀
  have hg_der : HasDerivAt g (-(deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ) + 1) 0 :=
    ((hasDerivAt_backward_char v hψ).add (hasDerivAt_id 0)).sub_const (ψ t₀ x₀)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_pos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ g h := by
    have hlt_t0 : ∀ᶠ h in 𝓝 (0 : ℝ), h < t₀ := isOpen_Iio.mem_nhds ht₀
    filter_upwards [self_mem_nhdsWithin, (hev_le.and hlt_t0).filter_mono nhdsWithin_le_nhds]
      with h hh_pos ⟨hu_le, hh_lt⟩
    simp only [Set.mem_Ioi] at hh_pos
    have hstep := seqHopfLax_le_free_step hφ (sub_nonneg.mpr hh_lt.le) hh_pos.le x₀ v
    have hsum : t₀ - h + h = t₀ := sub_add_cancel t₀ h
    rw [hsum, heq] at hstep
    have htr : (if ‖v‖ ≠ 0 then (1 : ℝ) else 0) * h ≤ h := by
      split_ifs
      · linarith
      · linarith
    dsimp only [g]
    linarith
  have hres := nonneg_of_hasDerivAt_right hg_der hg0 hg_pos
  linarith

/-- Subsolution velocity-minimum viscosity inequality `deriv χ t₀ ≤ 0` for `seqHopfLax φ_in`. -/
theorem seqHopfLax_subsolution_min {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (x₀ : E) (t₀ : ℝ) (χ : ℝ → ℝ) (hχ : ContDiffAt ℝ 1 χ t₀)
    (htouch : TauCeti.PDE.TouchesFromAboveOn (Set.Ioi 0)
      (fun t ↦ ⨅ w : E, seqHopfLax φ_in t x₀ w) χ t₀) :
    deriv χ t₀ ≤ 0 := by
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch
  rcases htouch with ⟨ht₀, heq, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ht₀)] at hle
  have hχ_der : HasDerivAt χ (deriv χ t₀) t₀ := (hχ.differentiableAt one_ne_zero).hasDerivAt
  have hc1 : HasDerivAt (fun h : ℝ ↦ t₀ - h) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub t₀
  let g : ℝ → ℝ := fun h ↦ χ (t₀ - h) - χ t₀
  have hg_der : HasDerivAt g (-deriv χ t₀) 0 := by
    have hχ0 : HasDerivAt χ (deriv χ t₀) ((fun h : ℝ ↦ t₀ - h) 0) := by
      simpa using hχ_der
    have hcomp : HasDerivAt (fun h : ℝ ↦ χ (t₀ - h)) (deriv χ t₀ * -1) 0 :=
      hχ0.comp (0 : ℝ) hc1
    have hmul : deriv χ t₀ * -1 = -deriv χ t₀ := by ring
    exact hmul ▸ hcomp.sub_const (χ t₀)
  have hg0 : g 0 = 0 := by simp [g]
  have hev_le : ∀ᶠ h : ℝ in 𝓝 0,
      (⨅ w : E, seqHopfLax φ_in (t₀ - h) x₀ w) ≤ χ (t₀ - h) := by
    have hc_sub : Continuous (fun h : ℝ ↦ t₀ - h) := continuous_const.sub continuous_id
    exact (hc_sub.continuousAt.tendsto.mono_right (by simp)).eventually hle
  have hg_pos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ g h := by
    have hlt_t0 : ∀ᶠ h in 𝓝 (0 : ℝ), h < t₀ := isOpen_Iio.mem_nhds ht₀
    filter_upwards [self_mem_nhdsWithin, (hev_le.and hlt_t0).filter_mono nhdsWithin_le_nhds]
      with h hh_pos ⟨hmin_le, hh_lt⟩
    simp only [Set.mem_Ioi] at hh_pos
    have ht_sub : 0 < t₀ - h := sub_pos.mpr hh_lt
    rw [ciInf_seqHopfLax_eq_zero_vel hφ ht_sub x₀] at hmin_le
    rw [ciInf_seqHopfLax_eq_zero_vel hφ ht₀ x₀] at heq
    have hanti := seqHopfLax_zero_vel_antitone hφ ht_sub.le (by linarith) x₀
    dsimp only [g]
    linarith
  have hres := nonneg_of_hasDerivAt_right hg_der hg0 hg_pos
  linarith

/-- Supersolution obstacle-transport viscosity inequality for `seqHopfLax φ_in`. -/
theorem seqHopfLax_supersolution_transport {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    {M : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (v : E) (t₀ : ℝ) (x₀ : E) (ψ : ℝ → E → ℝ)
    (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀))
    (htouch : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioi 0) Set.univ
      (fun t x ↦ seqHopfLax φ_in t x v) ψ t₀ x₀) :
    0 ≤ max (deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1)
      (seqHopfLax φ_in t₀ x₀ v - (⨅ w : E, seqHopfLax φ_in t₀ x₀ w) - ‖v‖ ^ 2 / 2) := by
  by_cases hobs : 0 ≤ seqHopfLax φ_in t₀ x₀ v - (⨅ w : E, seqHopfLax φ_in t₀ x₀ w) - ‖v‖ ^ 2 / 2
  · exact hobs.trans (le_max_right _ _)
  refine ( ?_ : 0 ≤ deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1).trans
    (le_max_left _ _)
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at htouch
  rcases htouch with ⟨ht₀, _, heq, hle⟩
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) := isOpen_Ioi.prod isOpen_univ
  rw [nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨ht₀, Set.mem_univ x₀⟩)] at hle
  rw [ciInf_seqHopfLax_eq_zero_vel hφ ht₀ x₀] at hobs
  let η := seqHopfLax φ_in t₀ x₀ 0 + ‖v‖ ^ 2 / 2 - seqHopfLax φ_in t₀ x₀ v
  have hη_pos : 0 < η := by
    dsimp only [η]
    linarith [not_le.mp hobs]
  have hv_ne : v ≠ 0 := by
    intro hv0
    subst hv0
    dsimp only [η] at hη_pos
    rw [norm_zero] at hη_pos
    linarith
  let M' := max M 0
  have hφ' : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M' :=
    fun z w ↦ (hφ z w).trans (le_max_left M 0)
  let Rv := Real.sqrt (4 * M' + ‖v‖ ^ 2 + 2)
  have hRv_nn : 0 ≤ Rv := Real.sqrt_nonneg _
  have hu_cont := continuousOn_seqHopfLax hcont hφ
  have hcat_0 : ContinuousAt (fun p : ℝ × E × E ↦ seqHopfLax φ_in p.1 p.2.1 p.2.2) (t₀, x₀, 0) :=
    hu_cont.continuousAt
      ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds
        ⟨ht₀, Set.mem_univ x₀, Set.mem_univ 0⟩)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hcat_0 (η / 2) (half_pos hη_pos)
  have hcat_v : ContinuousAt (fun p : ℝ × E × E ↦ seqHopfLax φ_in p.1 p.2.1 p.2.2) (t₀, x₀, v) :=
    hu_cont.continuousAt
      ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds
        ⟨ht₀, Set.mem_univ x₀, Set.mem_univ v⟩)
  have hcont_char : Continuous (fun h : ℝ ↦ (t₀ - h, x₀ - h • v, v)) :=
    (continuous_const.sub continuous_id).prodMk
      ((continuous_const.sub (continuous_id.smul continuous_const)).prodMk continuous_const)
  have hcat_char : ContinuousAt (fun h : ℝ ↦ seqHopfLax φ_in (t₀ - h) (x₀ - h • v) v + h) 0 := by
    have hpt_v : (t₀, x₀, v) = (t₀ - (0 : ℝ), x₀ - (0 : ℝ) • v, v) := by simp
    have hcat_v0 : ContinuousAt (fun p : ℝ × E × E ↦ seqHopfLax φ_in p.1 p.2.1 p.2.2)
        (t₀ - (0 : ℝ), x₀ - (0 : ℝ) • v, v) := by
      rw [← hpt_v]
      exact hcat_v
    have hcomp : ContinuousAt
        ((fun p : ℝ × E × E ↦ seqHopfLax φ_in p.1 p.2.1 p.2.2) ∘
          fun h : ℝ ↦ (t₀ - h, x₀ - h • v, v)) 0 :=
      ContinuousAt.comp (f := fun h : ℝ ↦ (t₀ - h, x₀ - h • v, v)) hcat_v0 hcont_char.continuousAt
    exact hcomp.add continuousAt_id
  have hev_v_lt : ∀ᶠ h : ℝ in 𝓝 0,
      seqHopfLax φ_in (t₀ - h) (x₀ - h • v) v + h < seqHopfLax φ_in t₀ x₀ v + η / 2 := by
    have hlim := Metric.continuousAt_iff.mp hcat_char (η / 2) (half_pos hη_pos)
    rcases hlim with ⟨δ_v, hδ_v_pos, hδ_v⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_v_pos] with h hh
    have hd := hδ_v hh
    simp only [sub_zero, zero_smul, add_zero, Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hcont_c2 : Continuous (fun h : ℝ ↦ (t₀ - h, x₀ - h • v)) :=
    (continuous_const.sub continuous_id).prodMk
      (continuous_const.sub (continuous_id.smul continuous_const))
  have hev_touch : ∀ᶠ h : ℝ in 𝓝 0,
      ψ (t₀ - h) (x₀ - h • v) ≤ seqHopfLax φ_in (t₀ - h) (x₀ - h • v) v :=
    (hcont_c2.continuousAt.tendsto.mono_right (by simp)).eventually hle
  let h_cap := min (t₀ / 2) (min (1 / 2) (min (r₀ / 2) (r₀ / (2 * (Rv + 1)))))
  have hh_cap_pos : 0 < h_cap :=
    lt_min (half_pos ht₀)
      (lt_min (by norm_num) (lt_min (half_pos hr₀_pos) (div_pos hr₀_pos (by positivity))))
  let g : ℝ → ℝ := fun h ↦ ψ t₀ x₀ - h - ψ (t₀ - h) (x₀ - h • v)
  have hg_der : HasDerivAt g (deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1) 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ ψ t₀ x₀ - h) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_sub (ψ t₀ x₀)
    have h2 := h1.sub (hasDerivAt_backward_char v hψ)
    have hlin : (-1 : ℝ) - -(deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ) =
        deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1 := by ring
    exact hlin ▸ h2
  have hg0 : g 0 = 0 := by simp [g]
  have hg_pos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ g h := by
    have hlt_cap : ∀ᶠ h in 𝓝 (0 : ℝ), h < h_cap := isOpen_Iio.mem_nhds hh_cap_pos
    filter_upwards [self_mem_nhdsWithin,
      (hev_touch.and (hev_v_lt.and hlt_cap)).filter_mono nhdsWithin_le_nhds]
      with h hh_pos ⟨hψ_le, hv_lt, hh_lt⟩
    simp only [Set.mem_Ioi] at hh_pos
    have hh_t0 : h < t₀ / 2 := hh_lt.trans_le (min_le_left _ _)
    have hh_half : h < 1 / 2 :=
      hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hh_r0 : h < r₀ / 2 :=
      hh_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hh_Rv : h < r₀ / (2 * (Rv + 1)) :=
      hh_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have ht_sub_pos : 0 < t₀ - h := by linarith
    have hφs : ∀ z w : E, |seqHopfLax φ_in (t₀ - h) z w - ‖w‖ ^ 2 / 2| ≤ M' :=
      fun z w ↦ abs_seqHopfLax_sub_norm_sq_div_two_le hφ' (t₀ - h) z w
    have hdpp : seqHopfLax φ_in t₀ x₀ v = seqHopfLax (seqHopfLax φ_in (t₀ - h)) h x₀ v := by
      simpa only [sub_add_cancel] using seqHopfLax_dpp hφ' ht_sub_pos.le hh_pos.le x₀ v
    have hdpp_rhs : seqHopfLax (seqHopfLax φ_in (t₀ - h)) h x₀ v =
        sInf {c : ℝ | ∃ (y : E) (n : ℕ) (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E),
          t 0 = 0 ∧ StrictMono t ∧ t (Fin.last n) ≤ h ∧
          (∀ k : Fin n, w k.castSucc ≠ w k.succ) ∧
          endPosSeq h y t w = x₀ ∧ w (Fin.last n) = v ∧
          c = seqHopfLax φ_in (t₀ - h) y (w 0) + strictJumpAction h t w} := by
      rw [seqHopfLax_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hh_pos.le hn]
    have hfree_le : seqHopfLax φ_in (t₀ - h) (x₀ - h • v) v + h ≤ seqHopfLax φ_in t₀ x₀ v := by
      rw [hdpp, hdpp_rhs]
      refine le_csInf (seqHopfLax_set_nonempty hh_pos.le _ x₀ v) ?_
      rintro _ ⟨y, n, t, w, ht0, hmono, hlast, _, hx, hv_end, rfl⟩
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · subst hn0
        have hl0 : (0 : Fin 1) = Fin.last 0 := rfl
        have hw0 : w 0 = v := hv_end
        have hend : endPosSeq h y t w = y + h • v := by
          rw [endPosSeq_apply, Fin.sum_univ_one, hl0, segDurSeq_last, ← hl0, ht0, sub_zero, hw0]
        have hact : strictJumpAction h t w = h := by
          rw [strictJumpAction_apply, Finset.sum_eq_zero (fun k _ ↦ Fin.elim0 k), Fin.sum_univ_one,
            hl0, segDurSeq_last, ← hl0, ht0, sub_zero, hw0,
            ite_eq_left_iff.mpr fun hc ↦ absurd (norm_ne_zero_iff.mpr hv_ne) hc]
          ring
        have hy_eq : y = x₀ - h • v := by rw [← hx, hend, add_sub_cancel_right]
        rw [hy_eq, hw0, hact]
      · by_cases hlow :
            seqHopfLax φ_in (t₀ - h) y (w 0) + strictJumpAction h t w ≤ M' + ‖v‖ ^ 2 / 2 + 1
        · have hvel_le : ∀ k, ‖w k‖ ≤ Rv :=
            norm_vel_le_of_strictJumpAction_le hφs hmono.monotone hlast hlow
          have hy_dist : ‖x₀ - y‖ ≤ h * Rv := by
            have hdiff_eq : x₀ - y = ∑ k : Fin (n + 1), segDurSeq h t k • w k := by
              rw [← hx, endPosSeq_apply, add_sub_cancel_left]
            rw [hdiff_eq]
            calc
              ‖∑ k : Fin (n + 1), segDurSeq h t k • w k‖
                  ≤ ∑ k : Fin (n + 1), ‖segDurSeq h t k • w k‖ := norm_sum_le _ _
              _ = ∑ k : Fin (n + 1), segDurSeq h t k * ‖w k‖ := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [norm_smul, Real.norm_eq_abs,
                    abs_of_nonneg (segDurSeq_nonneg hmono.monotone hlast k)]
              _ ≤ ∑ k : Fin (n + 1), segDurSeq h t k * Rv :=
                  Finset.sum_le_sum fun k _ ↦
                    mul_le_mul_of_nonneg_left (hvel_le k)
                      (segDurSeq_nonneg hmono.monotone hlast k)
              _ = h * Rv := by rw [← Finset.sum_mul, sum_segDurSeq ht0]
          have hd_p : dist (t₀ - h, y, (0 : E)) (t₀, x₀, (0 : E)) < r₀ := by
            rw [Prod.dist_eq, Prod.dist_eq, dist_self]
            have hdt : dist (t₀ - h) t₀ < r₀ := by
              rw [Real.dist_eq]
              have habs : |t₀ - h - t₀| = h := by
                rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh_pos]
              rw [habs]
              linarith
            have hdy : dist y x₀ < r₀ := by
              rw [dist_comm, dist_eq_norm]
              have h1 : h * Rv ≤ h * (Rv + 1) := by nlinarith [hh_pos]
              have h2 : h * (Rv + 1) < r₀ / 2 := by
                have hpos_Rv : 0 < 2 * (Rv + 1) := by positivity
                have hm := (lt_div_iff₀ hpos_Rv).mp hh_Rv
                linarith
              linarith
            exact max_lt hdt (max_lt hdy hr₀_pos)
          have hu_y0 := hr₀ hd_p
          rw [Real.dist_eq] at hu_y0
          dsimp only at hu_y0
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
          have hj_le : ‖v‖ ^ 2 / 2 ≤ strictJumpAction h t w := by
            have hidx : (⟨m, hm ▸ Nat.lt_succ_self m⟩ : Fin n).succ = Fin.last n :=
              Fin.ext (by simp [hm])
            have hsingle := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w i.succ‖)
              (Finset.mem_univ (⟨m, hm ▸ Nat.lt_succ_self m⟩ : Fin n))
            rw [hidx, hv_end] at hsingle
            have hrun : 0 ≤ ∑ k : Fin (n + 1),
                (if ‖w k‖ ≠ 0 then (1 : ℝ) else 0) * segDurSeq h t k := by
              refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_
                (segDurSeq_nonneg hmono.monotone hlast k)
              split_ifs
              · norm_num
              · norm_num
            rw [strictJumpAction_apply]
            linarith
          have hu_w0_ge : seqHopfLax φ_in (t₀ - h) y 0 ≤ seqHopfLax φ_in (t₀ - h) y (w 0) :=
            seqHopfLax_zero_vel_le hφ' ht_sub_pos y (w 0)
          have hlo_u0 : seqHopfLax φ_in t₀ x₀ 0 - η / 2 < seqHopfLax φ_in (t₀ - h) y 0 := by
            linarith [(abs_lt.mp hu_y0).1]
          have hη_def : η = seqHopfLax φ_in t₀ x₀ 0 + ‖v‖ ^ 2 / 2 - seqHopfLax φ_in t₀ x₀ v := rfl
          linarith
        · have hub_v : seqHopfLax φ_in (t₀ - h) (x₀ - h • v) v ≤ M' + ‖v‖ ^ 2 / 2 := by
            have hb := (abs_le.mp (hφs (x₀ - h • v) v)).2
            linarith
          linarith
    dsimp only [g]
    linarith [heq]
  exact nonneg_of_hasDerivAt_right hg_der hg0 hg_pos

/-- Supersolution stationary-minimum viscosity inequality `0 ≤ deriv χ t₀` when `0` is the unique
velocity minimizer of `seqHopfLax φ_in` at `(t₀, x₀)`. -/
theorem seqHopfLax_supersolution_min {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    {M : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (x₀ : E) (t₀ : ℝ)
    (huniq : ∀ w : E, seqHopfLax φ_in t₀ x₀ w = (⨅ z : E, seqHopfLax φ_in t₀ x₀ z) ↔ w = 0)
    (χ : ℝ → ℝ) (hχ : ContDiffAt ℝ 1 χ t₀)
    (htouch : TauCeti.PDE.TouchesFromBelowOn (Set.Ioi 0)
      (fun t ↦ ⨅ w : E, seqHopfLax φ_in t x₀ w) χ t₀) :
    0 ≤ deriv χ t₀ := by
  rw [TauCeti.PDE.touchesFromBelowOn_iff] at htouch
  rcases htouch with ⟨ht₀, heq, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ht₀)] at hle
  have hmin0 := ciInf_seqHopfLax_eq_zero_vel hφ ht₀ x₀
  have huniq0 : ∀ w : E, seqHopfLax φ_in t₀ x₀ w = seqHopfLax φ_in t₀ x₀ 0 → w = 0 := by
    intro w hw
    exact (huniq w).mp (hw.trans hmin0.symm)
  obtain ⟨s0, s1, _, _, hs0, hs1, _, _, hconst_le, hslack⟩ :=
    exists_twoStage_min_zero_vel hcont hφ ht₀ x₀
  have hlt_T : s0 + s1 < t₀ := hslack huniq0
  have hχ_der : HasDerivAt χ (deriv χ t₀) t₀ := (hχ.differentiableAt one_ne_zero).hasDerivAt
  have hc1 : HasDerivAt (fun h : ℝ ↦ t₀ - h) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub t₀
  let g : ℝ → ℝ := fun h ↦ χ t₀ - χ (t₀ - h)
  have hg_der : HasDerivAt g (deriv χ t₀) 0 := by
    have hpt : t₀ - (0 : ℝ) = t₀ := sub_zero t₀
    have hcomp := (hpt.symm ▸ hχ_der).comp (0 : ℝ) hc1
    simpa [mul_neg, mul_one] using hcomp.const_sub (χ t₀)
  have hg0 : g 0 = 0 := by simp [g]
  have hev_le : ∀ᶠ h : ℝ in 𝓝 0,
      χ (t₀ - h) ≤ ⨅ w : E, seqHopfLax φ_in (t₀ - h) x₀ w := by
    have hc_sub : Continuous (fun h : ℝ ↦ t₀ - h) := continuous_const.sub continuous_id
    exact (hc_sub.continuousAt.tendsto.mono_right (by simp)).eventually hle
  have hg_pos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ g h := by
    have hgap_pos : 0 < t₀ - (s0 + s1) := sub_pos.mpr hlt_T
    have hlt_gap : ∀ᶠ h in 𝓝 (0 : ℝ), h < t₀ - (s0 + s1) := isOpen_Iio.mem_nhds hgap_pos
    filter_upwards [self_mem_nhdsWithin, (hev_le.and hlt_gap).filter_mono nhdsWithin_le_nhds]
      with h hh_pos ⟨hχ_le, hh_lt⟩
    simp only [Set.mem_Ioi] at hh_pos
    have hs01_nn : 0 ≤ s0 + s1 := add_nonneg hs0 hs1
    have ht_sub_pos : 0 < t₀ - h := by linarith
    have hs_le_sub : s0 + s1 ≤ t₀ - h := by linarith
    rw [ciInf_seqHopfLax_eq_zero_vel hφ ht_sub_pos x₀] at hχ_le
    rw [hmin0] at heq
    have hle_t0 := hconst_le (t₀ - h) ht_sub_pos hs_le_sub
    dsimp only [g]
    linarith
  exact nonneg_of_hasDerivAt_right hg_der hg0 hg_pos

end PDE

end

end
