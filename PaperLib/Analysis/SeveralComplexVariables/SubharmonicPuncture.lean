module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import PaperLib.Analysis.SeveralComplexVariables.SubharmonicGluing
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# The Countable-Family Subharmonic Puncture Lemma

This module constructs the explicit planar disk-puncture modification `Complex.diskPuncture` and
proves the countable-family Puncture Lemma: given a continuous globally plurisubharmonic function
`u : ℂ → ℝ` and a countable pairwise disjoint family of open disks on which `u` is `C²` with
uniformly positive Laplacian lower bounds `Δ u ≥ m_k > 0`, replacing `u` inside each disk by its
planar Poisson integral plus `(1 / 4) * r_k ^ 2 * m_k * log (‖z - c_k‖ / r_k)` yields a globally
plurisubharmonic function agreeing with `u` outside the union of disks and having logarithmic poles
at each center.

## Main declarations

* `Complex.diskPuncture`, `Complex.diskPuncture_def`,
  `Complex.diskPuncture_apply_of_forall_notMem_ball`,
  `Complex.diskPuncture_apply_of_mem_ball`, `Complex.diskPuncture_center_eq_bot`,
  `Complex.diskPuncture_ne_bot_of_forall_ne_center`,
  `Complex.diskPuncture_le_sSup_sphere`, `Complex.diskPuncture_le_sSup_ball_sub_log`,
  `Complex.isPlurisubharmonicOn_diskPuncture`: explicit countable-family disk puncture construction
  and its global plurisubharmonicity and quantitative upper bounds.
* `Complex.exists_isPlurisubharmonicOn_puncture`,
  `Complex.exists_isPlurisubharmonicOn_puncture_of_sInf_laplacian_pos`,
  `Complex.exists_isPlurisubharmonicOn_puncture_fin`,
  `Complex.exists_isPlurisubharmonicOn_puncture_nat`: countable, `sInf`-Laplacian, finite, and
  sequential Puncture Lemmas.
* `Complex.exists_isPlurisubharmonicOn_puncture_norm_sq_ball_zero_one`: active witness applying the
  Puncture Lemma to `z ↦ ‖z‖ ^ 2` on `Metric.ball 0 1`.

## References

* Adi Glücksam, Shira Tanny, *On the (Dis)connection Between Growth and Primitive Periodic
  Points*, arXiv:2503.20034 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

private lemma exists_planarPoissonExtension_disk {g : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (sphere c R)) :
    ∃ P : ℂ → ℝ, ContinuousOn P (closedBall c R) ∧ HarmonicOnNhd P (ball c R) ∧
      (∀ w ∈ ball c R, P w = TauCeti.planarPoissonIntegral g c R w) ∧
      (∀ ζ ∈ sphere c R, P ζ = g ζ) ∧ P c = Real.circleAverage g c R := by
  classical
  have hg_abs : ContinuousOn g (sphere c |R|) := by rwa [abs_of_pos hR]
  let P : ℂ → ℝ := (ball c R).piecewise (TauCeti.planarPoissonIntegral g c R) g
  have hPb : ∀ w ∈ ball c R, P w = TauCeti.planarPoissonIntegral g c R w :=
    fun w hw ↦ piecewise_eq_of_mem _ _ _ hw
  have hPs : ∀ ζ ∈ sphere c R, P ζ = g ζ := fun ζ hζ ↦
    piecewise_eq_of_notMem _ _ _ (by rw [mem_ball, mem_sphere.1 hζ]; exact lt_irrefl R)
  have hhar := TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable'
  have hhar_ball : HarmonicOnNhd P (ball c R) := fun w hw ↦ by
    have hwc : w ∈ (sphere c |R|)ᶜ := by
      simp only [mem_compl_iff, mem_sphere, abs_of_pos hR]; exact (mem_ball.1 hw).ne
    have heq : P =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral g c R := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy using hPb y hy
    exact (harmonicAt_congr_nhds heq).2 (hhar w hwc)
  refine ⟨P, ?_, hhar_ball, hPb, hPs, ?_⟩
  · intro ζ hζ
    by_cases hζb : ζ ∈ ball c R
    · exact (hhar_ball ζ hζb).1.continuousAt.continuousWithinAt
    · have hζs : ζ ∈ sphere c R := mem_sphere.2 (le_antisymm (mem_closedBall.1 hζ)
        (not_lt.1 (by simpa [mem_ball] using hζb)))
      rw [ContinuousWithinAt, hPs ζ hζs, ← ball_union_sphere, nhdsWithin_union]
      have ht := TauCeti.tendsto_planarPoissonIntegral hg_abs (by rwa [abs_of_pos hR])
      rw [abs_of_pos hR] at ht
      exact (ht.congr' (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun w hw ↦ (hPb w hw).symm))).sup
        ((hg ζ hζs).tendsto.congr' (eventually_nhdsWithin_iff.2
          (Eventually.of_forall fun w hw ↦ (hPs w hw).symm)))
  · rw [hPb c (mem_ball_self hR), TauCeti.planarPoissonIntegral_def]
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    have hζR : ‖ζ - c‖ = R := by simpa [mem_sphere, dist_eq_norm, abs_of_pos hR] using hζ
    simp [poissonKernel_def, hζR, hR.ne']


private lemma deficit_lintegral_le_of_higher_bound {u : ℂ → EReal} {U : Set ℂ}
    (hu_top : ∀ w ∈ U, u w < ⊤) {z v : ℂ} (hz : z ∈ U)
    (hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U) {M M' : ℝ} (hMM' : M ≤ M')
    (hM_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * π), u (z + circleMap 0 1 θ • v) ≤ M) (hM'_z : u z ≤ M')
    (hM'_ineq : (ENNReal.ofReal (2 * π))⁻¹ * (∫⁻ θ in Ioc (0 : ℝ) (2 * π),
        ((M' : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) ≤ ((M' : EReal) - u z).toENNReal) :
    (ENNReal.ofReal (2 * π))⁻¹ * (∫⁻ θ in Ioc (0 : ℝ) (2 * π),
        ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) ≤ ((M : EReal) - u z).toENNReal := by
  rcases eq_bot_or_bot_lt (u z) with hz_bot | hz_bot
  · simp [hz_bot]
  · lift u z to ℝ using ⟨(hu_top z hz).ne, hz_bot.ne'⟩ with rz
    let d : ℝ := M' - M
    have hd : 0 ≤ d := sub_nonneg.2 hMM'
    have hpoint : ∀ θ ∈ Ioc (0 : ℝ) (2 * π),
        ((M' : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal =
          ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal + ENNReal.ofReal d := fun θ hθ ↦ by
      have ha_top := hu_top _ (hD (mem_image_of_mem _
        (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))))
      rcases eq_bot_or_bot_lt (u (z + circleMap 0 1 θ • v)) with hbot | hbot
      · rw [hbot]; simp
      · lift u (z + circleMap 0 1 θ • v) to ℝ using ⟨ha_top.ne, hbot.ne'⟩ with r hr
        have hrM : r ≤ M := EReal.coe_le_coe_iff.1 (hr ▸ hM_θ θ hθ)
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
          ← ENNReal.ofReal_add (sub_nonneg.2 hrM) hd]
        congr 1; dsimp [d]; ring
    have hshift : (ENNReal.ofReal (2 * π))⁻¹ * (∫⁻ θ in Ioc (0 : ℝ) (2 * π),
        ((M' : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) =
        (ENNReal.ofReal (2 * π))⁻¹ * (∫⁻ θ in Ioc (0 : ℝ) (2 * π),
          ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) + ENNReal.ofReal d := by
      rw [setLIntegral_congr_fun measurableSet_Ioc hpoint, lintegral_add_right _ measurable_const,
        setLIntegral_const, Real.volume_Ioc, sub_zero, mul_add, mul_comm (ENNReal.ofReal d),
        ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
    rw [hshift, ← EReal.coe_sub, EReal.real_coe_toENNReal] at hM'_ineq
    have hrz_M : rz ≤ M := by
      have := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (EReal.coe_le_coe_iff.1 hM'_z))).1
        (le_add_self.trans hM'_ineq)
      linarith
    have hrhs : ENNReal.ofReal (M' - rz) =
        ((M : EReal) - (rz : EReal)).toENNReal + ENNReal.ofReal d := by
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ← ENNReal.ofReal_add (sub_nonneg.2 hrz_M) hd]
      congr 1; linarith
    rw [hrhs] at hM'_ineq
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hM'_ineq


/-! ### The Puncture Lemma for countable families of disjoint disks -/

section Puncture

/-- Explicit disk-puncture modification of `u : ℂ → ℝ` on a family of disks `ball (c k) (r k)`
with Laplacian lower bounds `m k`, replacing `u` inside each disk by its planar Poisson integral
plus `((1 / 4) * r k ^ 2 * m k) * log (‖z - c k‖ / r k)` (with value `⊥` at each center `c k`). -/
noncomputable def diskPuncture {ι : Type*} (u : ℂ → ℝ) (c : ι → ℂ) (r m : ι → ℝ) (z : ℂ) : EReal :=
  @dite _ (∃ k, z ∈ ball (c k) (r k)) (Classical.propDecidable _)
    (fun h ↦ (TauCeti.planarPoissonIntegral u (c h.choose) (r h.choose) z : EReal) +
      ((((1 / 4 : ℝ) * (r h.choose) ^ 2 * m h.choose : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (‖z - c h.choose‖ / r h.choose))))
    (fun _ ↦ (u z : EReal))

/-- Explicit defining formula for `Complex.diskPuncture`. -/
theorem diskPuncture_def {ι : Type*} (u : ℂ → ℝ) (c : ι → ℂ) (r m : ι → ℝ) (z : ℂ) :
    diskPuncture u c r m z =
      @dite _ (∃ k, z ∈ ball (c k) (r k)) (Classical.propDecidable _)
        (fun h ↦ (TauCeti.planarPoissonIntegral u (c h.choose) (r h.choose) z : EReal) +
          ((((1 / 4 : ℝ) * (r h.choose) ^ 2 * m h.choose : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal (‖z - c h.choose‖ / r h.choose))))
        (fun _ ↦ (u z : EReal)) := by rfl

/-- Outside the union of the open disks `ball (c k) (r k)`, `Complex.diskPuncture` agrees with
`(u z : EReal)`. -/
@[simp, grind =]
theorem diskPuncture_apply_of_forall_notMem_ball {ι : Type*} {u : ℂ → ℝ} {c : ι → ℂ}
    {r m : ι → ℝ} {z : ℂ} (hz : ∀ k, z ∉ ball (c k) (r k)) :
    diskPuncture u c r m z = (u z : EReal) :=
  dite_eq_right fun ⟨k, hk⟩ ↦ hz k hk

/-- Inside the `k`-th disk of a pairwise disjoint family, `Complex.diskPuncture` evaluates to the
`k`-th Poisson integral plus logarithmic puncture term. -/
theorem diskPuncture_apply_of_mem_ball {ι : Type*} {u : ℂ → ℝ} {c : ι → ℂ} {r m : ι → ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    {k : ι} {z : ℂ} (hz : z ∈ ball (c k) (r k)) :
    diskPuncture u c r m z = (TauCeti.planarPoissonIntegral u (c k) (r k) z : EReal) +
      ((((1 / 4 : ℝ) * (r k) ^ 2 * m k : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (‖z - c k‖ / r k))) := by
  have hex : ∃ j, z ∈ ball (c j) (r j) := ⟨k, hz⟩
  rw [diskPuncture_def, dite_eq_left hex]
  have hchoose : hex.choose = k := by
    by_contra hne; exact Set.disjoint_left.1 (hdisj hne) hex.choose_spec hz
  simp only [hchoose]

/-- At each disk center `c k`, `Complex.diskPuncture` takes the value `⊥`. -/
theorem diskPuncture_center_eq_bot {ι : Type*} {u : ℂ → ℝ} {c : ι → ℂ} {r m : ι → ℝ}
    (hr : ∀ k, 0 < r k) (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hm_pos : ∀ k, 0 < m k) (k : ι) : diskPuncture u c r m (c k) = ⊥ := by
  rw [diskPuncture_apply_of_mem_ball hdisj (mem_ball_self (hr k))]
  have hA : 0 < (1 / 4 : ℝ) * (r k) ^ 2 * m k := by have := hr k; have := hm_pos k; positivity
  rw [sub_self, norm_zero, zero_div, ENNReal.ofReal_zero, ENNReal.log_zero,
    EReal.coe_mul_bot_of_pos hA, EReal.add_bot]

/-- Away from the centers `c k`, `Complex.diskPuncture` is never `⊥`. -/
theorem diskPuncture_ne_bot_of_forall_ne_center {ι : Type*} {u : ℂ → ℝ} {c : ι → ℂ}
    {r m : ι → ℝ} (hr : ∀ k, 0 < r k) {z : ℂ} (hz : ∀ k, z ≠ c k) :
    diskPuncture u c r m z ≠ ⊥ := by
  rw [diskPuncture_def]
  split_ifs with h
  · rw [ENNReal.log_ofReal_of_pos (div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hz h.choose)))
      (hr h.choose)), ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  · exact EReal.coe_ne_bot _

private lemma coe_add_mul_log_div_le {a A r₀ δ B : ℝ} (hA : 0 < A) (hr₀ : 0 < r₀)
    {c₀ z : ℂ} (hz : ‖z - c₀‖ ≤ δ * r₀) (ha : a ≤ B) :
    (a : EReal) + (A : EReal) * ENNReal.log (ENNReal.ofReal (‖z - c₀‖ / r₀)) ≤
      ((B + A * Real.log δ : ℝ) : EReal) := by
  by_cases hzc : z = c₀
  · subst hzc
    rw [sub_self, norm_zero, zero_div, ENNReal.ofReal_zero, ENNReal.log_zero,
      EReal.coe_mul_bot_of_pos hA, EReal.add_bot]; exact bot_le
  · have hpos : 0 < ‖z - c₀‖ / r₀ := div_pos (norm_pos_iff.2 (sub_ne_zero.2 hzc)) hr₀
    rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [Real.log_le_log hpos ((div_le_iff₀ hr₀).2 hz)]

private lemma planarPoissonIntegral_le_sSup_sphere {u : ℂ → ℝ} (hu_cont : Continuous u)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) {z : ℂ} (hz : z ∈ ball c₀ r₀) :
    TauCeti.planarPoissonIntegral u c₀ r₀ z ≤ sSup (u '' sphere c₀ r₀) := by
  have hbdd : BddAbove (u '' sphere c₀ r₀) := ((isCompact_sphere c₀ r₀).image hu_cont).bddAbove
  have hz' : z ∈ ball c₀ |r₀| := by rwa [abs_of_pos hr₀]
  calc TauCeti.planarPoissonIntegral u c₀ r₀ z
      ≤ TauCeti.planarPoissonIntegral (fun _ ↦ sSup (u '' sphere c₀ r₀)) c₀ r₀ z :=
        TauCeti.planarPoissonIntegral_mono hu_cont.continuousOn.circleIntegrable'
          continuousOn_const.circleIntegrable' hz'
          fun ζ hζ ↦ le_csSup hbdd ⟨ζ, by rwa [abs_of_pos hr₀] at hζ, rfl⟩
    _ = sSup (u '' sphere c₀ r₀) := TauCeti.planarPoissonIntegral_const hz' _

private lemma sSup_sphere_le_sSup_ball {u : ℂ → ℝ} (hu_cont : Continuous u)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) : sSup (u '' sphere c₀ r₀) ≤ sSup (u '' ball c₀ r₀) := by
  have hSne : (u '' sphere c₀ r₀).Nonempty := ⟨u (c₀ + r₀), c₀ + r₀, by simp [abs_of_pos hr₀], rfl⟩
  have hBbdd : BddAbove (u '' ball c₀ r₀) :=
    ((isCompact_closedBall c₀ r₀).image hu_cont).bddAbove.mono (image_mono ball_subset_closedBall)
  refine csSup_le hSne fun _ ⟨ζ, hζ, hEq⟩ ↦ hEq ▸ ?_
  have hcb_sub : closedBall c₀ r₀ ⊆ {w : ℂ | u w ≤ sSup (u '' ball c₀ r₀)} := by
    rw [← closure_ball c₀ hr₀.ne']
    exact (isClosed_le hu_cont continuous_const).closure_subset_iff.2
      fun w hw ↦ le_csSup hBbdd ⟨w, hw, rfl⟩
  exact hcb_sub (sphere_subset_closedBall hζ)

/-- Inside each disk `ball (c k) (r k)`, `Complex.diskPuncture` is bounded above by the supremum of
`u` over the boundary sphere `sphere (c k) (r k)`. -/
theorem diskPuncture_le_sSup_sphere {ι : Type*} {u : ℂ → ℝ} (hu_cont : Continuous u)
    {c : ι → ℂ} {r m : ι → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hm_pos : ∀ k, 0 < m k) {k : ι} {z : ℂ} (hz : z ∈ ball (c k) (r k)) :
    diskPuncture u c r m z ≤ ((sSup (u '' sphere (c k) (r k)) : ℝ) : EReal) := by
  rw [diskPuncture_apply_of_mem_ball hdisj hz]
  have hA : 0 < (1 / 4 : ℝ) * (r k) ^ 2 * m k := by have := hr k; have := hm_pos k; positivity
  have hnorm : ‖z - c k‖ ≤ 1 * r k := by rw [one_mul, ← dist_eq_norm]; exact (mem_ball.1 hz).le
  simpa [Real.log_one] using coe_add_mul_log_div_le hA (hr k) hnorm
    (planarPoissonIntegral_le_sSup_sphere hu_cont (hr k) hz)

/-- Inside the shrunk closed disk `closedBall (c k) (δ * r k)` (`0 < δ < 1`), `Complex.diskPuncture`
drops below `sSup (u '' ball (c k) (r k))` by at least `(1 / 4) * (r k) ^ 2 * m k * log (1 / δ)`. -/
theorem diskPuncture_le_sSup_ball_sub_log {ι : Type*} {u : ℂ → ℝ} (hu_cont : Continuous u)
    {c : ι → ℂ} {r m : ι → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hm_pos : ∀ k, 0 < m k) {k : ι} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ closedBall (c k) (δ * r k)) :
    diskPuncture u c r m z ≤ ((sSup (u '' ball (c k) (r k)) -
        (1 / 4 : ℝ) * (r k) ^ 2 * m k * Real.log (1 / δ) : ℝ) : EReal) := by
  have hz_ball : z ∈ ball (c k) (r k) := by
    rw [mem_ball]; exact (mem_closedBall.1 hz).trans_lt (by nlinarith [hr k, hδ.2])
  rw [diskPuncture_apply_of_mem_ball hdisj hz_ball]
  have hA : 0 < (1 / 4 : ℝ) * (r k) ^ 2 * m k := by have := hr k; have := hm_pos k; positivity
  have hle := coe_add_mul_log_div_le hA (hr k) (by simpa [mem_closedBall, dist_eq_norm] using hz)
    ((planarPoissonIntegral_le_sSup_sphere hu_cont (hr k) hz_ball).trans
      (sSup_sphere_le_sSup_ball hu_cont (hr k)))
  have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  simpa [hlog, sub_eq_add_neg] using hle

private lemma neg_one_sub_sq_le_log {t : ℝ} (ht1 : 1 / Real.sqrt 2 ≤ t) (ht2 : t ≤ 1) :
    -(1 - t ^ 2) ≤ Real.log t := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have ht_pos : 0 < t := (div_pos one_pos hsqrt_pos).trans_le ht1
  have hsq_half : (1 / 2 : ℝ) ≤ t ^ 2 := by
    have h1 := pow_le_pow_left₀ (div_pos one_pos hsqrt_pos).le ht1 2
    rwa [div_pow, one_pow, Real.sq_sqrt zero_le_two] at h1
  have hsq_le : t ^ 2 ≤ 1 := by nlinarith
  have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.2 (sq_pos_of_pos ht_pos))
  rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat] at hlog_inv
  have hfrac : (t ^ 2)⁻¹ - 1 ≤ 2 * (1 - t ^ 2) := by
    have hmul : 1 - t ^ 2 ≤ 2 * (1 - t ^ 2) * t ^ 2 := by nlinarith
    have hdiv := (div_le_iff₀ (sq_pos_of_pos ht_pos)).2 hmul
    rwa [sub_div, div_self (sq_pos_of_pos ht_pos).ne', one_div] at hdiv
  linarith

private lemma single_disk_collar_le {u : ℂ → ℝ} (hu_cont : Continuous u) {c₀ : ℂ} {r₀ m₀ : ℝ}
    (hr₀ : 0 < r₀) (hu_c2 : ContDiffOn ℝ 2 u (ball c₀ r₀)) (hm₀ : 0 < m₀)
    (hm_le : ∀ z ∈ ball c₀ r₀, m₀ ≤ Δ u z) :
    ∀ z ∈ ball c₀ r₀, r₀ / Real.sqrt 2 ≤ ‖z - c₀‖ →
      (u z : EReal) ≤ (TauCeti.planarPoissonIntegral u c₀ r₀ z : EReal) +
        ((((1 / 4 : ℝ) * r₀ ^ 2 * m₀ : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (‖z - c₀‖ / r₀))) := by
  let q : ℂ → ℝ := fun z ↦ (m₀ / 4) * ‖z - c₀‖ ^ 2
  let w : ℂ → ℝ := fun z ↦ u z - q z
  have hnsq_c2 : ContDiff ℝ 2 (fun y : ℂ ↦ ‖y - c₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hq_c2 : ContDiff ℝ 2 q := contDiff_const.mul hnsq_c2
  have hq_Δ : ∀ z : ℂ, Δ q z = m₀ := fun z ↦ by
    have htrans : Δ (fun y : ℂ ↦ ‖y - c₀‖ ^ 2) z = 4 := by
      have h1 := congrFun (TauCeti.laplacian_comp_add_right (fun y : ℂ ↦ ‖y‖ ^ 2) (-c₀)) z
      simp only [sub_eq_add_neg]; rw [h1, TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]
      norm_num
    change Δ ((m₀ / 4) • fun y : ℂ ↦ ‖y - c₀‖ ^ 2) z = m₀
    rw [laplacian_smul (𝕜 := ℝ) (x := z) (m₀ / 4) (hnsq_c2.contDiffAt (x := z)), htrans,
      smul_eq_mul]; ring
  have hw_sub : TauCeti.SubharmonicOn w (ball c₀ r₀) :=
    subharmonicOn_of_isPlurisubharmonicOn_coe isOpen_ball
      (hu_cont.sub hq_c2.continuous).continuousOn
      (isPlurisubharmonicOn_coe_of_laplacian_nonneg isOpen_ball (hu_c2.sub hq_c2.contDiffOn)
        fun z hz ↦ by
          change 0 ≤ Δ (u - q) z
          rw [(hu_c2.contDiffAt (isOpen_ball.mem_nhds hz)).laplacian_sub hq_c2.contDiffAt, hq_Δ z]
          exact sub_nonneg.2 (hm_le z hz))
  obtain ⟨P, hP_cont, hP_har, hP_ball, hP_sph, -⟩ :=
    exists_planarPoissonExtension_disk hr₀ hu_cont.continuousOn
  have hw_le_H : ∀ z ∈ closedBall c₀ r₀, w z ≤ P z - (m₀ / 4) * r₀ ^ 2 :=
    hw_sub.le_of_le_sphere (hu_cont.sub hq_c2.continuous).continuousOn
      (hP_har.sub (harmonicOnNhd_const _)) (hP_cont.sub continuousOn_const) fun ζ hζ ↦ by
        have hζR : ‖ζ - c₀‖ = r₀ := by simpa [mem_sphere, dist_eq_norm] using hζ
        simp [w, q, hP_sph ζ hζ, hζR]
  intro z hz hcol
  have ht_ge : 1 / Real.sqrt 2 ≤ ‖z - c₀‖ / r₀ := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 two_pos) hr₀, one_mul]
    exact (div_le_iff₀ (Real.sqrt_pos.2 two_pos)).1 hcol
  have ht_lt : ‖z - c₀‖ / r₀ < 1 := (div_lt_one hr₀).2 (by simpa [mem_ball, dist_eq_norm] using hz)
  have ht_pos : 0 < ‖z - c₀‖ / r₀ := (div_pos one_pos (Real.sqrt_pos.2 two_pos)).trans_le ht_ge
  have hlog := neg_one_sub_sq_le_log ht_ge ht_lt.le
  have h1 := hw_le_H z (ball_subset_closedBall hz)
  dsimp only [w, q] at h1; rw [hP_ball z hz] at h1
  have hA_pos : 0 < (1 / 4 : ℝ) * r₀ ^ 2 * m₀ := by positivity
  have halg : (m₀ / 4) * r₀ ^ 2 - (m₀ / 4) * ‖z - c₀‖ ^ 2 =
      ((1 / 4 : ℝ) * r₀ ^ 2 * m₀) * (1 - (‖z - c₀‖ / r₀) ^ 2) := by field_simp [hr₀.ne']
  rw [ENNReal.log_ofReal_of_pos ht_pos, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith

private lemma single_disk_isPlurisubharmonicOn {u : ℂ → ℝ} (hu_cont : Continuous u)
    (c₀ : ℂ) {r₀ m₀ : ℝ} (hr₀ : 0 < r₀) (hm₀ : 0 < m₀) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (TauCeti.planarPoissonIntegral u c₀ r₀ z : EReal) +
        ((((1 / 4 : ℝ) * r₀ ^ 2 * m₀ : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (‖z - c₀‖ / r₀)))) (ball c₀ r₀) := by
  have hhar : HarmonicOnNhd (TauCeti.planarPoissonIntegral u c₀ r₀) (ball c₀ r₀) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral hu_cont.continuousOn.circleIntegrable').mono
      fun w hw ↦ by simp only [mem_compl_iff, mem_sphere, abs_of_pos hr₀]; exact (mem_ball.1 hw).ne
  have hlog_psh : IsPlurisubharmonicOn
      (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal (‖z - c₀‖ / r₀))) (ball c₀ r₀) := by
    let f : ℂ → ℂ := fun z ↦ ((r₀ : ℂ)⁻¹) * (z - c₀)
    have hf : DifferentiableOn ℂ f (ball c₀ r₀) :=
      ((differentiable_const _).mul
        (differentiable_id.sub (differentiable_const c₀))).differentiableOn
    refine (isPlurisubharmonicOn_log_ofReal_norm isOpen_ball hf).congr fun z _ ↦ ?_
    simp [f, Complex.norm_real, Real.norm_of_nonneg hr₀.le, div_eq_inv_mul]
  exact (isPlurisubharmonicOn_coe_of_harmonicOnNhd hhar).add (hlog_psh.const_mul (by positivity))

private lemma finite_large_disks_intersecting {ι : Type*} {c : ι → ℂ} {r : ι → ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (z : ℂ) (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    {k : ι | ρ ≤ r k ∧ (ball (c k) (r k) ∩ ball z R).Nonempty}.Finite := by
  classical
  let S : Set ι := {k : ι | ρ ≤ r k ∧ (ball (c k) (r k) ∩ ball z R).Nonempty}
  have hex_q : ∀ k ∈ S, ∃ q : ℂ, ball q (ρ / 2) ⊆ ball (c k) (r k) ∧
      ball q (ρ / 2) ⊆ ball z (R + ρ) := fun k ⟨hρk, w, hwk, hwz⟩ ↦ by
    by_cases hdw : dist w (c k) ≤ ρ / 2
    · refine ⟨c k, ball_subset_ball (by linarith), fun y hy ↦ ?_⟩
      rw [mem_ball] at hy hwz ⊢
      have h2 := dist_triangle (c k) w z; rw [dist_comm (c k) w] at h2
      linarith [dist_triangle y (c k) z]
    · push Not at hdw
      have hd_pos : 0 < ‖w - c k‖ := by rw [← dist_eq_norm]; linarith
      let t : ℝ := (ρ / 2) / ‖w - c k‖
      have ht_pos : 0 < t := div_pos (half_pos hρ) hd_pos
      have ht_lt1 : t < 1 := (div_lt_one hd_pos).2 (by rwa [← dist_eq_norm])
      let q : ℂ := w + t • (c k - w)
      have hqw : dist q w = ρ / 2 := by
        rw [dist_eq_norm, show q - w = t • (c k - w) from add_sub_cancel_left w _, norm_smul,
          Real.norm_of_nonneg ht_pos.le, norm_sub_rev]; dsimp [t]; field_simp [hd_pos.ne']
      have hqc : dist q (c k) = ‖w - c k‖ - ρ / 2 := by
        have hsub : q - c k = (1 - t) • (w - c k) := by
          dsimp only [q]
          rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht_lt1.le)]
        dsimp [t]; field_simp [hd_pos.ne']
      refine ⟨q, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rw [mem_ball] at hy hwk ⊢; rw [dist_eq_norm] at hwk; linarith [dist_triangle y q (c k)]
      · rw [mem_ball] at hy hwz ⊢; linarith [dist_triangle y q z, dist_triangle q w z]
  let q : S → ℂ := fun k ↦ (hex_q k.val k.property).choose
  have hq_spec : ∀ k : S, ball (q k) (ρ / 2) ⊆ ball (c k.val) (r k.val) ∧
      ball (q k) (ρ / 2) ⊆ ball z (R + ρ) := fun k ↦ (hex_q k.val k.property).choose_spec
  have hvol_pos : 0 < volume (ball (0 : ℂ) (ρ / 2)) := measure_ball_pos volume 0 (half_pos hρ)
  have hcard_le : ∀ F : Finset S,
      (F.card : ℝ≥0∞) * volume (ball (0 : ℂ) (ρ / 2)) ≤ volume (ball z (R + ρ)) := fun F ↦ by
    have hpd : (F : Set S).PairwiseDisjoint fun k ↦ ball (q k) (ρ / 2) := fun i _ j _ hij ↦
      (hdisj (fun heq ↦ hij (Subtype.ext heq))).mono (hq_spec i).1 (hq_spec j).1
    rw [show (F.card : ℝ≥0∞) * volume (ball (0 : ℂ) (ρ / 2)) =
        volume (⋃ k ∈ F, ball (q k) (ρ / 2)) by
      rw [measure_biUnion_finset hpd (fun _ _ ↦ measurableSet_ball)]
      simp_rw [Measure.addHaar_ball_center volume _ (ρ / 2), Finset.sum_const, nsmul_eq_mul]]
    exact measure_mono (iUnion₂_subset fun k _ ↦ (hq_spec k).2)
  have hS_fin : Finite S := by
    by_contra hinf
    have : Infinite S := not_finite_iff_infinite.1 hinf
    obtain ⟨N, hN⟩ := exists_nat_gt ((volume (ball z (R + ρ))).toReal /
      (volume (ball (0 : ℂ) (ρ / 2))).toReal)
    obtain ⟨F, hF_card⟩ := Infinite.exists_subset_card_eq S N
    have hto := ENNReal.toReal_mono measure_ball_lt_top.ne (hF_card ▸ hcard_le F)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
    exact not_lt.2 ((le_div_iff₀
      (ENNReal.toReal_pos hvol_pos.ne' measure_ball_lt_top.ne)).2 hto) hN
  exact Set.toFinite S

private lemma diskPuncture_lt_top {ι : Type*} (u : ℂ → ℝ) (c : ι → ℂ) (r m : ι → ℝ)
    (hr : ∀ k, 0 < r k) (hm_pos : ∀ k, 0 < m k) (z : ℂ) : diskPuncture u c r m z < ⊤ := by
  rw [diskPuncture_def]
  split_ifs with h
  · have hA : 0 < (1 / 4 : ℝ) * (r h.choose) ^ 2 * m h.choose := by
      have := hr h.choose; have := hm_pos h.choose; positivity
    exact (EReal.add_ne_top (EReal.coe_ne_top _) ((EReal.mul_ne_top _ _).2
      ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.2 hA.le), .inl (EReal.coe_ne_top _),
        .inr (ENNReal.log_lt_top_iff.2 ENNReal.ofReal_lt_top).ne⟩)).lt_top
  · exact EReal.coe_lt_top _

private lemma upperSemicontinuous_diskPuncture {ι : Type*} {u : ℂ → ℝ} (hu_cont : Continuous u)
    {c : ι → ℂ} {r m : ι → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hm_pos : ∀ k, 0 < m k) : UpperSemicontinuous (diskPuncture u c r m) := by
  classical
  intro z₀ b hb
  by_cases hin : ∃ k, z₀ ∈ ball (c k) (r k)
  · obtain ⟨k, hzk⟩ := hin
    have hpsh := single_disk_isPlurisubharmonicOn hu_cont (c k) (hr k) (hm_pos k)
    have hval := diskPuncture_apply_of_mem_ball (u := u) (m := m) hdisj hzk
    have hlt₀ : (TauCeti.planarPoissonIntegral u (c k) (r k) z₀ : EReal) +
        ((((1 / 4 : ℝ) * (r k) ^ 2 * m k : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (‖z₀ - c k‖ / r k))) < b := by rwa [← hval]
    have hnhds := hpsh.upperSemicontinuousOn z₀ hzk b hlt₀
    rw [nhdsWithin_eq_nhds.2 (isOpen_ball.mem_nhds hzk)] at hnhds
    filter_upwards [isOpen_ball.mem_nhds hzk, hnhds] with z hz hlt
    rwa [diskPuncture_apply_of_mem_ball hdisj hz]
  · push Not at hin
    rw [diskPuncture_apply_of_forall_notMem_ball hin] at hb
    obtain ⟨q, hqu, hqb⟩ := EReal.exists_rat_btwn_of_lt hb
    let b₀ : ℝ := (q : ℝ)
    have hub₀ : u z₀ < b₀ := EReal.coe_lt_coe_iff.1 (by exact_mod_cast hqu)
    have hb₀b : (b₀ : EReal) < b := by exact_mod_cast hqb
    obtain ⟨δ₀, hδ₀, hball_u⟩ := Metric.isOpen_iff.1 (isOpen_lt hu_cont continuous_const) z₀ hub₀
    let L : Set ι := {k : ι | δ₀ / 4 ≤ r k ∧ (ball (c k) (r k) ∩ ball z₀ (δ₀ / 4)).Nonempty}
    have hL_fin : L.Finite := finite_large_disks_intersecting hdisj z₀ (δ₀ / 4) (by positivity)
    have hex_δk : ∀ k ∈ L, ∃ δk > 0, ∀ z ∈ ball z₀ δk ∩ ball (c k) (r k),
        diskPuncture u c r m z ≤ (b₀ : EReal) := fun k _ ↦ by
      by_cases hxs : z₀ ∈ sphere (c k) (r k)
      · have ht := TauCeti.tendsto_planarPoissonIntegral (g := u) (c := c k) (R := r k)
          (by rw [abs_of_pos (hr k)]; exact hu_cont.continuousOn) (by rwa [abs_of_pos (hr k)])
        rw [abs_of_pos (hr k)] at ht
        obtain ⟨δk, hδk, hδk_lt⟩ := Metric.eventually_nhds_iff.1
          (eventually_nhdsWithin_iff.1 (ht.eventually (Iio_mem_nhds hub₀)))
        refine ⟨δk, hδk, fun z ⟨hz_δ, hz_b⟩ ↦ ?_⟩
        rw [diskPuncture_apply_of_mem_ball hdisj hz_b]
        have hA : 0 < (1 / 4 : ℝ) * (r k) ^ 2 * m k := by have := hr k; have := hm_pos k; positivity
        have hnorm : ‖z - c k‖ ≤ 1 * r k := by
          rw [one_mul, ← dist_eq_norm]; exact (mem_ball.1 hz_b).le
        simpa [Real.log_one] using coe_add_mul_log_div_le hA (hr k) hnorm
          (hδk_lt (mem_ball.1 hz_δ) hz_b).le
      · have hdist : r k < dist z₀ (c k) := lt_of_le_of_ne
          (not_lt.1 (by simpa [mem_ball] using hin k)) (fun heq ↦ hxs (mem_sphere.2 heq.symm))
        refine ⟨dist z₀ (c k) - r k, sub_pos.2 hdist, fun z ⟨hz_δ, hz_b⟩ ↦ ?_⟩
        exfalso
        have htri := dist_triangle z₀ z (c k); rw [dist_comm z₀ z] at htri
        linarith [mem_ball.1 hz_δ, mem_ball.1 hz_b]
    let rad : ι → ℝ := fun k ↦ if hk : k ∈ L then (hex_δk k hk).choose else 1
    let Srad : Finset ℝ := insert (δ₀ / 4) (hL_fin.toFinset.image rad)
    let δ : ℝ := Srad.min' (Finset.insert_nonempty _ _)
    have hδ_pos : 0 < δ := (Finset.lt_min'_iff Srad _).2 fun x hx ↦ by
      rcases Finset.mem_insert.1 hx with rfl | hx_im
      · positivity
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx_im
        have hkL : k ∈ L := hL_fin.mem_toFinset.1 hk
        simpa only [rad, dite_eq_left hkL] using (hex_δk k hkL).choose_spec.1
    have hδ_le_q : δ ≤ δ₀ / 4 := Finset.min'_le Srad _ (Finset.mem_insert_self _ _)
    filter_upwards [ball_mem_nhds z₀ hδ_pos] with z hz
    refine lt_of_le_of_lt ?_ hb₀b
    by_cases hzk : ∃ k, z ∈ ball (c k) (r k)
    · obtain ⟨k, hz_b⟩ := hzk
      by_cases hrk : r k < δ₀ / 4
      · refine (diskPuncture_le_sSup_sphere hu_cont hr hdisj hm_pos hz_b).trans ?_
        rw [EReal.coe_le_coe_iff]
        refine csSup_le ⟨u (c k + r k), c k + r k, by simp [abs_of_pos (hr k)], rfl⟩
          fun _ ⟨ζ, hζ, hEq⟩ ↦ hEq ▸ (hball_u ?_).le
        rw [mem_ball]
        have h1 : dist ζ (c k) = r k := mem_sphere.1 hζ
        have h2 : dist (c k) z < r k := by rw [dist_comm]; exact mem_ball.1 hz_b
        have h3 : dist z z₀ < δ₀ / 4 := (mem_ball.1 hz).trans_le hδ_le_q
        linarith [dist_triangle ζ (c k) z₀, dist_triangle (c k) z z₀]
      · push Not at hrk
        have hkL : k ∈ L := ⟨hrk, z, hz_b, (ball_subset_ball hδ_le_q) hz⟩
        have hz_rad : z ∈ ball z₀ (rad k) := ball_subset_ball (Finset.min'_le Srad _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (hL_fin.mem_toFinset.2 hkL)))) hz
        simp only [rad, dite_eq_left hkL] at hz_rad
        exact (hex_δk k hkL).choose_spec.2 z ⟨hz_rad, hz_b⟩
    · push Not at hzk
      rw [diskPuncture_apply_of_forall_notMem_ball hzk, EReal.coe_le_coe_iff]
      exact (hball_u (ball_subset_ball (by linarith) hz)).le

private lemma exists_uniform_upper_bound_diskPuncture {ι : Type*} {u : ℂ → ℝ}
    (hu_cont : Continuous u) {c : ι → ℂ} {r m : ι → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hm_pos : ∀ k, 0 < m k) (z : ℂ) (R : ℝ) :
    ∃ M₀ : ℝ, ∀ S : Set ι, ∀ w ∈ closedBall z R,
      diskPuncture u (fun k : S ↦ c k.val) (fun k : S ↦ r k.val)
        (fun k : S ↦ m k.val) w ≤ (M₀ : EReal) := by
  let L : Set ι := {k : ι | 1 ≤ r k ∧ (ball (c k) (r k) ∩ ball z (R + 1)).Nonempty}
  have hL_fin : L.Finite := finite_large_disks_intersecting hdisj z (R + 1) one_pos
  let K' : Set ℂ := closedBall z (R + 2) ∪ ⋃ k ∈ L, sphere (c k) (r k)
  have hK'_comp : IsCompact K' :=
    (isCompact_closedBall z (R + 2)).union (hL_fin.isCompact_biUnion fun _ _ ↦ isCompact_sphere _ _)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ x ∈ K', u x ≤ M₀ := by
    obtain ⟨B, hB⟩ := hK'_comp.exists_bound_of_continuousOn hu_cont.continuousOn
    exact ⟨B, fun x hx ↦ (le_abs_self _).trans (hB x hx)⟩
  refine ⟨M₀, fun S w hw ↦ ?_⟩
  have hdisj_S : Pairwise fun i j : S ↦
      Disjoint (ball (c i.val) (r i.val)) (ball (c j.val) (r j.val)) :=
    hdisj.comp_of_injective Subtype.val_injective
  by_cases hwk : ∃ k : S, w ∈ ball (c k.val) (r k.val)
  · obtain ⟨k, hw_b⟩ := hwk
    refine (diskPuncture_le_sSup_sphere hu_cont (fun j : S ↦ hr j.val) hdisj_S
      (fun j : S ↦ hm_pos j.val) hw_b).trans ?_
    rw [EReal.coe_le_coe_iff]
    have hSne : (u '' sphere (c k.val) (r k.val)).Nonempty :=
      ⟨u (c k.val + r k.val), c k.val + r k.val, by simp [abs_of_pos (hr k.val)], rfl⟩
    refine csSup_le hSne fun _ ⟨ζ, hζ, hEq⟩ ↦ hEq ▸ hM₀ ζ ?_
    by_cases hrk : r k.val < 1
    · left; rw [mem_closedBall]
      have h1 : dist ζ (c k.val) = r k.val := mem_sphere.1 hζ
      have h2 : dist (c k.val) w < r k.val := by rw [dist_comm]; exact mem_ball.1 hw_b
      linarith [dist_triangle ζ (c k.val) z, dist_triangle (c k.val) w z, mem_closedBall.1 hw]
    · push Not at hrk
      exact Or.inr (mem_biUnion ⟨hrk, w, hw_b, closedBall_subset_ball (by linarith) hw⟩ hζ)
  · push Not at hwk
    rw [diskPuncture_apply_of_forall_notMem_ball hwk, EReal.coe_le_coe_iff]
    exact hM₀ w (Or.inl (closedBall_subset_closedBall (by linarith) hw))

private lemma isPlurisubharmonicOn_diskPuncture_finset {ι : Type*} {u : ℂ → ℝ}
    (hu_cont : Continuous u) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {c : ι → ℂ} {r m : ι → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hu_c2 : ∀ k, ContDiffOn ℝ 2 u (ball (c k) (r k)))
    (hm_pos : ∀ k, 0 < m k) (hm_le : ∀ k, ∀ z ∈ ball (c k) (r k), m k ≤ Δ u z)
    (F : Finset ι) :
    IsPlurisubharmonicOn
      (diskPuncture u (fun k : (F : Set ι) ↦ c k.val) (fun k : (F : Set ι) ↦ r k.val)
        (fun k : (F : Set ι) ↦ m k.val)) Set.univ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      exact hu_psh.congr fun z _ ↦
        (diskPuncture_apply_of_forall_notMem_ball
          fun k ↦ (Finset.notMem_empty k.val k.property).elim).symm
  | insert k F hkF ih =>
      let S_F : Set ι := (F : Set ι)
      let S_ins : Set ι := ((insert k F : Finset ι) : Set ι)
      have hdisj_F : Pairwise fun i j : S_F ↦
          Disjoint (ball (c i.val) (r i.val)) (ball (c j.val) (r j.val)) :=
        hdisj.comp_of_injective Subtype.val_injective
      have hdisj_ins : Pairwise fun i j : S_ins ↦
          Disjoint (ball (c i.val) (r i.val)) (ball (c j.val) (r j.val)) :=
        hdisj.comp_of_injective Subtype.val_injective
      let k' : S_ins := ⟨k, Finset.mem_coe.2 (Finset.mem_insert_self k F)⟩
      refine isPlurisubharmonicOn_glue_disk (c := c k) (R := r k) isOpen_univ ih ?_ ?_ ?_ ?_ ?_
      · intro z ⟨_, hz_not⟩
        by_cases hF : ∃ j : S_F, z ∈ ball (c j.val) (r j.val)
        · obtain ⟨j, hzj⟩ := hF
          let j' : S_ins := ⟨j.val, Finset.mem_coe.2 (Finset.mem_insert_of_mem j.property)⟩
          rw [diskPuncture_apply_of_mem_ball hdisj_ins (k := j') hzj,
            diskPuncture_apply_of_mem_ball hdisj_F (k := j) hzj]
        · push Not at hF
          rw [diskPuncture_apply_of_forall_notMem_ball, diskPuncture_apply_of_forall_notMem_ball hF]
          intro j; rcases Finset.mem_insert.1 (Finset.mem_coe.1 j.property) with hj_eq | hjF
          · simpa [hj_eq] using hz_not
          · exact hF ⟨j.val, hjF⟩
      · exact ((single_disk_isPlurisubharmonicOn hu_cont (c k) (hr k) (hm_pos k)).mono
          inter_subset_right).congr fun z ⟨_, hz⟩ ↦ (diskPuncture_apply_of_mem_ball (u := u)
            (m := fun j : S_ins ↦ m j.val) hdisj_ins (k := k') hz).symm
      · exact (upperSemicontinuous_diskPuncture hu_cont (fun j : S_ins ↦ hr j.val) hdisj_ins
          (fun j : S_ins ↦ hm_pos j.val)).upperSemicontinuousOn Set.univ
      · exact fun z _ ↦ diskPuncture_lt_top u (fun j : S_ins ↦ c j.val)
          (fun j : S_ins ↦ r j.val) (fun j : S_ins ↦ m j.val)
          (fun j : S_ins ↦ hr j.val) (fun j : S_ins ↦ hm_pos j.val) z
      · refine ⟨r k / Real.sqrt 2, div_lt_self (hr k) (by rw [Real.lt_sqrt zero_le_one]; norm_num),
          fun z ⟨_, hz⟩ hcol ↦ ?_⟩
        have hz_notF : ∀ j : S_F, z ∉ ball (c j.val) (r j.val) := fun j hzj ↦
          Set.disjoint_left.1
            (hdisj (show k ≠ j.val from fun heq ↦ hkF (heq ▸ j.property))) hz hzj
        rw [diskPuncture_apply_of_forall_notMem_ball hz_notF, diskPuncture_apply_of_mem_ball
          (u := u) (m := fun j : S_ins ↦ m j.val) hdisj_ins (k := k') hz]
        exact single_disk_collar_le hu_cont (hr k) (hu_c2 k) (hm_pos k) (hm_le k) z hz hcol

/-- **Global plurisubharmonicity of `Complex.diskPuncture` for any countable pairwise disjoint
family of disks.** -/
theorem isPlurisubharmonicOn_diskPuncture {ι : Type*} [Countable ι] {u : ℂ → ℝ}
    (hu_cont : Continuous u) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {c : ι → ℂ} {r m : ι → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hu_c2 : ∀ k, ContDiffOn ℝ 2 u (ball (c k) (r k)))
    (hm_pos : ∀ k, 0 < m k) (hm_le : ∀ k, ∀ z ∈ ball (c k) (r k), m k ≤ Δ u z) :
    IsPlurisubharmonicOn (diskPuncture u c r m) Set.univ := by
  classical
  have htop : ∀ z ∈ (Set.univ : Set ℂ), diskPuncture u c r m z < ⊤ :=
    fun z _ ↦ diskPuncture_lt_top u c r m hr hm_pos z
  have husc : UpperSemicontinuousOn (diskPuncture u c r m) Set.univ :=
    (upperSemicontinuous_diskPuncture hu_cont hr hdisj hm_pos).upperSemicontinuousOn Set.univ
  refine ⟨htop, husc, fun z _ ξ _ M hM ↦ ?_⟩
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let F : ℕ → Finset ι := fun n ↦ ((Set.finite_Iio n).preimage he.injOn).toFinset
  let vF : ℕ → ℂ → EReal := fun n ↦
    diskPuncture u (fun k : (F n : Set ι) ↦ c k.val) (fun k : (F n : Set ι) ↦ r k.val)
      (fun k : (F n : Set ι) ↦ m k.val)
  have hev_eq : ∀ w : ℂ, ∀ᶠ n in atTop, vF n w = diskPuncture u c r m w := fun w ↦ by
    by_cases hex : ∃ k, w ∈ ball (c k) (r k)
    · obtain ⟨k, hk⟩ := hex
      filter_upwards [eventually_ge_atTop (e k + 1)] with n hn
      have hdisj_n : Pairwise fun i j : (F n : Set ι) ↦
          Disjoint (ball (c i.val) (r i.val)) (ball (c j.val) (r j.val)) :=
        hdisj.comp_of_injective Subtype.val_injective
      have hkF : k ∈ (F n : Set ι) := by
        simp only [F, Finset.mem_coe, Set.Finite.mem_toFinset, mem_preimage, mem_Iio]; omega
      dsimp only [vF]
      rw [diskPuncture_apply_of_mem_ball hdisj_n (k := ⟨k, hkF⟩) hk,
        diskPuncture_apply_of_mem_ball hdisj hk]
    · push Not at hex
      exact Eventually.of_forall fun n ↦ by
        dsimp only [vF]
        rw [diskPuncture_apply_of_forall_notMem_ball (u := u)
            (c := fun k : (F n : Set ι) ↦ c k.val) (r := fun k : (F n : Set ι) ↦ r k.val)
            (m := fun k : (F n : Set ι) ↦ m k.val) fun j ↦ hex j.val,
          diskPuncture_apply_of_forall_notMem_ball hex]
  let R : ℝ := ‖ξ‖ + 1
  obtain ⟨M₀, hM₀⟩ := exists_uniform_upper_bound_diskPuncture hu_cont hr hdisj hm_pos z R
  let M' : ℝ := max M M₀
  have hM'_vF : ∀ n, ∀ w ∈ closedBall z R, vF n w ≤ (M' : EReal) :=
    fun n w hw ↦ (hM₀ (F n : Set ι) w hw).trans (EReal.coe_le_coe_iff.2 (le_max_right M M₀))
  have hM'_z : diskPuncture u c r m z ≤ (M' : EReal) := by
    obtain ⟨n, hn⟩ := (hev_eq z).exists
    rw [← hn]; exact hM'_vF n z (mem_closedBall_self (by positivity))
  have hcircle_mem : ∀ θ : ℝ, z + circleMap 0 1 θ • ξ ∈ closedBall z R := fun θ ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, smul_eq_mul, norm_mul,
      norm_circleMap_zero, abs_one, one_mul]; linarith
  refine deficit_lintegral_le_of_higher_bound htop (mem_univ z) (subset_univ _) (le_max_left M M₀)
    hM hM'_z ?_
  have hFn_psh : ∀ n : ℕ, IsPlurisubharmonicOn (vF n) Set.univ := fun n ↦
    isPlurisubharmonicOn_diskPuncture_finset hu_cont hu_psh hr hdisj hu_c2 hm_pos hm_le (F n)
  let g : ℕ → ℝ → ℝ≥0∞ := fun n θ ↦ ((M' : EReal) - vF n (z + circleMap 0 1 θ • ξ)).toENNReal
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦ by
    have husc_n : UpperSemicontinuous fun θ : ℝ ↦ vF n (z + circleMap 0 1 θ • ξ) :=
      (upperSemicontinuous_diskPuncture hu_cont (fun j : (F n : Set ι) ↦ hr j.val)
        (hdisj.comp_of_injective Subtype.val_injective)
        (fun j : (F n : Set ι) ↦ hm_pos j.val)).comp (by fun_prop)
    have hsub : LowerSemicontinuous fun θ : ℝ ↦ (M' : EReal) - vF n (z + circleMap 0 1 θ • ξ) := by
      refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y ↦ ?_
      have hpre : (fun θ : ℝ ↦ (M' : EReal) - vF n (z + circleMap 0 1 θ • ξ)) ⁻¹' Iic y =
          (fun θ : ℝ ↦ vF n (z + circleMap 0 1 θ • ξ)) ⁻¹' Ici ((M' : EReal) - y) := by
        ext θ; simp [EReal.coe_sub_le_comm]
      rw [hpre]; exact upperSemicontinuous_iff_isClosed_preimage.1 husc_n _
    exact EReal.continuous_toENNReal.measurable.comp hsub.measurable
  have hliminf_θ : ∀ θ : ℝ, liminf (fun n ↦ g n θ) atTop =
      ((M' : EReal) - diskPuncture u c r m (z + circleMap 0 1 θ • ξ)).toENNReal := fun θ ↦ by
    rw [liminf_congr ((hev_eq _).mono fun n hn ↦
      congrArg (fun x ↦ ((M' : EReal) - x).toENNReal) hn), liminf_const]
  have hliminf_z : liminf (fun n ↦ ((M' : EReal) - vF n z).toENNReal) atTop =
      ((M' : EReal) - diskPuncture u c r m z).toENNReal := by
    rw [liminf_congr ((hev_eq z).mono fun n hn ↦
      congrArg (fun x ↦ ((M' : EReal) - x).toENNReal) hn), liminf_const]
  have hfatou := lintegral_liminf_le (u := atTop)
    (μ := volume.restrict (Ioc (0 : ℝ) (2 * π))) hg_meas
  simp_rw [hliminf_θ] at hfatou
  exact calc
    (ENNReal.ofReal (2 * π))⁻¹ * (∫⁻ θ in Ioc (0 : ℝ) (2 * π),
        ((M' : EReal) - diskPuncture u c r m (z + circleMap 0 1 θ • ξ)).toENNReal)
      ≤ (ENNReal.ofReal (2 * π))⁻¹ * liminf (fun n ↦ ∫⁻ θ in Ioc (0 : ℝ) (2 * π), g n θ) atTop :=
        mul_le_mul_of_nonneg_left hfatou zero_le
    _ = liminf (fun n ↦ (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * π), g n θ) atTop :=
        (ENNReal.liminf_const_mul_of_ne_top (f := atTop)
          (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne')).symm
    _ ≤ liminf (fun n ↦ ((M' : EReal) - vF n z).toENNReal) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n ↦
          (hFn_psh n).deficit_lintegral_le (mem_univ z) (subset_univ _)
            fun θ _ ↦ hM'_vF n _ (hcircle_mem θ))
    _ = ((M' : EReal) - diskPuncture u c r m z).toENNReal := hliminf_z

/-- **The Puncture Lemma (countable family).** Given a continuous globally plurisubharmonic
function `u : ℂ → ℝ` and a countable pairwise disjoint family of open disks `ball (c k) (r k)` on
which `u` is `C²` with `Δ u ≥ m k > 0`, there exists a globally plurisubharmonic `v : ℂ → EReal`
agreeing with `u` outside the union of the disks, taking `⊥` precisely at the centers `c k`,
bounded above on each disk by `sSup (u '' sphere (c k) (r k))`, and satisfying the quantitative
logarithmic decay bound on every concentric disk `closedBall (c k) (δ * r k)` (`0 < δ < 1`). -/
theorem exists_isPlurisubharmonicOn_puncture {ι : Type*} [Countable ι] {u : ℂ → ℝ}
    (hu_cont : Continuous u) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {c : ι → ℂ} {r m : ι → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hu_c2 : ∀ k, ContDiffOn ℝ 2 u (ball (c k) (r k)))
    (hm_pos : ∀ k, 0 < m k) (hm_le : ∀ k, ∀ z ∈ ball (c k) (r k), m k ≤ Δ u z) :
    ∃ v : ℂ → EReal, IsPlurisubharmonicOn v Set.univ ∧
      (∀ z, (∀ k, z ∉ ball (c k) (r k)) → v z = (u z : EReal)) ∧
      (∀ k, v (c k) = ⊥) ∧ (∀ z, (∀ k, z ≠ c k) → v z ≠ ⊥) ∧
      (∀ k, ∀ z ∈ ball (c k) (r k), v z ≤ ((sSup (u '' sphere (c k) (r k)) : ℝ) : EReal)) ∧
      (∀ k, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ closedBall (c k) (δ * r k),
        v z ≤ ((sSup (u '' ball (c k) (r k)) -
          (1 / 4 : ℝ) * (r k) ^ 2 * m k * Real.log (1 / δ) : ℝ) : EReal)) :=
  ⟨diskPuncture u c r m,
    isPlurisubharmonicOn_diskPuncture hu_cont hu_psh hr hdisj hu_c2 hm_pos hm_le,
    fun _ hz ↦ diskPuncture_apply_of_forall_notMem_ball hz,
    fun k ↦ diskPuncture_center_eq_bot hr hdisj hm_pos k,
    fun _ hz ↦ diskPuncture_ne_bot_of_forall_ne_center hr hz,
    fun _ _ hz ↦ diskPuncture_le_sSup_sphere hu_cont hr hdisj hm_pos hz,
    fun _ _ hδ _ hz ↦ diskPuncture_le_sSup_ball_sub_log hu_cont hr hdisj hm_pos hδ hz⟩

/-- **The Puncture Lemma (`sInf` Laplacian lower bound).** Specialization of
`Complex.exists_isPlurisubharmonicOn_puncture` taking `m k := sInf (Δ u '' ball (c k) (r k))` when
each image `Δ u '' ball (c k) (r k)` has strictly positive infimum. -/
theorem exists_isPlurisubharmonicOn_puncture_of_sInf_laplacian_pos {ι : Type*} [Countable ι]
    {u : ℂ → ℝ} (hu_cont : Continuous u)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {c : ι → ℂ} {r : ι → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hu_c2 : ∀ k, ContDiffOn ℝ 2 u (ball (c k) (r k)))
    (hΔ_pos : ∀ k, 0 < sInf (Δ u '' ball (c k) (r k))) :
    ∃ v : ℂ → EReal, IsPlurisubharmonicOn v Set.univ ∧
      (∀ z, (∀ k, z ∉ ball (c k) (r k)) → v z = (u z : EReal)) ∧
      (∀ k, v (c k) = ⊥) ∧ (∀ z, (∀ k, z ≠ c k) → v z ≠ ⊥) ∧
      (∀ k, ∀ z ∈ ball (c k) (r k), v z ≤ ((sSup (u '' sphere (c k) (r k)) : ℝ) : EReal)) ∧
      (∀ k, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ closedBall (c k) (δ * r k),
        v z ≤ ((sSup (u '' ball (c k) (r k)) -
          (1 / 4 : ℝ) * (r k) ^ 2 * sInf (Δ u '' ball (c k) (r k)) * Real.log (1 / δ) : ℝ) :
          EReal)) := by
  have hΔ_bdd : ∀ k, BddBelow (Δ u '' ball (c k) (r k)) := fun k ↦
    ⟨0, by
      rintro _ ⟨z, hz, rfl⟩
      exact (isPlurisubharmonicOn_coe_iff_laplacian_nonneg isOpen_ball (hu_c2 k)).1
        (hu_psh.mono (subset_univ _)) z hz⟩
  exact exists_isPlurisubharmonicOn_puncture hu_cont hu_psh hr hdisj hu_c2 hΔ_pos
    fun k z hz ↦ csInf_le (hΔ_bdd k) ⟨z, hz, rfl⟩

/-- **The Puncture Lemma (finite family indexed by `Fin N`).** -/
theorem exists_isPlurisubharmonicOn_puncture_fin {N : ℕ} {u : ℂ → ℝ}
    (hu_cont : Continuous u) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {c : Fin N → ℂ} {r m : Fin N → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hu_c2 : ∀ k, ContDiffOn ℝ 2 u (ball (c k) (r k)))
    (hm_pos : ∀ k, 0 < m k) (hm_le : ∀ k, ∀ z ∈ ball (c k) (r k), m k ≤ Δ u z) :
    ∃ v : ℂ → EReal, IsPlurisubharmonicOn v Set.univ ∧
      (∀ z, (∀ k, z ∉ ball (c k) (r k)) → v z = (u z : EReal)) ∧
      (∀ k, v (c k) = ⊥) ∧ (∀ z, (∀ k, z ≠ c k) → v z ≠ ⊥) ∧
      (∀ k, ∀ z ∈ ball (c k) (r k), v z ≤ ((sSup (u '' sphere (c k) (r k)) : ℝ) : EReal)) ∧
      (∀ k, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ closedBall (c k) (δ * r k),
        v z ≤ ((sSup (u '' ball (c k) (r k)) -
          (1 / 4 : ℝ) * (r k) ^ 2 * m k * Real.log (1 / δ) : ℝ) : EReal)) :=
  exists_isPlurisubharmonicOn_puncture hu_cont hu_psh hr hdisj hu_c2 hm_pos hm_le

/-- **The Puncture Lemma (sequential family indexed by `ℕ`).** -/
theorem exists_isPlurisubharmonicOn_puncture_nat {u : ℂ → ℝ}
    (hu_cont : Continuous u) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {c : ℕ → ℂ} {r m : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hu_c2 : ∀ k, ContDiffOn ℝ 2 u (ball (c k) (r k)))
    (hm_pos : ∀ k, 0 < m k) (hm_le : ∀ k, ∀ z ∈ ball (c k) (r k), m k ≤ Δ u z) :
    ∃ v : ℂ → EReal, IsPlurisubharmonicOn v Set.univ ∧
      (∀ z, (∀ k, z ∉ ball (c k) (r k)) → v z = (u z : EReal)) ∧
      (∀ k, v (c k) = ⊥) ∧ (∀ z, (∀ k, z ≠ c k) → v z ≠ ⊥) ∧
      (∀ k, ∀ z ∈ ball (c k) (r k), v z ≤ ((sSup (u '' sphere (c k) (r k)) : ℝ) : EReal)) ∧
      (∀ k, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ closedBall (c k) (δ * r k),
        v z ≤ ((sSup (u '' ball (c k) (r k)) -
          (1 / 4 : ℝ) * (r k) ^ 2 * m k * Real.log (1 / δ) : ℝ) : EReal)) :=
  exists_isPlurisubharmonicOn_puncture hu_cont hu_psh hr hdisj hu_c2 hm_pos hm_le

end Puncture

/-! ### Active witness on `ℂ` -/

section Witness

/-- Active witness for `Complex.exists_isPlurisubharmonicOn_puncture` applied to `u(z) = ‖z‖ ^ 2`
(`Δ u ≡ 4`) on `Metric.ball 0 1`, yielding a globally plurisubharmonic `v : ℂ → EReal` with
`v 0 = ⊥`, `v 2 = 4`, and `v z = ‖z‖ ^ 2` for all `1 ≤ ‖z‖`. -/
theorem exists_isPlurisubharmonicOn_puncture_norm_sq_ball_zero_one :
    ∃ v : ℂ → EReal, IsPlurisubharmonicOn v Set.univ ∧ v 0 = ⊥ ∧ v 2 = (4 : EReal) ∧
      (∀ z : ℂ, 1 ≤ ‖z‖ → v z = ((‖z‖ ^ 2 : ℝ) : EReal)) := by
  let u : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2
  have hu_c2 : ContDiff ℝ 2 u := contDiff_norm_sq ℝ
  have hΔ : ∀ z : ℂ, Δ u z = 4 := fun z ↦ by
    rw [TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]; norm_num
  have hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ :=
    isPlurisubharmonicOn_coe_of_laplacian_nonneg isOpen_univ hu_c2.contDiffOn
      fun z _ ↦ by rw [hΔ z]; norm_num
  obtain ⟨v, hv_psh, hv_out, hv_bot, -, -, -⟩ :=
    exists_isPlurisubharmonicOn_puncture_fin (N := 1) hu_c2.continuous hu_psh
      (c := fun _ ↦ (0 : ℂ)) (r := fun _ ↦ (1 : ℝ)) (m := fun _ ↦ (4 : ℝ)) (fun _ ↦ zero_lt_one)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) (fun _ ↦ hu_c2.contDiffOn)
      (fun _ ↦ by norm_num) (fun _ z _ ↦ by rw [hΔ z])
  have hv_ext : ∀ z : ℂ, 1 ≤ ‖z‖ → v z = ((‖z‖ ^ 2 : ℝ) : EReal) := fun z hz ↦
    hv_out z fun _ hmem ↦ by rw [mem_ball_zero_iff] at hmem; linarith
  refine ⟨v, hv_psh, hv_bot 0, ?_, hv_ext⟩
  have hval := hv_ext 2 (by norm_num)
  have hnorm2 : (‖(2 : ℂ)‖ ^ 2 : ℝ) = 4 := by norm_num
  rw [hnorm2] at hval; exact_mod_cast hval

end Witness

end Complex
