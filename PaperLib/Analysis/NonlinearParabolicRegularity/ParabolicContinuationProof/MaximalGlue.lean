module

public import PaperLib.Analysis.NonlinearParabolicRegularity.BoundaryCharts
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SeeleyCorner
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.Uniqueness

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.CompatPoly
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Gluing and Extension Helpers for Maximal Parabolic Continuation

Provides the (under standard Lean axioms) gluing and extension infrastructure used to construct
maximal smooth
solutions of autonomous nonlinear parabolic initial-boundary value problems from short-time
existence and uniqueness:
* Locally finite smooth time partition-of-unity gluing (`gluedTimeSol`) of an increasing cofinal
  sequence of admissible smooth solutions on `closure Q × [0, T_k]` into a single `C^∞` solution
  on `closure Q × [0, T_max)`.
* Uniform-in-space time-Cauchy continuous extension (`endpointDerivExtend`) of all space-time
  `iteratedFDeriv`s to the closed terminal cylinder `closure Q × [0, T_star]`.
* Finite `C^∞` spatial partitions of unity on compact subsets of `EuclideanSpace ℝ (Fin n)`
  (`exists_spatial_pou_of_compact`).

## Main declarations

* `TauCeti.PDE.gluedTimeSol`, `TauCeti.PDE.gluedTimeSol_def`, `TauCeti.PDE.gluedTimeSol_apply`,
  `TauCeti.PDE.gluedTimeSol_eq_on`, `TauCeti.PDE.contDiffAt_gluedTimeSol`.
* `TauCeti.PDE.endpointDerivExtend`, `TauCeti.PDE.endpointDerivExtend_def`,
  `TauCeti.PDE.endpointDerivExtend_apply`, `TauCeti.PDE.continuousOn_endpointDerivExtend`,
  `TauCeti.PDE.endpointDerivExtend_eq_iteratedFDeriv`.
* `TauCeti.PDE.exists_spatial_pou_of_compact`,
  `TauCeti.PDE.exists_spatial_extension_from_closure`,
  `TauCeti.PDE.exists_backward_boundary_extension`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ContDiff ENNReal

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet4 (n : ℕ) := Euc n × ℝ × Euc n × Mat n

/-! ### Section 1: Locally finite smooth time gluing -/

section TimeGluing

/-- Left transition cutoff for the `k`-th time partition-of-unity window. -/
@[expose] def timeCutLeft (T : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then T 0 / 3 else (2 * T (k - 1) + T k) / 3

/-- Right transition cutoff for the `k`-th time partition-of-unity window. -/
@[expose] def timeCutRight (T : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 2 * T 0 / 3 else (T (k - 1) + 2 * T k) / 3

/-- Smooth cutoff `1` on `(-∞, timeCutLeft T k]` and `0` on `[timeCutRight T k, ∞)`. -/
@[expose] def timePhi (T : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((timeCutRight T k - t) / (timeCutRight T k - timeCutLeft T k))

/-- Locally finite smooth time partition of unity associated to an increasing sequence `T`. -/
@[expose] def timePsi (T : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => timePhi T 0
  | k + 1 => fun t ↦ timePhi T (k + 1) t - timePhi T k t

private lemma timeCutLeft_lt_right {T : ℕ → ℝ} (hT0 : 0 < T 0) (hT : StrictMono T) (k : ℕ) :
    timeCutLeft T k < timeCutRight T k := by
  cases k with
  | zero => dsimp only [timeCutLeft, timeCutRight]; simp only [↓reduceIte]; linarith
  | succ k =>
    dsimp only [timeCutLeft, timeCutRight]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    linarith [hT (Nat.lt_succ_self k)]

private lemma timeCutRight_lt_T {T : ℕ → ℝ} (hT0 : 0 < T 0) (hT : StrictMono T) (k : ℕ) :
    timeCutRight T k < T k := by
  cases k with
  | zero => dsimp only [timeCutRight]; simp only [↓reduceIte]; linarith
  | succ k =>
    dsimp only [timeCutRight]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    linarith [hT (Nat.lt_succ_self k)]

private lemma T_lt_timeCutLeft_succ {T : ℕ → ℝ} (hT : StrictMono T) (k : ℕ) :
    T k < timeCutLeft T (k + 1) := by
  dsimp only [timeCutLeft]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  linarith [hT (Nat.lt_succ_self k)]

private lemma timeCutLeft_mono {T : ℕ → ℝ} (hT0 : 0 < T 0) (hT : StrictMono T) :
    Monotone (timeCutLeft T) := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha; rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · refine (ih (Nat.le_of_lt_succ hlt)).trans ?_
      exact ((timeCutLeft_lt_right hT0 hT b).trans (timeCutRight_lt_T hT0 hT b)).le.trans
        (T_lt_timeCutLeft_succ hT b).le

private lemma contDiff_timePhi (T : ℕ → ℝ) (k : ℕ) : ContDiff ℝ ∞ (timePhi T k) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

private lemma contDiff_timePsi (T : ℕ → ℝ) (k : ℕ) : ContDiff ℝ ∞ (timePsi T k) := by
  cases k with
  | zero => exact contDiff_timePhi T 0
  | succ k => exact (contDiff_timePhi T (k + 1)).sub (contDiff_timePhi T k)

private lemma timePhi_eq_one {T : ℕ → ℝ} (hT0 : 0 < T 0) (hT : StrictMono T) {k : ℕ} {t : ℝ}
    (ht : t ≤ timeCutLeft T k) : timePhi T k t = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr (timeCutLeft_lt_right hT0 hT k))).mpr (by linarith))

private lemma timePhi_eq_zero {T : ℕ → ℝ} (hT0 : 0 < T 0) (hT : StrictMono T) {k : ℕ} {t : ℝ}
    (ht : timeCutRight T k ≤ t) : timePhi T k t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr (timeCutLeft_lt_right hT0 hT k)).le)

private lemma timePsi_eq_zero_of_le_left {T : ℕ → ℝ} (hT0 : 0 < T 0) (hT : StrictMono T)
    {m k : ℕ} (hm : m < k) {t : ℝ} (ht : t ≤ timeCutLeft T m) : timePsi T k t = 0 := by
  cases k with
  | zero => omega
  | succ r =>
    have hmr : m ≤ r := Nat.lt_succ_iff.mp hm
    have h1 : t ≤ timeCutLeft T r := ht.trans (timeCutLeft_mono hT0 hT hmr)
    have h2 : t ≤ timeCutLeft T (r + 1) :=
      ht.trans (timeCutLeft_mono hT0 hT (Nat.le_succ_of_le hmr))
    simp only [timePsi, timePhi_eq_one hT0 hT h2, timePhi_eq_one hT0 hT h1, sub_self]

private lemma timePsi_eq_zero_of_right_le {T : ℕ → ℝ} (hT0 : 0 < T 0) (hT : StrictMono T)
    {k : ℕ} {t : ℝ} (ht : timeCutRight T k ≤ t) : timePsi T k t = 0 := by
  cases k with
  | zero => exact timePhi_eq_zero hT0 hT ht
  | succ r =>
    have hr : timeCutRight T r ≤ t :=
      ((timeCutRight_lt_T hT0 hT r).trans
        ((T_lt_timeCutLeft_succ hT r).trans (timeCutLeft_lt_right hT0 hT (r + 1)))).le.trans ht
    simp only [timePsi, timePhi_eq_zero hT0 hT ht, timePhi_eq_zero hT0 hT hr, sub_self]

private lemma sum_range_timePsi (T : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (N + 1), timePsi T k t = timePhi T N t := by
  induction N with
  | zero => simp [timePsi]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    dsimp only [timePsi]
    ring

/-- Smooth locally finite time-gluing of a sequence of functions `u_seq k` along a strictly
increasing horizon sequence `T k`. -/
def gluedTimeSol (T : ℕ → ℝ) (u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∑' k : ℕ, timePsi T k t * u_seq k x t

/-- Definitional unfolding of `gluedTimeSol`. -/
theorem gluedTimeSol_def (T : ℕ → ℝ) (u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    gluedTimeSol T u_seq = fun x t ↦ ∑' k : ℕ, timePsi T k t * u_seq k x t := by
  funext x t; rw [gluedTimeSol]

/-- Pointwise evaluation formula for `gluedTimeSol`. -/
@[simp, grind =] theorem gluedTimeSol_apply (T : ℕ → ℝ)
    (u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    gluedTimeSol T u_seq x t = ∑' k : ℕ, timePsi T k t * u_seq k x t := by
  rw [gluedTimeSol]

private lemma gluedTimeSol_eq_sum_range {T : ℕ → ℝ} (hT0 : 0 < T 0) (hT : StrictMono T)
    (u_seq : ℕ → Euc n → ℝ → ℝ) {m : ℕ} (x : Euc n) {t : ℝ} (ht : t ≤ timeCutLeft T (m + 1)) :
    gluedTimeSol T u_seq x t =
      ∑ k ∈ Finset.range (m + 2), timePsi T k t * u_seq k x t := by
  rw [gluedTimeSol_apply]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hlt : m + 1 < k := by
    rw [Finset.mem_range, not_lt] at hk
    omega
  rw [timePsi_eq_zero_of_le_left hT0 hT hlt ht, zero_mul]

/-- On `S × [0, T m]`, the glued solution `gluedTimeSol T u_seq` equals `u_seq m` whenever the
sequence agrees on overlaps. -/
theorem gluedTimeSol_eq_on {S : Set (EuclideanSpace ℝ (Fin n))} {T : ℕ → ℝ}
    (hT0 : 0 < T 0) (hT : StrictMono T)
    {u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hagree : ∀ j k, j ≤ k → ∀ x ∈ S, ∀ t ∈ Icc 0 (T j), u_seq j x t = u_seq k x t)
    (m : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) {t : ℝ} (ht : t ∈ Icc 0 (T m)) :
    gluedTimeSol T u_seq x t = u_seq m x t := by
  have htle : t ≤ timeCutLeft T (m + 1) := ht.2.trans (T_lt_timeCutLeft_succ hT m).le
  rw [gluedTimeSol_eq_sum_range hT0 hT u_seq x htle]
  have hterm : ∀ k ∈ Finset.range (m + 2),
      timePsi T k t * u_seq k x t = timePsi T k t * u_seq m x t := fun k _ ↦ by
    by_cases hlt : t < timeCutRight T k
    · have ht_k : t ∈ Icc 0 (T k) := ⟨ht.1, (hlt.trans (timeCutRight_lt_T hT0 hT k)).le⟩
      rcases le_total k m with hkm | hmk
      · rw [hagree k m hkm x hx t ht_k]
      · rw [hagree m k hmk x hx t ht]
    · push Not at hlt
      rw [timePsi_eq_zero_of_right_le hT0 hT hlt, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_range_timePsi,
    timePhi_eq_one hT0 hT htle, one_mul]

/-- Local `C^∞` smoothness of `gluedTimeSol T u_seq` on `S × [0, T_max)` when each `u_seq k` is
`C^∞` on `S × [0, T k]`. -/
theorem contDiffAt_gluedTimeSol {S : Set (EuclideanSpace ℝ (Fin n))} {T : ℕ → ℝ}
    (hT0 : 0 < T 0) (hT : StrictMono T)
    {u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsm : ∀ k, ∀ z ∈ S ×ˢ Icc 0 (T k), ContDiffAt ℝ ∞ (uncurry (u_seq k)) z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) {t : ℝ} (ht0 : 0 ≤ t)
    {m : ℕ} (htm : t < T m) :
    ContDiffAt ℝ ∞ (uncurry (gluedTimeSol T u_seq)) (x, t) := by
  have hev_eq : uncurry (gluedTimeSol T u_seq) =ᶠ[𝓝 (x, t)]
      fun z : Euc n × ℝ ↦ ∑ k ∈ Finset.range (m + 2), timePsi T k z.2 * u_seq k z.1 z.2 := by
    have hlt_cut : t < timeCutLeft T (m + 1) := htm.trans (T_lt_timeCutLeft_succ hT m)
    filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds hlt_cut] with z hz
    exact gluedTimeSol_eq_sum_range hT0 hT u_seq z.1 (le_of_lt hz)
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev_eq
  refine ContDiffAt.sum fun k _ ↦ ?_
  by_cases hle : t ≤ timeCutRight T k
  · have htk : t ∈ Icc 0 (T k) := ⟨ht0, hle.trans_lt (timeCutRight_lt_T hT0 hT k) |>.le⟩
    exact ((contDiff_timePsi T k).contDiffAt.comp (x, t) contDiffAt_snd).mul
      (hsm k (x, t) ⟨hx, htk⟩)
  · push Not at hle
    have hev0 : (fun z : Euc n × ℝ ↦ timePsi T k z.2 * u_seq k z.1 z.2) =ᶠ[𝓝 (x, t)] 0 := by
      filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hle] with z hz
      simp [timePsi_eq_zero_of_right_le hT0 hT (le_of_lt hz)]
    exact contDiffAt_const.congr_of_eventuallyEq hev0

end TimeGluing

/-! ### Section 2: Uniform Cauchy extension of `iteratedFDeriv` to `[0, T_star]` -/

section EndpointExtension

private abbrev CMM (n m : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ

/-- Continuous extension of `iteratedFDeriv ℝ m (uncurry u)` from `S × [0, T_star)` to
`S × [0, T_star]`, taking left limits along `𝓝[<] T_star` at `t = T_star`. -/
def endpointDerivExtend (T_star : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (m : ℕ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ :=
  if z.2 < T_star then iteratedFDeriv ℝ m (uncurry u) z
  else limUnder (𝓝[<] T_star) (fun s ↦ iteratedFDeriv ℝ m (uncurry u) (z.1, s))

/-- Definitional unfolding of `endpointDerivExtend`. -/
theorem endpointDerivExtend_def (T_star : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (m : ℕ) :
    endpointDerivExtend T_star u m = fun z ↦
      if z.2 < T_star then iteratedFDeriv ℝ m (uncurry u) z
      else limUnder (𝓝[<] T_star) (fun s ↦ iteratedFDeriv ℝ m (uncurry u) (z.1, s)) := by
  funext z; rw [endpointDerivExtend]

/-- Pointwise evaluation formula for `endpointDerivExtend`. -/
@[simp, grind =] theorem endpointDerivExtend_apply (T_star : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (m : ℕ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    endpointDerivExtend T_star u m z =
      if z.2 < T_star then iteratedFDeriv ℝ m (uncurry u) z
      else limUnder (𝓝[<] T_star) (fun s ↦ iteratedFDeriv ℝ m (uncurry u) (z.1, s)) := by
  rw [endpointDerivExtend]

/-- On `S × [0, T_star)`, `endpointDerivExtend` agrees with `iteratedFDeriv ℝ m (uncurry u)`. -/
theorem endpointDerivExtend_eq_iteratedFDeriv {S : Set (EuclideanSpace ℝ (Fin n))}
    {T_star : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (m : ℕ)
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z ∈ S ×ˢ Ico 0 T_star) :
    endpointDerivExtend T_star u m z = iteratedFDeriv ℝ m (uncurry u) z := by
  rw [endpointDerivExtend_apply, ite_eq_left_iff]
  exact fun h ↦ absurd hz.2.2 h

private lemma iteratedFDeriv_time_lip {S : Set (Euc n)} {T_star : ℝ}
    {u : Euc n → ℝ → ℝ}
    (hu_sm : ∀ z ∈ S ×ˢ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) z)
    {m : ℕ} {C_succ : ℝ}
    (hC : ∀ x ∈ S, ∀ t ∈ Ico 0 T_star, ‖iteratedFDeriv ℝ (m + 1) (uncurry u) (x, t)‖ ≤ C_succ)
    {x : Euc n} (hx : x ∈ S) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ico 0 T_star) (ht₂ : t₂ ∈ Ico 0 T_star) :
    ‖iteratedFDeriv ℝ m (uncurry u) (x, t₁) - iteratedFDeriv ℝ m (uncurry u) (x, t₂)‖ ≤
      C_succ * |t₁ - t₂| := by
  let f : ℝ → CMM n m := fun s ↦ iteratedFDeriv ℝ m (uncurry u) (x, s)
  have hdiff : ∀ s ∈ Ico 0 T_star, DifferentiableAt ℝ f s := fun s hs ↦ by
    have hd := ((hu_sm (x, s) ⟨hx, hs⟩).differentiableAt_iteratedFDeriv
      (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)))
    exact hd.comp s ((differentiableAt_const x).prodMk differentiableAt_id)
  have hderiv_le : ∀ s ∈ Ico 0 T_star, ‖deriv f s‖ ≤ C_succ := fun s hs ↦ by
    have hd := ((hu_sm (x, s) ⟨hx, hs⟩).differentiableAt_iteratedFDeriv
      (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦ (x, τ)) ((0 : Euc n), (1 : ℝ)) s :=
      (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    have hcomp := hd.comp_hasDerivAt s hline
    change ‖deriv (iteratedFDeriv ℝ m (uncurry u) ∘ Prod.mk x) s‖ ≤ C_succ
    rw [hcomp.deriv]
    have hle1 : ‖fderiv ℝ (iteratedFDeriv ℝ m (uncurry u)) (x, s) ((0 : Euc n), (1 : ℝ))‖ ≤
        ‖fderiv ℝ (iteratedFDeriv ℝ m (uncurry u)) (x, s)‖ * ‖((0 : Euc n), (1 : ℝ))‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hnorm01 : ‖((0 : Euc n), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have hnorm_fd : ‖fderiv ℝ (iteratedFDeriv ℝ m (uncurry u)) (x, s)‖ =
        ‖iteratedFDeriv ℝ (m + 1) (uncurry u) (x, s)‖ := by
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [hnorm01, mul_one, hnorm_fd] at hle1
    exact hle1.trans (hC x hx s hs)
  have hmv := (convex_Ico 0 T_star).norm_image_sub_le_of_norm_deriv_le
    hdiff hderiv_le ht₂ ht₁
  simpa [f, Real.norm_eq_abs, abs_sub_comm] using hmv

private lemma tendsto_endpointDerivExtend_nhdsLT {S : Set (Euc n)} {T_star : ℝ}
    (hT_pos : 0 < T_star) {u : Euc n → ℝ → ℝ}
    (hu_sm : ∀ z ∈ S ×ˢ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) z)
    {m : ℕ} {C_succ : ℝ} (hC_nn : 0 ≤ C_succ)
    (hC : ∀ x ∈ S, ∀ t ∈ Ico 0 T_star, ‖iteratedFDeriv ℝ (m + 1) (uncurry u) (x, t)‖ ≤ C_succ)
    {x : Euc n} (hx : x ∈ S) :
    Tendsto (fun s ↦ iteratedFDeriv ℝ m (uncurry u) (x, s)) (𝓝[<] T_star)
      (𝓝 (endpointDerivExtend T_star u m (x, T_star))) := by
  rw [endpointDerivExtend_apply, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl T_star h).elim]
  let f : ℝ → CMM n m := fun s ↦ iteratedFDeriv ℝ m (uncurry u) (x, s)
  have hcf : Cauchy (Filter.map f (𝓝[<] T_star)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    let δ : ℝ := min (T_star / 2) (ε / (2 * (C_succ + 1)))
    have hδ : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ_le : δ ≤ T_star / 2 := min_le_left _ _
    refine ⟨f '' Ioo (T_star - δ) T_star, ?_, ?_⟩
    · exact Filter.image_mem_map (Ioo_mem_nhdsLT (by linarith))
    · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      have h1 : s₁ ∈ Ico 0 T_star := ⟨by linarith [hs₁.1], hs₁.2⟩
      have h2 : s₂ ∈ Ico 0 T_star := ⟨by linarith [hs₂.1], hs₂.2⟩
      rw [dist_eq_norm]
      have hlip := iteratedFDeriv_time_lip hu_sm hC hx h1 h2
      have hdiff : |s₁ - s₂| ≤ δ :=
        abs_le.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
      have hle2 : C_succ * |s₁ - s₂| ≤ C_succ * (ε / (2 * (C_succ + 1))) :=
        mul_le_mul_of_nonneg_left (hdiff.trans (min_le_right _ _)) hC_nn
      have hltε : C_succ * (ε / (2 * (C_succ + 1))) < ε := by
        have hpos : 0 < C_succ + 1 := by linarith
        calc C_succ * (ε / (2 * (C_succ + 1)))
            ≤ (C_succ + 1) * (ε / (2 * (C_succ + 1))) := by gcongr; linarith
          _ = ε / 2 := by field_simp [hpos.ne']
          _ < ε := by linarith
      exact hlip.trans_lt (hle2.trans_lt hltε)
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcf
  exact tendsto_nhds_limUnder ⟨L, hL⟩

/-- Continuity of `endpointDerivExtend T_star u m` on the closed cylinder `S × [0, T_star]`. -/
theorem continuousOn_endpointDerivExtend {S : Set (EuclideanSpace ℝ (Fin n))} {T_star : ℝ}
    (hT_pos : 0 < T_star) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_sm : ∀ z ∈ S ×ˢ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) z)
    (hCm : ∀ m, ∃ C_m ≥ 0, ∀ x ∈ S, ∀ t ∈ Ico 0 T_star,
      ‖iteratedFDeriv ℝ m (uncurry u) (x, t)‖ ≤ C_m)
    (m : ℕ) :
    ContinuousOn (endpointDerivExtend T_star u m) (S ×ˢ Icc 0 T_star) := by
  obtain ⟨C_succ, hC_nn, hC⟩ := hCm (m + 1)
  have hcont_lt : ContinuousOn (iteratedFDeriv ℝ m (uncurry u)) (S ×ˢ Ico 0 T_star) :=
    fun z hz ↦ ((hu_sm z hz).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  rintro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩
  rcases eq_or_lt_of_le ht₀.2 with ht₀_eq | ht₀_lt
  · change t₀ = T_star at ht₀_eq
    have hgoal : ContinuousWithinAt (endpointDerivExtend T_star u m) (S ×ˢ Icc 0 T_star)
        (x₀, T_star) := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let δ_t : ℝ := min (T_star / 2) (ε / (4 * (C_succ + 1)))
      have hδt_pos : 0 < δ_t := lt_min (by linarith) (by positivity)
      have hδt_le : δ_t ≤ T_star / 2 := min_le_left _ _
      let s₀ : ℝ := T_star - δ_t
      have hs₀_mem : s₀ ∈ Ico 0 T_star := ⟨by linarith, by linarith⟩
      have hs₀_lt : s₀ < T_star := hs₀_mem.2
      have hclose : ∀ x ∈ S, ∀ t ∈ Icc s₀ T_star,
          dist (endpointDerivExtend T_star u m (x, t))
            (iteratedFDeriv ℝ m (uncurry u) (x, s₀)) ≤ ε / 4 := by
        intro x hx t ht
        have ht_mem : t ∈ Icc 0 T_star := ⟨hs₀_mem.1.trans ht.1, ht.2⟩
        have hlip_le : ∀ s ∈ Ico s₀ T_star,
            dist (iteratedFDeriv ℝ m (uncurry u) (x, s))
              (iteratedFDeriv ℝ m (uncurry u) (x, s₀)) ≤ ε / 4 := fun s hs ↦ by
          have hs_mem : s ∈ Ico 0 T_star := ⟨hs₀_mem.1.trans hs.1, hs.2⟩
          rw [dist_eq_norm]
          have hlip := iteratedFDeriv_time_lip hu_sm hC hx hs_mem hs₀_mem
          have hsd : |s - s₀| ≤ δ_t := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hle2 : C_succ * |s - s₀| ≤ C_succ * (ε / (4 * (C_succ + 1))) :=
            mul_le_mul_of_nonneg_left (hsd.trans (min_le_right _ _)) hC_nn
          have hpos : 0 < C_succ + 1 := by linarith
          have hlt4 : C_succ * (ε / (4 * (C_succ + 1))) ≤ ε / 4 := by
            calc C_succ * (ε / (4 * (C_succ + 1)))
                ≤ (C_succ + 1) * (ε / (4 * (C_succ + 1))) := by gcongr; linarith
              _ = ε / 4 := by field_simp [hpos.ne']
          exact hlip.trans (hle2.trans hlt4)
        rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
        · rw [ht_eq]
          have htend := tendsto_endpointDerivExtend_nhdsLT hT_pos hu_sm hC_nn hC hx
          have hev : ∀ᶠ s in 𝓝[<] T_star,
              dist (iteratedFDeriv ℝ m (uncurry u) (x, s))
                (iteratedFDeriv ℝ m (uncurry u) (x, s₀)) ≤ ε / 4 :=
            Filter.eventually_of_mem (Ioo_mem_nhdsLT hs₀_lt) fun s hs ↦ hlip_le s ⟨hs.1.le, hs.2⟩
          exact le_of_tendsto (htend.dist tendsto_const_nhds) hev
        · rw [endpointDerivExtend_eq_iteratedFDeriv m ⟨hx, ⟨ht_mem.1, ht_lt⟩⟩]
          exact hlip_le t ⟨ht.1, ht_lt⟩
      obtain ⟨δ_x, hδx_pos, hδx⟩ := Metric.continuousWithinAt_iff.mp
        ((hcont_lt.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, hs₀_mem⟩) x₀ hx₀) (ε / 4) (by positivity)
      refine ⟨min δ_x δ_t, lt_min hδx_pos hδt_pos, fun ⟨x, t⟩ ⟨hx, ht⟩ hdist ↦ ?_⟩
      have hdist_x : dist x x₀ < δ_x := (le_max_left (dist x x₀) (dist t T_star)).trans_lt
        (hdist.trans_le (min_le_left _ _))
      have hdist_t : dist t T_star < δ_t := (le_max_right (dist x x₀) (dist t T_star)).trans_lt
        (hdist.trans_le (min_le_right _ _))
      have ht_Icc : t ∈ Icc s₀ T_star := ⟨by linarith [(abs_lt.mp hdist_t).1], ht.2⟩
      have h1 := hclose x hx t ht_Icc
      have h2 : dist (iteratedFDeriv ℝ m (uncurry u) (x, s₀))
          (iteratedFDeriv ℝ m (uncurry u) (x₀, s₀)) ≤ ε / 4 := by
        simpa [s₀] using (hδx hx hdist_x).le
      have h3 := hclose x₀ hx₀ T_star ⟨hs₀_lt.le, le_rfl⟩
      calc dist (endpointDerivExtend T_star u m (x, t))
            (endpointDerivExtend T_star u m (x₀, T_star))
          ≤ dist (endpointDerivExtend T_star u m (x, t))
              (iteratedFDeriv ℝ m (uncurry u) (x, s₀)) +
            dist (iteratedFDeriv ℝ m (uncurry u) (x, s₀))
              (iteratedFDeriv ℝ m (uncurry u) (x₀, s₀)) +
            dist (iteratedFDeriv ℝ m (uncurry u) (x₀, s₀))
              (endpointDerivExtend T_star u m (x₀, T_star)) :=
            dist_triangle4 _ _ _ _
        _ ≤ ε / 4 + ε / 4 + ε / 4 :=
            add_le_add (add_le_add h1 h2) (by rw [dist_comm]; exact h3)
        _ < ε := by linarith
    simpa only [ht₀_eq] using hgoal
  · have hnhds : S ×ˢ Ico 0 T_star ∈ 𝓝[S ×ˢ Icc 0 T_star] (x₀, t₀) := by
      rw [nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod self_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio T_star, isOpen_Iio, ht₀_lt, fun t ⟨ht_lt, ht_Icc⟩ ↦
          ⟨ht_Icc.1, ht_lt⟩⟩)
    refine ((hcont_lt (x₀, t₀) ⟨hx₀, ⟨ht₀.1, ht₀_lt⟩⟩).mono_of_mem_nhdsWithin
      hnhds).congr_of_eventuallyEq
      ?_ (endpointDerivExtend_eq_iteratedFDeriv m ⟨hx₀, ⟨ht₀.1, ht₀_lt⟩⟩)
    filter_upwards [hnhds] with z hz
    exact endpointDerivExtend_eq_iteratedFDeriv m hz

end EndpointExtension

/-! ### Section 3: Spatial partition of unity and Seeley boundary extensions -/

section SpatialAndBoundaryExtension

/-- Finite `C^∞` spatial partition of unity on a compact set `K ⊆ U_init` subordinate to an open
cover `W : Fin N → Set (EuclideanSpace ℝ (Fin n))`. -/
theorem exists_spatial_pou_of_compact {K U_init : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hU_init : IsOpen U_init) (hKU : K ⊆ U_init) {N : ℕ}
    {W : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hW_open : ∀ i, IsOpen (W i)) (hW_cov : K ⊆ ⋃ i, W i) :
    ∃ (U_star : Set (EuclideanSpace ℝ (Fin n)))
      (α : Fin N → EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U_star ∧ K ⊆ U_star ∧ U_star ⊆ U_init ∧
      (∀ i, ContDiffOn ℝ ∞ (α i) U_star) ∧
      (∀ i, tsupport (α i) ⊆ W i) ∧
      (∀ x ∈ U_star, ∑ i : Fin N, α i x = 1) ∧
      (∀ i x, 0 ≤ α i x) := by
  classical
  have hball_ex : ∀ p : K, ∃ i : Fin N, ∃ r > 0, closedBall p.val r ⊆ W i := fun p ↦ by
    have hp := hW_cov p.property
    rw [mem_iUnion] at hp
    rcases hp with ⟨i, hi⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hW_open i) p.val hi
    exact ⟨i, δ / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩
  choose i_p r_p hr_pos hcl_sub using hball_ex
  let b_p : ∀ p : K, ContDiffBump p.val :=
    fun p ↦ ⟨r_p p / 2, r_p p, half_pos (hr_pos p), by linarith [hr_pos p]⟩
  have hcov_ball : K ⊆ ⋃ p : K, ball p.val (r_p p / 2) := fun p hp ↦
    mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (half_pos (hr_pos ⟨p, hp⟩))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p : K ↦ ball p.val (r_p p / 2))
    (fun _ ↦ isOpen_ball) hcov_ball
  let g : Fin N → Euc n → ℝ := fun i x ↦
    ∑ p ∈ s.filter (fun p ↦ i_p p = i), (b_p p : Euc n → ℝ) x
  let S : Euc n → ℝ := fun x ↦ ∑ i : Fin N, g i x
  have hg_cd : ∀ i, ContDiff ℝ ∞ (g i) := fun i ↦ ContDiff.sum fun p _ ↦ (b_p p).contDiff
  have hS_cd : ContDiff ℝ ∞ S := ContDiff.sum fun i _ ↦ hg_cd i
  have hg_nn : ∀ i x, 0 ≤ g i x := fun i x ↦ Finset.sum_nonneg fun p _ ↦ (b_p p).nonneg
  have hS_nn : ∀ x, 0 ≤ S x := fun x ↦ Finset.sum_nonneg fun i _ ↦ hg_nn i x
  let U_star : Set (Euc n) := {x | 0 < S x} ∩ U_init
  have hU_open : IsOpen U_star := (isOpen_lt continuous_const hS_cd.continuous).inter hU_init
  have hK_sub : K ⊆ U_star := fun x hx ↦ by
    have hx' := hs hx
    simp only [mem_iUnion] at hx'
    rcases hx' with ⟨p, hps, hxp⟩
    have hb1 : (b_p p : Euc n → ℝ) x = 1 :=
      (b_p p).one_of_mem_closedBall (ball_subset_closedBall hxp)
    have hge1 : 1 ≤ g (i_p p) x := by
      rw [← hb1]
      exact Finset.single_le_sum (fun q _ ↦ (b_p q).nonneg) (Finset.mem_filter.mpr ⟨hps, rfl⟩)
    have hSge : g (i_p p) x ≤ S x :=
      Finset.single_le_sum (fun i _ ↦ hg_nn i x) (Finset.mem_univ (i_p p))
    exact ⟨by change 0 < S x; linarith, hKU hx⟩
  let α : Fin N → Euc n → ℝ := fun i x ↦ g i x / S x
  refine ⟨U_star, α, hU_open, hK_sub, inter_subset_right, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hg_cd i).contDiffOn.div hS_cd.contDiffOn fun x hx ↦ ne_of_gt hx.1
  · intro i
    have hsupp : Function.support (α i) ⊆ ⋃ p ∈ s.filter (fun p ↦ i_p p = i),
        closedBall p.val (r_p p) := fun x hx ↦ by
      have hg_ne : g i x ≠ 0 := fun h0 ↦ hx (by simp [α, h0])
      obtain ⟨p, hp, hbp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg_ne
      refine mem_biUnion hp ?_
      have hmem : x ∈ Function.support (b_p p : Euc n → ℝ) := hbp
      rw [(b_p p).support_eq] at hmem
      exact ball_subset_closedBall hmem
    have hclosed : IsClosed (⋃ p ∈ s.filter (fun p ↦ i_p p = i), closedBall p.val (r_p p)) :=
      (s.filter (fun p ↦ i_p p = i)).finite_toSet.isClosed_biUnion fun p _ ↦ isClosed_closedBall
    refine (closure_minimal hsupp hclosed).trans (iUnion₂_subset fun p hp ↦ ?_)
    have hi : i_p p = i := (Finset.mem_filter.mp hp).2
    rw [← hi]
    exact hcl_sub p
  · intro x hx
    dsimp only [α]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hx.1)
  · intro i x
    exact div_nonneg (hg_nn i x) (hS_nn x)

private def compDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g_D : ∀ k : ℕ, F → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ F) ℝ)
    (Ψ : E → F) (m : ℕ) (z : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
  FormalMultilinearSeries.taylorComp (fun k ↦ g_D k (Ψ z)) (ftaylorSeries ℝ Ψ z) m

private lemma compDeriv_zero_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g_D : ∀ k : ℕ, F → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ F) ℝ)
    (Ψ : E → F) (z : E) :
    compDeriv g_D Ψ 0 z ![] = g_D 0 (Ψ z) ![] := by
  let S_g : FormalMultilinearSeries ℝ F ℝ := fun k ↦ g_D k (Ψ z)
  dsimp only [compDeriv, FormalMultilinearSeries.taylorComp]
  rw [Finset.univ_unique, Finset.sum_singleton]
  change (S_g.compAlongOrderedFinpartition (ftaylorSeries ℝ Ψ z) default) ![] = _
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  have hlen0 : (default : OrderedFinpartition 0).length = 0 :=
    congrArg OrderedFinpartition.length (Subsingleton.elim _ (OrderedFinpartition.atomic 0))
  have hvec0 : (default : OrderedFinpartition 0).applyOrderedFinpartition
      (fun m ↦ ftaylorSeries ℝ Ψ z ((default : OrderedFinpartition 0).partSize m)) ![] =
      fun _ ↦ 0 := funext fun i ↦ Fin.elim0 (hlen0 ▸ i)
  rw [hvec0]
  change (S_g (default : OrderedFinpartition 0).length) _ = _
  rw [hlen0]
  exact congrArg (g_D 0 (Ψ z)) (funext fun i ↦ Fin.elim0 i)

private lemma continuousOn_compDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S_src : Set E} {S_tgt : Set F}
    {g_D : ∀ k : ℕ, F → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ F) ℝ}
    {Ψ : E → F} (hg_cont : ∀ k, ContinuousOn (g_D k) S_tgt)
    (hmaps : MapsTo Ψ S_src S_tgt) (hΨ_cd : ∀ z ∈ S_src, ContDiffAt ℝ ∞ Ψ z) (m : ℕ) :
    ContinuousOn (compDeriv g_D Ψ m) S_src := by
  have hΨ_cont : ContinuousOn Ψ S_src := fun z hz ↦ (hΨ_cd z hz).continuousAt.continuousWithinAt
  have hft_cont : ∀ j : ℕ, ContinuousOn (fun z ↦ ftaylorSeries ℝ Ψ z j) S_src := fun j z hz ↦
    ((hΨ_cd z hz).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  refine continuousOn_finsetSum _ fun c _ ↦ ?_
  let B := c.compAlongOrderedFinpartitionL ℝ E F ℝ
  change ContinuousOn
    ((fun p : (F [×c.length]→L[ℝ] ℝ) × (∀ i : Fin c.length, E [×c.partSize i]→L[ℝ] F) ↦
        B p.1 p.2) ∘
      (fun z ↦ (g_D c.length (Ψ z), fun i ↦ ftaylorSeries ℝ Ψ z (c.partSize i)))) S_src
  refine B.continuous_uncurry_of_multilinear.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
  · exact (hg_cont c.length).comp hΨ_cont hmaps
  · exact continuousOn_pi.mpr fun i ↦ hft_cont (c.partSize i)

private lemma compDeriv_eq_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g_D : ∀ k : ℕ, F → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ F) ℝ}
    {f : F → ℝ} {Ψ : E → F} {z : E} {m : ℕ}
    (hf : ContDiffAt ℝ ∞ f (Ψ z)) (hΨ : ContDiffAt ℝ ∞ Ψ z)
    (heq : ∀ k ≤ m, g_D k (Ψ z) = iteratedFDeriv ℝ k f (Ψ z)) :
    compDeriv g_D Ψ m z = iteratedFDeriv ℝ m (f ∘ Ψ) z := by
  rw [iteratedFDeriv_comp hf hΨ (by simp)]
  let S_g : FormalMultilinearSeries ℝ F ℝ := fun k ↦ g_D k (Ψ z)
  dsimp only [compDeriv, FormalMultilinearSeries.taylorComp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change S_g.compAlongOrderedFinpartition (ftaylorSeries ℝ Ψ z) c =
    (ftaylorSeries ℝ f (Ψ z)).compAlongOrderedFinpartition (ftaylorSeries ℝ Ψ z) c
  ext v
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  change S_g c.length _ = _
  rw [show S_g c.length = g_D c.length (Ψ z) from rfl, heq c.length c.length_le]
  rfl

private lemma mulFn_fderiv_eq (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ q.1 * q.2) p =
      p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.2)
      (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  rw [hd.fderiv, add_comm]

private lemma mulFn_iteratedFDeriv_one_clm :
    ∃ L : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) [×1]→L[ℝ] ℝ),
      iteratedFDeriv ℝ 1 (fun q : ℝ × ℝ ↦ q.1 * q.2) = ⇑L := by
  let B : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) [×1]→L[ℝ] ℝ) :=
    (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).symm.toLinearIsometry.toContinuousLinearMap.comp B
  refine ⟨L, funext fun p ↦ ?_⟩
  ext v
  rw [iteratedFDeriv_one_apply, mulFn_fderiv_eq]
  change (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (v 0) =
    B p (v 0)
  simp [B]

private lemma mul_const_left_iteratedFDeriv_eq_zero (b : ℝ) :
    ∀ (r : ℕ) (v : Fin r → ℝ),
      (iteratedFDeriv ℝ r (fun p : ℝ × ℝ ↦ p.1 * p.2) (0, b)) (fun i ↦ (0, v i)) = 0 := by
  intro r v
  let B : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hB : fderiv ℝ (fun q : ℝ × ℝ ↦ q.1 * q.2) = ⇑B := funext fun p ↦ by
    rw [mulFn_fderiv_eq]; refine ContinuousLinearMap.ext fun w ↦ ?_; simp [B]
  match r with
  | 0 => simp [iteratedFDeriv_zero_apply]
  | 1 =>
    rw [iteratedFDeriv_one_apply, mulFn_fderiv_eq]
    simp
  | 2 =>
    rw [iteratedFDeriv_succ_apply_right, hB, iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv]
    simp [B, Fin.init_def]
  | k + 3 =>
    have hB_it1 : iteratedFDeriv ℝ 1 (⇑B) =
        fun _ ↦ (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)).symm B := by
      funext z; refine ContinuousMultilinearMap.ext fun w ↦ ?_
      rw [iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv]
      rfl
    have hB_it_ge : ∀ m : ℕ, iteratedFDeriv ℝ (m + 2) (⇑B) = 0 := by
      intro m
      induction m with
      | zero =>
        funext z
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hB_it1, fderiv_const_apply]
        simp only [Pi.zero_apply, map_zero]
      | succ m ih =>
        funext z
        rw [Nat.succ_add, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih,
          Pi.zero_def, fderiv_const_apply]
        simp only [Pi.zero_apply, map_zero]
    have hmul_ge : iteratedFDeriv ℝ (k + 3) (fun p : ℝ × ℝ ↦ p.1 * p.2) (0, b) = 0 := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hB, hB_it_ge k, Pi.zero_apply]
      simp only [map_zero]
    rw [hmul_ge, zero_apply]

private lemma continuousOn_cmm_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {S : Set E}
    {f g : E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun z ↦ (f z).prod (g z)) S := by
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hfδ⟩ := Metric.continuousWithinAt_iff.mp (hf z hz) ε hε
  obtain ⟨δ₂, hδ₂, hgδ⟩ := Metric.continuousWithinAt_iff.mp (hg z hz) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw hdw ↦ ?_⟩
  have h1 := hfδ hw (hdw.trans_le (min_le_left _ _))
  have h2 := hgδ hw (hdw.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at h1 h2 ⊢
  have hbd : ‖(f w).prod (g w) - (f z).prod (g z)‖ ≤ max ‖f w - f z‖ ‖g w - g z‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left (norm_nonneg _)) fun v ↦ ?_
    have hdiff : ((f w).prod (g w) - (f z).prod (g z)) v = ((f w - f z) v, (g w - g z) v) := rfl
    rw [hdiff, Prod.norm_def, max_mul_of_nonneg _ _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
    exact max_le_max ((f w - f z).le_opNorm v) ((g w - g z).le_opNorm v)
  exact hbd.trans_lt (max_lt h1 h2)

private lemma cutoff_prod_halfSpace_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) {W_op W_cl O₁ S_cut : Set E} [DecidablePred (· ∈ O₁)]
    (hW_op : IsOpen W_op) (hW_sub : W_op ⊆ W_cl) (hO₁ : IsOpen O₁) (hS_cut_closed : IsClosed S_cut)
    (hS_cut_sub : S_cut ⊆ O₁) (hK_comp : IsCompact (S_cut ∩ (W_cl ∩ {z | 0 ≤ ℓ z})))
    {χ u : E → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_zero : ∀ z ∉ S_cut, χ z = 0)
    {D : ∀ m : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ}
    (hD_cont : ∀ m, ContinuousOn (D m) (O₁ ∩ (W_cl ∩ {z | 0 ≤ ℓ z})))
    (hu_cd : ContDiffOn ℝ ∞ u (O₁ ∩ (W_op ∩ {z | 0 < ℓ z})))
    (hD_eq : ∀ m, ∀ z ∈ O₁ ∩ (W_op ∩ {z | 0 < ℓ z}), D m z = iteratedFDeriv ℝ m u z)
    (hD0 : ∀ z ∈ O₁ ∩ (W_cl ∩ {z | 0 ≤ ℓ z}), D 0 z ![] = u z) :
    let f : E → ℝ := fun z ↦ χ z * u z
    let mulFn : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
    let F : ∀ m : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
      fun m z ↦ if z ∈ O₁
        then FormalMultilinearSeries.taylorComp (ftaylorSeries ℝ mulFn (χ z, D 0 z ![]))
          (fun k ↦ (iteratedFDeriv ℝ k χ z).prod (D k z)) m
        else 0
    (∀ m, ContinuousOn (F m) (W_cl ∩ {z | 0 ≤ ℓ z})) ∧
    (∀ m, ∃ B ≥ 0, ∀ z ∈ W_cl ∩ {z | 0 ≤ ℓ z}, ‖F m z‖ ≤ B) ∧
    ContDiffOn ℝ ∞ f (W_op ∩ {z | 0 < ℓ z}) ∧
    (∀ m, ∀ z ∈ W_op ∩ {z | 0 < ℓ z}, F m z = iteratedFDeriv ℝ m f z) ∧
    (∀ z ∈ W_cl ∩ {z | 0 ≤ ℓ z}, F 0 z ![] = f z) := by
  intro f mulFn F
  have hmul_cd : ContDiff ℝ ∞ mulFn := contDiff_fst.mul contDiff_snd
  have hχ_it_zero : ∀ z ∉ S_cut, ∀ k, iteratedFDeriv ℝ k χ z = 0 := fun z hz k ↦ by
    have hev : χ =ᶠ[𝓝 z] (0 : E → ℝ) := by
      filter_upwards [hS_cut_closed.isOpen_compl.mem_nhds hz] with w hw; exact hχ_zero w hw
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero]; rfl
  have hF_zero_out : ∀ m, ∀ z ∉ S_cut, F m z = 0 := fun m z hz ↦ by
    dsimp only [F]; split_ifs with hzO
    · dsimp only [FormalMultilinearSeries.taylorComp]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      ext v
      let S_prod : FormalMultilinearSeries ℝ E (ℝ × ℝ) :=
        fun k ↦ (iteratedFDeriv ℝ k χ z).prod (D k z)
      change ((ftaylorSeries ℝ mulFn (χ z, D 0 z ![])).compAlongOrderedFinpartition S_prod c) v = 0
      rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
        OrderedFinpartition.applyOrderedFinpartition_apply]
      have hvec : (fun i : Fin c.length ↦
          S_prod (c.partSize i) (v ∘ c.emb i)) =
          fun i : Fin c.length ↦ (0, D (c.partSize i) z (v ∘ c.emb i)) := by
        funext i
        change (iteratedFDeriv ℝ (c.partSize i) χ z (v ∘ c.emb i),
          D (c.partSize i) z (v ∘ c.emb i)) = _
        rw [hχ_it_zero z hz (c.partSize i), zero_apply]
      rw [hvec, hχ_zero z hz]
      exact mul_const_left_iteratedFDeriv_eq_zero (D 0 z ![]) c.length
        (fun i ↦ D (c.partSize i) z (v ∘ c.emb i))
    · rfl
  have hF_cont_O₁ : ∀ m, ContinuousOn (F m) (O₁ ∩ (W_cl ∩ {z | 0 ≤ ℓ z})) := fun m ↦ by
    let S_in := O₁ ∩ (W_cl ∩ {z | 0 ≤ ℓ z})
    have hsub : ContinuousOn (fun z ↦
        FormalMultilinearSeries.taylorComp (ftaylorSeries ℝ mulFn (χ z, D 0 z ![]))
          (fun k ↦ (iteratedFDeriv ℝ k χ z).prod (D k z)) m) S_in := by
      refine continuousOn_finsetSum _ fun c _ ↦ ?_
      let B := c.compAlongOrderedFinpartitionL ℝ E (ℝ × ℝ) ℝ
      have hpair : ContinuousOn (fun z ↦ (χ z, D 0 z ![])) S_in :=
        hχ_cd.continuous.continuousOn.prodMk
          (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E)
            ℝ ![]).continuous.comp_continuousOn (hD_cont 0)))
      have hmul_ft : ContinuousOn
          (fun z ↦ ftaylorSeries ℝ mulFn (χ z, D 0 z ![]) c.length) S_in :=
        ((hmul_cd.continuous_iteratedFDeriv (by simp)).comp_continuousOn hpair)
      have hp_cont : ContinuousOn
          (fun z ↦ fun i : Fin c.length ↦
            (iteratedFDeriv ℝ (c.partSize i) χ z).prod (D (c.partSize i) z)) S_in :=
        continuousOn_pi.mpr fun i ↦ continuousOn_cmm_prod
          ((hχ_cd.continuous_iteratedFDeriv (by simp)).continuousOn) (hD_cont (c.partSize i))
      exact B.continuous_uncurry_of_multilinear.comp_continuousOn (hmul_ft.prodMk hp_cont)
    exact hsub.congr fun z hz ↦ by simp [F, hz.1]
  have hF_cont : ∀ m, ContinuousOn (F m) (W_cl ∩ {z | 0 ≤ ℓ z}) := fun m z hz ↦ by
    by_cases hzO : z ∈ O₁
    · have hnhds : O₁ ∩ (W_cl ∩ {w | 0 ≤ ℓ w}) ∈ 𝓝[W_cl ∩ {w | 0 ≤ ℓ w}] z := by
        rw [inter_comm O₁]; exact inter_mem_nhdsWithin _ (hO₁.mem_nhds hzO)
      exact ((hF_cont_O₁ m z ⟨hzO, hz⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
        EventuallyEq.rfl rfl
    · have hzS : z ∉ S_cut := fun h ↦ hzO (hS_cut_sub h)
      have hnhds : S_cutᶜ ∩ (W_cl ∩ {w | 0 ≤ ℓ w}) ∈ 𝓝[W_cl ∩ {w | 0 ≤ ℓ w}] z := by
        rw [inter_comm S_cutᶜ]
        exact inter_mem_nhdsWithin _ (hS_cut_closed.isOpen_compl.mem_nhds hzS)
      refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (hF_zero_out m z hzS)
      filter_upwards [hnhds] with w hw; exact hF_zero_out m w hw.1
  have hF_bdd : ∀ m, ∃ B ≥ 0, ∀ z ∈ W_cl ∩ {z | 0 ≤ ℓ z}, ‖F m z‖ ≤ B := fun m ↦ by
    obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn ((hF_cont m).mono inter_subset_right)
    refine ⟨max C 0, le_max_right _ _, fun z hz ↦ ?_⟩
    by_cases hzS : z ∈ S_cut
    · exact (hC z ⟨hzS, hz⟩).trans (le_max_left _ _)
    · rw [hF_zero_out m z hzS, norm_zero]; exact le_max_right _ _
  have hopen_pos : IsOpen (W_op ∩ {z | 0 < ℓ z}) :=
    hW_op.inter (isOpen_lt continuous_const ℓ.continuous)
  have hf_cd : ContDiffOn ℝ ∞ f (W_op ∩ {z | 0 < ℓ z}) := fun z hz ↦ by
    by_cases hzO : z ∈ O₁
    · exact (hχ_cd.contDiffAt.mul
        (hu_cd.contDiffAt ((hO₁.inter hopen_pos).mem_nhds ⟨hzO, hz⟩))).contDiffWithinAt
    · have hzS : z ∉ S_cut := fun h ↦ hzO (hS_cut_sub h)
      have hev : f =ᶠ[𝓝 z] (0 : E → ℝ) := by
        filter_upwards [hS_cut_closed.isOpen_compl.mem_nhds hzS] with w hw; simp [f, hχ_zero w hw]
      exact (contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hF_eq : ∀ m, ∀ z ∈ W_op ∩ {z | 0 < ℓ z}, F m z = iteratedFDeriv ℝ m f z := fun m z hz ↦ by
    by_cases hzO : z ∈ O₁
    · have hmem : z ∈ O₁ ∩ (W_op ∩ {w | 0 < ℓ w}) := ⟨hzO, hz⟩
      have hu_at : ContDiffAt ℝ ∞ u z := hu_cd.contDiffAt ((hO₁.inter hopen_pos).mem_nhds hmem)
      have hpair_at : ContDiffAt ℝ ∞ (fun w ↦ (χ w, u w)) z := hχ_cd.contDiffAt.prodMk hu_at
      have hf_eq_comp : f = mulFn ∘ fun w ↦ (χ w, u w) := rfl
      rw [hf_eq_comp, iteratedFDeriv_comp hmul_cd.contDiffAt hpair_at (by simp)]
      dsimp only [F]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hzO).elim]
      have hD0_z : D 0 z ![] = u z := hD0 z ⟨hzO, hW_sub hz.1, show 0 ≤ ℓ z from le_of_lt hz.2⟩
      rw [hD0_z]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      congr 1
      funext k
      change (iteratedFDeriv ℝ k χ z).prod (D k z) =
        iteratedFDeriv ℝ k (fun w ↦ (χ w, u w)) z
      rw [iteratedFDeriv_prodMk hχ_cd.contDiffAt hu_at (by simp), hD_eq k z hmem]
    · have hzS : z ∉ S_cut := fun h ↦ hzO (hS_cut_sub h)
      have hev : f =ᶠ[𝓝 z] (0 : E → ℝ) := by
        filter_upwards [hS_cut_closed.isOpen_compl.mem_nhds hzS] with w hw; simp [f, hχ_zero w hw]
      rw [hF_zero_out m z hzS, (hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero]; rfl
  have hF0_eq : ∀ z ∈ W_cl ∩ {z | 0 ≤ ℓ z}, F 0 z ![] = f z := fun z hz ↦ by
    by_cases hzO : z ∈ O₁
    · dsimp only [F]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hzO).elim]
      dsimp only [FormalMultilinearSeries.taylorComp]
      rw [Finset.univ_unique, Finset.sum_singleton]
      let S_prod : FormalMultilinearSeries ℝ E (ℝ × ℝ) :=
        fun k ↦ (iteratedFDeriv ℝ k χ z).prod (D k z)
      change (ftaylorSeries ℝ mulFn (χ z, D 0 z ![])).compAlongOrderedFinpartition
          S_prod default ![] = f z
      rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
      have hlen0 : (default : OrderedFinpartition 0).length = 0 :=
        congrArg OrderedFinpartition.length (Subsingleton.elim _ (OrderedFinpartition.atomic 0))
      have hvec0 : (default : OrderedFinpartition 0).applyOrderedFinpartition
          (fun m ↦ S_prod ((default : OrderedFinpartition 0).partSize m)) ![] = fun _ ↦ 0 :=
        funext fun i ↦ Fin.elim0 (hlen0 ▸ i)
      rw [hvec0]
      change (ftaylorSeries ℝ mulFn (χ z, D 0 z ![]) (default : OrderedFinpartition 0).length) _ = _
      rw [hlen0]
      change (iteratedFDeriv ℝ 0 mulFn (χ z, D 0 z ![])) _ = _
      rw [iteratedFDeriv_zero_apply, hD0 z ⟨hzO, hz⟩]
    · have hzS : z ∉ S_cut := fun h ↦ hzO (hS_cut_sub h)
      rw [hF_zero_out 0 z hzS]
      simp [f, hχ_zero z hzS]
  exact ⟨hF_cont, hF_bdd, hf_cd, hF_eq, hF0_eq⟩

private def radialCut {n : ℕ} (x₀ : Euc n) (r₁ r₂ : ℝ) (x : Euc n) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - ‖x - x₀‖ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

private lemma contDiff_radialCut {n : ℕ} (x₀ : Euc n) (r₁ r₂ : ℝ) :
    ContDiff ℝ ∞ (radialCut x₀ r₁ r₂) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)

private lemma radialCut_eq_one {n : ℕ} {x₀ x : Euc n} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hx : x ∈ ball x₀ r₁) : radialCut x₀ r₁ r₂ x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by nlinarith)]
  have hlt : ‖x - x₀‖ < r₁ := by simpa only [mem_ball, dist_eq_norm] using hx
  nlinarith [norm_nonneg (x - x₀)]

private lemma radialCut_eq_zero {n : ℕ} {x₀ x : Euc n} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hx : x ∉ closedBall x₀ r₂) : radialCut x₀ r₁ r₂ x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [div_nonpos_iff]; right
  rw [mem_closedBall, dist_eq_norm, not_le] at hx
  exact ⟨by nlinarith [norm_nonneg (x - x₀)], by nlinarith⟩

private def upperTimeCut (δ T₀ t : ℝ) : ℝ := Real.smoothTransition ((T₀ - t) / (T₀ - δ))

private lemma contDiff_upperTimeCut (δ T₀ : ℝ) : ContDiff ℝ ∞ (upperTimeCut δ T₀) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

private lemma upperTimeCut_eq_one {δ T₀ t : ℝ} (hδT : δ < T₀) (ht : t ≤ δ) :
    upperTimeCut δ T₀ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hδT)).mpr (by linarith))

private lemma upperTimeCut_eq_zero {δ T₀ t : ℝ} (hδT : δ < T₀) (ht : T₀ ≤ t) :
    upperTimeCut δ T₀ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hδT).le)

/-- Spatial `C^∞` extension from `closure Q × (a', b')` across `frontier Q` for any smooth
bounded domain `Q ⊂ ℝⁿ` (`0 < n`), given continuous extensions `D m` of `iteratedFDeriv ℝ m` up
to `closure Q × (a, b)`. -/
theorem exists_spatial_extension_from_closure {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) {a a' b' b : ℝ}
    (haa' : a < a') (hb'b : b' < b)
    {h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {D : ∀ m : ℕ, EuclideanSpace ℝ (Fin n) × ℝ →
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ}
    (hD_cont : ∀ m, ContinuousOn (D m) (closure Q ×ˢ Ioo a b))
    (hh_cd : ContDiffOn ℝ ∞ (uncurry h) (Q ×ˢ Ioo a b))
    (hD_eq : ∀ m, ∀ z ∈ Q ×ˢ Ioo a b, D m z = iteratedFDeriv ℝ m (uncurry h) z)
    (hD0 : ∀ z ∈ closure Q ×ˢ Ioo a b, D 0 z ![] = h z.1 z.2) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (H : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      IsOpen U ∧ closure Q ⊆ U ∧ ContDiffOn ℝ ∞ (uncurry H) (U ×ˢ Ioo a' b') ∧
      ∀ x ∈ closure Q, ∀ t ∈ Ioo a' b', H x t = h x t := by
  classical
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hQ_open : IsOpen Q := hQ.isOpen
  have hloc : ∀ x₀ : closure Q, ∃ (W : Set (Euc n)) (w : Euc n → ℝ → ℝ),
      IsOpen W ∧ x₀.val ∈ W ∧ ContDiffOn ℝ ∞ (uncurry w) (W ×ˢ Ioo a' b') ∧
      ∀ x ∈ W ∩ closure Q, ∀ t ∈ Ioo a' b', w x t = h x t := fun ⟨x₀, hx₀⟩ ↦ by
    by_cases hx₀Q : x₀ ∈ Q
    · obtain ⟨r, hr, hrQ⟩ := Metric.isOpen_iff.mp hQ_open x₀ hx₀Q
      refine ⟨ball x₀ r, h, isOpen_ball, mem_ball_self hr, ?_, fun _ _ _ _ ↦ rfl⟩
      exact hh_cd.mono (Set.prod_mono hrQ (Ioo_subset_Ioo haa'.le hb'b.le))
    · have hx₀_fr : x₀ ∈ frontier Q := ⟨hx₀, by rwa [hQ_open.interior_eq]⟩
      obtain ⟨C⟩ := exists_boundaryChart hn hQ isOpen_univ ⟨mem_univ x₀, hx₀_fr⟩
      let Ψ : Euc n × ℝ → Euc n × ℝ := fun z ↦ (chartPsi C z.1, z.2)
      have hΨ_cd : ContDiff ℝ ∞ Ψ :=
        ((contDiff_chartPsi C).comp contDiff_fst).prodMk contDiff_snd
      have hΨ_eq : ∀ y ∈ ball (0 : Euc n) C.R, ∀ t : ℝ, Ψ (y, t) = (C.e.symm y, t) :=
        fun y hy t ↦ by
          dsimp only [Ψ]
          rw [chartPsi_eq_of_mem_closedBall C (ball_subset_closedBall hy)]
      let h_ch : Euc n → ℝ → ℝ := fun y t ↦ h (chartPsi C y) t
      let D_ch : ∀ m : ℕ, Euc n × ℝ → CMM n m := compDeriv D Ψ
      have hD_ch_cont : ∀ m, ContinuousOn (D_ch m)
          ((ball (0 : Euc n) C.R ∩ {y | 0 ≤ y i_last}) ×ˢ Ioo a b) := fun m ↦ by
        refine continuousOn_compDeriv hD_cont ?_ (fun _ _ ↦ hΨ_cd.contDiffAt) m
        intro ⟨y, t⟩ ⟨⟨hy_ball, hy_nn⟩, ht⟩
        rw [hΨ_eq y hy_ball t]
        have hy2 : y ∈ ball (0 : Euc n) (2 * C.R) := ball_subset_ball (by linarith [C.hR]) hy_ball
        exact ⟨(C.symm_mem_closure_iff y hy2).mpr hy_nn, ht⟩
      have hh_ch_cd : ContDiffOn ℝ ∞ (uncurry h_ch)
          ((ball (0 : Euc n) C.R ∩ {y | 0 < y i_last}) ×ˢ Ioo a b) := by
        change ContDiffOn ℝ ∞ (uncurry h ∘ Ψ) _
        refine hh_cd.comp hΨ_cd.contDiffOn ?_
        intro ⟨y, t⟩ ⟨⟨hy_ball, hy_pos⟩, ht⟩
        rw [hΨ_eq y hy_ball t]
        have hy2 : y ∈ ball (0 : Euc n) (2 * C.R) := ball_subset_ball (by linarith [C.hR]) hy_ball
        exact ⟨(C.symm_mem_Q_iff y hy2).mpr hy_pos, ht⟩
      have hD_ch_eq : ∀ m, ∀ z ∈ (ball (0 : Euc n) C.R ∩ {y | 0 < y i_last}) ×ˢ Ioo a b,
          D_ch m z = iteratedFDeriv ℝ m (uncurry h_ch) z := fun m z hz ↦ by
        have hΨz : Ψ z ∈ Q ×ˢ Ioo a b := by
          rw [show z = (z.1, z.2) from rfl, hΨ_eq z.1 hz.1.1 z.2]
          have hy2 : z.1 ∈ ball (0 : Euc n) (2 * C.R) :=
            ball_subset_ball (by linarith [C.hR]) hz.1.1
          exact ⟨(C.symm_mem_Q_iff z.1 hy2).mpr hz.1.2, hz.2⟩
        exact compDeriv_eq_iteratedFDeriv
          (hh_cd.contDiffAt ((hQ_open.prod isOpen_Ioo).mem_nhds hΨz))
          hΨ_cd.contDiffAt fun k _ ↦ hD_eq k (Ψ z) hΨz
      have hD_ch0 : ∀ z ∈ (ball (0 : Euc n) C.R ∩ {y | 0 ≤ y i_last}) ×ˢ Ioo a b,
          D_ch 0 z ![] = h_ch z.1 z.2 := fun z hz ↦ by
        rw [compDeriv_zero_eval]
        have hΨz : Ψ z ∈ closure Q ×ˢ Ioo a b := by
          rw [show z = (z.1, z.2) from rfl, hΨ_eq z.1 hz.1.1 z.2]
          have hy2 : z.1 ∈ ball (0 : Euc n) (2 * C.R) :=
            ball_subset_ball (by linarith [C.hR]) hz.1.1
          exact ⟨(C.symm_mem_closure_iff z.1 hy2).mpr hz.1.2, hz.2⟩
        exact hD0 (Ψ z) hΨz
      obtain ⟨v, hv_cd, hv_eq⟩ := exists_contDiffAt_halfSpace_seeley_extension hn C.hR haa' hb'b
        hD_ch_cont hh_ch_cd hD_ch_eq hD_ch0
      let W : Set (Euc n) := C.e.source ∩ C.e ⁻¹' ball 0 (C.R / 2)
      let w : Euc n → ℝ → ℝ := fun x t ↦ v (C.e x, t)
      refine ⟨W, w, C.e.continuousOn.isOpen_inter_preimage C.e.open_source isOpen_ball,
        ⟨C.x₀_mem, by simp [C.toFun_x₀, half_pos C.hR]⟩, ?_, ?_⟩
      · exact hv_cd.comp (((C.toFun_cd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
          fun z hz ↦ ⟨hz.1.2, hz.2⟩
      · intro x ⟨hxW, hxcl⟩ t ht
        have he_symm : C.e.symm (C.e x) = x := C.e.left_inv hxW.1
        have hnn : 0 ≤ C.e x i_last :=
          (C.symm_mem_closure_iff (C.e x) (ball_subset_ball (by linarith [C.hR]) hxW.2)).mp
            (by rwa [he_symm])
        change v (C.e x, t) = h x t
        rw [hv_eq (C.e x, t) ⟨⟨hxW.2, hnn⟩, ht⟩]
        dsimp only [h_ch]
        have hy_cl : C.e x ∈ closedBall (0 : Euc n) C.R :=
          ball_subset_closedBall (ball_subset_ball (by linarith [C.hR]) hxW.2)
        rw [chartPsi_eq_of_mem_closedBall C hy_cl, he_symm]
  by_cases hQ_ne : (closure Q).Nonempty
  swap
  · refine ⟨∅, fun _ _ ↦ 0, isOpen_empty, fun x hx ↦ (hQ_ne ⟨x, hx⟩).elim, ?_,
      fun x hx ↦ (hQ_ne ⟨x, hx⟩).elim⟩
    rw [Set.empty_prod]; exact contDiffOn_empty
  choose W_pt w_pt hW_open hx_mem hw_cd hw_eq using hloc
  obtain ⟨s, hs⟩ := hQ.isCompact_closure.elim_finite_subcover W_pt hW_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hx_mem ⟨x, hx⟩⟩
  let idx := (s.equivFin).symm
  let W_fin : Fin s.card → Set (Euc n) := fun i ↦ W_pt (idx i).val
  let w_fin : Fin s.card → Euc n → ℝ → ℝ := fun i ↦ w_pt (idx i).val
  have hcov_fin : closure Q ⊆ ⋃ i : Fin s.card, W_fin i := fun x hx ↦ by
    obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.mp (hs hx)
    refine mem_iUnion.mpr ⟨s.equivFin ⟨p, hps⟩, ?_⟩
    simpa [W_fin, idx] using hxp
  obtain ⟨U, α, hU_open, hclU, _, hα_cd, hα_supp, hα_sum, _⟩ :=
    exists_spatial_pou_of_compact hQ.isCompact_closure isOpen_univ (subset_univ _)
      (fun i ↦ hW_open (idx i).val) hcov_fin
  let H : Euc n → ℝ → ℝ := fun x t ↦ ∑ i : Fin s.card, α i x * w_fin i x t
  refine ⟨U, H, hU_open, hclU, ?_, ?_⟩
  · intro ⟨x, t⟩ ⟨hxU, ht⟩
    refine (ContDiffAt.sum fun i _ ↦ ?_).contDiffWithinAt
    by_cases hxW : x ∈ W_fin i
    · exact (((hα_cd i).contDiffAt (hU_open.mem_nhds hxU)).comp (x, t) contDiffAt_fst).mul
        ((hw_cd (idx i).val).contDiffAt (((hW_open
            (idx i).val).prod isOpen_Ioo).mem_nhds ⟨hxW, ht⟩))
    · have hnot : x ∉ tsupport (α i) := fun h ↦ hxW (hα_supp i h)
      rw [notMem_tsupport_iff_eventuallyEq] at hnot
      have hev : (fun z : Euc n × ℝ ↦ α i z.1 * w_fin i z.1 z.2) =ᶠ[𝓝 (x, t)] 0 := by
        filter_upwards [continuousAt_fst.eventually hnot] with z hz
        have hz' : α i z.1 = 0 := hz; simp [hz']
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro x hx t ht
    have hterm : ∀ i : Fin s.card, α i x * w_fin i x t = α i x * h x t := fun i ↦ by
      by_cases hα0 : α i x = 0
      · simp [hα0]
      · have hxW : x ∈ W_fin i := hα_supp i (subset_tsupport (α i) hα0)
        exact congrArg (α i x * ·) (hw_eq (idx i).val x ⟨hxW, hx⟩ t ht)
    dsimp only [H]
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.sum_mul, hα_sum x (hclU hx), one_mul]

private lemma backward_interior_local {Q U_init : Set (Euc n)}
    (hQ_open : IsOpen Q) (hcl_init : closure Q ⊆ U_init)
    {g : Euc n → ℝ} {T_star : ℝ} (hT_pos : 0 < T_star) {u : Euc n → ℝ → ℝ}
    {D : ∀ m : ℕ, Euc n × ℝ → CMM n m}
    (hD_cont : ∀ m, ContinuousOn (D m) (closure Q ×ˢ Icc 0 T_star))
    (hu_sm : ∀ z ∈ closure Q ×ˢ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) z)
    (hD_eq : ∀ m, ∀ z ∈ closure Q ×ˢ Ico 0 T_star, D m z = iteratedFDeriv ℝ m (uncurry u) z)
    (hD0 : ∀ z ∈ closure Q ×ˢ Ico 0 T_star, D 0 z ![] = u z.1 z.2)
    {x₀ : Euc n} (hx₀Q : x₀ ∈ Q) :
    ∃ (W : Set (Euc n)) (δ : ℝ) (w : Euc n → ℝ → ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U_init ∧ 0 < δ ∧ δ < T_star ∧
      ContDiffOn ℝ ∞ (uncurry w) (W ×ˢ Ioo (T_star - δ) (T_star + δ)) ∧
      (∀ x ∈ W ∩ closure Q, ∀ t ∈ Ico (T_star - δ) T_star, w x t = u x t) ∧
      (∀ x ∈ W ∩ closure Q, w x T_star = D 0 (x, T_star) ![]) ∧
      (∀ x ∈ W ∩ frontier Q, ∀ t ∈ Ioo (T_star - δ) (T_star + δ), w x t = g x) := by
  let u_rev : Euc n → ℝ → ℝ := fun x s ↦ if s = 0 then D 0 (x, T_star) ![] else u x (T_star - s)
  let Ψ_rev : Euc n × ℝ → Euc n × ℝ := fun z ↦ (z.1, T_star - z.2)
  have hΨ_rev_cd : ContDiff ℝ ∞ Ψ_rev := contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  let D_rev : ∀ m : ℕ, Euc n × ℝ → CMM n m := compDeriv D Ψ_rev
  have hD_rev_cont : ∀ m, ContinuousOn (D_rev m) (Q ×ˢ Ico 0 T_star) := fun m ↦
    continuousOn_compDeriv hD_cont
      (fun ⟨x, s⟩ ⟨hx, hs⟩ ↦ ⟨subset_closure hx, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩)
      (fun _ _ ↦ hΨ_rev_cd.contDiffAt) m
  have hu_rev_cd : ContDiffOn ℝ ∞ (uncurry u_rev) (Q ×ˢ Ioo 0 T_star) := fun ⟨x, s⟩ ⟨hxQ, hs⟩ ↦ by
    have hs1 : 0 < s := hs.1
    have hs2 : s < T_star := hs.2
    have hev : uncurry u_rev =ᶠ[𝓝 (x, s)] (uncurry u ∘ Ψ_rev) := by
      filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hs1] with w hw
      simp [uncurry, u_rev, Ψ_rev, ne_of_gt hw]
    have hΨ_mem : Ψ_rev (x, s) ∈ closure Q ×ˢ Ico 0 T_star :=
      ⟨subset_closure hxQ, ⟨by linarith, by linarith⟩⟩
    exact ((hu_sm _ hΨ_mem).comp (x, s) hΨ_rev_cd.contDiffAt).congr_of_eventuallyEq
      hev |>.contDiffWithinAt
  have hD_rev_eq : ∀ m, ∀ z ∈ Q ×ˢ Ioo 0 T_star,
      D_rev m z = iteratedFDeriv ℝ m (uncurry u_rev) z := fun m ⟨x, s⟩ ⟨hxQ, hs⟩ ↦ by
    have hΨ_mem : Ψ_rev (x, s) ∈ closure Q ×ˢ Ico 0 T_star :=
      ⟨subset_closure hxQ, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
    have hev : uncurry u_rev =ᶠ[𝓝 (x, s)] (uncurry u ∘ Ψ_rev) := by
      filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hs.1] with w hw
      simp [uncurry, u_rev, Ψ_rev, ne_of_gt hw]
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
    exact compDeriv_eq_iteratedFDeriv (hu_sm _ hΨ_mem) hΨ_rev_cd.contDiffAt
      fun k _ ↦ hD_eq k _ hΨ_mem
  have hD_rev0 : ∀ z ∈ Q ×ˢ Ico 0 T_star, D_rev 0 z ![] = u_rev z.1 z.2 := fun ⟨x, s⟩ ⟨hx, hs⟩ ↦ by
    rw [compDeriv_zero_eval]
    dsimp only [u_rev, Ψ_rev]
    split_ifs with hs0
    · rw [hs0, sub_zero]
    · exact hD0 (x, T_star - s) ⟨subset_closure hx, ⟨by linarith [hs.2],
        sub_lt_self T_star (lt_of_le_of_ne hs.1 (Ne.symm hs0))⟩⟩
  obtain ⟨r, hr, δ, hδ0, _, hballQ, v, hv_cd, hv_eq⟩ :=
    exists_contDiffAt_halfTime_seeley_extension hQ_open hx₀Q hT_pos
      hD_rev_cont hu_rev_cd hD_rev_eq hD_rev0
  let W := ball x₀ r
  let w : Euc n → ℝ → ℝ := fun x t ↦ v (x, T_star - t)
  refine ⟨W, δ / 2, w, isOpen_ball, mem_ball_self hr, hballQ.trans (subset_closure.trans hcl_init),
    half_pos hδ0, by linarith, ?_, ?_, ?_, ?_⟩
  · exact hv_cd.comp hΨ_rev_cd.contDiffOn
      fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ⟨hx, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  · intro x ⟨hxW, _⟩ t ht
    change v (x, T_star - t) = u x t
    rw [hv_eq (x, T_star - t) ⟨hxW, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩]
    simp [u_rev, show T_star - t ≠ 0 by linarith [ht.2]]
  · intro x ⟨hxW, _⟩
    change v (x, T_star - T_star) = D 0 (x, T_star) ![]
    rw [sub_self, hv_eq (x, 0) ⟨hxW, ⟨le_rfl, hδ0⟩⟩]
    simp [u_rev]
  · intro x ⟨hxW, hxfr⟩
    exact absurd (hballQ hxW) (hQ_open.interior_eq ▸ hxfr.2)

private lemma backward_boundary_local {Q U_init : Set (Euc n)}
    (hn : 0 < n) {g : Euc n → ℝ} (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x)
    {T_star : ℝ} (hT_pos : 0 < T_star) {u : Euc n → ℝ → ℝ}
    {D : ∀ m : ℕ, Euc n × ℝ → CMM n m}
    (hD_cont : ∀ m, ContinuousOn (D m) (closure Q ×ˢ Icc 0 T_star))
    (hu_sm : ∀ z ∈ closure Q ×ˢ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) z)
    (hD_eq : ∀ m, ∀ z ∈ closure Q ×ˢ Ico 0 T_star, D m z = iteratedFDeriv ℝ m (uncurry u) z)
    (hD0 : ∀ z ∈ closure Q ×ˢ Ico 0 T_star, D 0 z ![] = u z.1 z.2)
    (hu_bc : ∀ x ∈ frontier Q, ∀ t ∈ Ico 0 T_star, u x t = g x)
    {x₀ : Euc n} (C : BoundaryChart hn Q U_init x₀) :
    ∃ (W : Set (Euc n)) (δ : ℝ) (w : Euc n → ℝ → ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U_init ∧ 0 < δ ∧ δ < T_star ∧
      ContDiffOn ℝ ∞ (uncurry w) (W ×ˢ Ioo (T_star - δ) (T_star + δ)) ∧
      (∀ x ∈ W ∩ closure Q, ∀ t ∈ Ico (T_star - δ) T_star, w x t = u x t) ∧
      (∀ x ∈ W ∩ closure Q, w x T_star = D 0 (x, T_star) ![]) ∧
      (∀ x ∈ W ∩ frontier Q, ∀ t ∈ Ioo (T_star - δ) (T_star + δ), w x t = g x) := by
  classical
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let r := C.R
  let u_rev : Euc n → ℝ → ℝ := fun x s ↦ if s = 0 then D 0 (x, T_star) ![] else u x (T_star - s)
  let Ψ_ch : Euc n × ℝ → Euc n × ℝ := fun z ↦ (chartPsi C z.1, T_star - z.2)
  have hΨ_ch_cd : ContDiff ℝ ∞ Ψ_ch :=
    ((contDiff_chartPsi C).comp contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
  have hg_ch_cd : ContDiff ℝ ∞ (chartG C g) := contDiff_chartG C hg_sm
  let u_ch : Euc n → ℝ → ℝ := fun y s ↦ u_rev (chartPsi C y) s - chartG C g y
  let D_ch : ∀ m : ℕ, Euc n × ℝ → CMM n m := fun m z ↦
    compDeriv D Ψ_ch m z - iteratedFDeriv ℝ m (fun p : Euc n × ℝ ↦ chartG C g p.1) z
  have hD_ch_cont : ∀ m, ContinuousOn (D_ch m)
      ((ball (0 : Euc n) r ∩ {y | 0 ≤ y i_last}) ×ˢ Ico 0 T_star) := fun m ↦ by
    refine (continuousOn_compDeriv hD_cont ?_ (fun _ _ ↦ hΨ_ch_cd.contDiffAt) m).sub ?_
    · intro ⟨y, s⟩ ⟨⟨hy_ball, hy_nn⟩, hs⟩
      rw [show Ψ_ch (y, s) = (C.e.symm y, T_star - s) by
        dsimp only [Ψ_ch]; rw [chartPsi_eq_of_mem_closedBall C (ball_subset_closedBall hy_ball)]]
      exact ⟨(C.symm_mem_closure_iff y (ball_subset_ball (by linarith [C.hR]) hy_ball)).mpr hy_nn,
        ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
    · exact ((hg_ch_cd.comp contDiff_fst).continuous_iteratedFDeriv (by simp)).continuousOn
  have hu_ch_cd : ContDiffOn ℝ ∞ (uncurry u_ch)
      ((ball (0 : Euc n) r ∩ {y | 0 < y i_last}) ×ˢ Ioo 0 T_star) := fun ⟨y, s⟩ hz ↦ by
    have hΨ_mem : Ψ_ch (y, s) ∈ closure Q ×ˢ Ico 0 T_star := by
      rw [show Ψ_ch (y, s) = (C.e.symm y, T_star - s) by
        dsimp only [Ψ_ch]; rw [chartPsi_eq_of_mem_closedBall C (ball_subset_closedBall hz.1.1)]]
      have hy2 : y ∈ ball (0 : Euc n) (2 * C.R) := ball_subset_ball (by linarith [C.hR]) hz.1.1
      exact ⟨subset_closure ((C.symm_mem_Q_iff y hy2).mpr hz.1.2),
        ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩
    have hev : uncurry u_ch =ᶠ[𝓝 (y, s)]
        (fun p : Euc n × ℝ ↦ uncurry u (Ψ_ch p) - chartG C g p.1) := by
      filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hz.2.1] with p hp
      simp [uncurry, u_ch, u_rev, Ψ_ch, ne_of_gt hp]
    exact (((hu_sm _ hΨ_mem).comp (y, s) hΨ_ch_cd.contDiffAt).sub
      ((hg_ch_cd.comp contDiff_fst).contDiffAt)).congr_of_eventuallyEq hev |>.contDiffWithinAt
  have hD_ch_eq : ∀ m, ∀ z ∈ (ball (0 : Euc n) r ∩ {y | 0 < y i_last}) ×ˢ Ioo 0 T_star,
      D_ch m z = iteratedFDeriv ℝ m (uncurry u_ch) z := fun m ⟨y, s⟩ hz ↦ by
    have hΨ_mem : Ψ_ch (y, s) ∈ closure Q ×ˢ Ico 0 T_star := by
      rw [show Ψ_ch (y, s) = (C.e.symm y, T_star - s) by
        dsimp only [Ψ_ch]; rw [chartPsi_eq_of_mem_closedBall C (ball_subset_closedBall hz.1.1)]]
      have hy2 : y ∈ ball (0 : Euc n) (2 * C.R) := ball_subset_ball (by linarith [C.hR]) hz.1.1
      exact ⟨subset_closure ((C.symm_mem_Q_iff y hy2).mpr hz.1.2),
        ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩
    have hev : uncurry u_ch =ᶠ[𝓝 (y, s)]
        ((uncurry u ∘ Ψ_ch) - (chartG C g ∘ Prod.fst)) := by
      filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hz.2.1] with p hp
      simp [uncurry, u_ch, u_rev, Ψ_ch, ne_of_gt hp]
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds,
      iteratedFDeriv_sub_apply (((hu_sm _ hΨ_mem).comp (y, s) hΨ_ch_cd.contDiffAt).of_le (by simp))
        ((hg_ch_cd.comp contDiff_fst).contDiffAt.of_le (by simp))]
    dsimp only [D_ch]
    congr 1
    exact compDeriv_eq_iteratedFDeriv (hu_sm _ hΨ_mem) hΨ_ch_cd.contDiffAt
      fun k _ ↦ hD_eq k _ hΨ_mem
  have hD_ch0 : ∀ z ∈ (ball (0 : Euc n) r ∩ {y | 0 ≤ y i_last}) ×ˢ Ico 0 T_star,
      D_ch 0 z ![] = u_ch z.1 z.2 := fun ⟨y, s⟩ hz ↦ by
    dsimp only [D_ch]
    rw [sub_apply, compDeriv_zero_eval, iteratedFDeriv_zero_apply]
    have hy_cl : chartPsi C y ∈ closure Q := by
      rw [chartPsi_eq_of_mem_closedBall C (ball_subset_closedBall hz.1.1)]
      exact (C.symm_mem_closure_iff y (ball_subset_ball (by linarith [C.hR]) hz.1.1)).mpr hz.1.2
    dsimp only [u_ch, u_rev, Ψ_ch]
    congr 1
    split_ifs with hs0
    · rw [hs0, sub_zero]
    · exact hD0 _ ⟨hy_cl, ⟨by linarith [hz.2.2],
        sub_lt_self T_star (lt_of_le_of_ne hz.2.1 (Ne.symm hs0))⟩⟩
  let ℓ_t : Euc n × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ ℝ
  let e_t : Euc n × ℝ := (0, 1)
  let W_op : Set (Euc n × ℝ) := {z | 0 < z.1 i_last}
  let W_cl : Set (Euc n × ℝ) := {z | 0 ≤ z.1 i_last}
  have hW_op : IsOpen W_op :=
    isOpen_lt continuous_const ((EuclideanSpace.proj i_last).continuous.comp continuous_fst)
  let χ : Euc n × ℝ → ℝ :=
    fun z ↦ radialCut 0 (r / 2) (3 * r / 4) z.1 * upperTimeCut (T_star / 2) (3 * T_star / 4) z.2
  have hχ_cd : ContDiff ℝ ∞ χ :=
    ((contDiff_radialCut 0 (r / 2) (3 * r / 4)).comp contDiff_fst).mul
      ((contDiff_upperTimeCut (T_star / 2) (3 * T_star / 4)).comp contDiff_snd)
  let O₁ : Set (Euc n × ℝ) := ball (0 : Euc n) r ×ˢ Iio T_star
  let S_cut : Set (Euc n × ℝ) := closedBall (0 : Euc n) (3 * r / 4) ×ˢ Iic (3 * T_star / 4)
  have hK_comp : IsCompact (S_cut ∩ (W_cl ∩ {z | 0 ≤ ℓ_t z})) := by
    have hK_eq : S_cut ∩ (W_cl ∩ {z | 0 ≤ ℓ_t z}) =
        (closedBall (0 : Euc n) (3 * r / 4) ∩ {x | 0 ≤ x i_last}) ×ˢ Icc 0 (3 * T_star / 4) := by
      ext z; simp [S_cut, W_cl, ℓ_t]; tauto
    rw [hK_eq]
    exact ((isCompact_closedBall 0 (3 * r / 4)).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj i_last).continuous)).prod isCompact_Icc
  have hχ_zero : ∀ z ∉ S_cut, χ z = 0 := fun z hz ↦ by
    rcases not_and_or.mp (by simpa only [S_cut, mem_prod] using hz) with hx | ht
    · simp [χ, radialCut_eq_zero (by linarith [C.hR] : 0 < r / 2)
        (by linarith [C.hR] : r / 2 < 3 * r / 4) hx]
    · simp only [mem_Iic, not_le] at ht
      simp [χ, upperTimeCut_eq_zero (by linarith : T_star / 2 < 3 * T_star / 4) ht.le]
  have hset_cl : O₁ ∩ (W_cl ∩ {z | 0 ≤ ℓ_t z}) =
      (ball (0 : Euc n) r ∩ {x | 0 ≤ x i_last}) ×ˢ Ico 0 T_star := by
    ext z; simp [O₁, W_cl, ℓ_t]; tauto
  have hset_op : O₁ ∩ (W_op ∩ {z | 0 < ℓ_t z}) =
      (ball (0 : Euc n) r ∩ {x | 0 < x i_last}) ×ˢ Ioo 0 T_star := by
    ext z; simp [O₁, W_op, ℓ_t]; tauto
  have hW_sub : W_op ⊆ W_cl := fun _ hz ↦ le_of_lt (by simpa [W_op] using hz)
  have hcut := cutoff_prod_halfSpace_data ℓ_t hW_op hW_sub
    (isOpen_ball.prod isOpen_Iio) (isClosed_closedBall.prod isClosed_Iic)
    (fun _ hz ↦ ⟨closedBall_subset_ball (by linarith [C.hR]) hz.1,
      lt_of_le_of_lt hz.2 (by linarith)⟩)
    hK_comp hχ_cd hχ_zero
    (fun m ↦ by rw [hset_cl]; exact hD_ch_cont m) (by rw [hset_op]; exact hu_ch_cd)
    (fun m z hz ↦ hD_ch_eq m z (hset_op ▸ hz)) (fun z hz ↦ hD_ch0 z (hset_cl ▸ hz))
  have hS_cl_t : ∀ k : ℕ, ∀ z ∈ W_cl, ℓ_t z ≤ 0 →
      hyperplaneScale ℓ_t e_t (-((2 : ℝ) ^ k)) z ∈ W_cl := fun k z hz _ ↦ by
    change 0 ≤ z.1 i_last at hz
    change 0 ≤ (z + _).1 i_last
    simpa [e_t] using hz
  have hS_op_t : ∀ k : ℕ, ∀ z ∈ W_op, ℓ_t z < 0 →
      hyperplaneScale ℓ_t e_t (-((2 : ℝ) ^ k)) z ∈ W_op := fun k z hz _ ↦ by
    change 0 < z.1 i_last at hz
    change 0 < (z + _).1 i_last
    simpa [e_t] using hz
  have hext_t := seeleyInf_halfSpace_extension ℓ_t (rfl : ℓ_t e_t = 1) hW_op
    hW_sub hS_cl_t hS_op_t
    hcut.1 hcut.2.1 hcut.2.2.1 hcut.2.2.2.1 hcut.2.2.2.2
  let mulFn : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
  let F₁ : ∀ m : ℕ, Euc n × ℝ → CMM n m := fun m z ↦
    if z ∈ O₁ then FormalMultilinearSeries.taylorComp (ftaylorSeries ℝ mulFn (χ z, D_ch 0 z ![]))
      (fun k ↦ (iteratedFDeriv ℝ k χ z).prod (D_ch k z)) m else 0
  let v₁ := seeleyInfExtend ℓ_t e_t (fun z ↦ χ z * uncurry u_ch z)
  let D₁ := seeleyInfDerivExtend ℓ_t e_t F₁
  have hv₁_zero_bdry : ∀ y ∈ ball (0 : Euc n) (r / 2), y i_last = 0 →
      ∀ s ∈ Ioo (-(T_star / 2)) (T_star / 2), v₁ (y, s) = 0 := by
    intro y hy hy0 s hs
    have hzero_nonneg : ∀ τ : ℝ, 0 ≤ τ → τ < T_star → χ (y, τ) * u_ch y τ = 0 := by
      intro τ hτ0 hτT
      by_cases hτ_cut : 3 * T_star / 4 ≤ τ
      · exact mul_eq_zero_of_left
          (mul_eq_zero_of_right _ (upperTimeCut_eq_zero
            (by linarith : T_star / 2 < 3 * T_star / 4) hτ_cut)) _
      · push Not at hτ_cut
        have hy_ball : y ∈ ball (0 : Euc n) r := ball_subset_ball (by linarith [C.hR]) hy
        have hy_fr : C.e.symm y ∈ frontier Q :=
          (C.symm_mem_frontier_iff y (ball_subset_ball (by linarith [C.hR]) hy_ball)).mpr hy0
        have hu_ch0 : u_ch y τ = 0 := by
          dsimp only [u_ch, u_rev]
          rw [chartPsi_eq_of_mem_closedBall C (ball_subset_closedBall hy_ball),
            chartG_eq_of_mem_closedBall C g (ball_subset_closedBall hy_ball)]
          split_ifs with hτ_eq
          · have hx_cl : C.e.symm y ∈ closure Q := frontier_subset_closure hy_fr
            have htend_D : Tendsto (fun t ↦ D 0 (C.e.symm y, t) ![]) (𝓝[<] T_star)
                (𝓝 (D 0 (C.e.symm y, T_star) ![])) := by
              have hcont0 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ Euc n × ℝ)
                ℝ ![]).continuous.continuousAt.comp_continuousWithinAt
                (hD_cont 0 (C.e.symm y, T_star) ⟨hx_cl, ⟨hT_pos.le, le_rfl⟩⟩)).tendsto
              have hline : Tendsto (fun t : ℝ ↦ (C.e.symm y, t)) (𝓝[<] T_star)
                  (𝓝[closure Q ×ˢ Icc 0 T_star] (C.e.symm y, T_star)) := by
                refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
                · rw [nhds_prod_eq]
                  exact tendsto_const_nhds.prodMk (tendsto_id.mono_left nhdsWithin_le_nhds)
                · exact Filter.eventually_of_mem (Ioo_mem_nhdsLT hT_pos) fun t ht ↦
                    ⟨hx_cl, ⟨ht.1.le, ht.2.le⟩⟩
              exact hcont0.comp hline
            have hev_g : (fun t ↦ D 0 (C.e.symm y, t) ![]) =ᶠ[𝓝[<] T_star]
                fun _ ↦ g (C.e.symm y) := by
              filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
              rw [hD0 (C.e.symm y, t) ⟨hx_cl, ⟨ht.1.le, ht.2⟩⟩,
                hu_bc (C.e.symm y) hy_fr t ⟨ht.1.le, ht.2⟩]
            rw [tendsto_nhds_unique htend_D (tendsto_const_nhds.congr' hev_g.symm), sub_self]
          · rw [hu_bc (C.e.symm y) hy_fr (T_star - τ) ⟨by linarith,
              sub_lt_self T_star (lt_of_le_of_ne hτ0 (Ne.symm hτ_eq))⟩, sub_self]
        rw [hu_ch0, mul_zero]
    by_cases hs0 : 0 ≤ s
    · change seeleyInfExtend ℓ_t e_t (fun z ↦ χ z * uncurry u_ch z) (y, s) = 0
      rw [seeleyInfExtend_of_nonneg _ _ _ (by simpa [ℓ_t] using hs0)]
      exact hzero_nonneg s hs0 (by linarith [hs.2])
    · push Not at hs0
      have hneg : seeleyInfExtend ℓ_t e_t (fun z ↦ χ z * uncurry u_ch z) (y, s) =
          ∑' k : ℕ, seeleyInfWeight k *
            (χ (hyperplaneScale ℓ_t e_t (-((2 : ℝ) ^ k)) (y, s)) *
              uncurry u_ch (hyperplaneScale ℓ_t e_t (-((2 : ℝ) ^ k)) (y, s))) :=
        ite_eq_right_iff.mpr fun h ↦ absurd (by simpa [ℓ_t] using h) (not_le.mpr hs0)
      change seeleyInfExtend ℓ_t e_t (fun z ↦ χ z * uncurry u_ch z) (y, s) = 0
      rw [hneg, tsum_congr (fun k : ℕ ↦ ?_), tsum_zero]
      have hscale : hyperplaneScale ℓ_t e_t (-((2 : ℝ) ^ k)) (y, s) =
          (y, -((2 : ℝ) ^ k) * s) := by
        ext <;> simp [hyperplaneScale_apply, ℓ_t, e_t]; ring
      rw [hscale]
      have hτ_pos : 0 < -((2 : ℝ) ^ k) * s := by
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
      by_cases hτ_ge : T_star ≤ -((2 : ℝ) ^ k) * s
      · have hcut0 : χ (y, -((2 : ℝ) ^ k) * s) = 0 := mul_eq_zero_of_right _
          (upperTimeCut_eq_zero (by linarith : T_star / 2 < 3 * T_star / 4) (by linarith))
        rw [hcut0, zero_mul, mul_zero]
      · push Not at hτ_ge
        rw [show uncurry u_ch (y, -((2 : ℝ) ^ k) * s) = u_ch y (-((2 : ℝ) ^ k) * s) from rfl,
          hzero_nonneg _ hτ_pos.le hτ_ge, mul_zero]
  have hv₁_nonneg_eq : ∀ y ∈ ball (0 : Euc n) (r / 4), ∀ τ ∈ Icc 0 (T_star / 2),
      v₁ (y, τ) = u_ch y τ := fun y hy τ hτ ↦ by
    have hnonneg : 0 ≤ ℓ_t (y, τ) := by simpa [ℓ_t] using hτ.1
    change seeleyInfExtend ℓ_t e_t (fun z ↦ χ z * uncurry u_ch z) (y, τ) = u_ch y τ
    rw [seeleyInfExtend_of_nonneg _ _ _ hnonneg]
    have hcut1 : χ (y, τ) = 1 := by
      dsimp only [χ]
      rw [radialCut_eq_one (by linarith [C.hR] : 0 < r / 2)
          (by linarith [C.hR] : r / 2 < 3 * r / 4) (ball_subset_ball (by linarith [C.hR]) hy),
        upperTimeCut_eq_one (by linarith : T_star / 2 < 3 * T_star / 4) hτ.2, mul_one]
    rw [hcut1, one_mul]
    rfl
  obtain ⟨v, hv_cd, hv_eq⟩ := exists_contDiffAt_halfSpace_seeley_extension hn
    (r := r / 2) (a := -(T_star / 2)) (a' := -(T_star / 4)) (b' := T_star / 4) (b := T_star / 2)
    (by linarith [C.hR]) (by linarith) (by linarith)
    (u := curry v₁) (D := D₁)
    (fun m ↦ (hext_t.2.1 m).mono fun z hz ↦ hz.1.2)
    (hext_t.2.2.1.mono fun z hz ↦ hz.1.2)
    (fun m z hz ↦ hext_t.2.2.2.1 m z hz.1.2) (fun z hz ↦ hext_t.2.2.2.2 z hz.1.2)
  let W : Set (Euc n) := C.e.source ∩ C.e ⁻¹' ball 0 (r / 4)
  let w : Euc n → ℝ → ℝ := fun x t ↦ v (C.e x, T_star - t) + g x
  have hW_sub_U : W ⊆ U_init := fun x hx ↦ by
    have he_symm : C.e.symm (C.e x) = x := C.e.left_inv hx.1
    rw [← he_symm]
    exact C.symm_maps_U (ball_subset_ball (by linarith [C.hR]) hx.2)
  have hr4_eq : r / 4 = r / 2 / 2 := by ring
  refine ⟨W, T_star / 8, w,
    C.e.continuousOn.isOpen_inter_preimage C.e.open_source isOpen_ball,
    ⟨C.x₀_mem, by simp [C.toFun_x₀]; linarith [C.hR]⟩,
    hW_sub_U, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · intro ⟨x, t⟩ ⟨hxW, ht⟩
    have hv_at : ContDiffAt ℝ ∞ v (C.e x, T_star - t) :=
      hv_cd.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds
        ⟨hr4_eq ▸ hxW.2, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩)
    exact ((hv_at.comp (x, t) ((C.toFun_cd.contDiffAt.comp (x, t) contDiffAt_fst).prodMk
      (contDiffAt_const.sub contDiffAt_snd))).add
      ((hg_sm x (hW_sub_U hxW)).comp (x, t) contDiffAt_fst)).contDiffWithinAt
  · intro x ⟨hxW, _⟩ t ht
    have he_symm : C.e.symm (C.e x) = x := C.e.left_inv hxW.1
    have hnn : 0 ≤ C.e x i_last :=
      (C.symm_mem_closure_iff (C.e x) (ball_subset_ball (by linarith [C.hR]) hxW.2)).mp
        (by rwa [he_symm])
    change v (C.e x, T_star - t) + g x = u x t
    rw [hv_eq _ ⟨⟨hr4_eq ▸ hxW.2, hnn⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩,
      show curry v₁ (C.e x) (T_star - t) = v₁ (C.e x, T_star - t) from rfl,
      hv₁_nonneg_eq (C.e x) hxW.2 (T_star - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    dsimp only [u_ch, u_rev]
    have hy_cl : C.e x ∈ closedBall (0 : Euc n) C.R :=
      ball_subset_closedBall (ball_subset_ball (by linarith [C.hR]) hxW.2)
    rw [chartPsi_eq_of_mem_closedBall C hy_cl, chartG_eq_of_mem_closedBall C g hy_cl, he_symm,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [ht.2]), sub_sub_cancel]
    ring
  · intro x ⟨hxW, _⟩
    have he_symm : C.e.symm (C.e x) = x := C.e.left_inv hxW.1
    have hnn : 0 ≤ C.e x i_last :=
      (C.symm_mem_closure_iff (C.e x) (ball_subset_ball (by linarith [C.hR]) hxW.2)).mp
        (by rwa [he_symm])
    change v (C.e x, T_star - T_star) + g x = D 0 (x, T_star) ![]
    rw [sub_self, hv_eq _ ⟨⟨hr4_eq ▸ hxW.2, hnn⟩, ⟨by linarith, by linarith⟩⟩,
      show curry v₁ (C.e x) 0 = v₁ (C.e x, 0) from rfl,
      hv₁_nonneg_eq (C.e x) hxW.2 0 ⟨le_rfl, by linarith⟩]
    dsimp only [u_ch, u_rev]
    have hy_cl : C.e x ∈ closedBall (0 : Euc n) C.R :=
      ball_subset_closedBall (ball_subset_ball (by linarith [C.hR]) hxW.2)
    rw [chartPsi_eq_of_mem_closedBall C hy_cl, chartG_eq_of_mem_closedBall C g hy_cl, he_symm,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    ring
  · intro x ⟨hxW, hxfr⟩ t ht
    have he_symm : C.e.symm (C.e x) = x := C.e.left_inv hxW.1
    have hy0 : C.e x i_last = 0 :=
      (C.symm_mem_frontier_iff (C.e x) (ball_subset_ball (by linarith [C.hR]) hxW.2)).mp
        (by rwa [he_symm])
    change v (C.e x, T_star - t) + g x = g x
    rw [hv_eq _ ⟨⟨hr4_eq ▸ hxW.2, hy0.ge⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩,
      show curry v₁ (C.e x, T_star - t).1 (C.e x, T_star - t).2 = v₁ (C.e x, T_star - t) from rfl,
      hv₁_zero_bdry (C.e x) (ball_subset_ball (by linarith [C.hR]) hxW.2) hy0
        (T_star - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      zero_add]

/-- Backward-in-time boundary-preserving `C^∞` Seeley extension at a terminal horizon `T_star > 0`:
produces an open neighborhood `U_star ⊇ closure Q` (`U_star ⊆ U_init`), `0 < δ < T_star`, and
`u_bar ∈ C^∞(U_star × (T_star - δ, T_star + δ))` agreeing with `u` on
`closure Q × [T_star - δ, T_star)`, equal to `D 0 (x, T_star) ![]` at `t = T_star`, equal to
`g x` identically on `frontier Q × (T_star - δ, T_star + δ)`, and matching `D m (x, T_star)` on
`closure Q`. -/
theorem exists_backward_boundary_extension {Q U_init : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q)
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x)
    {T_star : ℝ} (hT_pos : 0 < T_star) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {D : ∀ m : ℕ, EuclideanSpace ℝ (Fin n) × ℝ →
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ}
    (hD_cont : ∀ m, ContinuousOn (D m) (closure Q ×ˢ Icc 0 T_star))
    (hu_sm : ∀ z ∈ closure Q ×ˢ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) z)
    (hD_eq : ∀ m, ∀ z ∈ closure Q ×ˢ Ico 0 T_star, D m z = iteratedFDeriv ℝ m (uncurry u) z)
    (hD0 : ∀ z ∈ closure Q ×ˢ Ico 0 T_star, D 0 z ![] = u z.1 z.2)
    (hu_bc : ∀ x ∈ frontier Q, ∀ t ∈ Ico 0 T_star, u x t = g x) :
    ∃ (U_star : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
      (u_bar : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      IsOpen U_star ∧ closure Q ⊆ U_star ∧ U_star ⊆ U_init ∧ 0 < δ ∧ δ < T_star ∧
      ContDiffOn ℝ ∞ (uncurry u_bar) (U_star ×ˢ Ioo (T_star - δ) (T_star + δ)) ∧
      (∀ x ∈ closure Q, ∀ t ∈ Ico (T_star - δ) T_star, u_bar x t = u x t) ∧
      (∀ x ∈ closure Q, u_bar x T_star = D 0 (x, T_star) ![]) ∧
      (∀ x ∈ frontier Q, ∀ t ∈ Ioo (T_star - δ) (T_star + δ), u_bar x t = g x) ∧
      (∀ m, ∀ x ∈ closure Q, iteratedFDeriv ℝ m (uncurry u_bar) (x, T_star) = D m (x, T_star)) := by
  classical
  by_cases hQ_ne : (closure Q).Nonempty
  swap
  · refine ⟨U_init, T_star / 2, fun _ _ ↦ 0, hU_init, hcl_init, subset_rfl,
      half_pos hT_pos, by linarith, contDiffOn_const, fun x hx ↦ (hQ_ne ⟨x, hx⟩).elim,
      fun x hx ↦ (hQ_ne ⟨x, hx⟩).elim, fun x hx ↦ (hQ_ne ⟨x, frontier_subset_closure hx⟩).elim,
      fun _ x hx ↦ (hQ_ne ⟨x, hx⟩).elim⟩
  have hQ_open : IsOpen Q := hQ.isOpen
  have hloc : ∀ x₀ : closure Q, ∃ (W : Set (Euc n)) (δ : ℝ) (w : Euc n → ℝ → ℝ),
      IsOpen W ∧ x₀.val ∈ W ∧ W ⊆ U_init ∧ 0 < δ ∧ δ < T_star ∧
      ContDiffOn ℝ ∞ (uncurry w) (W ×ˢ Ioo (T_star - δ) (T_star + δ)) ∧
      (∀ x ∈ W ∩ closure Q, ∀ t ∈ Ico (T_star - δ) T_star, w x t = u x t) ∧
      (∀ x ∈ W ∩ closure Q, w x T_star = D 0 (x, T_star) ![]) ∧
      (∀ x ∈ W ∩ frontier Q, ∀ t ∈ Ioo (T_star - δ) (T_star + δ), w x t = g x) := fun ⟨x₀, hx₀⟩ ↦ by
    by_cases hx₀Q : x₀ ∈ Q
    · exact backward_interior_local hQ_open hcl_init hT_pos hD_cont hu_sm hD_eq hD0 hx₀Q
    · obtain ⟨C⟩ := exists_boundaryChart hn hQ hU_init
        ⟨hcl_init hx₀, ⟨hx₀, by rwa [hQ_open.interior_eq]⟩⟩
      exact backward_boundary_local hn hg_sm hT_pos hD_cont hu_sm hD_eq hD0 hu_bc C
  choose W_pt δ_pt w_pt hW_open hx_mem hW_sub hδ_pos hδ_lt hw_cd hw_eq hw_top hw_bc using hloc
  obtain ⟨s, hs⟩ := hQ.isCompact_closure.elim_finite_subcover W_pt hW_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hx_mem ⟨x, hx⟩⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hQ_ne
    obtain ⟨p, hps, _⟩ := mem_iUnion₂.mp (hs hx₀)
    exact ⟨p, hps⟩
  let δ : ℝ := s.inf' hs_ne δ_pt
  have hδ_pos' : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ hδ_pos p
  have hδ_lt' : δ < T_star := by
    obtain ⟨p₀, hp₀⟩ := hs_ne
    exact (Finset.inf'_le δ_pt hp₀).trans_lt (hδ_lt p₀)
  let idx := (s.equivFin).symm
  let W_fin : Fin s.card → Set (Euc n) := fun i ↦ W_pt (idx i).val
  let w_fin : Fin s.card → Euc n → ℝ → ℝ := fun i ↦ w_pt (idx i).val
  have hδ_le_fin : ∀ i : Fin s.card, δ ≤ δ_pt (idx i).val :=
      fun i ↦ Finset.inf'_le δ_pt (idx i).property
  have hcov_fin : closure Q ⊆ ⋃ i : Fin s.card, W_fin i := fun x hx ↦ by
    obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.mp (hs hx)
    refine mem_iUnion.mpr ⟨s.equivFin ⟨p, hps⟩, ?_⟩
    simpa [W_fin, idx] using hxp
  obtain ⟨U_star, α, hU_open, hclU, hU_sub, hα_cd, hα_supp, hα_sum, _⟩ :=
    exists_spatial_pou_of_compact hQ.isCompact_closure hU_init hcl_init
      (fun i ↦ hW_open (idx i).val) hcov_fin
  let u_bar : Euc n → ℝ → ℝ := fun x t ↦ ∑ i : Fin s.card, α i x * w_fin i x t
  have hu_bar_cd : ContDiffOn ℝ ∞ (uncurry u_bar) (U_star ×ˢ Ioo (T_star - δ) (T_star + δ)) := by
    intro ⟨x, t⟩ ⟨hxU, ht⟩
    refine (ContDiffAt.sum fun i _ ↦ ?_).contDiffWithinAt
    by_cases hxW : x ∈ W_fin i
    · have ht_i : t ∈ Ioo (T_star - δ_pt (idx i).val) (T_star + δ_pt (idx i).val) :=
        ⟨by linarith [ht.1, hδ_le_fin i], by linarith [ht.2, hδ_le_fin i]⟩
      exact (((hα_cd i).contDiffAt (hU_open.mem_nhds hxU)).comp (x, t) contDiffAt_fst).mul
        ((hw_cd (idx i).val).contDiffAt (((hW_open
            (idx i).val).prod isOpen_Ioo).mem_nhds ⟨hxW, ht_i⟩))
    · have hnot : x ∉ tsupport (α i) := fun h ↦ hxW (hα_supp i h)
      rw [notMem_tsupport_iff_eventuallyEq] at hnot
      have hev : (fun z : Euc n × ℝ ↦ α i z.1 * w_fin i z.1 z.2) =ᶠ[𝓝 (x, t)] 0 := by
        filter_upwards [continuousAt_fst.eventually hnot] with z hz
        have hz' : α i z.1 = 0 := hz; simp [hz']
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hu_bar_eq : ∀ x ∈ closure Q, ∀ t ∈ Ico (T_star - δ) T_star, u_bar x t = u x t := by
    intro x hx t ht
    have hterm : ∀ i : Fin s.card, α i x * w_fin i x t = α i x * u x t := fun i ↦ by
      by_cases hα0 : α i x = 0
      · simp [hα0]
      · exact congrArg (α i x * ·) (hw_eq (idx i).val x
          ⟨hα_supp i (subset_tsupport (α i) hα0), hx⟩ t ⟨by linarith [ht.1, hδ_le_fin i], ht.2⟩)
    dsimp only [u_bar]
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.sum_mul, hα_sum x (hclU hx), one_mul]
  have hu_bar_top : ∀ x ∈ closure Q, u_bar x T_star = D 0 (x, T_star) ![] := by
    intro x hx
    have hterm : ∀ i : Fin s.card, α i x * w_fin i x T_star = α i x * D 0 (x, T_star) ![] :=
      fun i ↦ by
        by_cases hα0 : α i x = 0
        · simp [hα0]
        have hxW : x ∈ W_fin i := hα_supp i (subset_tsupport (α i) hα0)
        exact congrArg (α i x * ·) (hw_top (idx i).val x ⟨hxW, hx⟩)
    dsimp only [u_bar]
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.sum_mul, hα_sum x (hclU hx), one_mul]
  have hu_bar_bc : ∀ x ∈ frontier Q, ∀ t ∈ Ioo (T_star - δ) (T_star + δ), u_bar x t = g x := by
    intro x hx t ht
    have hterm : ∀ i : Fin s.card, α i x * w_fin i x t = α i x * g x := fun i ↦ by
      by_cases hα0 : α i x = 0
      · simp [hα0]
      · exact congrArg (α i x * ·) (hw_bc (idx i).val x ⟨hα_supp i (subset_tsupport
          (α i) hα0), hx⟩ t
          ⟨by linarith [ht.1, hδ_le_fin i], by linarith [ht.2, hδ_le_fin i]⟩)
    dsimp only [u_bar]
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.sum_mul,
      hα_sum x (hclU (frontier_subset_closure hx)), one_mul]
  have hu_bar_deriv : ∀ m, ∀ x ∈ closure Q,
      iteratedFDeriv ℝ m (uncurry u_bar) (x, T_star) = D m (x, T_star) := fun m x hx ↦ by
    have hcl_mem : (x, T_star) ∈ closure (Q ×ˢ Ioo (T_star - δ) T_star) := by
      rw [closure_prod_eq, closure_Ioo (by linarith : T_star - δ ≠ T_star)]
      exact ⟨hx, right_mem_Icc.mpr (by linarith)⟩
    have hcont1 : ContinuousAt (iteratedFDeriv ℝ m (uncurry u_bar)) (x, T_star) :=
      (hu_bar_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds
        ⟨hclU hx, ⟨by linarith, by linarith⟩⟩)).continuousAt_iteratedFDeriv (by simp)
    have hcont2 : ContinuousWithinAt (D m) (closure Q ×ˢ Icc 0 T_star) (x, T_star) :=
      hD_cont m (x, T_star) ⟨hx, ⟨hT_pos.le, le_rfl⟩⟩
    have hsub : Q ×ˢ Ioo (T_star - δ) T_star ⊆ closure Q ×ˢ Icc 0 T_star :=
      Set.prod_mono subset_closure fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
    have heq_open : EqOn (iteratedFDeriv ℝ m (uncurry u_bar)) (D m)
        (Q ×ˢ Ioo (T_star - δ) T_star) := fun ⟨y, t⟩ ⟨hyQ, ht⟩ ↦ by
      have hev : uncurry u_bar =ᶠ[𝓝 (y, t)] uncurry u := by
        filter_upwards [(hQ_open.prod isOpen_Ioo).mem_nhds ⟨hyQ, ht⟩] with w hw
        exact hu_bar_eq w.1 (subset_closure hw.1) w.2 ⟨hw.2.1.le, hw.2.2⟩
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds,
        ← hD_eq m (y, t) ⟨subset_closure hyQ, ⟨by linarith [ht.1], ht.2⟩⟩]
    have hne : (𝓝[Q ×ˢ Ioo (T_star - δ) T_star] (x, T_star)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl_mem
    exact tendsto_nhds_unique (hcont1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont2.tendsto.mono_left (nhdsWithin_mono _ hsub)).congr'
        (eventually_mem_nhdsWithin.mono fun z hz ↦ (heq_open hz).symm))
  exact ⟨U_star, δ, u_bar, hU_open, hclU, hU_sub, hδ_pos', hδ_lt', hu_bar_cd,
    hu_bar_eq, hu_bar_top, hu_bar_bc, hu_bar_deriv⟩

end SpatialAndBoundaryExtension

end TauCeti.PDE
end
