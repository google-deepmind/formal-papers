module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.MaximalPasting
public import PaperLib.Analysis.PDE.ParabolicContinuation.Defs
import PaperLib.Analysis.NonlinearParabolicRegularity.BoundaryCharts
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialGluing
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SeeleyMoments
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Maximal Parabolic Continuation from Short-Time Existence and Uniqueness
Constructs the maximal admissible smooth parabolic IBVP solution on `closure Q × [0, T_max)`
(`0 < T_max ≤ ⊤`) from short-time smooth existence and smooth nonlinear parabolic uniqueness,
proving the continuation alternative via endpoint derivative extension, backward boundary-preserving
Seeley extension, jet propagation, and smooth time-partition gluing.

## Main declarations
* `TauCeti.PDE.hasMaximalParabolicContinuationFrom_of_shortTime`
* `TauCeti.PDE.hasMaximalParabolicContinuationFrom_of_shortTime_paraboloid_fin2`
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology PaperLib.Analysis.PDE
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ContDiff Manifold Matrix.Norms.Elementwise RealInnerProductSpace

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev CMM (n m : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ

/-! ### Section 1: Time-partition gluing, endpoint extension, and backward Seeley extension -/

section TimeGluing

private def timeCutLeft (T : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then T 0 / 3 else (2 * T (k - 1) + T k) / 3
private def timeCutRight (T : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 2 * T 0 / 3 else (T (k - 1) + 2 * T k) / 3
private def timePhi (T : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((timeCutRight T k - t) / (timeCutRight T k - timeCutLeft T k))
private def timePsi (T : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => timePhi T 0
  | k + 1 => fun t ↦ timePhi T (k + 1) t - timePhi T k t

private lemma timeCutLeft_lt_right {T : ℕ → ℝ} (hT0 : 0 < T 0) (hT : StrictMono T) (k : ℕ) :
    timeCutLeft T k < timeCutRight T k := by
  cases k with
  | zero => simp only [timeCutLeft, timeCutRight, ↓reduceIte]; linarith
  | succ k => simp only [timeCutLeft, timeCutRight, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]; linarith [hT (Nat.lt_succ_self k)]
private lemma timeCutRight_lt_T {T : ℕ → ℝ} (hT0 : 0 < T 0) (hT : StrictMono T) (k : ℕ) :
    timeCutRight T k < T k := by
  cases k with
  | zero => simp only [timeCutRight, ↓reduceIte]; linarith
  | succ k => simp only [timeCutRight, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]; linarith [hT (Nat.lt_succ_self k)]
private lemma T_lt_timeCutLeft_succ {T : ℕ → ℝ} (hT : StrictMono T) (k : ℕ) :
    T k < timeCutLeft T (k + 1) := by
  simp only [timeCutLeft, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  linarith [hT (Nat.lt_succ_self k)]
private lemma timeCutLeft_mono {T : ℕ → ℝ} (hT0 : 0 < T 0) (hT : StrictMono T) :
    Monotone (timeCutLeft T) :=
  monotone_nat_of_le_succ fun k ↦
    ((timeCutLeft_lt_right hT0 hT k).trans (timeCutRight_lt_T hT0 hT k)).le.trans
      (T_lt_timeCutLeft_succ hT k).le

private lemma contDiff_timePsi (T : ℕ → ℝ) (k : ℕ) : ContDiff ℝ ∞ (timePsi T k) := by
  have hphi : ∀ j, ContDiff ℝ ∞ (timePhi T j) := fun j ↦
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  cases k with
  | zero => exact hphi 0
  | succ k => exact (hphi (k + 1)).sub (hphi k)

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
    have h1 := timePhi_eq_one hT0 hT (ht.trans (timeCutLeft_mono hT0 hT (Nat.le_succ_of_le hmr)))
    have h2 := timePhi_eq_one hT0 hT (ht.trans (timeCutLeft_mono hT0 hT hmr))
    simp only [timePsi, h1, h2, sub_self]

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
  | succ N ih => rw [Finset.sum_range_succ, ih]; dsimp only [timePsi]; ring

private def gluedTimeSol (T : ℕ → ℝ) (u_seq : ℕ → Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  ∑' k : ℕ, timePsi T k t * u_seq k x t

private lemma gluedTimeSol_eq_sum_range {T : ℕ → ℝ} (hT0 : 0 < T 0) (hT : StrictMono T)
    (u_seq : ℕ → Euc n → ℝ → ℝ) {m : ℕ} (x : Euc n) {t : ℝ} (ht : t ≤ timeCutLeft T (m + 1)) :
    gluedTimeSol T u_seq x t = ∑ k ∈ Finset.range (m + 2), timePsi T k t * u_seq k x t :=
  tsum_eq_sum fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [timePsi_eq_zero_of_le_left hT0 hT (by omega) ht, zero_mul]

private lemma gluedTimeSol_eq_on {S : Set (Euc n)} {T : ℕ → ℝ}
    (hT0 : 0 < T 0) (hT : StrictMono T) {u_seq : ℕ → Euc n → ℝ → ℝ}
    (hagree : ∀ j k, j ≤ k → ∀ x ∈ S, ∀ t ∈ Icc 0 (T j), u_seq j x t = u_seq k x t)
    (m : ℕ) {x : Euc n} (hx : x ∈ S) {t : ℝ} (ht : t ∈ Icc 0 (T m)) :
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
    · rw [timePsi_eq_zero_of_right_le hT0 hT (not_lt.mp hlt), zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_range_timePsi,
    timePhi_eq_one hT0 hT htle, one_mul]

private lemma contDiffAt_gluedTimeSol {S : Set (Euc n)} {T : ℕ → ℝ}
    (hT0 : 0 < T 0) (hT : StrictMono T) {u_seq : ℕ → Euc n → ℝ → ℝ}
    (hsm : ∀ k, ∀ z ∈ S ×ˢ Icc 0 (T k), ContDiffAt ℝ ∞ (uncurry (u_seq k)) z)
    {x : Euc n} (hx : x ∈ S) {t : ℝ} (ht0 : 0 ≤ t) {m : ℕ} (htm : t < T m) :
    ContDiffAt ℝ ∞ (uncurry (gluedTimeSol T u_seq)) (x, t) := by
  have hev_eq : uncurry (gluedTimeSol T u_seq) =ᶠ[𝓝 (x, t)]
      fun z : Euc n × ℝ ↦ ∑ k ∈ Finset.range (m + 2), timePsi T k z.2 * u_seq k z.1 z.2 := by
    filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds
      (htm.trans (T_lt_timeCutLeft_succ hT m))] with z hz
    exact gluedTimeSol_eq_sum_range hT0 hT u_seq z.1 (le_of_lt hz)
  refine (ContDiffAt.sum fun k _ ↦ ?_).congr_of_eventuallyEq hev_eq
  by_cases hle : t ≤ timeCutRight T k
  · exact ((contDiff_timePsi T k).contDiffAt.comp (x, t) contDiffAt_snd).mul
      (hsm k (x, t) ⟨hx, ht0, (hle.trans_lt (timeCutRight_lt_T hT0 hT k)).le⟩)
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <| by
      filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds (not_le.mp hle)] with z hz
      simp [timePsi_eq_zero_of_right_le hT0 hT (le_of_lt hz)]

end TimeGluing

section EndpointExtension

private def endpointDerivExtend (T_star : ℝ) (u : Euc n → ℝ → ℝ)
    (m : ℕ) (z : Euc n × ℝ) : CMM n m :=
  if z.2 < T_star then iteratedFDeriv ℝ m (uncurry u) z
  else limUnder (𝓝[<] T_star) (fun s ↦ iteratedFDeriv ℝ m (uncurry u) (z.1, s))

private lemma endpointDerivExtend_eq_iteratedFDeriv {S : Set (Euc n)}
    {T_star : ℝ} {u : Euc n → ℝ → ℝ} (m : ℕ)
    {z : Euc n × ℝ} (hz : z ∈ S ×ˢ Ico 0 T_star) :
    endpointDerivExtend T_star u m z = iteratedFDeriv ℝ m (uncurry u) z :=
  ite_eq_left hz.2.2

private lemma iteratedFDeriv_time_lip {S : Set (Euc n)} {T_star : ℝ} {u : Euc n → ℝ → ℝ}
    (hu_sm : ∀ z ∈ S ×ˢ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) z)
    {m : ℕ} {C_succ : ℝ}
    (hC : ∀ x ∈ S, ∀ t ∈ Ico 0 T_star, ‖iteratedFDeriv ℝ (m + 1) (uncurry u) (x, t)‖ ≤ C_succ)
    {x : Euc n} (hx : x ∈ S) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ico 0 T_star) (ht₂ : t₂ ∈ Ico 0 T_star) :
    ‖iteratedFDeriv ℝ m (uncurry u) (x, t₁) - iteratedFDeriv ℝ m (uncurry u) (x, t₂)‖ ≤
      C_succ * |t₁ - t₂| := by
  let f : ℝ → CMM n m := fun s ↦ iteratedFDeriv ℝ m (uncurry u) (x, s)
  have hdiff : ∀ s ∈ Ico 0 T_star, DifferentiableAt ℝ f s := fun s hs ↦
    ((hu_sm (x, s) ⟨hx, hs⟩).differentiableAt_iteratedFDeriv
      (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).comp s
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hderiv_le : ∀ s ∈ Ico 0 T_star, ‖deriv f s‖ ≤ C_succ := fun s hs ↦ by
    have hcomp := (((hu_sm (x, s) ⟨hx, hs⟩).differentiableAt_iteratedFDeriv
      (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
    change ‖deriv (iteratedFDeriv ℝ m (uncurry u) ∘ Prod.mk x) s‖ ≤ C_succ
    rw [hcomp.deriv]
    have hle1 := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (iteratedFDeriv ℝ m (uncurry u)) (x, s)) ((0 : Euc n), (1 : ℝ))
    have hfd : ‖fderiv ℝ (iteratedFDeriv ℝ m (uncurry u)) (x, s)‖ =
        ‖iteratedFDeriv ℝ (m + 1) (uncurry u) (x, s)‖ := by
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [show ‖((0 : Euc n), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one, hfd] at hle1
    exact hle1.trans (hC x hx s hs)
  simpa [f, Real.norm_eq_abs, abs_sub_comm] using
    (convex_Ico 0 T_star).norm_image_sub_le_of_norm_deriv_le hdiff hderiv_le ht₂ ht₁

private lemma tendsto_endpointDerivExtend_nhdsLT {S : Set (Euc n)} {T_star : ℝ}
    (hT_pos : 0 < T_star) {u : Euc n → ℝ → ℝ}
    (hu_sm : ∀ z ∈ S ×ˢ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) z)
    {m : ℕ} {C_succ : ℝ} (hC_nn : 0 ≤ C_succ)
    (hC : ∀ x ∈ S, ∀ t ∈ Ico 0 T_star, ‖iteratedFDeriv ℝ (m + 1) (uncurry u) (x, t)‖ ≤ C_succ)
    {x : Euc n} (hx : x ∈ S) :
    Tendsto (fun s ↦ iteratedFDeriv ℝ m (uncurry u) (x, s)) (𝓝[<] T_star)
      (𝓝 (endpointDerivExtend T_star u m (x, T_star))) := by
  rw [endpointDerivExtend, ite_eq_right (lt_irrefl T_star)]
  let f : ℝ → CMM n m := fun s ↦ iteratedFDeriv ℝ m (uncurry u) (x, s)
  refine tendsto_nhds_limUnder (CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨inferInstance,
    fun ε hε ↦ ?_⟩))
  let δ : ℝ := min (T_star / 2) (ε / (2 * (C_succ + 1)))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_le : δ ≤ T_star / 2 := min_le_left _ _
  refine ⟨f '' Ioo (T_star - δ) T_star, Filter.image_mem_map (Ioo_mem_nhdsLT (by linarith)), ?_⟩
  rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
  rw [dist_eq_norm]
  have hlip := iteratedFDeriv_time_lip hu_sm hC hx ⟨by linarith [hs₁.1], hs₁.2⟩
    ⟨by linarith [hs₂.1], hs₂.2⟩
  have hdiff : |s₁ - s₂| ≤ δ :=
    abs_le.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
  have hpos : 0 < C_succ + 1 := by linarith
  exact hlip.trans_lt <| calc
    C_succ * |s₁ - s₂| ≤ C_succ * (ε / (2 * (C_succ + 1))) :=
      mul_le_mul_of_nonneg_left (hdiff.trans (min_le_right _ _)) hC_nn
    _ ≤ (C_succ + 1) * (ε / (2 * (C_succ + 1))) := by gcongr; linarith
    _ = ε / 2 := by field_simp [hpos.ne']
    _ < ε := by linarith

private lemma continuousOn_endpointDerivExtend {S : Set (Euc n)} {T_star : ℝ}
    (hT_pos : 0 < T_star) {u : Euc n → ℝ → ℝ}
    (hu_sm : ∀ z ∈ S ×ˢ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) z)
    (hCm : ∀ m, ∃ C_m ≥ 0, ∀ x ∈ S, ∀ t ∈ Ico 0 T_star,
      ‖iteratedFDeriv ℝ m (uncurry u) (x, t)‖ ≤ C_m) (m : ℕ) :
    ContinuousOn (endpointDerivExtend T_star u m) (S ×ˢ Icc 0 T_star) := by
  obtain ⟨C_succ, hC_nn, hC⟩ := hCm (m + 1)
  have hcont_lt : ContinuousOn (iteratedFDeriv ℝ m (uncurry u)) (S ×ˢ Ico 0 T_star) :=
    fun z hz ↦ ((hu_sm z hz).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  rintro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩
  rcases eq_or_lt_of_le ht₀.2 with ht₀_eq | ht₀_lt
  · change t₀ = T_star at ht₀_eq
    rw [ht₀_eq, Metric.continuousWithinAt_iff]
    intro ε hε
    let δ_t : ℝ := min (T_star / 2) (ε / (4 * (C_succ + 1)))
    have hδt_pos : 0 < δ_t := lt_min (by linarith) (by positivity)
    have hδt_le : δ_t ≤ T_star / 2 := min_le_left _ _
    let s₀ : ℝ := T_star - δ_t
    have hs₀_mem : s₀ ∈ Ico 0 T_star := ⟨by linarith, by linarith⟩
    have hclose : ∀ x ∈ S, ∀ t ∈ Icc s₀ T_star,
        dist (endpointDerivExtend T_star u m (x, t))
          (iteratedFDeriv ℝ m (uncurry u) (x, s₀)) ≤ ε / 4 := by
      intro x hx t ht
      have hlip_le : ∀ s ∈ Ico s₀ T_star,
          dist (iteratedFDeriv ℝ m (uncurry u) (x, s))
            (iteratedFDeriv ℝ m (uncurry u) (x, s₀)) ≤ ε / 4 := fun s hs ↦ by
        rw [dist_eq_norm]
        have hpos : 0 < C_succ + 1 := by linarith
        calc ‖iteratedFDeriv ℝ m (uncurry u) (x, s) - iteratedFDeriv ℝ m (uncurry u) (x, s₀)‖
            ≤ C_succ * |s - s₀| :=
              iteratedFDeriv_time_lip hu_sm hC hx ⟨hs₀_mem.1.trans hs.1, hs.2⟩ hs₀_mem
          _ ≤ C_succ * (ε / (4 * (C_succ + 1))) :=
              mul_le_mul_of_nonneg_left
                ((abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (min_le_right _ _))
                hC_nn
          _ ≤ (C_succ + 1) * (ε / (4 * (C_succ + 1))) := by gcongr; linarith
          _ = ε / 4 := by field_simp [hpos.ne']
      rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
      · rw [ht_eq]
        exact le_of_tendsto ((tendsto_endpointDerivExtend_nhdsLT hT_pos hu_sm hC_nn hC hx).dist
          tendsto_const_nhds) (Filter.eventually_of_mem (Ioo_mem_nhdsLT hs₀_mem.2)
            fun s hs ↦ hlip_le s ⟨hs.1.le, hs.2⟩)
      · rw [endpointDerivExtend_eq_iteratedFDeriv m ⟨hx, hs₀_mem.1.trans ht.1, ht_lt⟩]
        exact hlip_le t ⟨ht.1, ht_lt⟩
    obtain ⟨δ_x, hδx_pos, hδx⟩ := Metric.continuousWithinAt_iff.mp
      ((hcont_lt.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hs₀_mem⟩) x₀ hx₀) (ε / 4) (by positivity)
    refine ⟨min δ_x δ_t, lt_min hδx_pos hδt_pos, fun ⟨x, t⟩ ⟨hx, ht⟩ hdist ↦ ?_⟩
    have hdx : dist x x₀ < δ_x := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
    have hdt : dist t T_star < δ_t :=
      (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    have h1 := hclose x hx t ⟨by linarith [(abs_lt.mp hdt).1], ht.2⟩
    have h2 : dist (iteratedFDeriv ℝ m (uncurry u) (x, s₀))
        (iteratedFDeriv ℝ m (uncurry u) (x₀, s₀)) ≤ ε / 4 := by simpa [s₀] using (hδx hx hdx).le
    have h3 := hclose x₀ hx₀ T_star ⟨hs₀_mem.2.le, le_rfl⟩
    have htri := dist_triangle4 (endpointDerivExtend T_star u m (x, t))
      (iteratedFDeriv ℝ m (uncurry u) (x, s₀)) (iteratedFDeriv ℝ m (uncurry u) (x₀, s₀))
      (endpointDerivExtend T_star u m (x₀, T_star))
    rw [dist_comm] at h3; linarith
  · have hnhds : S ×ˢ Ico 0 T_star ∈ 𝓝[S ×ˢ Icc 0 T_star] (x₀, t₀) := by
      rw [nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod self_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio T_star, isOpen_Iio, ht₀_lt, fun t ⟨hlt, hIcc⟩ ↦ ⟨hIcc.1, hlt⟩⟩)
    exact ((hcont_lt (x₀, t₀) ⟨hx₀, ht₀.1, ht₀_lt⟩).mono_of_mem_nhdsWithin
      hnhds).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun _ hz ↦ endpointDerivExtend_eq_iteratedFDeriv m hz)
      (endpointDerivExtend_eq_iteratedFDeriv m ⟨hx₀, ht₀.1, ht₀_lt⟩)

end EndpointExtension

section BackwardSeeleyExtension

private lemma interior_nonneg_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) {e : E} (he : ℓ e = 1) :
    interior {z : E | 0 ≤ ℓ z} = {z : E | 0 < ℓ z} := by
  ext z; constructor
  · intro hz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hne : ‖e‖ ≠ 0 := fun h ↦ by have : e = 0 := norm_eq_zero.mp h; simp [this] at he
    have hmem : z - (ε / (2 * ‖e‖)) • e ∈ ball z ε := by
      rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hε (by positivity)), div_mul_eq_mul_div,
        mul_div_mul_right _ _ hne]; linarith
    have hnn : 0 ≤ ℓ (z - (ε / (2 * ‖e‖)) • e) := hball hmem
    rw [map_sub, map_smul, he, smul_eq_mul, mul_one] at hnn
    have : 0 < ε / (2 * ‖e‖) := div_pos hε (by positivity)
    change 0 < ℓ z; linarith
  · intro hz
    exact mem_interior.mpr ⟨{w | 0 < ℓ w}, fun _ hw ↦ Set.mem_ofPred.mpr (le_of_lt hw),
      isOpen_Ioi.preimage ℓ.continuous, hz⟩

/-- On any convex set `S` with nonempty interior, a function that is `C^∞` on `interior S` whose
`iteratedFDeriv`s admit continuous extensions `D m` to `S` with `D 0 z ![] = f z` is `C^∞` on `S`.
-/
private lemma contDiffOn_of_continuousOn_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {z_in : E} (hz_in : z_in ∈ interior S)
    {f : E → ℝ} {D : ∀ m : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ}
    (hD_cont : ∀ m, ContinuousOn (D m) S) (hf_int : ContDiffOn ℝ ∞ f (interior S))
    (hD_eq : ∀ m, ∀ z ∈ interior S, D m z = iteratedFDeriv ℝ m f z)
    (hD0 : ∀ z ∈ S, D 0 z ![] = f z) :
    ContDiffOn ℝ ∞ f S := by
  have hcombo : ∀ z ∈ S, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → (1 - ε) • z + ε • z_in ∈ interior S := by
    intro z hz ε hε0 hε1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_in)
    refine mem_interior.mpr ⟨ball ((1 - ε) • z + ε • z_in) (ε * r), ?_, isOpen_ball,
      mem_ball_self (mul_pos hε0 hr)⟩
    intro w hw
    let y : E := z_in + ε⁻¹ • (w - ((1 - ε) • z + ε • z_in))
    have hy : y ∈ ball z_in r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hε0]
      have hlt : ‖w - ((1 - ε) • z + ε • z_in)‖ < ε * r := mem_ball_iff_norm.mp hw
      calc ε⁻¹ * ‖w - ((1 - ε) • z + ε • z_in)‖ < ε⁻¹ * (ε * r) := by gcongr
        _ = r := by field_simp [hε0.ne']
    have hw_eq : w = (1 - ε) • z + ε • y := by
      dsimp only [y]
      rw [smul_add, smul_inv_smul₀ hε0.ne', ← add_assoc, add_comm ((1 - ε) • z) (ε • z_in),
        add_sub_cancel]
    rw [hw_eq]; exact hS hz (hball hy) (by linarith) hε0.le (by ring)
  have hfderiv_int : ∀ m, ∀ z ∈ interior S, HasFDerivAt (D m) (D (m + 1) z).curryLeft z := by
    intro m z hz
    have hd : HasFDerivAt (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ (m + 1) f z).curryLeft z := by
      have h1 := ((hf_int.contDiffAt (isOpen_interior.mem_nhds hz)).differentiableAt_iteratedFDeriv
        (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).hasFDerivAt
      have heq : fderiv ℝ (iteratedFDeriv ℝ m f) z = (iteratedFDeriv ℝ (m + 1) f z).curryLeft := by
        ext x v
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
          ContinuousMultilinearMap.curryLeft_apply, continuousMultilinearCurryLeftEquiv_symm_apply]
        simp
      rwa [heq] at h1
    rw [hD_eq (m + 1) z hz]
    exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hz)
      fun w hw ↦ hD_eq m w hw)
  refine HasFTaylorSeriesUpToOn.contDiffOn (n := (⊤ : ℕ∞)) (f' := fun z m ↦ D m z)
    ⟨fun z hz ↦ by
      rw [ContinuousMultilinearMap.curry0_apply, Subsingleton.elim (0 : Fin 0 → E) ![]]
      exact hD0 z hz, fun m _ z₀ hz₀ ↦ ?_, fun m _ ↦ hD_cont m⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  obtain ⟨δ, hδ, hD_close⟩ := Metric.continuousWithinAt_iff.mp (hD_cont (m + 1) z₀ hz₀) η hη
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hδ))
    self_mem_nhdsWithin] with z ⟨hz_ball, hzS⟩
  have hzd : ‖z - z₀‖ < δ := mem_ball_iff_norm.mp hz_ball
  have h_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖D m ((1 - ε) • z + ε • z_in) - D m ((1 - ε) • z₀ + ε • z_in) -
        (D (m + 1) z₀).curryLeft ((1 - ε) • (z - z₀))‖ ≤ η * ((1 - ε) * ‖z - z₀‖) := by
    have hε₀ : 0 < min 1 ((δ - ‖z - z₀‖) / (‖z_in - z₀‖ + 1)) :=
      lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε ⟨hε0, hε_lt⟩
    have hε1 : ε ≤ 1 := hε_lt.le.trans (min_le_left _ _)
    have hε_sm : ε * ‖z_in - z₀‖ < δ - ‖z - z₀‖ := by
      have h2 : ε * (‖z_in - z₀‖ + 1) < δ - ‖z - z₀‖ :=
        (lt_div_iff₀ (by positivity)).mp (hε_lt.trans_le (min_le_right _ _))
      nlinarith
    let z₀' := (1 - ε) • z₀ + ε • z_in
    let z' := (1 - ε) • z + ε • z_in
    have hdiff_eq : z' - z₀' = (1 - ε) • (z - z₀) := by dsimp only [z', z₀']; module
    let γ : ℝ → E := fun s ↦ z₀' + s • (z' - z₀')
    let h : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
      fun s ↦ D m (γ s) - (D (m + 1) z₀).curryLeft (s • (z' - z₀'))
    have hγ_int : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ interior S := fun s hs ↦ by
      rw [show γ s = (1 - ε) • ((1 - s) • z₀ + s • z) + ε • z_in by
        dsimp only [γ, z', z₀']; module]
      exact hcombo _ (hS hz₀ hzS (by linarith [hs.2]) hs.1 (by ring)) hε0 hε1
    have hγ_close : ∀ s ∈ Icc (0 : ℝ) 1, ‖D (m + 1) (γ s) - D (m + 1) z₀‖ ≤ η := fun s hs ↦ by
      have hnorm : ‖γ s - z₀‖ < δ := by
        rw [show γ s - z₀ = ((1 - ε) * s) • (z - z₀) + ε • (z_in - z₀) by
          dsimp only [γ, z', z₀']; module]
        have h1 : ‖((1 - ε) * s) • (z - z₀)‖ ≤ ‖z - z₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hs.1)]
          have hle1 : (1 - ε) * s ≤ 1 := by nlinarith [hs.1, hs.2]
          nlinarith [norm_nonneg (z - z₀)]
        have h2 : ‖ε • (z_in - z₀)‖ = ε * ‖z_in - z₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
        linarith [norm_add_le (((1 - ε) * s) • (z - z₀)) (ε • (z_in - z₀))]
      rw [← dist_eq_norm]
      exact (hD_close (interior_subset (hγ_int s hs)) (mem_ball_iff_norm.mpr hnorm)).le
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h) (f' := fun s ↦ (D (m + 1) (γ s) - D (m + 1) z₀).curryLeft (z' - z₀'))
      (C := η * ‖z' - z₀'‖)
      (fun s hs ↦ by
        have hd1 := (hfderiv_int m (γ s) (hγ_int s hs)).comp_hasDerivAt s
          (by simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (z' - z₀')).const_add z₀')
        have hd2 := ((D (m + 1) z₀).curryLeft.hasFDerivAt).comp_hasDerivAt s
          (by simpa only [one_smul] using (hasDerivAt_id' s).smul_const (z' - z₀'))
        exact ((hd1.sub hd2).congr_deriv (by
          change (D (m + 1) (γ s)).curryLeft _ - (D (m + 1) z₀).curryLeft _ = _
          ext v; simp [ContinuousMultilinearMap.curryLeft_apply]; ring)).hasDerivWithinAt)
      (fun s hs ↦ by
        have h1 := ContinuousLinearMap.le_opNorm
          (D (m + 1) (γ s) - D (m + 1) z₀).curryLeft (z' - z₀')
        rw [ContinuousMultilinearMap.curryLeft_norm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (hγ_close s hs) (norm_nonneg _)))
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [show h 1 - h 0 = D m z' - D m z₀' - (D (m + 1) z₀).curryLeft (z' - z₀') by
        simp [h, γ]; abel,
      hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hmv
    simpa [z', z₀'] using hmv
  have ht_pt : ∀ {w : E}, w ∈ S →
      Tendsto (fun ε : ℝ ↦ (1 - ε) • w + ε • z_in) (𝓝[>] 0) (𝓝[S] w) := fun {w} hw ↦
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ (1 - ε) • w + ε • z_in).tendsto
        0).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
        fun _ ⟨hε0, hε1⟩ ↦ interior_subset (hcombo w hw hε0 hε1.le))
  have ht_lhs : Tendsto
      (fun ε : ℝ ↦ ‖D m ((1 - ε) • z + ε • z_in) - D m ((1 - ε) • z₀ + ε • z_in) -
        (D (m + 1) z₀).curryLeft ((1 - ε) • (z - z₀))‖) (𝓝[>] 0)
      (𝓝 ‖D m z - D m z₀ - (D (m + 1) z₀).curryLeft (z - z₀)‖) :=
    ((((hD_cont m z hzS).tendsto.comp (ht_pt hzS)).sub
      ((hD_cont m z₀ hz₀).tendsto.comp (ht_pt hz₀))).sub <| by
        have hc : Continuous (fun ε : ℝ ↦ (D (m + 1) z₀).curryLeft ((1 - ε) • (z - z₀))) := by
          fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds).norm
  have ht_rhs : Tendsto (fun ε : ℝ ↦ η * ((1 - ε) * ‖z - z₀‖)) (𝓝[>] 0) (𝓝 (η * ‖z - z₀‖)) := by
    have hc : Continuous (fun ε : ℝ ↦ η * ((1 - ε) * ‖z - z₀‖)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto ht_lhs ht_rhs h_ev

private def compDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g_D : ∀ k : ℕ, F → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ F) ℝ) (Ψ : E → F) (m : ℕ)
    (z : E) : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
  FormalMultilinearSeries.taylorComp (fun k ↦ g_D k (Ψ z)) (ftaylorSeries ℝ Ψ z) m

private lemma compDeriv_zero_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g_D : ∀ k : ℕ, F → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ F) ℝ) (Ψ : E → F) (z : E) :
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
  rw [hvec0]; change (S_g (default : OrderedFinpartition 0).length) _ = _; rw [hlen0]
  exact congrArg (g_D 0 (Ψ z)) (funext fun i ↦ Fin.elim0 i)

private lemma continuousOn_compDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S_src : Set E} {S_tgt : Set F}
    {g_D : ∀ k : ℕ, F → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ F) ℝ} {Ψ : E → F}
    (hg_cont : ∀ k, ContinuousOn (g_D k) S_tgt) (hmaps : MapsTo Ψ S_src S_tgt)
    (hΨ_cd : ∀ z ∈ S_src, ContDiffAt ℝ ∞ Ψ z) (m : ℕ) : ContinuousOn (compDeriv g_D Ψ m) S_src :=
  continuousOn_finsetSum _ fun c _ ↦
    (c.compAlongOrderedFinpartitionL ℝ E F ℝ).continuous_uncurry_of_multilinear.comp_continuousOn
      (((hg_cont c.length).comp (fun z hz ↦ (hΨ_cd z hz).continuousAt.continuousWithinAt)
        hmaps).prodMk (continuousOn_pi.mpr fun _ z hz ↦
        ((hΨ_cd z hz).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt))

private lemma compDeriv_eq_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g_D : ∀ k : ℕ, F → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ F) ℝ}
    {f : F → ℝ} {Ψ : E → F} {z : E} {m : ℕ}
    (hf : ContDiffAt ℝ ∞ f (Ψ z)) (hΨ : ContDiffAt ℝ ∞ Ψ z)
    (heq : ∀ k ≤ m, g_D k (Ψ z) = iteratedFDeriv ℝ k f (Ψ z)) :
    compDeriv g_D Ψ m z = iteratedFDeriv ℝ m (f ∘ Ψ) z := by
  rw [iteratedFDeriv_comp hf hΨ (by simp)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ext v; simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  change g_D c.length (Ψ z) _ = _; rw [heq c.length c.length_le]; rfl

private def radialCut (x₀ : Euc n) (r₁ r₂ : ℝ) (x : Euc n) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - ‖x - x₀‖ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))
private lemma contDiff_radialCut (x₀ : Euc n) (r₁ r₂ : ℝ) : ContDiff ℝ ∞ (radialCut x₀ r₁ r₂) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (by
    rw [show (fun x : Euc n ↦ ‖x - x₀‖ ^ 2) = fun x ↦ inner ℝ (x - x₀) (x - x₀) from
      funext fun x ↦ (real_inner_self_eq_norm_sq _).symm]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const))).div_const _)
private lemma radialCut_eq_one {x₀ x : Euc n} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hx : x ∈ closedBall x₀ r₁) : radialCut x₀ r₁ r₂ x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).mpr
    (by nlinarith [mem_closedBall_iff_norm.mp hx, norm_nonneg (x - x₀)]))
private lemma radialCut_eq_zero {x₀ x : Euc n} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hx : r₂ ≤ ‖x - x₀‖) : radialCut x₀ r₁ r₂ x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - x₀)]) (by nlinarith))
private def upperTimeCut (δ T₀ t : ℝ) : ℝ := Real.smoothTransition ((T₀ - t) / (T₀ - δ))
private lemma contDiff_upperTimeCut (δ T₀ : ℝ) : ContDiff ℝ ∞ (upperTimeCut δ T₀) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
private lemma upperTimeCut_eq_one {δ T₀ t : ℝ} (hδT : δ < T₀) (ht : t ≤ δ) :
    upperTimeCut δ T₀ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
private lemma upperTimeCut_eq_zero {δ T₀ t : ℝ} (hδT : δ < T₀) (ht : T₀ ≤ t) :
    upperTimeCut δ T₀ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma seeleyInf_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) {e : E} (he : ℓ e = 1) (W_op W_cl : Set E)
    (hW_op : IsOpen W_op) (hW_cl : IsClosed W_cl) (hsub : W_op ⊆ W_cl)
    (hW_cl_sc : ∀ k : ℕ, ∀ z ∈ W_cl, ℓ z ≤ 0 → hyperplaneScale ℓ e (-2 ^ k) z ∈ W_cl)
    (hW_op_sc : ∀ k : ℕ, ∀ z ∈ W_op, ℓ z < 0 → hyperplaneScale ℓ e (-2 ^ k) z ∈ W_op)
    (hU : UniqueDiffOn ℝ (W_cl ∩ {z | 0 ≤ ℓ z})) {f : E → ℝ}
    (hf_cd : ContDiffOn ℝ ∞ f (W_cl ∩ {z | 0 ≤ ℓ z}))
    {K U_out : Set E} (hK : IsCompact K) (hU_out : IsOpen U_out)
    (hKU : ∀ z ∈ W_cl, 0 ≤ ℓ z → z ∉ K → z ∈ U_out) (hf_zero : ∀ z ∈ U_out, f z = 0) :
    (∀ z ∈ W_cl, 0 ≤ ℓ z → seeleyInfExtend ℓ e f z = f z) ∧
    (∀ m : ℕ, ContinuousOn
      (seeleyInfDerivExtend ℓ e (fun k ↦ iteratedFDerivWithin ℝ k f (W_cl ∩ {z | 0 ≤ ℓ z})) m)
      W_cl) ∧
    ContDiffOn ℝ ∞ (seeleyInfExtend ℓ e f) W_op ∧
    (∀ m : ℕ, ∀ z ∈ W_op,
      seeleyInfDerivExtend ℓ e (fun k ↦ iteratedFDerivWithin ℝ k f (W_cl ∩ {z | 0 ≤ ℓ z})) m z =
        iteratedFDeriv ℝ m (seeleyInfExtend ℓ e f) z) ∧
    (∀ z ∈ W_cl,
      seeleyInfDerivExtend ℓ e (fun k ↦ iteratedFDerivWithin ℝ k f (W_cl ∩ {z | 0 ≤ ℓ z})) 0 z ![]
        = seeleyInfExtend ℓ e f z) := by
  let H := W_cl ∩ {z | 0 ≤ ℓ z}
  let F : ∀ m : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
    fun m ↦ iteratedFDerivWithin ℝ m f H
  have hH_cl : IsClosed H := hW_cl.inter (isClosed_Ici.preimage ℓ.continuous)
  have hF_cont : ∀ m, ContinuousOn (F m) H := fun m ↦
    hf_cd.continuousOn_iteratedFDerivWithin (by simp) hU
  have hF_bdd : ∀ m, ∃ B ≥ 0, ∀ z ∈ H, ‖F m z‖ ≤ B := fun m ↦ by
    obtain ⟨B, hB⟩ := (hK.inter_right hH_cl).exists_bound_of_continuousOn
      ((hF_cont m).mono inter_subset_right)
    refine ⟨max B 0, le_max_right _ _, fun z hz ↦ ?_⟩
    by_cases hzK : z ∈ K
    · exact (hB z ⟨hzK, hz⟩).trans (le_max_left _ _)
    · have hzU : z ∈ U_out := hKU z hz.1 hz.2 hzK
      have hev : f =ᶠ[𝓝[H] z] (fun _ : E ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (hU_out.mem_nhds hzU)) hf_zero
      have hFz : F m z = 0 := by
        dsimp only [F]
        rw [hev.iteratedFDerivWithin_eq (hf_zero z hzU) m]
        cases m with
        | zero => ext; simp
        | succ m => exact congrFun (iteratedFDerivWithin_const_of_ne m.succ_ne_zero (0 : ℝ) H) z
      rw [hFz, norm_zero]; exact le_max_right _ _
  have hW_op_pos : IsOpen (W_op ∩ {z | 0 < ℓ z}) := hW_op.inter (isOpen_Ioi.preimage ℓ.continuous)
  have hsub_H : W_op ∩ {z | 0 < ℓ z} ⊆ H :=
    fun z ⟨hzW, hzℓ⟩ ↦ ⟨hsub hzW, Set.mem_ofPred.mpr (le_of_lt hzℓ)⟩
  refine seeleyInf_halfSpace_extension ℓ he hW_op hsub hW_cl_sc hW_op_sc hF_cont hF_bdd
    (hf_cd.mono hsub_H) (fun m z hz ↦ ?_) (fun z _ ↦ iteratedFDerivWithin_zero_apply ..)
  exact iteratedFDerivWithin_eq_iteratedFDeriv hU
    (((hf_cd.mono hsub_H).contDiffAt (hW_op_pos.mem_nhds hz)).of_le (by simp)) (hsub_H hz)

private def cutoffZeroExt (x₀ : Euc n) (r T_star : ℝ) (S : Set (Euc n × ℝ))
    (u : Euc n × ℝ → ℝ) (z : Euc n × ℝ) : ℝ :=
  open Classical in
  if z ∈ S then
    (radialCut x₀ (r / 2) (3 * r / 4) z.1 * upperTimeCut (T_star / 2) (3 * T_star / 4) z.2) * u z
  else 0

private lemma contDiffOn_cutoffZeroExt {x₀ : Euc n} {r T_star : ℝ} (hr : 0 < r) (hT : 0 < T_star)
    (W_cl S : Set (Euc n × ℝ))
    (hS_sub : ∀ z ∈ W_cl, 0 ≤ z.2 → z.1 ∈ ball x₀ (7 * r / 8) → z.2 < 7 * T_star / 8 → z ∈ S)
    {u : Euc n × ℝ → ℝ} (hu_cd : ContDiffOn ℝ ∞ u S) :
    (∀ z, 3 * r / 4 < ‖z.1 - x₀‖ ∨ 3 * T_star / 4 < z.2 → cutoffZeroExt x₀ r T_star S u z = 0) ∧
    ContDiffOn ℝ ∞ (cutoffZeroExt x₀ r T_star S u) (W_cl ∩ {z | 0 ≤ z.2}) := by
  classical
  let χ : Euc n × ℝ → ℝ := fun z ↦
    radialCut x₀ (r / 2) (3 * r / 4) z.1 * upperTimeCut (T_star / 2) (3 * T_star / 4) z.2
  have hχ_cd : ContDiff ℝ ∞ χ :=
    ((contDiff_radialCut x₀ _ _).comp contDiff_fst).mul
      ((contDiff_upperTimeCut _ _).comp contDiff_snd)
  have hf_zero : ∀ z, 3 * r / 4 < ‖z.1 - x₀‖ ∨ 3 * T_star / 4 < z.2 →
      cutoffZeroExt x₀ r T_star S u z = 0 := by
    intro z hz; dsimp only [cutoffZeroExt]; split_ifs with hmem
    · rcases hz with h1 | h2
      · rw [radialCut_eq_zero (by linarith) (by linarith) h1.le, zero_mul, zero_mul]
      · rw [upperTimeCut_eq_zero (by linarith) h2.le, mul_zero, zero_mul]
    · rfl
  refine ⟨hf_zero, fun ⟨x, s⟩ ⟨hxW, hs0⟩ ↦ ?_⟩
  by_cases h1 : x ∈ ball x₀ (7 * r / 8) ∧ s < 7 * T_star / 8
  · have hU_op : IsOpen (ball x₀ (7 * r / 8) ×ˢ Iio (7 * T_star / 8)) := isOpen_ball.prod isOpen_Iio
    have hsub_S : (ball x₀ (7 * r / 8) ×ˢ Iio (7 * T_star / 8)) ∩ (W_cl ∩ {z | 0 ≤ z.2}) ⊆ S :=
      fun z ⟨hz, hzW, hz0⟩ ↦ hS_sub z hzW hz0 hz.1 hz.2
    have hmemS : (x, s) ∈ S := hS_sub (x, s) hxW hs0 h1.1 h1.2
    have hev : cutoffZeroExt x₀ r T_star S u =ᶠ[𝓝[W_cl ∩ {z | 0 ≤ z.2}] (x, s)]
        (fun z ↦ χ z * u z) := by
      filter_upwards [nhdsWithin_le_nhds (hU_op.mem_nhds h1), self_mem_nhdsWithin]
        with z hz ⟨hzW, hz0⟩
      exact ite_eq_left (hS_sub z hzW hz0 hz.1 hz.2)
    refine (((hχ_cd.contDiffOn.mul hu_cd) (x, s) hmemS).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem (nhdsWithin_le_nhds (hU_op.mem_nhds h1))
        self_mem_nhdsWithin) hsub_S)).congr_of_eventuallyEq hev (ite_eq_left hmemS)
  · have hU_op : IsOpen {z : Euc n × ℝ | 3 * r / 4 < ‖z.1 - x₀‖ ∨ 3 * T_star / 4 < z.2} :=
      (isOpen_lt continuous_const (continuous_fst.sub continuous_const).norm).union
        (isOpen_lt continuous_const continuous_snd)
    have hmem_out : (x, s) ∈ {z : Euc n × ℝ | 3 * r / 4 < ‖z.1 - x₀‖ ∨ 3 * T_star / 4 < z.2} := by
      by_contra hnot
      simp only [mem_ofPred_eq, not_or, not_lt] at hnot
      exact h1 ⟨mem_ball_iff_norm.mpr (by linarith [hnot.1]), by linarith [hnot.2]⟩
    exact contDiffWithinAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (hU_op.mem_nhds hmem_out)) hf_zero)
      (hf_zero _ hmem_out)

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
      (∀ x ∈ W ∩ frontier Q, ∀ t ∈ Ioo (T_star - δ) (T_star + δ), w x t = g x) := by
  classical
  obtain ⟨r, hr, hballQ⟩ := Metric.isOpen_iff.mp hQ_open x₀ hx₀Q
  let u_rev : Euc n × ℝ → ℝ := fun z ↦
    if z.2 = 0 then D 0 (z.1, T_star) ![] else u z.1 (T_star - z.2)
  let Ψ_rev : Euc n × ℝ → Euc n × ℝ := fun z ↦ (z.1, T_star - z.2)
  have hΨ_cd : ContDiff ℝ ∞ Ψ_rev := contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  let S := ball x₀ r ×ˢ Icc 0 T_star
  have hS_conv : Convex ℝ S := (convex_ball x₀ r).prod (convex_Icc 0 T_star)
  have hS_int : interior S = ball x₀ r ×ˢ Ioo 0 T_star := by
    rw [interior_prod_eq, isOpen_ball.interior_eq, interior_Icc]
  have h_inS : (x₀, T_star / 2) ∈ interior S := by
    rw [hS_int]; exact ⟨mem_ball_self hr, by linarith, by linarith⟩
  have hΨ_maps : MapsTo Ψ_rev S (closure Q ×ˢ Icc 0 T_star) :=
    fun ⟨x, s⟩ ⟨hx, hs⟩ ↦ ⟨subset_closure (hballQ hx), by linarith [hs.2], by linarith [hs.1]⟩
  have hD_rev_cont : ∀ m, ContinuousOn (compDeriv D Ψ_rev m) S :=
    fun m ↦ continuousOn_compDeriv hD_cont hΨ_maps (fun _ _ ↦ hΨ_cd.contDiffAt) m
  have hu_rev_cd : ContDiffOn ℝ ∞ u_rev S := by
    refine contDiffOn_of_continuousOn_iteratedFDeriv hS_conv h_inS hD_rev_cont
      (fun ⟨x, s⟩ hz ↦ ?_) (fun m ⟨x, s⟩ hz ↦ ?_) (fun ⟨x, s⟩ ⟨hx, hs⟩ ↦ ?_)
    · rw [hS_int] at hz
      have hev : u_rev =ᶠ[𝓝 (x, s)] (uncurry u ∘ Ψ_rev) :=
        Filter.eventually_of_mem ((isOpen_Ioi.preimage continuous_snd).mem_nhds hz.2.1)
          fun p hp ↦ by simp [u_rev, uncurry, Ψ_rev, ne_of_gt hp]
      have hmem : Ψ_rev (x, s) ∈ closure Q ×ˢ Ico 0 T_star :=
        ⟨subset_closure (hballQ hz.1), by linarith [hz.2.2], by linarith [hz.2.1]⟩
      exact (((hu_sm _ hmem).comp (x, s) hΨ_cd.contDiffAt).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · rw [hS_int] at hz
      have hev : u_rev =ᶠ[𝓝 (x, s)] (uncurry u ∘ Ψ_rev) :=
        Filter.eventually_of_mem ((isOpen_Ioi.preimage continuous_snd).mem_nhds hz.2.1)
          fun p hp ↦ by simp [u_rev, uncurry, Ψ_rev, ne_of_gt hp]
      have hmem : Ψ_rev (x, s) ∈ closure Q ×ˢ Ico 0 T_star :=
        ⟨subset_closure (hballQ hz.1), by linarith [hz.2.2], by linarith [hz.2.1]⟩
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
      exact compDeriv_eq_iteratedFDeriv (hu_sm _ hmem) hΨ_cd.contDiffAt fun k _ ↦ hD_eq k _ hmem
    · rw [compDeriv_zero_eval]; dsimp only [u_rev, Ψ_rev]; split_ifs with hs0
      · rw [hs0, sub_zero]
      · exact hD0 (x, T_star - s) ⟨subset_closure (hballQ hx), by linarith [hs.2],
          sub_lt_self T_star (lt_of_le_of_ne hs.1 (Ne.symm hs0))⟩
  let ℓ_t : Euc n × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Euc n) ℝ
  let e_t : Euc n × ℝ := (0, 1)
  obtain ⟨hf_zero_out, hf_cd⟩ := contDiffOn_cutoffZeroExt hr hT_pos univ S
    (fun z _ hz0 hz1 hz2 ↦ ⟨ball_subset_ball (by linarith) hz1, hz0, by linarith⟩) hu_rev_cd
  have hU_Ht : UniqueDiffOn ℝ (univ ∩ {z : Euc n × ℝ | 0 ≤ ℓ_t z}) := by
    rw [univ_inter]
    exact uniqueDiffOn_convex ((convex_Ici (0 : ℝ)).linear_preimage ℓ_t.toLinearMap)
      ⟨(0, 1), by rw [interior_nonneg_clm ℓ_t (e := e_t) rfl]; exact Set.mem_ofPred.mpr zero_lt_one⟩
  have hext := seeleyInf_of_contDiffOn ℓ_t (e := e_t) rfl univ univ isOpen_univ isClosed_univ
    subset_rfl (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) hU_Ht hf_cd
    (K := closedBall x₀ (7 * r / 8) ×ˢ Icc 0 (7 * T_star / 8))
    (U_out := {z | 3 * r / 4 < ‖z.1 - x₀‖ ∨ 3 * T_star / 4 < z.2})
    ((isCompact_closedBall _ _).prod isCompact_Icc)
    ((isOpen_lt continuous_const (continuous_fst.sub continuous_const).norm).union
      (isOpen_lt continuous_const continuous_snd))
    (fun z _ hz0 hzK ↦ by
      by_contra hnot; simp only [mem_ofPred_eq, not_or, not_lt] at hnot
      exact hzK ⟨mem_closedBall_iff_norm.mpr (by linarith [hnot.1]), hz0, by linarith [hnot.2]⟩)
    hf_zero_out
  let v := seeleyInfExtend ℓ_t e_t (cutoffZeroExt x₀ r T_star S u_rev)
  refine ⟨ball x₀ (r / 2), T_star / 2, fun x t ↦ v (x, T_star - t),
    isOpen_ball, mem_ball_self (by linarith),
    (ball_subset_ball (by linarith)).trans (hballQ.trans (subset_closure.trans hcl_init)),
    by linarith, by linarith,
    (hext.2.2.1.comp hΨ_cd.contDiffOn fun _ _ ↦ trivial).mono (subset_univ _), ?_, ?_⟩
  · intro x ⟨hxW, _⟩ t ht
    have hmemS : (x, T_star - t) ∈ S :=
      ⟨ball_subset_ball (by linarith) hxW, by linarith [ht.2], by linarith [ht.1]⟩
    change v (x, T_star - t) = u x t
    dsimp only [v]
    rw [hext.1 (x, T_star - t) trivial (by simp [ℓ_t]; linarith [ht.2])]
    dsimp only [cutoffZeroExt]
    rw [ite_eq_left hmemS,
      radialCut_eq_one (by linarith) (by linarith) (ball_subset_closedBall hxW),
      upperTimeCut_eq_one (by linarith) (by linarith [ht.1]), mul_one, one_mul]
    dsimp only [u_rev]; rw [ite_eq_right (by linarith [ht.2]), sub_sub_cancel]
  · intro x ⟨hxW, hxfr⟩
    exact absurd (hballQ (ball_subset_ball (by linarith) hxW)) (hQ_open.interior_eq ▸ hxfr.2)

/-- Two-step Seeley extension of a `C^∞` function on `(ball 0 r ∩ {y i ≥ 0}) × [0, T_star]`
vanishing on `{y i = 0}` to a global `C^∞` function still vanishing on `{y i = 0}`. -/
private lemma corner_to_full_seeley (i_last : Fin n) {r T_star : ℝ} (hr : 0 < r) (hT : 0 < T_star)
    {u_ch : Euc n × ℝ → ℝ}
    (hu_ch_cd : ContDiffOn ℝ ∞ u_ch ((ball (0 : Euc n) r ∩ {y | 0 ≤ y i_last}) ×ˢ Icc 0 T_star))
    (hu_ch_zero_bdry : ∀ y ∈ ball (0 : Euc n) r, y i_last = 0 → ∀ s ∈ Icc 0 T_star,
      u_ch (y, s) = 0) :
    ∃ v : Euc n × ℝ → ℝ, ContDiffOn ℝ ∞ v univ ∧
      (∀ y ∈ ball (0 : Euc n) (r / 4), 0 ≤ y i_last → ∀ s ∈ Icc 0 (T_star / 4),
        v (y, s) = u_ch (y, s)) ∧
      (∀ y : Euc n, y i_last = 0 → ∀ s : ℝ, v (y, s) = 0) := by
  classical
  let ℓ_y : Euc n × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj i_last).comp (ContinuousLinearMap.fst ℝ (Euc n) ℝ)
  let e_y : Euc n × ℝ := (EuclideanSpace.single i_last 1, 0)
  have hℓ_y_e : ℓ_y e_y = 1 := by simp [ℓ_y, e_y]
  let ℓ_t : Euc n × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Euc n) ℝ
  let e_t : Euc n × ℝ := (0, 1)
  let S := (ball (0 : Euc n) r ∩ {y | 0 ≤ y i_last}) ×ˢ Icc 0 T_star
  let W_cl : Set (Euc n × ℝ) := {z | 0 ≤ ℓ_y z}
  let W_op : Set (Euc n × ℝ) := {z | 0 < ℓ_y z}
  let f₁ := cutoffZeroExt 0 r T_star S u_ch
  obtain ⟨hf₁_zero_out, hf₁_cd⟩ := contDiffOn_cutoffZeroExt (x₀ := (0 : Euc n)) hr hT W_cl S
    (fun z hzW hz0 hz1 hz2 ↦ ⟨⟨ball_subset_ball (by linarith) hz1, hzW⟩, hz0, by linarith⟩)
    hu_ch_cd
  have hf₁_zero_bdry : ∀ y : Euc n, y i_last = 0 → ∀ s : ℝ, 0 ≤ s → f₁ (y, s) = 0 := by
    intro y hy0 s _; dsimp only [f₁, cutoffZeroExt]; split_ifs with hmem
    · rw [hu_ch_zero_bdry y hmem.1.1 hy0 s hmem.2, mul_zero]
    · rfl
  have hU_corner : UniqueDiffOn ℝ (W_cl ∩ {z | 0 ≤ ℓ_t z}) :=
    uniqueDiffOn_convex
      (((convex_Ici (0 : ℝ)).linear_preimage ℓ_y.toLinearMap).inter
        ((convex_Ici (0 : ℝ)).linear_preimage ℓ_t.toLinearMap))
      ⟨(EuclideanSpace.single i_last 1, 1), mem_interior.mpr
        ⟨W_op ∩ {z | 0 < ℓ_t z},
          fun _ ⟨h1, h2⟩ ↦ ⟨Set.mem_ofPred.mpr (le_of_lt h1), Set.mem_ofPred.mpr (le_of_lt h2)⟩,
          (isOpen_Ioi.preimage ℓ_y.continuous).inter (isOpen_Ioi.preimage ℓ_t.continuous),
          ⟨by simp [W_op, ℓ_y], Set.mem_ofPred.mpr zero_lt_one⟩⟩⟩
  have hext₁ := seeleyInf_of_contDiffOn ℓ_t (e := e_t) rfl W_op W_cl
    (isOpen_Ioi.preimage ℓ_y.continuous) (isClosed_Ici.preimage ℓ_y.continuous)
    (fun _ h ↦ Set.mem_ofPred.mpr (le_of_lt h))
    (fun k ⟨y, s⟩ hy _ ↦ Set.mem_ofPred.mpr <| by
      simpa [W_cl, hyperplaneScale_apply, ℓ_y, ℓ_t, e_t] using hy)
    (fun k ⟨y, s⟩ hy _ ↦ Set.mem_ofPred.mpr <| by
      simpa [W_op, hyperplaneScale_apply, ℓ_y, ℓ_t, e_t] using hy)
    hU_corner hf₁_cd
    (K := closedBall (0 : Euc n) (7 * r / 8) ×ˢ Icc 0 (7 * T_star / 8))
    (U_out := {z | 3 * r / 4 < ‖z.1 - 0‖ ∨ 3 * T_star / 4 < z.2})
    ((isCompact_closedBall _ _).prod isCompact_Icc)
    ((isOpen_lt continuous_const (continuous_fst.sub continuous_const).norm).union
      (isOpen_lt continuous_const continuous_snd))
    (fun z _ hz0 hzK ↦ by
      by_contra hnot; simp only [mem_ofPred_eq, not_or, not_lt] at hnot
      exact hzK ⟨mem_closedBall_zero_iff.mpr (by rw [sub_zero] at hnot; linarith [hnot.1]),
        hz0, by linarith [hnot.2]⟩)
    hf₁_zero_out
  let v₁ := seeleyInfExtend ℓ_t e_t f₁
  have hv₁_zero_bdry : ∀ y : Euc n, y i_last = 0 → ∀ s : ℝ, v₁ (y, s) = 0 := by
    intro y hy0 s
    rcases le_or_gt 0 s with hs0 | hsneg
    · dsimp only [v₁]
      rw [hext₁.1 (y, s) (Set.mem_ofPred.mpr (by simp [ℓ_y, hy0])) hs0]
      exact hf₁_zero_bdry y hy0 s hs0
    · dsimp only [v₁, seeleyInfExtend]
      rw [ite_eq_right (show ¬(0 ≤ ℓ_t (y, s)) by simp [ℓ_t, hsneg])]
      have h0 : (fun k : ℕ ↦ seeleyInfWeight k * f₁ (hyperplaneScale ℓ_t e_t (-2 ^ k) (y, s))) =
          fun _ ↦ 0 := funext fun k ↦ by
        have hsc : hyperplaneScale ℓ_t e_t (-2 ^ k) (y, s) = (y, -2 ^ k * s) := by
          ext <;> simp [hyperplaneScale_apply, ℓ_t, e_t]; ring
        rw [hsc, hf₁_zero_bdry y hy0 _ (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]),
          mul_zero]
      rw [h0, tsum_zero]
  have hW_int : interior W_cl = W_op := interior_nonneg_clm ℓ_y hℓ_y_e
  have hW_conv : Convex ℝ W_cl := (convex_Ici (0 : ℝ)).linear_preimage ℓ_y.toLinearMap
  have hW_in : (EuclideanSpace.single i_last 1, (0 : ℝ)) ∈ interior W_cl := by
    rw [hW_int]; simp [W_op, ℓ_y]
  have hv₁_cd : ContDiffOn ℝ ∞ v₁ W_cl :=
    contDiffOn_of_continuousOn_iteratedFDeriv hW_conv hW_in hext₁.2.1
      (hW_int ▸ hext₁.2.2.1) (fun m z hz ↦ hext₁.2.2.2.1 m z (hW_int ▸ hz)) hext₁.2.2.2.2
  let χ₂ : Euc n × ℝ → ℝ := fun z ↦
    radialCut 0 (r / 4) (3 * r / 8) z.1 *
      (upperTimeCut (T_star / 4) (3 * T_star / 8) z.2 *
        upperTimeCut (T_star / 4) (3 * T_star / 8) (-z.2))
  have hχ₂_cd : ContDiff ℝ ∞ χ₂ :=
    ((contDiff_radialCut 0 _ _).comp contDiff_fst).mul
      (((contDiff_upperTimeCut _ _).comp contDiff_snd).mul
        ((contDiff_upperTimeCut _ _).comp contDiff_snd.neg))
  let f₂ : Euc n × ℝ → ℝ := fun z ↦ χ₂ z * v₁ z
  have hf₂_zero_out : ∀ z : Euc n × ℝ, 3 * r / 8 < ‖z.1‖ ∨ 3 * T_star / 8 < |z.2| →
      f₂ z = 0 := fun z hz ↦ by
    dsimp only [f₂, χ₂]
    rcases hz with h1 | h2
    · rw [radialCut_eq_zero (by linarith) (by linarith) (by simpa using h1.le), zero_mul, zero_mul]
    · rcases le_or_gt 0 z.2 with hs | hs
      · rw [abs_of_nonneg hs] at h2
        rw [upperTimeCut_eq_zero (by linarith) h2.le, zero_mul, mul_zero, zero_mul]
      · rw [abs_of_neg hs] at h2
        rw [upperTimeCut_eq_zero (by linarith) h2.le, mul_zero, mul_zero, zero_mul]
  have hU_Wcl : UniqueDiffOn ℝ (univ ∩ {z : Euc n × ℝ | 0 ≤ ℓ_y z}) := by
    rw [univ_inter]; exact uniqueDiffOn_convex hW_conv ⟨_, hW_in⟩
  have hext₂ := seeleyInf_of_contDiffOn ℓ_y hℓ_y_e univ univ isOpen_univ isClosed_univ subset_rfl
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) hU_Wcl
    (by rw [univ_inter]; exact hχ₂_cd.contDiffOn.mul hv₁_cd)
    (K := closedBall (0 : Euc n) (r / 2) ×ˢ Icc (-(T_star / 2)) (T_star / 2))
    (U_out := {z | 3 * r / 8 < ‖z.1‖ ∨ 3 * T_star / 8 < |z.2|})
    ((isCompact_closedBall _ _).prod isCompact_Icc)
    ((isOpen_lt continuous_const continuous_fst.norm).union
      (isOpen_lt continuous_const continuous_snd.abs))
    (fun z _ _ hzK ↦ by
      by_contra hnot; simp only [mem_ofPred_eq, not_or, not_lt] at hnot
      exact hzK ⟨mem_closedBall_zero_iff.mpr (by linarith [hnot.1]),
        (abs_le.mp (by linarith [hnot.2])).1, (abs_le.mp (by linarith [hnot.2])).2⟩)
    hf₂_zero_out
  refine ⟨seeleyInfExtend ℓ_y e_y f₂, hext₂.2.2.1, fun y hyb hnn s hs ↦ ?_, fun y hy0 s ↦ ?_⟩
  · have hmemS : (y, s) ∈ S :=
      ⟨⟨ball_subset_ball (by linarith) hyb, hnn⟩, hs.1, by linarith [hs.2]⟩
    rw [hext₂.1 (y, s) trivial (by simpa [ℓ_y] using hnn)]
    have hχ₂ : χ₂ (y, s) = 1 := by
      dsimp only [χ₂]
      rw [radialCut_eq_one (by linarith) (by linarith) (ball_subset_closedBall hyb),
        upperTimeCut_eq_one (by linarith) hs.2,
        upperTimeCut_eq_one (by linarith) (by linarith [hs.1]), mul_one, mul_one]
    change χ₂ (y, s) * seeleyInfExtend ℓ_t e_t f₁ (y, s) = u_ch (y, s)
    rw [hχ₂, one_mul, hext₁.1 (y, s) (Set.mem_ofPred.mpr (by simpa [ℓ_y] using hnn)) hs.1]
    dsimp only [cutoffZeroExt]
    rw [ite_eq_left hmemS,
      radialCut_eq_one (by linarith) (by linarith)
        (ball_subset_closedBall (ball_subset_ball (by linarith) hyb)),
      upperTimeCut_eq_one (by linarith) (by linarith [hs.2]), mul_one, one_mul]
  · rw [hext₂.1 (y, s) trivial (by simp [ℓ_y, hy0])]
    simp [f₂, hv₁_zero_bdry y hy0 s]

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
      (∀ x ∈ W ∩ frontier Q, ∀ t ∈ Ioo (T_star - δ) (T_star + δ), w x t = g x) := by
  classical
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let r := C.R
  have hr : 0 < r := C.hR
  let u_rev : Euc n → ℝ → ℝ := fun x s ↦ if s = 0 then D 0 (x, T_star) ![] else u x (T_star - s)
  let Ψ_ch : Euc n × ℝ → Euc n × ℝ := fun z ↦ (chartPsi C z.1, T_star - z.2)
  have hΨ_ch_cd : ContDiff ℝ ∞ Ψ_ch :=
    ((contDiff_chartPsi C).comp contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
  have hg_ch_cd : ContDiff ℝ ∞ (chartG C g) := contDiff_chartG C hg_sm
  let u_ch : Euc n × ℝ → ℝ := fun z ↦ u_rev (chartPsi C z.1) z.2 - chartG C g z.1
  let D_ch : ∀ m : ℕ, Euc n × ℝ → CMM n m := fun m z ↦
    compDeriv D Ψ_ch m z - iteratedFDeriv ℝ m (fun p : Euc n × ℝ ↦ chartG C g p.1) z
  let S := (ball (0 : Euc n) r ∩ {y | 0 ≤ y i_last}) ×ˢ Icc 0 T_star
  have hS_conv : Convex ℝ S :=
    ((convex_ball (0 : Euc n) r).inter
      ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj i_last).toLinearMap)).prod
      (convex_Icc 0 T_star)
  have hS_int : interior S = (ball (0 : Euc n) r ∩ {y | 0 < y i_last}) ×ˢ Ioo 0 T_star := by
    have h1 : interior {y : Euc n | 0 ≤ y i_last} = {y : Euc n | 0 < y i_last} :=
      interior_nonneg_clm (EuclideanSpace.proj i_last) (e := EuclideanSpace.single i_last 1)
        (by simp)
    rw [interior_prod_eq, interior_inter, isOpen_ball.interior_eq, interior_Icc, h1]
  have h_inS : ((r / 2) • EuclideanSpace.single i_last (1 : ℝ), T_star / 2) ∈ interior S := by
    rw [hS_int]; refine ⟨⟨?_, by simp [hr]⟩, by linarith, by linarith⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; simp [hr]
  have hΨ_maps : MapsTo Ψ_ch S (closure Q ×ˢ Icc 0 T_star) := fun ⟨y, s⟩ ⟨⟨hyb, hynn⟩, hs⟩ ↦ by
    rw [show Ψ_ch (y, s) = (C.e.symm y, T_star - s) by
      dsimp only [Ψ_ch]; rw [chartPsi_eq_of_mem_closedBall C (ball_subset_closedBall hyb)]]
    exact ⟨(C.symm_mem_closure_iff y (ball_subset_ball (by linarith) hyb)).mpr hynn,
      by linarith [hs.2], by linarith [hs.1]⟩
  have hD_ch_cont : ∀ m, ContinuousOn (D_ch m) S := fun m ↦
    (continuousOn_compDeriv hD_cont hΨ_maps (fun _ _ ↦ hΨ_ch_cd.contDiffAt) m).sub
      ((hg_ch_cd.comp contDiff_fst).continuous_iteratedFDeriv (by simp)).continuousOn
  have hu_ch_cd : ContDiffOn ℝ ∞ u_ch S := by
    refine contDiffOn_of_continuousOn_iteratedFDeriv hS_conv h_inS hD_ch_cont
      (fun ⟨y, s⟩ hz ↦ ?_) (fun m ⟨y, s⟩ hz ↦ ?_) (fun ⟨y, s⟩ ⟨⟨hyb, hynn⟩, hs⟩ ↦ ?_)
    · rw [hS_int] at hz
      have hmem : Ψ_ch (y, s) ∈ closure Q ×ˢ Ico 0 T_star :=
        ⟨(hΨ_maps ⟨⟨hz.1.1, Set.mem_ofPred.mpr (le_of_lt hz.1.2)⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩).1,
          by linarith [hz.2.2], by linarith [hz.2.1]⟩
      have hev : u_ch =ᶠ[𝓝 (y, s)] (fun p : Euc n × ℝ ↦ uncurry u (Ψ_ch p) - chartG C g p.1) :=
        Filter.eventually_of_mem ((isOpen_Ioi.preimage continuous_snd).mem_nhds hz.2.1)
          fun p hp ↦ by simp [u_ch, u_rev, uncurry, Ψ_ch, ne_of_gt hp]
      exact ((((hu_sm _ hmem).comp (y, s) hΨ_ch_cd.contDiffAt).sub
        (hg_ch_cd.comp contDiff_fst).contDiffAt).congr_of_eventuallyEq hev).contDiffWithinAt
    · rw [hS_int] at hz
      have hmem : Ψ_ch (y, s) ∈ closure Q ×ˢ Ico 0 T_star :=
        ⟨(hΨ_maps ⟨⟨hz.1.1, Set.mem_ofPred.mpr (le_of_lt hz.1.2)⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩).1,
          by linarith [hz.2.2], by linarith [hz.2.1]⟩
      have hev : u_ch =ᶠ[𝓝 (y, s)] ((uncurry u ∘ Ψ_ch) - (chartG C g ∘ Prod.fst)) :=
        Filter.eventually_of_mem ((isOpen_Ioi.preimage continuous_snd).mem_nhds hz.2.1)
          fun p hp ↦ by simp [u_ch, u_rev, uncurry, Ψ_ch, ne_of_gt hp]
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds,
        iteratedFDeriv_sub_apply (((hu_sm _ hmem).comp (y, s) hΨ_ch_cd.contDiffAt).of_le (by simp))
          ((hg_ch_cd.comp contDiff_fst).contDiffAt.of_le (by simp))]
      dsimp only [D_ch]
      rw [compDeriv_eq_iteratedFDeriv (hu_sm _ hmem) hΨ_ch_cd.contDiffAt fun k _ ↦ hD_eq k _ hmem]
      rfl
    · dsimp only [D_ch]
      rw [sub_apply, compDeriv_zero_eval, iteratedFDeriv_zero_apply]
      dsimp only [u_ch, u_rev, Ψ_ch]; congr 1; split_ifs with hs0
      · rw [hs0, sub_zero]
      · exact hD0 _ ⟨(hΨ_maps ⟨⟨hyb, hynn⟩, hs⟩).1, by linarith [hs.2],
          sub_lt_self T_star (lt_of_le_of_ne hs.1 (Ne.symm hs0))⟩
  have hu_ch_zero_bdry : ∀ y ∈ ball (0 : Euc n) r, y i_last = 0 → ∀ s ∈ Icc 0 T_star,
      u_ch (y, s) = 0 := by
    intro y hyb hy0 s hs
    have hfr : C.e.symm y ∈ frontier Q :=
      (C.symm_mem_frontier_iff y (ball_subset_ball (by linarith) hyb)).mpr hy0
    have hval : ∀ s' ∈ Ioc 0 T_star, u_ch (y, s') = 0 := fun s' hs' ↦ by
      dsimp only [u_ch, u_rev]
      rw [chartPsi_eq_of_mem_closedBall C (ball_subset_closedBall hyb),
        chartG_eq_of_mem_closedBall C g (ball_subset_closedBall hyb),
        ite_eq_right (ne_of_gt hs'.1),
        hu_bc _ hfr _ ⟨by linarith [hs'.2], by linarith [hs'.1]⟩, sub_self]
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have htend : Tendsto (fun s' : ℝ ↦ u_ch (y, s')) (𝓝[>] 0) (𝓝 (u_ch (y, 0))) := by
        refine (hu_ch_cd.continuousOn (y, 0)
          ⟨⟨hyb, hy0.ge⟩, left_mem_Icc.mpr hT_pos.le⟩).tendsto.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT hT_pos)
            fun s' hs' ↦ ⟨⟨hyb, hy0.ge⟩, hs'.1.le, hs'.2.le⟩)
        rw [nhds_prod_eq]
        exact tendsto_const_nhds.prodMk (tendsto_id.mono_left nhdsWithin_le_nhds)
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hT_pos)
          fun s' hs' ↦ (hval s' ⟨hs'.1, hs'.2.le⟩).symm))
    · exact hval s ⟨hs_pos, hs.2⟩
  obtain ⟨v, hv_cd, hv_eq, hv_zero⟩ :=
    corner_to_full_seeley i_last hr hT_pos hu_ch_cd hu_ch_zero_bdry
  let W : Set (Euc n) := C.e.source ∩ C.e ⁻¹' ball 0 (r / 4)
  have hW_sub_U : W ⊆ U_init := fun x hx ↦ by
    rw [← C.e.left_inv hx.1]; exact C.symm_maps_U (ball_subset_ball (by linarith) hx.2)
  refine ⟨W, T_star / 4, fun x t ↦ v (C.e x, T_star - t) + g x,
    C.e.continuousOn.isOpen_inter_preimage C.e.open_source isOpen_ball,
    ⟨C.x₀_mem, by simp [C.toFun_x₀]; linarith⟩, hW_sub_U, by linarith, by linarith, ?_, ?_, ?_⟩
  · intro ⟨x, t⟩ ⟨hxW, _⟩
    exact (((hv_cd.contDiffAt Filter.univ_mem).comp (x, t)
      ((C.toFun_cd.contDiffAt.comp (x, t) contDiffAt_fst).prodMk
        (contDiffAt_const.sub contDiffAt_snd))).add
      ((hg_sm x (hW_sub_U hxW)).comp (x, t) contDiffAt_fst)).contDiffWithinAt
  · intro x ⟨hxW, hxcl⟩ t ht
    have he_symm : C.e.symm (C.e x) = x := C.e.left_inv hxW.1
    have hnn : 0 ≤ C.e x i_last :=
      (C.symm_mem_closure_iff (C.e x) (ball_subset_ball (by linarith) hxW.2)).mp (by rwa [he_symm])
    have hy_cl : C.e x ∈ closedBall (0 : Euc n) C.R :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hxW.2)
    dsimp only
    rw [hv_eq (C.e x) hxW.2 hnn (T_star - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    dsimp only [u_ch, u_rev]
    rw [chartPsi_eq_of_mem_closedBall C hy_cl, chartG_eq_of_mem_closedBall C g hy_cl, he_symm,
      ite_eq_right (by linarith [ht.2]), sub_sub_cancel]; ring
  · intro x ⟨hxW, hxfr⟩ t _
    have he_symm : C.e.symm (C.e x) = x := C.e.left_inv hxW.1
    have hy0 : C.e x i_last = 0 :=
      (C.symm_mem_frontier_iff (C.e x) (ball_subset_ball (by linarith) hxW.2)).mp (by rwa [he_symm])
    dsimp only; rw [hv_zero (C.e x) hy0 (T_star - t), zero_add]

private lemma exists_backward_boundary_extension {Q U_init : Set (Euc n)}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q)
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    {g : Euc n → ℝ} (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x)
    {T_star : ℝ} (hT_pos : 0 < T_star) {u : Euc n → ℝ → ℝ}
    {D : ∀ m : ℕ, Euc n × ℝ → CMM n m}
    (hD_cont : ∀ m, ContinuousOn (D m) (closure Q ×ˢ Icc 0 T_star))
    (hu_sm : ∀ z ∈ closure Q ×ˢ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) z)
    (hD_eq : ∀ m, ∀ z ∈ closure Q ×ˢ Ico 0 T_star, D m z = iteratedFDeriv ℝ m (uncurry u) z)
    (hD0 : ∀ z ∈ closure Q ×ˢ Ico 0 T_star, D 0 z ![] = u z.1 z.2)
    (hu_bc : ∀ x ∈ frontier Q, ∀ t ∈ Ico 0 T_star, u x t = g x) :
    ∃ (U_star : Set (Euc n)) (δ : ℝ) (u_bar : Euc n → ℝ → ℝ),
      IsOpen U_star ∧ closure Q ⊆ U_star ∧ U_star ⊆ U_init ∧ 0 < δ ∧ δ < T_star ∧
      ContDiffOn ℝ ∞ (uncurry u_bar) (U_star ×ˢ Ioo (T_star - δ) (T_star + δ)) ∧
      (∀ x ∈ closure Q, ∀ t ∈ Ico (T_star - δ) T_star, u_bar x t = u x t) ∧
      (∀ x ∈ frontier Q, ∀ t ∈ Ioo (T_star - δ) (T_star + δ), u_bar x t = g x) := by
  classical
  by_cases hQ_ne : (closure Q).Nonempty
  swap
  · refine ⟨U_init, T_star / 2, fun _ _ ↦ 0, hU_init, hcl_init, subset_rfl,
      half_pos hT_pos, by linarith, contDiffOn_const, fun x hx ↦ (hQ_ne ⟨x, hx⟩).elim,
      fun x hx ↦ (hQ_ne ⟨x, frontier_subset_closure hx⟩).elim⟩
  have hQ_open : IsOpen Q := hQ.isOpen
  have hloc : ∀ x₀ : closure Q, ∃ (W : Set (Euc n)) (δ : ℝ) (w : Euc n → ℝ → ℝ),
      IsOpen W ∧ x₀.val ∈ W ∧ W ⊆ U_init ∧ 0 < δ ∧ δ < T_star ∧
      ContDiffOn ℝ ∞ (uncurry w) (W ×ˢ Ioo (T_star - δ) (T_star + δ)) ∧
      (∀ x ∈ W ∩ closure Q, ∀ t ∈ Ico (T_star - δ) T_star, w x t = u x t) ∧
      (∀ x ∈ W ∩ frontier Q, ∀ t ∈ Ioo (T_star - δ) (T_star + δ), w x t = g x) := fun ⟨x₀, hx₀⟩ ↦ by
    by_cases hx₀Q : x₀ ∈ Q
    · exact backward_interior_local hQ_open hcl_init hT_pos hD_cont hu_sm hD_eq hD0 hx₀Q
    · obtain ⟨C⟩ := exists_boundaryChart hn hQ hU_init
        ⟨hcl_init hx₀, ⟨hx₀, by rwa [hQ_open.interior_eq]⟩⟩
      exact backward_boundary_local hn hg_sm hT_pos hD_cont hu_sm hD_eq hD0 hu_bc C
  choose W_pt δ_pt w_pt hW_open hx_mem hW_sub hδ_pos hδ_lt hw_cd hw_eq hw_bc using hloc
  obtain ⟨s, hs⟩ := hQ.isCompact_closure.elim_finite_subcover W_pt hW_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hx_mem ⟨x, hx⟩⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hQ_ne; obtain ⟨p, hps, _⟩ := mem_iUnion₂.mp (hs hx₀); exact ⟨p, hps⟩
  let δ : ℝ := s.inf' hs_ne δ_pt
  have hδ_pos' : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ hδ_pos p
  have hδ_lt' : δ < T_star := by
    obtain ⟨p, hp⟩ := hs_ne; exact (Finset.inf'_le _ hp).trans_lt (hδ_lt p)
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Euc n)
    isClosed_closure (fun p : s ↦ W_pt p.val) (fun p ↦ hW_open p.val)
    (fun x hx ↦ by
      obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.mp (hs hx); exact mem_iUnion.mpr ⟨⟨p, hps⟩, hxp⟩)
  let u_bar : Euc n → ℝ → ℝ := fun x t ↦ ∑ p : s, ρ p x * w_pt p.val x t
  have hsum_eq : ∀ {x t c}, x ∈ closure Q → (∀ p : s, x ∈ W_pt p.val → w_pt p.val x t = c) →
      u_bar x t = c := fun {x t c} hx hval ↦ by
    have hterm : ∀ p : s, ρ p x * w_pt p.val x t = ρ p x * c := fun p ↦ by
      by_cases hxW : x ∈ W_pt p.val
      · rw [hval p hxW]
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxW (hρ_sub p h), zero_mul, zero_mul]
    dsimp only [u_bar]
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
      ρ.sum_eq_one hx, one_mul]
  refine ⟨U_init, δ, u_bar, hU_init, hcl_init, subset_rfl, hδ_pos', hδ_lt', ?_,
    fun x hx t ht ↦ hsum_eq hx fun p hxW ↦
      hw_eq p.val x ⟨hxW, hx⟩ t ⟨by linarith [ht.1, Finset.inf'_le δ_pt p.property], ht.2⟩,
    fun x hx t ht ↦ hsum_eq (frontier_subset_closure hx) fun p hxW ↦
      hw_bc p.val x ⟨hxW, hx⟩ t
        ⟨by linarith [ht.1, Finset.inf'_le δ_pt p.property],
         by linarith [ht.2, Finset.inf'_le δ_pt p.property]⟩⟩
  refine ContDiffOn.sum fun p _ ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_
  have hδp : δ ≤ δ_pt p.val := Finset.inf'_le _ p.property
  have hρ_cd : ContDiff ℝ ∞ (ρ p) := contMDiff_iff_contDiff.mp (ρ p).contMDiff
  by_cases hxW : x ∈ W_pt p.val
  · exact ((hρ_cd.contDiffAt.comp (x, t) contDiffAt_fst).mul
      ((hw_cd p.val).contDiffAt (((hW_open p.val).prod isOpen_Ioo).mem_nhds
        ⟨hxW, by linarith [ht.1], by linarith [ht.2]⟩))).contDiffWithinAt
  · have hnot : x ∉ tsupport (ρ p) := fun h ↦ hxW (hρ_sub p h)
    exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <|
      Filter.eventually_of_mem
        (((isClosed_tsupport _).isOpen_compl.preimage continuous_fst).mem_nhds hnot)
        fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]).contDiffWithinAt

end BackwardSeeleyExtension

/-! ### Section 2: Maximal continuation from short-time existence and positive witness -/

section MaximalContinuationTheorem

private def IsAdmissibleOn
    (Q : Set (Euc n)) (Ω_jet : Set (Euc n × ℝ × Euc n × Mat n))
    (F : Euc n → ℝ → Euc n → Mat n → ℝ) (g u₀ : Euc n → ℝ)
    (T : ℝ) (u : Euc n → ℝ → ℝ) : Prop :=
  0 < T ∧
  (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) ∧
  (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
    (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet) ∧
  (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t =
    F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
  (∀ x ∈ closure Q, u x 0 = u₀ x) ∧
  (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) ∧
  (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ∃ lam₁ Lam₁, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
        (hessianMatrix (fun y ↦ u y t) x)))

private lemma extend_beyond_horizon
    {Q U_init : Set (Euc n)} (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q)
    {Ω_jet : Set (Euc n × ℝ × Euc n × Mat n)} (hΩ : IsOpen Ω_jet)
    {F : Euc n → ℝ → Euc n → Mat n → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    {g u₀ : Euc n → ℝ} (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x)
    (hshort : ∀ (U_cur : Set (Euc n)) (u_cur : Euc n → ℝ) (lam_cur Lam_cur : ℝ),
      IsOpen U_cur → closure Q ⊆ U_cur → U_cur ⊆ U_init →
      (∀ x ∈ U_cur, ContDiffAt ℝ ∞ u_cur x) →
      SatisfiesNonlinearParabolicCompatibility Q U_cur F g u_cur →
      (∀ x ∈ closure Q, (x, u_cur x, gradient u_cur x, hessianMatrix u_cur x) ∈ Ω_jet) →
      0 < lam_cur → lam_cur ≤ Lam_cur →
      (∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam_cur Lam_cur
        (matrixPartialDeriv (F x (u_cur x) (gradient u_cur x)) (hessianMatrix u_cur x))) →
      ∃ (T : ℝ) (v : Euc n → ℝ → ℝ), 0 < T ∧
        (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry v) z) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, v x t, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ Ω_jet) ∧
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (v x) t =
          F x (v x t) (gradient (fun y ↦ v y t) x) (hessianMatrix (fun y ↦ v y t) x)) ∧
        (∀ x ∈ closure Q, v x 0 = u_cur x) ∧
        (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, v x t = g x) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ∃ lam' Lam', IsUniformlyParabolicMatrix lam' Lam'
            (matrixPartialDeriv (F x (v x t) (gradient (fun y ↦ v y t) x))
              (hessianMatrix (fun y ↦ v y t) x))))
    {T_star : ℝ} (hT_pos : 0 < T_star) {u : Euc n → ℝ → ℝ}
    (hu_sm : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) (x, t))
    (hu_jet : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star,
      (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet)
    (hu_pde : ∀ x ∈ Q, ∀ t ∈ Ioo 0 T_star, deriv (u x) t =
      F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x))
    (hu_init : ∀ x ∈ closure Q, u x 0 = u₀ x)
    (hu_bc : ∀ x ∈ frontier Q, ∀ t ∈ Ico 0 T_star, u x t = g x)
    {K_jet : Set (Euc n × ℝ × Euc n × Mat n)} (hK_comp : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    {lam₁ Lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁)
    (hK_mem : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star,
      (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet)
    (hpar_mem : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star, IsUniformlyParabolicMatrix lam₁ Lam₁
        (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x)))
    (hCm : ∀ m : ℕ, ∃ C_m ≥ 0, ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star,
      ‖iteratedFDeriv ℝ m (uncurry u) (x, t)‖ ≤ C_m) :
    ∃ (τ : ℝ) (u_ext : Euc n → ℝ → ℝ),
      0 < τ ∧ IsAdmissibleOn Q Ω_jet F g u₀ (T_star + τ) u_ext := by
  have hu_sm' : ∀ z ∈ closure Q ×ˢ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) z :=
    fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ hu_sm x hx t ht
  let D := endpointDerivExtend T_star u
  have hD_cont : ∀ m, ContinuousOn (D m) (closure Q ×ˢ Icc 0 T_star) := fun m ↦
    continuousOn_endpointDerivExtend hT_pos hu_sm' hCm m
  have hD_eq : ∀ m, ∀ z ∈ closure Q ×ˢ Ico 0 T_star, D m z = iteratedFDeriv ℝ m (uncurry u) z :=
    fun m _ hz ↦ endpointDerivExtend_eq_iteratedFDeriv m hz
  have hD0 : ∀ z ∈ closure Q ×ˢ Ico 0 T_star, D 0 z ![] = u z.1 z.2 := fun z hz ↦ by
    rw [hD_eq 0 z hz, iteratedFDeriv_zero_apply]; rfl
  obtain ⟨U_star, δ, u_bar, hU_star, hcl_star, hU_sub, hδ_pos, hδT,
      hu_bar_cd, hu_bar_eq, hu_bar_bc⟩ :=
    exists_backward_boundary_extension hn hQ hU_init hcl_init hg_sm hT_pos
      hD_cont hu_sm' hD_eq hD0 hu_bc
  let u_T : Euc n → ℝ := fun x ↦ u_bar x T_star
  obtain ⟨hu_T_cd, hu_T_jet, hu_T_par, hu_T_compat⟩ :=
    compat_and_bounds_at_terminal hQ hU_star hcl_star hΩ hK_comp hK_sub hF_sm hδ_pos hδT
      hu_bar_cd hu_bar_eq hu_bar_bc hK_mem (fun x hxQ t ht hlt ↦ hu_pde x hxQ t ⟨ht.1, hlt⟩)
      hpar_mem
  obtain ⟨τ, v, hτ_pos, hv_sm, hv_jet, hv_pde, hv_init, hv_bc, hv_par⟩ :=
    hshort U_star u_T lam₁ Lam₁ hU_star hcl_star hU_sub hu_T_cd hu_T_compat hu_T_jet
      hlam₁ hLam₁ hu_T_par
  obtain ⟨u_ext, hu_ext_sm, hu_ext_jet, hu_ext_pde, hu_ext_init, hu_ext_bc, hjet_lt, hjet_ge⟩ :=
    paste_continuation_solution hn hQ hU_star hcl_star hΩ hF_sm hδ_pos hδT hτ_pos
      hu_sm hu_jet hu_pde hu_init hu_bc hu_bar_cd hu_bar_eq hu_T_jet
      hv_sm hv_jet hv_pde hv_init hv_bc
  have hu_ext_par : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 (T_star + τ), ∃ lam' Lam',
      IsUniformlyParabolicMatrix lam' Lam'
        (matrixPartialDeriv (F x (u_ext x t) (gradient (fun y ↦ u_ext y t) x))
          (hessianMatrix (fun y ↦ u_ext y t) x)) := fun x hx t ht ↦ by
    rcases lt_or_ge t T_star with hlt | hge
    · have hj := hjet_lt x hx t ⟨ht.1, hlt⟩
      simp only [Prod.mk.injEq] at hj
      rw [hj.2.1, hj.2.2.1, hj.2.2.2]; exact ⟨lam₁, Lam₁, hpar_mem x hx t ⟨ht.1, hlt⟩⟩
    · have hj := hjet_ge x hx t ⟨hge, ht.2⟩
      simp only [Prod.mk.injEq] at hj
      rw [hj.2.1, hj.2.2.1, hj.2.2.2]
      exact hv_par x hx (t - T_star) ⟨by linarith, by linarith [ht.2]⟩
  exact ⟨τ, u_ext, hτ_pos, by linarith, hu_ext_sm, hu_ext_jet, hu_ext_pde, hu_ext_init,
    hu_ext_bc, hu_ext_par⟩

/-- **Maximal parabolic continuation from short-time existence and uniqueness**: given a short-time
smooth IBVP existence theorem `hshort` for compatible smooth initial data on open neighborhoods of
`closure Q`, there exists a maximal horizon `0 < T_max ≤ ⊤` and a smooth solution
`u ∈ C^∞(closure Q × [0, T_max))` witnessing `HasMaximalParabolicContinuation`.
-/
theorem hasMaximalParabolicContinuationFrom_of_shortTime
    {Q U_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ : ℝ}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x) (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀)
    (hpar_init : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x)))
    (hshort : ∀ (U_cur : Set (EuclideanSpace ℝ (Fin n))) (u_cur : EuclideanSpace ℝ (Fin n) → ℝ)
      (lam_cur Lam_cur : ℝ), IsOpen U_cur → closure Q ⊆ U_cur → U_cur ⊆ U_init →
      (∀ x ∈ U_cur, ContDiffAt ℝ ∞ u_cur x) →
      SatisfiesNonlinearParabolicCompatibility Q U_cur F g u_cur →
      (∀ x ∈ closure Q, (x, u_cur x, gradient u_cur x, hessianMatrix u_cur x) ∈ Ω_jet) →
      0 < lam_cur → lam_cur ≤ Lam_cur →
      (∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam_cur Lam_cur
        (matrixPartialDeriv (F x (u_cur x) (gradient u_cur x)) (hessianMatrix u_cur x))) →
      ∃ (T : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ), 0 < T ∧
        (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry v) z) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, v x t, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ Ω_jet) ∧
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (v x) t =
          F x (v x t) (gradient (fun y ↦ v y t) x) (hessianMatrix (fun y ↦ v y t) x)) ∧
        (∀ x ∈ closure Q, v x 0 = u_cur x) ∧
        (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, v x t = g x) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ∃ lam' Lam', IsUniformlyParabolicMatrix lam' Lam'
            (matrixPartialDeriv (F x (v x t) (gradient (fun y ↦ v y t) x))
              (hessianMatrix (fun y ↦ v y t) x)))) :
    HasMaximalParabolicContinuation ∞ Q
      {q | (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω_jet}
      (fun x _t z p r ↦ F x z p r) (fun x _t ↦ g x) u₀ := by
  classical
  let S : Set ENNReal :=
    {t | ∃ (T : ℝ) (u : Euc n → ℝ → ℝ), ENNReal.ofReal T = t ∧ IsAdmissibleOn Q Ω_jet F g u₀ T u}
  let T_max : ENNReal := sSup S
  obtain ⟨T₀, u_init_sol, hT₀_pos, hsm₀, hjet₀, hpde₀, hinit₀, hbc₀, hpar₀⟩ :=
    hshort U_init u₀ lam₀ Lam₀ hU_init hcl_init subset_rfl hu₀_sm hcompat hjet_init hlam hLam
      hpar_init
  have hadm₀ : IsAdmissibleOn Q Ω_jet F g u₀ T₀ u_init_sol :=
    ⟨hT₀_pos, hsm₀, hjet₀, hpde₀, hinit₀, hbc₀, hpar₀⟩
  have hS_ne : S.Nonempty := ⟨ENNReal.ofReal T₀, T₀, u_init_sol, rfl, hadm₀⟩
  have hTmax_pos : 0 < T_max :=
    (ENNReal.ofReal_pos.mpr hT₀_pos).trans_le
      (le_sSup (⟨T₀, u_init_sol, rfl, hadm₀⟩ : ENNReal.ofReal T₀ ∈ S))
  have huniq : ∀ {T₁ T₂ : ℝ} {u₁ u₂ : Euc n → ℝ → ℝ},
      IsAdmissibleOn Q Ω_jet F g u₀ T₁ u₁ → IsAdmissibleOn Q Ω_jet F g u₀ T₂ u₂ →
      T₁ ≤ T₂ → ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T₁, u₁ x t = u₂ x t := by
    intro T₁ T₂ u₁ u₂ ha₁ ha₂ hle
    exact smooth_nonlinear_parabolic_unique hQ.isOpen hQ.isBounded ha₁.1 hΩ hF_sm
      ha₁.2.1 (fun z hz ↦ ha₂.2.1 z ⟨hz.1, hz.2.1, hz.2.2.trans hle⟩)
      ha₁.2.2.1 ha₁.2.2.2.1 (fun x hx t ht ↦ ha₂.2.2.2.1 x hx t ⟨ht.1, ht.2.trans hle⟩)
      (fun x hx ↦ (ha₁.2.2.2.2.1 x hx).trans (ha₂.2.2.2.2.1 x hx).symm)
      (fun x hx t ht ↦ (ha₁.2.2.2.2.2.1 x hx t ht).trans
        (ha₂.2.2.2.2.2.1 x hx t ⟨ht.1, ht.2.trans hle⟩).symm)
      ha₁.2.2.2.2.2.2
  have hex_max : ∃ u_max : Euc n → ℝ → ℝ,
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ENNReal.ofReal t < T_max →
        ContDiffAt ℝ ∞ (uncurry u_max) (x, t)) ∧
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ENNReal.ofReal t < T_max →
        (x, u_max x t, gradient (fun y ↦ u_max y t) x,
          hessianMatrix (fun y ↦ u_max y t) x) ∈ Ω_jet) ∧
      (∀ x ∈ Q, ∀ t, 0 < t → ENNReal.ofReal t < T_max →
        deriv (u_max x) t = F x (u_max x t) (gradient (fun y ↦ u_max y t) x)
          (hessianMatrix (fun y ↦ u_max y t) x)) ∧
      (∀ x ∈ closure Q, u_max x 0 = u₀ x) ∧
      (∀ x ∈ frontier Q, ∀ t, 0 ≤ t → ENNReal.ofReal t < T_max → u_max x t = g x) := by
    by_cases hmem : T_max ∈ S
    · obtain ⟨T_s, u_s, hTs_eq, hadm_s⟩ := hmem
      have hle : ∀ {t}, ENNReal.ofReal t < T_max → t ≤ T_s := fun h ↦
        ((ENNReal.ofReal_lt_ofReal_iff hadm_s.1).mp (hTs_eq ▸ h)).le
      exact ⟨u_s, fun x hx t h0 hlt ↦ hadm_s.2.1 (x, t) ⟨hx, h0, hle hlt⟩,
        fun x hx t h0 hlt ↦ hadm_s.2.2.1 x hx t ⟨h0, hle hlt⟩,
        fun x hx t h0 hlt ↦ hadm_s.2.2.2.1 x hx t ⟨h0, hle hlt⟩, hadm_s.2.2.2.2.1,
        fun x hx t h0 hlt ↦ hadm_s.2.2.2.2.2.1 x hx t ⟨h0, hle hlt⟩⟩
    · have hlt_Tmax : ∀ {t : ENNReal}, t ∈ S → t < T_max := fun ht ↦
        lt_of_le_of_ne (le_sSup ht) fun heq ↦ hmem (heq ▸ ht)
      let StepState := Σ' (T : ℝ) (u : Euc n → ℝ → ℝ), ENNReal.ofReal T < T_max ∧
        IsAdmissibleOn Q Ω_jet F g u₀ T u
      let nextStep : (s : StepState) → Σ' (s' : StepState),
          (if T_max = ⊤ then max (s.1 + 1) (T₀ + 1) < s'.1
           else (s.1 + T_max.toReal) / 2 < s'.1) := fun ⟨T, _, hT_lt, _⟩ ↦ by
        let target : ℝ := if T_max = ⊤ then max (T + 1) (T₀ + 1) else (T + T_max.toReal) / 2
        have htarget_lt : ENNReal.ofReal target < T_max := by
          by_cases htop : T_max = ⊤
          · simp [htop]
          · have hpos := ENNReal.toReal_pos hTmax_pos.ne' htop
            have hT_lt_real : T < T_max.toReal :=
              (ENNReal.ofReal_lt_ofReal_iff hpos).mp ((ENNReal.ofReal_toReal htop).symm ▸ hT_lt)
            have hmid_lt : target < T_max.toReal := by
              simp only [target, htop, ↓reduceIte]; linarith
            simpa [ENNReal.ofReal_toReal htop] using (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hmid_lt
        have hex : ∃ T' u', ENNReal.ofReal target < ENNReal.ofReal T' ∧
            ENNReal.ofReal T' < T_max ∧ IsAdmissibleOn Q Ω_jet F g u₀ T' u' := by
          obtain ⟨_, ⟨T', u', rfl, hadm'⟩, hs_gt⟩ := lt_sSup_iff.mp htarget_lt
          exact ⟨T', u', hs_gt, hlt_Tmax ⟨T', u', rfl, hadm'⟩, hadm'⟩
        let T' := Classical.choose hex
        let u' := Classical.choose (Classical.choose_spec hex)
        have hspec' := Classical.choose_spec (Classical.choose_spec hex)
        refine ⟨⟨T', u', hspec'.2.1, hspec'.2.2⟩, ?_⟩
        have hlt' : target < T' := (ENNReal.ofReal_lt_ofReal_iff hspec'.2.2.1).mp hspec'.1
        dsimp [target] at hlt'
        split_ifs at hlt' ⊢ <;> exact hlt'
      let seq : ℕ → StepState := Nat.rec
        ⟨T₀, u_init_sol, hlt_Tmax ⟨T₀, u_init_sol, rfl, hadm₀⟩, hadm₀⟩ fun _ cur ↦ (nextStep cur).1
      let T_seq : ℕ → ℝ := fun k ↦ (seq k).1
      let u_seq : ℕ → Euc n → ℝ → ℝ := fun k ↦ (seq k).2.1
      have hadm_seq : ∀ k, IsAdmissibleOn Q Ω_jet F g u₀ (T_seq k) (u_seq k) := fun k ↦
        (seq k).2.2.2
      have hT0_seq : 0 < T_seq 0 := (hadm_seq 0).1
      have hT_succ : ∀ k, T_seq k < T_seq (k + 1) ∧
          (if T_max = ⊤ then max (T_seq k + 1) (T₀ + 1) < T_seq (k + 1)
           else (T_seq k + T_max.toReal) / 2 < T_seq (k + 1)) := fun k ↦ by
        have hspec := (nextStep (seq k)).2
        refine ⟨?_, hspec⟩
        by_cases htop : T_max = ⊤
        · simp only [htop, ↓reduceIte] at hspec
          linarith [lt_of_le_of_lt (le_max_left _ _) hspec]
        · simp only [htop, ↓reduceIte] at hspec
          have h1 : ENNReal.ofReal (seq k).1 < ENNReal.ofReal T_max.toReal := by
            rw [ENNReal.ofReal_toReal htop]; exact (seq k).2.2.1
          have hT_lt_real :=
            (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hTmax_pos.ne' htop)).mp h1
          linarith
      have hT_mono : StrictMono T_seq := strictMono_nat_of_lt_succ fun k ↦ (hT_succ k).1
      have hcofinal : ∀ t, ENNReal.ofReal t < T_max → ∃ k : ℕ, t < T_seq k := fun t ht ↦ by
        by_cases htop : T_max = ⊤
        · have hlb : ∀ k : ℕ, T₀ + k ≤ T_seq k := fun k ↦ by
            induction k with
            | zero => change T₀ + (0 : ℕ) ≤ T₀; norm_num
            | succ k ih =>
              have hs := (hT_succ k).2; simp only [htop, ↓reduceIte] at hs
              have := lt_of_le_of_lt (le_max_left _ _) hs; push_cast; linarith
          obtain ⟨k, _⟩ := exists_nat_gt (t - T₀); exact ⟨k, by linarith [hlb k]⟩
        · have ht_lt : t < T_max.toReal := by
            by_cases ht0 : 0 ≤ t
            · exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hTmax_pos.ne' htop)).mp
                ((ENNReal.ofReal_toReal htop).symm ▸ ht)
            · exact lt_trans (not_le.mp ht0) (ENNReal.toReal_pos hTmax_pos.ne' htop)
          have hgap : ∀ k : ℕ, T_max.toReal - T_seq k ≤ (T_max.toReal - T₀) / 2 ^ k := fun k ↦ by
            induction k with
            | zero => change T_max.toReal - T₀ ≤ _; simp
            | succ k ih =>
              have hs := (hT_succ k).2; simp only [htop, ↓reduceIte] at hs
              have hdiv : ((T_max.toReal - T₀) / 2 ^ k) / 2 =
                  (T_max.toReal - T₀) / 2 ^ (k + 1) := by rw [pow_succ]; ring
              linarith
          have htend : Tendsto (fun k : ℕ ↦ (T_max.toReal - T₀) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.div_atTop
              (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
          obtain ⟨k, _⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr ht_lt))).exists
          exact ⟨k, by linarith [hgap k]⟩
      have hagree : ∀ j k, j ≤ k → ∀ x ∈ closure Q, ∀ t ∈ Icc 0 (T_seq j),
          u_seq j x t = u_seq k x t := fun j k hjk ↦
        huniq (hadm_seq j) (hadm_seq k) (hT_mono.monotone hjk)
      let u_glued := gluedTimeSol T_seq u_seq
      have hug_eq : ∀ k, ∀ x ∈ closure Q, ∀ t ∈ Icc 0 (T_seq k), u_glued x t = u_seq k x t :=
        fun k x hx t ht ↦ gluedTimeSol_eq_on hT0_seq hT_mono hagree k hx ht
      have hug_sm : ∀ x ∈ closure Q, ∀ t, 0 ≤ t → ENNReal.ofReal t < T_max →
          ContDiffAt ℝ ∞ (uncurry u_glued) (x, t) := fun x hx t ht0 htlt ↦ by
        obtain ⟨k, hk⟩ := hcofinal t htlt
        exact contDiffAt_gluedTimeSol hT0_seq hT_mono (fun m z hz ↦ (hadm_seq m).2.1 z hz) hx ht0 hk
      have hgh_cl_k : ∀ {k : ℕ} {x : Euc n} {t : ℝ}, x ∈ closure Q → t ∈ Icc 0 (T_seq k) →
          gradient (fun y ↦ u_glued y t) x = gradient (fun y ↦ u_seq k y t) x ∧
          hessianMatrix (fun y ↦ u_glued y t) x = hessianMatrix (fun y ↦ u_seq k y t) x :=
        fun {k x t} hx ht ↦ grad_hess_eq_of_eqOn_closure hQ.isOpen hx
          ((hug_sm x hx t ht.1 ((seq k).2.2.1.trans_le' (ENNReal.ofReal_le_ofReal ht.2))).of_le
            (by simp) |>.comp x (contDiffAt_id.prodMk contDiffAt_const))
          (((hadm_seq k).2.1 (x, t) ⟨hx, ht⟩ |>.of_le (by simp)).comp x
            (contDiffAt_id.prodMk contDiffAt_const))
          fun y hy ↦ hug_eq k y hy t ht
      refine ⟨u_glued, hug_sm, fun x hx t ht0 htlt ↦ ?_, fun x hx t ht0 htlt ↦ ?_,
        fun x hx ↦ by
          rw [hug_eq 0 x hx 0 (left_mem_Icc.mpr hT0_seq.le)]; exact (hadm_seq 0).2.2.2.2.1 x hx,
        fun x hx t ht0 htlt ↦ by
          obtain ⟨k, hk⟩ := hcofinal t htlt
          rw [hug_eq k x (frontier_subset_closure hx) t ⟨ht0, hk.le⟩]
          exact (hadm_seq k).2.2.2.2.2.1 x hx t ⟨ht0, hk.le⟩⟩
      · obtain ⟨k, hk⟩ := hcofinal t htlt; obtain ⟨hgr, hhs⟩ := hgh_cl_k hx ⟨ht0, hk.le⟩
        rw [hug_eq k x hx t ⟨ht0, hk.le⟩, hgr, hhs]; exact (hadm_seq k).2.2.1 x hx t ⟨ht0, hk.le⟩
      · obtain ⟨k, hk⟩ := hcofinal t htlt
        have hev_t : u_glued x =ᶠ[𝓝 t] u_seq k x := Filter.eventually_of_mem
          (isOpen_Ioo.mem_nhds ⟨ht0, hk⟩) fun s hs ↦
            hug_eq k x (subset_closure hx) s ⟨hs.1.le, hs.2.le⟩
        obtain ⟨hgr, hhs⟩ := hgh_cl_k (subset_closure hx) ⟨ht0.le, hk.le⟩
        rw [hev_t.deriv_eq, hug_eq k x (subset_closure hx) t ⟨ht0.le, hk.le⟩, hgr, hhs]
        exact (hadm_seq k).2.2.2.1 x hx t ⟨ht0, hk.le⟩
  obtain ⟨u_max, hu_sm, hu_jet, hu_pde, hu_init, hu_bc⟩ := hex_max
  refine ⟨T_max, u_max, hTmax_pos, hu_sm, hu_jet, hu_pde, hu_init, hu_bc, fun hfin ↦ ?_⟩
  by_contra hne
  let T_star : ℝ := T_max.toReal
  have hT_star_pos : 0 < T_star := ENNReal.toReal_pos hTmax_pos.ne' hne
  have hTs_star : ENNReal.ofReal T_star = T_max := ENNReal.ofReal_toReal hne
  obtain ⟨⟨K_jet5, hK5_comp, hK5_sub, hK5_mem⟩, ⟨lam₁, Lam₁, hlam₁, hLam₁, hpar_mem⟩, hCm⟩ :=
    hfin T_star hT_star_pos hTs_star
  let π : Euc n × ℝ × ℝ × Euc n × Mat n → Euc n × ℝ × Euc n × Mat n :=
    fun q ↦ (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2)
  have hπ_cont : Continuous π := continuous_fst.prodMk
    (continuous_snd.snd.fst.prodMk (continuous_snd.snd.snd.fst.prodMk continuous_snd.snd.snd.snd))
  have hlt_of_Ico : ∀ {t : ℝ}, t ∈ Ico 0 T_star → ENNReal.ofReal t < T_max := fun ht ↦
    hTs_star ▸ (ENNReal.ofReal_lt_ofReal_iff hT_star_pos).mpr ht.2
  obtain ⟨τ, u_ext, hτ_pos, hadm_ext⟩ := extend_beyond_horizon hn hQ hΩ hF_sm hU_init hcl_init
    hg_sm hshort hT_star_pos (fun x hx t ht ↦ hu_sm x hx t ht.1 (hlt_of_Ico ht))
    (fun x hx t ht ↦ hu_jet x hx t ht.1 (hlt_of_Ico ht))
    (fun x hx t ht ↦ hu_pde x hx t ht.1 (hlt_of_Ico ⟨ht.1.le, ht.2⟩)) hu_init
    (fun x hx t ht ↦ hu_bc x hx t ht.1 (hlt_of_Ico ht))
    (hK5_comp.image hπ_cont) (by rintro _ ⟨q, hq, rfl⟩; exact hK5_sub hq) hlam₁ hLam₁
    (fun x hx t ht ↦ ⟨_, hK5_mem (x, t) ⟨hx, ht⟩, rfl⟩)
    (fun x hx t ht ↦ hpar_mem (x, t) ⟨hx, ht⟩) (fun m ↦ hCm m (mod_cast le_top))
  have hlt : T_max < ENNReal.ofReal (T_star + τ) := by
    rw [← hTs_star]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact absurd (le_sSup (⟨T_star + τ, u_ext, rfl, hadm_ext⟩ : ENNReal.ofReal (T_star + τ) ∈ S))
    (not_le.mpr hlt)

/-- Positive witness (`n = 2`): on `Metric.ball 0 1 ⊆ ℝ²` with autonomous operator
`F(x, z, p, R) = tr(R) - 2 ⟪x, p⟫ + 3 z`, `g = 0`, and `u₀(x) = 1 - ‖x‖²`, all hypotheses of
`hasMaximalParabolicContinuationFrom_of_shortTime` hold under standard Lean axioms, yielding
`HasMaximalParabolicContinuation` whenever short-time smooth existence is supplied. -/
theorem hasMaximalParabolicContinuationFrom_of_shortTime_paraboloid_fin2
    (hshort : ∀ (U_cur : Set (EuclideanSpace ℝ (Fin 2))) (u_cur : EuclideanSpace ℝ (Fin 2) → ℝ)
      (lam_cur Lam_cur : ℝ),
      IsOpen U_cur → closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆ U_cur →
      U_cur ⊆ Set.univ →
      (∀ x ∈ U_cur, ContDiffAt ℝ ∞ u_cur x) →
      SatisfiesNonlinearParabolicCompatibility (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) U_cur
        (fun x z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z)) 0 u_cur →
      (∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        (x, u_cur x, gradient u_cur x, hessianMatrix u_cur x) ∈ Set.univ) →
      0 < lam_cur → lam_cur ≤ Lam_cur →
      (∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        IsUniformlyParabolicMatrix lam_cur Lam_cur
          (matrixPartialDeriv
            ((fun x z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z)) x
              (u_cur x) (gradient u_cur x))
            (hessianMatrix u_cur x))) →
      ∃ (T : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ), 0 < T ∧
        (∀ z ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ×ˢ Icc 0 T,
          ContDiffAt ℝ ∞ (uncurry v) z) ∧
        (∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), ∀ t ∈ Icc 0 T,
          (x, v x t, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ Set.univ) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ t ∈ Ioc 0 T, deriv (v x) t =
          (∑ k : Fin 2, hessianMatrix (fun y ↦ v y t) x k k) +
            (-2 * inner ℝ x (gradient (fun y ↦ v y t) x) + 3 * v x t)) ∧
        (∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), v x 0 = u_cur x) ∧
        (∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), ∀ t ∈ Icc 0 T, v x t = 0) ∧
        (∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), ∀ t ∈ Icc 0 T,
          ∃ lam' Lam', IsUniformlyParabolicMatrix lam' Lam'
            (matrixPartialDeriv
              ((fun x z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z)) x
                (v x t) (gradient (fun y ↦ v y t) x))
              (hessianMatrix (fun y ↦ v y t) x)))) :
    HasMaximalParabolicContinuation ∞ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) Set.univ
      (fun x _t z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z))
      0 (fun x ↦ 1 - ‖x‖ ^ 2) := by
  let Q : Set (Euc 2) := Metric.ball 0 1
  let F : Euc 2 → ℝ → Euc 2 → Mat 2 → ℝ :=
    fun x z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z)
  let u₀ : Euc 2 → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  let w : Euc 2 → ℝ → ℝ := fun x t ↦ (1 - ‖x‖ ^ 2) * Real.exp (-t)
  have hQ : IsSmoothBoundedDomain Q := isSmoothBoundedDomain_ball 0 zero_lt_one
  have hF_sm : ContDiffOn ℝ ∞ (fun q : Euc 2 × ℝ × Euc 2 × Mat 2 ↦
      F q.1 q.2.1 q.2.2.1 q.2.2.2) Set.univ := by
    let diagEntry : Fin 2 → Mat 2 →L[ℝ] ℝ := fun i ↦ LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine ((ContDiff.sum fun i _ ↦ (diagEntry i).contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).add
      ((contDiff_const.mul (contDiff_fst.inner ℝ
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).add
        (contDiff_const.mul (contDiff_fst.comp contDiff_snd)))).contDiffOn
  have hu₀_cd : ContDiff ℝ ∞ u₀ := contDiff_const.sub (by
    rw [show (fun x : Euc 2 ↦ ‖x‖ ^ 2) = fun x ↦ inner ℝ x x from
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm]
    exact contDiff_id.inner ℝ contDiff_id)
  have hw_cd : ContDiff ℝ ∞ (uncurry w) :=
    (hu₀_cd.comp contDiff_fst).mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have hcompat : SatisfiesNonlinearParabolicCompatibility Q Set.univ F 0 u₀ := by
    refine satisfiesNonlinearParabolicCompatibility_of_solution (w := w) zero_lt_one
      (fun _ _ _ _ ↦ hw_cd.contDiffAt)
      (fun x _ ↦ Filter.Eventually.of_forall fun y ↦ by simp [w, u₀])
      (fun x hx t _ ↦ by
        have hfr : ‖x‖ = 1 := by simpa [Q, frontier_ball (0 : Euc 2) one_ne_zero] using hx.2
        simp [w, hfr]) (fun x _ ↦ Filter.Eventually.of_forall fun ⟨y, t⟩ ↦ ?_)
    have hdt : deriv (w y) t = -(1 - ‖y‖ ^ 2) * Real.exp (-t) :=
      ((((hasDerivAt_id t).neg.exp).const_mul (1 - ‖y‖ ^ 2)).congr_deriv (by simp; ring)).deriv
    have hfn : (fun z : Euc 2 ↦ w z t) = fun z ↦ Real.exp (-t) - Real.exp (-t) * inner ℝ z z :=
      funext fun z ↦ by simp [w]; ring
    have hfd : fderiv ℝ (fun z : Euc 2 ↦ w z t) =
        fun z ↦ (-2 * Real.exp (-t)) • InnerProductSpace.toDual ℝ (Euc 2) z := by
      funext z; rw [hfn]
      have h1 := ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).const_mul (Real.exp (-t))
      exact (((hasFDerivAt_const (Real.exp (-t)) z).sub h1).congr_fderiv
        (by ext v; simp [real_inner_comm]; ring)).fderiv
    have hgrad : gradient (fun z ↦ w z t) y = (-2 * Real.exp (-t)) • y := by
      ext i; rw [gradient_apply_eq_fderiv, hfd]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, PiLp.smul_apply]
      rw [real_inner_comm, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    have hhess : ∀ i : Fin 2, hessianMatrix (fun z ↦ w z t) y i i = -2 * Real.exp (-t) := fun i ↦ by
      rw [hessianMatrix_apply, hfd]
      let L₂ := (-2 * Real.exp (-t)) • (InnerProductSpace.toDual ℝ (Euc 2)).toContinuousLinearMap
      change (fderiv ℝ L₂ y) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = _
      rw [L₂.hasFDerivAt.fderiv]; simp [L₂]
    rw [hdt]; dsimp only [F]
    simp_rw [hhess, hgrad, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [Fin.sum_univ_two, w]; ring
  refine hasMaximalParabolicContinuationFrom_of_shortTime (n := 2) (by decide) hQ isOpen_univ
    hF_sm isOpen_univ (subset_univ _) (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ hu₀_cd.contDiffAt)
    hcompat (fun _ _ ↦ Set.mem_univ _) zero_lt_one le_rfl (fun _ _ ↦ ?_) hshort
  rw [matrixPartialDeriv_trace_add_const]; exact isUniformlyParabolicMatrix_one

end MaximalContinuationTheorem

end TauCeti.PDE
end
