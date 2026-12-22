module

public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.Basic
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Probability.Ergodic.PoissonMixing
public import PaperLib.Probability.PointProcess.StationaryPalm.PalmMeasure
public import PaperLib.Probability.PointProcess.StationaryPalm.Shift
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Dynamics.Ergodic.TempelmanErgodic.AveragingExamples
import PaperLib.Dynamics.Ergodic.TempelmanErgodic.ConvexGeometry
import PaperLib.Dynamics.Ergodic.TempelmanErgodic.MaximalPointwise
import PaperLib.Probability.PointProcess.StationaryPalm.Stationarity
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.GiryMonad

/-!
# Convex Averaging Sequences and Marked Poisson Spatial Ergodic Theorems

Convex averaging sequences (`Convex.IsAveragingSeq`), spatial Birkhoff averages
(`MeasureTheory.spatialBirkhoffAvg`), Tempelman transfer to finite-dimensional inner product spaces,
Daley–Vere-Jones Proposition 13.4.I for stationary marked Poisson random measures with `SigmaFinite`
mark measure `ν`, Matthes–Mecke marked Palm equivalence, and witnesses on `ℝ`, `ℝ²`.

## References

* Thomas van der Jagt, Geurt Jongbloed, Martina Vittorietti, *Inverting Poisson-Laguerre
  tessellations*, arXiv:2606.02065 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
universe u v w
open Filter Function MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Pointwise Topology symmDiff

/-! ### 1. Convex averaging sequences and dilation/erosion geometry -/
namespace Convex
section AveragingDef
variable {E : Type*} [NormedAddCommGroup E]
private lemma isCompact_eroded {K : Set E} (hK : IsCompact K) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact {y : E | Metric.closedBall y R ⊆ K} :=
  have heq : {y : E | Metric.closedBall y R ⊆ K} = ⋂ u ∈ Metric.closedBall (0 : E) R,
      (fun y : E ↦ y + u) ⁻¹' K := by
    ext y; simp only [mem_ofPred_eq, mem_iInter, mem_preimage, Metric.mem_closedBall]
    exact ⟨fun h u hu ↦ h (by simpa [dist_eq_norm] using hu),
      fun h z hz ↦ by simpa using h (z - y) (by simpa [dist_eq_norm] using hz)⟩
  hK.of_isClosed_subset (heq ▸ isClosed_biInter fun _ _ ↦ hK.isClosed.preimage
    (continuous_id.add continuous_const)) fun _ hy ↦ hy (Metric.mem_closedBall_self hR)

private lemma ball_subset_eroded {K : Set E} {x : E} {r R : ℝ} (hx : Metric.ball x (r + R) ⊆ K) :
    Metric.ball x r ⊆ {y | Metric.closedBall y R ⊆ K} := fun y hy z hz ↦ hx <| by
  rw [Metric.mem_ball] at hy ⊢; rw [Metric.mem_closedBall] at hz; linarith [dist_triangle z y x]
variable [NormedSpace ℝ E]
/-- A sequence `W : ℕ → Set E` is a **convex averaging sequence** if each `W n` is convex and
compact, `W` is monotone increasing, and `W n` contains open balls of arbitrarily large radius. -/
def IsAveragingSeq (W : ℕ → Set E) : Prop := (∀ n, Convex ℝ (W n)) ∧ (∀ n, IsCompact (W n)) ∧
  Monotone W ∧ ∀ R : ℝ, ∃ n, ∃ x, Metric.ball x R ⊆ W n

/-- Definitional expansion of `Convex.IsAveragingSeq`. -/
theorem isAveragingSeq_def (W : ℕ → Set E) : IsAveragingSeq W = ((∀ n, Convex ℝ (W n)) ∧
    (∀ n, IsCompact (W n)) ∧ Monotone W ∧ ∀ R : ℝ, ∃ n, ∃ x, Metric.ball x R ⊆ W n) := rfl

/-- Equivalent characterization of `Convex.IsAveragingSeq`. -/
@[simp, grind =] theorem isAveragingSeq_iff {W : ℕ → Set E} : IsAveragingSeq W ↔
    (∀ n, Convex ℝ (W n)) ∧ (∀ n, IsCompact (W n)) ∧ Monotone W ∧
      ∀ R : ℝ, ∃ n, ∃ x, Metric.ball x R ⊆ W n := Iff.rfl

/-- Every term of a convex averaging sequence is convex. -/
theorem IsAveragingSeq.convex {W : ℕ → Set E} (hW : IsAveragingSeq W) (n : ℕ) :
    Convex ℝ (W n) := hW.1 n

/-- Every term of a convex averaging sequence is compact. -/
theorem IsAveragingSeq.isCompact {W : ℕ → Set E} (hW : IsAveragingSeq W) (n : ℕ) :
    IsCompact (W n) := hW.2.1 n

/-- A convex averaging sequence is monotone increasing. -/
theorem IsAveragingSeq.monotone {W : ℕ → Set E} (hW : IsAveragingSeq W) : Monotone W := hW.2.2.1

/-- A convex averaging sequence contains open balls of arbitrarily large radius. -/
theorem IsAveragingSeq.exists_ball_subset {W : ℕ → Set E} (hW : IsAveragingSeq W) (R : ℝ) :
    ∃ n, ∃ x, Metric.ball x R ⊆ W n := hW.2.2.2 R

/-- For any radius `R`, `W n` eventually contains some closed ball of radius `R`. -/
theorem IsAveragingSeq.eventually_exists_closedBall_subset {W : ℕ → Set E}
    (hW : IsAveragingSeq W) (R : ℝ) : ∀ᶠ n in atTop, ∃ x : E, Metric.closedBall x R ⊆ W n :=
  let ⟨N, x, hx⟩ := hW.exists_ball_subset (max R 0 + 1)
  eventually_atTop.mpr ⟨N, fun _ hn ↦ ⟨x, (Metric.closedBall_subset_ball
    (by linarith [le_max_left R 0])).trans (hx.trans (hW.monotone hn))⟩⟩

/-- Eventually every term of a convex averaging sequence is a full-dimensional convex body. -/
theorem IsAveragingSeq.isConvexBody_eventually {W : ℕ → Set E} (hW : IsAveragingSeq W) :
    ∀ᶠ n in atTop, IsConvexBody (W n) := let ⟨N, x, hx⟩ := hW.exists_ball_subset 1
  (eventually_ge_atTop N).mono fun _ hn ↦ ⟨hW.convex _, hW.isCompact _, ⟨x, mem_interior.mpr
    ⟨Metric.ball x 1, hx.trans (hW.monotone hn), Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩⟩⟩

private lemma convex_eroded {K : Set E} (hK : Convex ℝ K) (R : ℝ) :
    Convex ℝ {y : E | Metric.closedBall y R ⊆ K} := fun y₁ hy₁ y₂ hy₂ a b ha hb hab z hz ↦ by
  have hxy (y : E) : y + (z - (a • y₁ + b • y₂)) ∈ Metric.closedBall y R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.mem_closedBall.mp hz
  convert hK (hy₁ (hxy y₁)) (hy₂ (hxy y₂)) ha hb hab using 1
  rw [show a • (y₁ + (z - (a • y₁ + b • y₂))) + b • (y₂ + (z - (a • y₁ + b • y₂))) =
    (a + b) • z - (a + b - 1) • (a • y₁ + b • y₂) by module, hab]; simp

private lemma mem_scale_add {K : Set E} {x v : E} {r R : ℝ} (hsub : Metric.closedBall x r ⊆ K)
    (hr : 0 < r) (hR : 0 < R) (hv : ‖v‖ ≤ R) : x + (r / R) • v ∈ K := hsub <| by
  rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by field_simp)

private lemma add_closedBall_subset_vadd_smul {K : Set E} (hK : Convex ℝ K) {x : E} {r R : ℝ}
    (hsub : Metric.closedBall x r ⊆ K) (hr : 0 < r) (hR : 0 ≤ R) :
    K + Metric.closedBall (0 : E) R ⊆ x +ᵥ ((1 + R / r) • ((-x) +ᵥ K)) := by
  rintro _ ⟨k, hk, u, hu, rfl⟩; rcases hR.eq_or_lt with rfl | hRp
  · simpa [show u = 0 by simpa using hu, one_smul, vadd_vadd] using hk
  refine ⟨(1 + R / r) • (-x + ((r / (r + R)) • k + (R / (r + R)) • (x + (r / R) • u))), ⟨_, ⟨_,
    hK hk (mem_scale_add hsub hr hRp (by simpa [dist_zero_right] using hu)) (by positivity)
      (by positivity) (by field_simp), rfl⟩, rfl⟩, ?_⟩
  change x + (1 + R / r) • (-x + ((r / (r + R)) • k + (R / (r + R)) • (x + (r / R) • u))) = k + u
  simp only [smul_add, smul_neg, smul_smul, show (1 + R / r) * (r / (r + R)) = 1 by field_simp,
    show (1 + R / r) * (R / (r + R) * (r / R)) = 1 by field_simp,
    show (1 + R / r) * (R / (r + R)) = R / r by field_simp, one_smul]; module

private lemma vadd_smul_subset_eroded {K : Set E} (hK : Convex ℝ K) {x : E} {r R : ℝ}
    (hsub : Metric.closedBall x r ⊆ K) (hR : 0 ≤ R) (hRr : R < r) :
    x +ᵥ ((1 - R / r) • ((-x) +ᵥ K)) ⊆ {y : E | Metric.closedBall y R ⊆ K} := by
  have hr : 0 < r := hR.trans_lt hRr; rcases hR.eq_or_lt with rfl | hRp
  · intro y hy z hz; simpa [show z = y by simpa using Metric.mem_closedBall.mp hz] using hy
  rintro _ ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩ z hz; let y : E := x + (1 - R / r) • (-x + k)
  convert hK hk (mem_scale_add hsub hr hRp (by simpa [y, vadd_eq_add, dist_eq_norm] using hz))
    (sub_nonneg.mpr (div_le_one_of_le₀ hRr.le hr.le)) (by positivity) (sub_add_cancel _ _) using 1
  rw [show z = y + (z - y) by simp]; dsimp only [y]; simp only [smul_add, smul_neg, smul_smul,
    show (R / r) * (r / R) = 1 by field_simp, one_smul]; module

/-- Dilating a convex averaging sequence by `Metric.closedBall 0 R` (`0 ≤ R`) preserves it. -/
theorem IsAveragingSeq.add_closedBall [FiniteDimensional ℝ E] {W : ℕ → Set E}
    (hW : IsAveragingSeq W) {R : ℝ} (hR : 0 ≤ R) :
    IsAveragingSeq (fun n ↦ W n + Metric.closedBall (0 : E) R) :=
  ⟨fun n ↦ (hW.convex n).add (convex_closedBall 0 R), fun n ↦ (hW.isCompact n).add
    (isCompact_closedBall 0 R), fun _ _ hmn ↦ add_subset_add (hW.monotone hmn) Subset.rfl,
    fun r ↦ let ⟨n, x, hx⟩ := hW.exists_ball_subset r
      ⟨n, x, hx.trans fun w hw ↦ ⟨w, hw, 0, Metric.mem_closedBall_self hR, add_zero w⟩⟩⟩

/-- Eroding a convex averaging sequence by radius `R ≥ 0` yields a convex averaging sequence. -/
theorem IsAveragingSeq.eroded {W : ℕ → Set E} (hW : IsAveragingSeq W) {R : ℝ} (hR : 0 ≤ R) :
    IsAveragingSeq (fun n ↦ {y : E | Metric.closedBall y R ⊆ W n}) :=
  ⟨fun n ↦ convex_eroded (hW.convex n) R, fun n ↦ isCompact_eroded (hW.isCompact n) hR,
    fun _ _ hmn _ hy ↦ hy.trans (hW.monotone hmn), fun r ↦
      let ⟨n, x, hx⟩ := hW.exists_ball_subset (max r 0 + R)
      ⟨n, x, (Metric.ball_subset_ball (le_max_left r 0)).trans (ball_subset_eroded hx)⟩⟩

/-- Tail-shifting an eroded convex averaging sequence makes every term a convex body. -/
theorem IsAveragingSeq.eroded_shift {W : ℕ → Set E} (hW : IsAveragingSeq W) {R : ℝ} (hR : 0 ≤ R) :
    ∃ N₀ : ℕ, IsAveragingSeq (fun n ↦ {y : E | Metric.closedBall y R ⊆ W (n + N₀)}) ∧
      ∀ n, IsConvexBody {y : E | Metric.closedBall y R ⊆ W (n + N₀)} := by
  obtain ⟨N₀, x, hx⟩ := hW.exists_ball_subset (1 + R); have her := hW.eroded hR
  exact ⟨N₀, ⟨fun _ ↦ her.convex _, fun _ ↦ her.isCompact _, fun _ _ hmn ↦ her.monotone
    (Nat.add_le_add_right hmn N₀), fun r ↦ let ⟨n, y, hy⟩ := her.exists_ball_subset r; ⟨n, y,
      hy.trans (her.monotone (by omega))⟩⟩, fun n ↦ ⟨her.convex _, her.isCompact _, ⟨x,
    mem_interior.mpr ⟨Metric.ball x 1, ball_subset_eroded (hx.trans (hW.monotone (Nat.le_add_left
      N₀ n))), Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩⟩⟩
end AveragingDef

section MeasureAveragingProps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- Eventually `0 < volume (W n)` for any convex averaging sequence. -/
theorem IsAveragingSeq.volume_pos {W : ℕ → Set E} (hW : IsAveragingSeq W) :
    ∀ᶠ n in atTop, 0 < volume (W n) := hW.isConvexBody_eventually.mono fun _ hn ↦ hn.volume_pos

/-- Eventually `0 < volume.real (W n)` for any convex averaging sequence. -/
theorem IsAveragingSeq.volumeReal_pos {W : ℕ → Set E} (hW : IsAveragingSeq W) :
    ∀ᶠ n in atTop, 0 < volume.real (W n) :=
  hW.isConvexBody_eventually.mono fun _ hn ↦ hn.volumeReal_pos

/-- Every term of a convex averaging sequence has finite Lebesgue measure. -/
theorem IsAveragingSeq.volume_ne_top {W : ℕ → Set E} (hW : IsAveragingSeq W) (n : ℕ) :
    volume (W n) ≠ ∞ := (hW.isCompact n).measure_lt_top.ne

/-- Lebesgue measure of `W n` tends to `∞` whenever `E` is nontrivial. -/
theorem IsAveragingSeq.tendsto_volume_atTop [Nontrivial E] {W : ℕ → Set E}
    (hW : IsAveragingSeq W) : Tendsto (fun n ↦ volume (W n)) atTop (𝓝 ∞) :=
  ENNReal.tendsto_nhds_top fun C ↦ by
    have hv := (isConvexBody_closedBall (0 : E) zero_lt_one).volumeReal_pos
    obtain ⟨k, hk⟩ := exists_nat_gt (((C + 1 : ℕ) : ℝ) / volume.real (Metric.closedBall (0 : E) 1))
    have hpow : ((C + 1 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) ^ Module.finrank ℝ E * volume.real
        (Metric.closedBall (0 : E) 1) := (((div_lt_iff₀ hv).mp hk).le).trans <|
      mul_le_mul_of_nonneg_right ((by linarith : (k : ℝ) ≤ (k : ℝ) + 1).trans
        (le_self_pow₀ (by linarith) Module.finrank_pos.ne')) hv.le
    refine (hW.eventually_exists_closedBall_subset ((k : ℝ) + 1)).mono fun _ ⟨x, hx⟩ ↦
      (by norm_cast; omega : (C : ℝ≥0∞) < ((C + 1 : ℕ) : ℝ≥0∞)).trans_le ((ENNReal.ofReal_natCast _
        ▸ ENNReal.ofReal_le_ofReal hpow).trans_eq (by rw [ENNReal.ofReal_mul (pow_nonneg
          (by positivity) _), measureReal_def, ENNReal.ofReal_toReal (isCompact_closedBall 0
          1).measure_lt_top.ne, Measure.addHaar_closedBall' volume x (by positivity)]) |>.trans
        (measure_mono hx))

/-- Real Lebesgue volume `volume.real (W n)` diverges to `∞` when `E` is nontrivial. -/
theorem IsAveragingSeq.tendsto_volumeReal_atTop [Nontrivial E] {W : ℕ → Set E}
    (hW : IsAveragingSeq W) : Tendsto (fun n ↦ volume.real (W n)) atTop atTop :=
  tendsto_atTop.mpr fun C ↦ let ⟨k, hk⟩ := exists_nat_ge C
    ((ENNReal.tendsto_nhds_top_iff_nat.mp hW.tendsto_volume_atTop k).and
      hW.isConvexBody_eventually).mono fun _ ⟨hn, hbody⟩ ↦
      hk.trans (by simpa [measureReal_def] using ENNReal.toReal_mono hbody.volume_ne_top hn.le)

private lemma volumeReal_vadd_smul {S : Set E} (x : E) {c : ℝ} (hc : 0 ≤ c) :
    volume.real (x +ᵥ (c • ((-x) +ᵥ S))) = c ^ Module.finrank ℝ E * volume.real S := by
  simp [measureReal_def, measure_vadd, abs_of_nonneg hc, pow_nonneg hc]

private lemma tendsto_one_of_pow_bound (d : ℕ) (a b : ℝ) {r : ℕ → ℝ} (h : ∀ k : ℕ, ∀ᶠ n in atTop,
    |r n - 1| ≤ |(1 + a / ((k : ℝ) + b)) ^ d - 1|) : Tendsto r atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp (((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds))).pow d)) ε hε
  exact (h k).mono fun _ hn ↦ hn.trans_lt (by simpa [Real.dist_eq] using hk k le_rfl)

/-- The asymptotic volume ratio of the closed `R`-dilation to `W n` converges to `1`. -/
theorem IsAveragingSeq.tendsto_volumeReal_add_closedBall_ratio {W : ℕ → Set E}
    (hW : IsAveragingSeq W) {R : ℝ} (hR : 0 ≤ R) : Tendsto (fun n ↦
      volume.real (W n + Metric.closedBall (0 : E) R) / volume.real (W n)) atTop (𝓝 1) :=
  tendsto_one_of_pow_bound (Module.finrank ℝ E) R 1 fun k ↦
    (hW.eventually_exists_closedBall_subset ((k : ℝ) + 1) |>.and hW.volumeReal_pos).mono
      fun n ⟨⟨x, hx⟩, hpos⟩ ↦ by
    have hlow : 1 ≤ volume.real (W n + Metric.closedBall (0 : E) R) / volume.real (W n) :=
      (one_le_div hpos).mpr (measureReal_mono (fun w hw ↦ ⟨w, hw, 0, Metric.mem_closedBall_self hR,
        add_zero w⟩) ((hW.isCompact n).add (isCompact_closedBall 0 R)).measure_lt_top.ne)
    have hup := (div_le_iff₀ hpos).mpr <| (measureReal_mono (add_closedBall_subset_vadd_smul
      (hW.convex n) hx (by positivity) hR) <| by
        rw [measure_vadd volume x, Measure.addHaar_smul_of_nonneg volume (by positivity),
          measure_vadd volume (-x)]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hW.volume_ne_top n)).trans_eq
      (volumeReal_vadd_smul x (by positivity))
    rw [abs_of_nonneg (sub_nonneg.mpr hlow), abs_of_nonneg (sub_nonneg.mpr
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))]; linarith

/-- The asymptotic volume ratio of the closed `R`-erosion to `W n` converges to `1`. -/
theorem IsAveragingSeq.tendsto_volumeReal_eroded_ratio {W : ℕ → Set E} (hW : IsAveragingSeq W)
    {R : ℝ} (hR : 0 ≤ R) : Tendsto (fun n ↦
      volume.real {y : E | Metric.closedBall y R ⊆ W n} / volume.real (W n)) atTop (𝓝 1) :=
  tendsto_one_of_pow_bound (Module.finrank ℝ E) (-R) (R + 1) fun k ↦
    (hW.eventually_exists_closedBall_subset ((k : ℝ) + R + 1) |>.and hW.volumeReal_pos).mono
      fun n ⟨⟨x, hx⟩, hpos⟩ ↦ by
    have hup : volume.real {y : E | Metric.closedBall y R ⊆ W n} / volume.real (W n) ≤ 1 :=
      (div_le_one hpos).mpr (measureReal_mono (fun _ hy ↦ hy (Metric.mem_closedBall_self hR))
        (hW.volume_ne_top n))
    have hc : 0 ≤ 1 - R / ((k : ℝ) + R + 1) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
    have hlow := (le_div_iff₀ hpos).mpr <| (volumeReal_vadd_smul x hc).symm.trans_le
      (measureReal_mono (vadd_smul_subset_eroded (hW.convex n) hx hR (by linarith))
        ((isCompact_eroded (hW.isCompact n) hR).measure_lt_top (μ := volume)).ne)
    rw [show 1 + -R / ((k : ℝ) + (R + 1)) = 1 - R / ((k : ℝ) + R + 1) by ring,
      abs_of_nonpos (sub_nonpos.mpr hup), abs_of_nonpos (sub_nonpos.mpr
        (pow_le_one₀ hc (sub_le_self _ (by positivity))))]; linarith
end MeasureAveragingProps
end Convex

/-! ### 2. Spatial Birkhoff averages and Tempelman transfer -/
namespace MeasureTheory
/-- The spatial Birkhoff average `⨍ x in W, f (γ x ω) ∂volume` on a measure space `E`. -/
def spatialBirkhoffAvg {E Ω : Type*} [MeasureSpace E] (W : Set E) (γ : E → Ω → Ω)
    (f : Ω → ℝ) (ω : Ω) : ℝ := addActionSetAvg (volume : Measure E) W γ f ω

/-- Definitional expansion of `MeasureTheory.spatialBirkhoffAvg`. -/
theorem spatialBirkhoffAvg_def {E Ω : Type*} [MeasureSpace E] (W : Set E) (γ : E → Ω → Ω)
    (f : Ω → ℝ) (ω : Ω) : spatialBirkhoffAvg W γ f ω = ⨍ x in W, f (γ x ω) ∂volume := rfl

/-- Identification of `MeasureTheory.spatialBirkhoffAvg` with
`PaperLib.MeasureTheory.addActionSetAvg`. -/
theorem spatialBirkhoffAvg_eq_addActionSetAvg {E Ω : Type*} [MeasureSpace E] (W : Set E)
    (γ : E → Ω → Ω) (f : Ω → ℝ) (ω : Ω) :
    spatialBirkhoffAvg W γ f ω = addActionSetAvg volume W γ f ω := rfl

/-- Spatial Birkhoff average over the empty set is `0`. -/
@[simp, grind =] theorem spatialBirkhoffAvg_empty {E Ω : Type*} [MeasureSpace E] (γ : E → Ω → Ω)
    (f : Ω → ℝ) (ω : Ω) : spatialBirkhoffAvg (∅ : Set E) γ f ω = 0 := by simp [spatialBirkhoffAvg]

/-- Spatial Birkhoff average of the zero function is `0`. -/
@[simp, grind =] theorem spatialBirkhoffAvg_zero_fun {E Ω : Type*} [MeasureSpace E] (W : Set E)
    (γ : E → Ω → Ω) (ω : Ω) :
    spatialBirkhoffAvg W γ (0 : Ω → ℝ) ω = 0 := by simp [spatialBirkhoffAvg]

/-- Scalar homogeneity of `MeasureTheory.spatialBirkhoffAvg`. -/
@[simp, grind =] theorem spatialBirkhoffAvg_smul {E Ω : Type*} [MeasureSpace E] (W : Set E)
    (γ : E → Ω → Ω) (c : ℝ) (f : Ω → ℝ) (ω : Ω) : spatialBirkhoffAvg W γ (c • f) ω =
    c * spatialBirkhoffAvg W γ f ω := by simp [spatialBirkhoffAvg]

/-- Negation covariance of `MeasureTheory.spatialBirkhoffAvg`. -/
@[simp, grind =] theorem spatialBirkhoffAvg_neg {E Ω : Type*} [MeasureSpace E] (W : Set E)
    (γ : E → Ω → Ω) (f : Ω → ℝ) (ω : Ω) : spatialBirkhoffAvg W γ (-f) ω =
    -spatialBirkhoffAvg W γ f ω := by
  simp [spatialBirkhoffAvg_eq_addActionSetAvg, addActionSetAvg_def, average, integral_neg]

/-- Spatial Birkhoff average of a constant `c` on a window of positive finite volume equals `c`. -/
theorem spatialBirkhoffAvg_const {E Ω : Type*} [MeasureSpace E] {W : Set E} (h0 : volume W ≠ 0)
    (htop : volume W ≠ ∞) (γ : E → Ω → Ω) (c : ℝ) (ω : Ω) :
    spatialBirkhoffAvg W γ (fun _ ↦ c) ω = c := by
  rw [spatialBirkhoffAvg_eq_addActionSetAvg, addActionSetAvg_eq_addActionMeasureAvg]
  have : IsProbabilityMeasure ((volume W)⁻¹ • (volume : Measure E).restrict W) :=
    ⟨by simp [ENNReal.inv_mul_cancel h0 htop]⟩
  exact addActionMeasureAvg_const _ γ c ω

private lemma isPointwiseAveragingSetSeq_image_addEquiv' {G : Type v} {G' : Type w}
    [AddMonoid G] [AddMonoid G'] [MeasurableSpace G] [MeasurableSpace G']
    {μ : Measure G} {μ' : Measure G'} (e : G ≃+ G') (he_m : Measurable e)
    (he_sm : Measurable e.symm) (he_mp : MeasurePreserving e μ μ') {T : ℕ → Set G}
    (hT : IsPointwiseAveragingSetSeq.{u, v} μ T) :
    IsPointwiseAveragingSetSeq.{u, w} μ' (fun n ↦ e '' T n) := by
  let eM : G ≃ᵐ G' := ⟨e.toEquiv, he_m, he_sm⟩
  have himg (s : Set G) : e '' s = eM.symm ⁻¹' s :=
    Set.ext fun _ ↦ ⟨fun ⟨_, hy, h⟩ ↦ by simpa [← h, eM] using hy, fun h ↦ ⟨_, h, by simp [eM]⟩⟩
  have hmeas {s : Set G} (hs : MeasurableSet s) : μ' (e '' s) = μ s := by
    rw [← he_mp.measure_preimage (himg s ▸ he_sm hs).nullMeasurableSet, e.injective.preimage_image]
  have hT' := isPointwiseAveragingSetSeq_iff.mp hT; obtain ⟨N, hN⟩ := eventually_atTop.mp hT'.1
  refine isPointwiseAveragingSetSeq_iff.mpr ⟨hT'.1.mono fun _ ⟨hm, _, _⟩ ↦ ⟨(himg _).symm ▸
    he_sm hm, by rwa [hmeas hm], by rwa [hmeas hm]⟩, fun {Ω} _ P _ γ hγ f hf ↦ (hT'.2 P (γ ∘ e)
    (hγ.comp_addMonoidHom (π := e.toAddMonoidHom) he_m) f hf).mono fun ω hω ↦ ?_⟩
  rw [← addActionInvariantSigma_comp_of_surjective (γ := γ) (P := P) e.surjective]
  refine hω.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_); dsimp only
  rw [addActionSetAvg_eq_addActionMeasureAvg, addActionSetAvg_eq_addActionMeasureAvg,
    addActionMeasureAvg_def, addActionMeasureAvg_def, hmeas (hN n hn).1, integral_smul_measure,
    integral_smul_measure, smul_eq_mul, smul_eq_mul, ← he_mp.map_eq]
  congr 2; change _ = ∫ x in e '' T n, f (γ x ω) ∂Measure.map eM μ
  rw [setIntegral_map_equiv eM (fun g' ↦ f (γ g' ω)) (e '' T n),
    show (eM : G → G') ⁻¹' (e '' T n) = T n from by ext; simp [eM]]; rfl

/-- Every convex averaging sequence on a finite-dimensional real inner product space `E` is a
pointwise averaging sequence of sets with respect to Lebesgue measure `volume`. -/
theorem isPointwiseAveragingSetSeq_of_isAveragingSeq {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W : ℕ → Set E} (hW : Convex.IsAveragingSeq W) :
    IsPointwiseAveragingSetSeq.{u, v} volume W := by
  classical
  let b := stdOrthonormalBasis ℝ E; let eL := b.repr.symm; obtain ⟨n₀, c₀, hc₀⟩ :=
    hW.exists_ball_subset 1
  let S (n : ℕ) := (Finset.range (n + 1)).filter fun k : ℕ ↦
    ∃ c : E, Metric.ball c ((k : ℝ) + 1) ⊆ W (n + n₀)
  have hkn (n : ℕ) := (Finset.mem_filter.mp ((S n).max'_mem ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos n), c₀, by simpa using hc₀.trans (hW.monotone
      (Nat.le_add_left n₀ n))⟩⟩)).2
  have hT'_pt := isPointwiseAveragingSetSeq_of_convex_ball_subset_euclidean.{u}
    (c := fun n ↦ eL.symm (Classical.choose (hkn n))) (fun _ _ h ↦ Set.image_mono (hW.monotone
      (Nat.add_le_add_right h _))) (fun _ ↦ (hW.convex _).linear_image
      eL.symm.toLinearEquiv.toLinearMap) (fun _ ↦
      eL.symm.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
        (hW.isCompact _).isClosed.measurableSet) (fun _ ↦
      eL.symm.isometry.lipschitzWith.isBounded_image (hW.isCompact _).isBounded) (fun n y hy ↦
      ⟨eL y, Classical.choose_spec (hkn n) (by simpa [Metric.mem_ball, dist_eq_norm,
        ← eL.symm.norm_map, eL.symm.map_sub] using hy), by simp⟩) (tendsto_atTop.mpr fun R ↦ by
      obtain ⟨K, hK⟩ := exists_nat_gt R; obtain ⟨N₁, c₁, hc₁⟩ := hW.exists_ball_subset ((K : ℝ) + 1)
      refine eventually_atTop.mpr ⟨max K N₁, fun n hn ↦ hK.le.trans <| le_trans (Nat.cast_le.mpr
        (Finset.le_max' (S n) K (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((le_max_left K N₁).trans hn)), c₁, hc₁.trans (hW.monotone (by omega))⟩))) (by linarith)⟩)
  have hshift_pt := (show (fun n ↦ eL '' (eL.symm '' W (n + n₀))) = fun n ↦ W (n + n₀) from
      funext fun _ ↦ by ext; simp) ▸ isPointwiseAveragingSetSeq_image_addEquiv'.{u, 0, v}
    eL.toAddEquiv eL.continuous.measurable eL.symm.continuous.measurable
    b.measurePreserving_repr_symm hT'_pt
  exact isPointwiseAveragingSetSeq_iff.mpr ⟨hW.volume_pos.mono fun n hn ↦
    ⟨(hW.isCompact n).isClosed.measurableSet, hn.ne', hW.volume_ne_top n⟩, fun P _ γ hγ f hf ↦
      ((isPointwiseAveragingSetSeq_iff.mp hshift_pt).2 P γ hγ f hf).mono fun _ hω ↦
        (tendsto_add_atTop_iff_nat n₀).mp hω⟩

/-- Every convex averaging sequence on a finite-dimensional real inner product space `E` is a mean
`L²` averaging sequence for Lebesgue measure. -/
theorem isMeanAveragingSetSeq_of_isAveragingSeq {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W : ℕ → Set E} (hW : Convex.IsAveragingSeq W) : IsMeanAveragingSetSeq.{u, v} volume W :=
  (isPointwiseAveragingSetSeq_of_isAveragingSeq.{u, v} hW).isMeanAveragingSetSeq
end MeasureTheory
namespace Convex
section SpatialErgodicTheorems
variable {E : Type v} {Ω : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
  {P : Measure Ω} {γ : E → Ω → Ω} {W : ℕ → Set E}
/-- Pointwise Tempelman ergodic theorem along a convex averaging sequence: `spatialBirkhoffAvg`
converges `P`-a.e. to `P[f | addActionInvariantSigma γ P]`. -/
theorem IsAveragingSeq.ae_tendsto_spatialBirkhoffAvg_condExp [IsProbabilityMeasure P]
    (hW : IsAveragingSeq W) (hγ : IsMeasurePreservingAddAction γ P) {f : Ω → ℝ}
    (hf : Integrable f P) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ spatialBirkhoffAvg (W n) γ f ω) atTop
      (𝓝 (P[f | addActionInvariantSigma γ P] ω)) :=
  (isPointwiseAveragingSetSeq_of_isAveragingSeq.{u, v} hW).2 P γ hγ f hf

/-- Pointwise ergodic theorem for an ergodic additive action along a convex averaging sequence. -/
theorem IsAveragingSeq.ae_tendsto_spatialBirkhoffAvg_integral [IsProbabilityMeasure P]
    (hW : IsAveragingSeq W) (hγ : IsMeasurePreservingAddAction γ P) (herg : IsErgodicAddAction γ P)
    {f : Ω → ℝ} (hf : Integrable f P) : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ spatialBirkhoffAvg (W n) γ f ω) atTop (𝓝 (∫ ω', f ω' ∂P)) :=
  (isPointwiseAveragingSetSeq_of_isAveragingSeq.{u, v} hW).tendsto_integral_of_isErgodicAddAction
    hγ herg hf

/-- Mean `L²` ergodic theorem for an ergodic additive action along a convex averaging sequence. -/
theorem IsAveragingSeq.tendsto_l2_spatialBirkhoffAvg_integral [IsProbabilityMeasure P]
    (hW : IsAveragingSeq W) (hγ : IsMeasurePreservingAddAction γ P) (herg : IsErgodicAddAction γ P)
    {f : Ω → ℝ} (hf : MemLp f 2 P) : Tendsto (fun n ↦ eLpNorm
      (fun ω ↦ spatialBirkhoffAvg (W n) γ f ω - ∫ ω', f ω' ∂P) 2 P) atTop (𝓝 0) :=
  ((isMeanAveragingSetSeq_of_isAveragingSeq.{u, v} hW).2 P γ hγ f hf).congr fun _ ↦
    eLpNorm_congr_ae ((herg.condExp_ae_eq_integral (hf.integrable one_le_two)).mono fun _ hω ↦ by
      simp only [spatialBirkhoffAvg_eq_addActionSetAvg, hω])
end SpatialErgodicTheorems
end Convex

/-! ### 3. Daley–Vere-Jones Proposition 13.4.I and Palm spatial ergodic theorems -/
namespace ProbabilityTheory
section MarkedPoissonErgodic
private abbrev unitBall (E : Type*) [NormedAddCommGroup E] : Set E := Metric.closedBall (0 : E) 1

private lemma unitBall_vol_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < (volume : Measure E) (unitBall E) :=
  (Convex.isConvexBody_closedBall (0 : E) zero_lt_one).volume_pos

private lemma measurable_insertZero {E M α : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace M] [MeasurableSpace α] {f : M × Measure (E × M) → α} (hf : Measurable f) :
    Measurable fun q : M × Measure (E × M) ↦ f (q.1, q.2 + Measure.dirac (0, q.1)) :=
  hf.comp <| measurable_fst.prodMk <| Measure.measurable_add_measure.comp <|
    measurable_snd.prodMk <| Measure.measurable_dirac.comp (measurable_const.prodMk measurable_fst)

private abbrev coverSet (E : Type*) {M : Type*} [NormedAddCommGroup E] [MeasurableSpace M]
    (ν : Measure M) [SigmaFinite ν] (n : ℕ) : Set (E × M) :=
  Metric.closedBall (0 : E) (n : ℝ) ×ˢ spanningSets ν n

private lemma measurableSet_coverSet (E : Type*) {M : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace M] (ν : Measure M) [SigmaFinite ν]
    (n : ℕ) : MeasurableSet (coverSet E ν n) :=
  measurableSet_closedBall.prod (measurableSet_spanningSets ν n)

private lemma iUnion_coverSet (E : Type*) {M : Type*} [NormedAddCommGroup E] [MeasurableSpace M]
    (ν : Measure M) [SigmaFinite ν] : ⋃ n, coverSet E ν n = univ :=
  eq_univ_iff_forall.mpr fun ⟨x, m⟩ ↦ mem_iUnion.mpr <| let ⟨n₁, hn₁⟩ := exists_nat_ge ‖x‖
    let ⟨n₂, hn₂⟩ := mem_iUnion.mp ((iUnion_spanningSets ν).symm ▸ mem_univ m)
    ⟨max n₁ n₂, Metric.mem_closedBall.mpr ((dist_zero_right x).symm ▸ hn₁.trans (Nat.cast_le.mpr
      (le_max_left _ _))), monotone_spanningSets ν (le_max_right _ _) hn₂⟩

private def goodConfigs (E : Type*) {M : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace M] (ν : Measure M) [SigmaFinite ν] : Set (Measure (E × M)) :=
  {μ | ∀ n : ℕ, μ (coverSet E ν n) < ∞}
section SafeShift
variable {E M : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace M]
private lemma measurableSet_goodConfigs [OpensMeasurableSpace E] (ν : Measure M) [SigmaFinite ν] :
    MeasurableSet (goodConfigs E ν) :=
  (show goodConfigs E ν = ⋂ n : ℕ, {μ | μ (coverSet E ν n) < ∞} by ext; simp [goodConfigs]) ▸
    MeasurableSet.iInter fun n ↦ measurableSet_lt
      (Measure.measurable_coe (measurableSet_coverSet E ν n)) measurable_const

private lemma markedShift_mem_goodConfigs [BorelSpace E] {ν : Measure M} [SigmaFinite ν]
    {μ : Measure (E × M)} (hμ : μ ∈ goodConfigs E ν) (x : E) : μ.markedShift x ∈ goodConfigs E ν :=
  fun n ↦ let ⟨k₀, _⟩ := exists_nat_ge (‖x‖ + (n : ℝ))
    (Measure.markedShift_apply (μ := μ) x _).symm ▸ (measure_mono fun ⟨y, m⟩ ⟨hy, hm⟩ ↦ by
      simp only [coverSet, mem_prod, Metric.mem_closedBall, dist_zero_right] at hy hm ⊢
      exact ⟨(norm_add_le (y - x) x).trans' (by rw [sub_add_cancel]) |>.trans
        (by linarith [show (k₀ : ℝ) ≤ max n k₀ from Nat.cast_le.mpr (le_max_right n k₀)]),
        monotone_spanningSets ν (le_max_left n k₀) hm⟩).trans_lt (hμ (max n k₀))

private lemma ae_mem_goodConfigs_poissonLaw_prod [OpensMeasurableSpace E] [ProperSpace E]
    {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ] {ν : Measure M} [SigmaFinite ν] :
    ∀ᵐ μ ∂(Λ.prod ν).poissonLaw, μ ∈ goodConfigs E ν :=
  ae_all_iff.mpr fun n ↦ (isPoissonRandomMeasure_poissonLaw (Λ.prod ν)).ae_lt_top
    (measurableSet_coverSet E ν n) (by
      rw [coverSet, Measure.prod_prod]
      exact ENNReal.mul_lt_top (isCompact_closedBall 0 n).measure_lt_top
        (measure_spanningSets_lt_top ν n))

private def safeMarkedShift (ν : Measure M) [SigmaFinite ν] (x : E) (μ : Measure (E × M)) :
    Measure (E × M) := by classical exact if μ ∈ goodConfigs E ν then μ.markedShift x else μ

private lemma safeMarkedShift_eq (ν : Measure M) [SigmaFinite ν] {μ : Measure (E × M)}
    (hμ : μ ∈ goodConfigs E ν) (x : E) : safeMarkedShift ν x μ = μ.markedShift x := by
  simp [safeMarkedShift, hμ]

private lemma measurable_safeMarkedShift [ProperSpace E] [BorelSpace E] (ν : Measure M)
    [SigmaFinite ν] : Measurable (Function.uncurry (safeMarkedShift (E := E) ν)) := by
  classical
  let tr : E × Measure (E × M) → Measure (E × M) := {q : E × Measure (E × M) | ∀ n,
    q.2 (coverSet E ν n) < ∞}.indicator fun q ↦ q.2.markedShift q.1
  have htr : Measurable tr := by
    simpa only [tr, Measure.restrict_univ, Measure.markedShift_def] using
      Measure.measurable_indicator_cover_map (measurableSet_coverSet E ν) (iUnion_coverSet E ν)
        MeasurableSet.univ measurable_snd (ψ_trunc := fun (p : E × Measure (E × M)) z ↦
          (z.1 - p.1, z.2)) (((measurable_fst.comp measurable_snd).sub
            (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd))
        fun _ _ _ ↦ rfl
  have heq : (fun q : E × Measure (E × M) ↦ if q.2 ∈ goodConfigs E ν then tr q else q.2) =
      Function.uncurry (safeMarkedShift (E := E) ν) := funext fun ⟨_, μ⟩ ↦ by
    dsimp only [Function.uncurry, safeMarkedShift]; split_ifs with hg
    · exact indicator_of_mem hg _
    · rfl
  exact heq ▸ Measurable.ite
    ((measurableSet_goodConfigs ν).preimage measurable_snd) htr measurable_snd

private lemma mp_markedShift [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ] [Λ.IsAddRightInvariant] {ν : Measure M}
    [SigmaFinite ν] (x : E) :
    MeasurePreserving (Measure.markedShift x) (Λ.prod ν).poissonLaw (Λ.prod ν).poissonLaw :=
  ⟨Measure.measurable_markedShift x,
    isStationaryMarkedMeasureLaw_iff.mp (isStationaryMarkedMeasureLaw_poissonLaw_prod Λ ν) x⟩

private lemma isMeasurePreservingAddAction_safeMarkedShift [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    [Λ.IsAddRightInvariant] {ν : Measure M} [SigmaFinite ν] :
    IsMeasurePreservingAddAction (safeMarkedShift (E := E) ν) (Λ.prod ν).poissonLaw :=
  ⟨fun μ ↦ by by_cases hμ : μ ∈ goodConfigs E ν <;> simp [safeMarkedShift, hμ],
    fun x y μ ↦ by by_cases hμ : μ ∈ goodConfigs E ν <;> simp [safeMarkedShift, hμ,
      markedShift_mem_goodConfigs, Measure.markedShift_markedShift, add_comm x y],
    measurable_safeMarkedShift ν, fun x ↦ ⟨(measurable_safeMarkedShift (E := E) ν).comp
      (measurable_const.prodMk measurable_id), (Measure.map_congr
      (ae_mem_goodConfigs_poissonLaw_prod.mono fun μ hμ ↦ safeMarkedShift_eq ν hμ x)).trans
      (mp_markedShift x).map_eq⟩⟩

private lemma isErgodicAddAction_safeMarkedShift [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [Nontrivial E] {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    [Λ.IsAddRightInvariant] {ν : Measure M} [SigmaFinite ν] :
    IsErgodicAddAction (safeMarkedShift (E := E) ν) (Λ.prod ν).poissonLaw :=
  isErgodicAddAction_iff_prob.mpr fun _ ⟨hS, hinv⟩ ↦
    poissonLaw_prod_eq_zero_or_one_of_markedShift_invariant (Λ := Λ) (ν := ν) hS fun x ↦
      measure_mono_null (fun μ hμ ↦ (em (μ ∈ goodConfigs E ν)).elim (fun hg ↦ Or.inr (by
        simpa only [mem_symmDiff, mem_preimage, safeMarkedShift_eq ν hg] using hμ)) Or.inl)
        (measure_union_null (ae_iff.mp ae_mem_goodConfigs_poissonLaw_prod) (hinv x))
end SafeShift
private abbrev setLIntegralMarkedShift {E M : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace M] (W : Set E) (f : M × Measure (E × M) → ℝ≥0∞) (μ : Measure (E × M)) :
    ℝ≥0∞ := ∫⁻ p in W ×ˢ (univ : Set M), f (p.2, μ.markedShift p.1) ∂μ

private def smearedObsMeas {E M : Type*} [NormedAddCommGroup E] [MeasureSpace E] [MeasurableSpace M]
    (ν : Measure M) [SigmaFinite ν] (f : M × Measure (E × M) → ℝ≥0∞) (μ : Measure (E × M)) :
    ℝ≥0∞ := (volume (unitBall E))⁻¹ * ∑' k : ℕ, {μ : Measure (E × M) |
  μ (unitBall E ×ˢ disjointed (spanningSets ν) k) < ∞}.indicator (fun μ ↦ ∫⁻ p in
    unitBall E ×ˢ disjointed (spanningSets ν) k, f (p.2, safeMarkedShift ν p.1 μ) ∂μ) μ

private lemma measurable_smearedObsMeas {E M : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [MeasurableSpace M] (ν : Measure M) [SigmaFinite ν]
    {f : M × Measure (E × M) → ℝ≥0∞} (hf : Measurable f) : Measurable (smearedObsMeas ν f) :=
  (Measurable.tsum fun k ↦ Measure.measurable_indicator_lt_top_setLIntegral
    (measurableSet_closedBall.prod (MeasurableSet.disjointed (measurableSet_spanningSets ν) k))
    (hf.comp ((measurable_snd.comp measurable_fst).prodMk ((measurable_safeMarkedShift ν).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))).const_mul _

private lemma smearedObsMeas_eq {E M : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace M] (ν : Measure M) [SigmaFinite ν]
    (f : M × Measure (E × M) → ℝ≥0∞) {μ : Measure (E × M)} (hμ : μ ∈ goodConfigs E ν) :
    smearedObsMeas ν f μ = (volume (unitBall E))⁻¹ * setLIntegralMarkedShift (unitBall E) f μ := by
  have hm (k : ℕ) := measurableSet_closedBall (x := (0 : E)) (ε := 1) |>.prod
    (MeasurableSet.disjointed (measurableSet_spanningSets ν) k)
  have hterm (k : ℕ) : {μ : Measure (E × M) | μ (unitBall E ×ˢ disjointed (spanningSets ν) k) <
      ∞}.indicator (fun μ ↦ ∫⁻ p in unitBall E ×ˢ disjointed (spanningSets ν) k,
        f (p.2, safeMarkedShift ν p.1 μ) ∂μ) μ =
      ∫⁻ p in unitBall E ×ˢ disjointed (spanningSets ν) k, f (p.2, μ.markedShift p.1) ∂μ := by
    rw [indicator_of_mem ((measure_mono (Set.prod_mono (Metric.closedBall_subset_closedBall
      (by norm_cast; exact le_max_left 1 k)) ((disjointed_subset _ _).trans
        (monotone_spanningSets ν (le_max_right 1 k))))).trans_lt (hμ (max 1 k)))]
    exact setLIntegral_congr_fun (hm k) fun _ _ ↦ by rw [safeMarkedShift_eq ν hμ]
  rw [smearedObsMeas, tsum_congr hterm, ← lintegral_iUnion hm fun _ _ hij ↦ Set.disjoint_left.mpr
    fun _ h1 h2 ↦ Set.disjoint_left.mp (disjoint_disjointed (spanningSets ν) hij) h1.2 h2.2,
    ← prod_iUnion, iUnion_disjointed, iUnion_spanningSets]
section PoissonErgodicBody
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
private lemma lintegral_set_smearedObsMeas {ν : Measure M} [SigmaFinite ν]
    {f : M × Measure (E × M) → ℝ≥0∞} (hf : Measurable f) {μ : Measure (E × M)}
    (hμ : μ ∈ goodConfigs E ν) {W : Set E} :
    ∫⁻ y in W, smearedObsMeas ν f (safeMarkedShift ν y μ) ∂volume = (volume (unitBall E))⁻¹ *
      ∫⁻ p, f (p.2, μ.markedShift p.1) * volume (W ∩ Metric.closedBall p.1 1) ∂μ := by
  have : SigmaFinite μ := ⟨⟨⟨coverSet E ν, fun _ ↦ trivial, hμ, iUnion_coverSet E ν⟩⟩⟩
  let K (y : E) (p : E × M) :=
    (unitBall E).indicator (fun _ ↦ f (p.2, safeMarkedShift ν p.1 μ)) (p.1 - y)
  have hK : Measurable (Function.uncurry K) := (hf.comp ((measurable_snd.comp measurable_snd).prodMk
    ((measurable_safeMarkedShift ν).comp ((measurable_fst.comp measurable_snd).prodMk
      measurable_const)))).indicator (measurableSet_closedBall.preimage
        ((measurable_fst.comp measurable_snd).sub measurable_fst))
  have hrow (y : E) : smearedObsMeas ν f (safeMarkedShift ν y μ) =
      (volume (unitBall E))⁻¹ * ∫⁻ p, K y p ∂μ := by
    have hq_m : Measurable ((unitBall E ×ˢ (univ : Set M)).indicator fun q : E × M ↦
        f (q.2, safeMarkedShift ν (y + q.1) μ)) := (hf.comp (measurable_snd.prodMk
      ((measurable_safeMarkedShift ν).comp (((measurable_const (a := y)).add
        measurable_fst).prodMk measurable_const)))).indicator
        (measurableSet_closedBall.prod MeasurableSet.univ)
    have heq : (fun p : E × M ↦ (unitBall E ×ˢ (univ : Set M)).indicator (fun q ↦
        f (q.2, (μ.markedShift y).markedShift q.1)) p) = (unitBall E ×ˢ (univ : Set M)).indicator
        fun q ↦ f (q.2, safeMarkedShift ν (y + q.1) μ) := funext fun p ↦ by
      by_cases hp : p ∈ unitBall E ×ˢ (univ : Set M) <;>
        simp [hp, Measure.markedShift_markedShift, safeMarkedShift_eq ν hμ]
    rw [safeMarkedShift_eq ν hμ y, smearedObsMeas_eq ν f (markedShift_mem_goodConfigs hμ y),
      setLIntegralMarkedShift, ← lintegral_indicator (measurableSet_closedBall.prod
        MeasurableSet.univ), heq, Measure.lintegral_markedShift y μ hq_m]
    exact congrArg _ (lintegral_congr fun p ↦ by
      by_cases hp : p.1 - y ∈ unitBall E <;> simp [K, hp, mem_prod, safeMarkedShift_eq ν hμ])
  simp_rw [hrow]; rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr unitBall_vol_pos.ne'),
    lintegral_lintegral_swap (f := K) hK.aemeasurable]
  refine congrArg _ (lintegral_congr fun p ↦ ?_)
  have hcol : (fun y : E ↦ K y p) =
      (Metric.closedBall p.1 1).indicator (fun _ ↦ f (p.2, μ.markedShift p.1)) := funext fun y ↦ by
    have hm : p.1 - y ∈ unitBall E ↔ y ∈ Metric.closedBall p.1 1 := by
      simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_cases hy : y ∈ Metric.closedBall p.1 1 <;> simp [K, hy, hm, safeMarkedShift_eq ν hμ]
  rw [hcol, setLIntegral_indicator measurableSet_closedBall, setLIntegral_const, inter_comm]

private lemma lintegral_smearedObsMeas_bounds {ν : Measure M} [SigmaFinite ν]
    {f : M × Measure (E × M) → ℝ≥0∞} (hf : Measurable f) {μ : Measure (E × M)}
    (hμ : μ ∈ goodConfigs E ν) {W : Set E} (hWc : IsCompact W) :
    (∫⁻ y in {y : E | Metric.closedBall y 1 ⊆ W}, smearedObsMeas ν f (safeMarkedShift ν y μ)
      ∂volume ≤ setLIntegralMarkedShift W f μ) ∧ (setLIntegralMarkedShift W f μ ≤
      ∫⁻ y in W + unitBall E, smearedObsMeas ν f (safeMarkedShift ν y μ) ∂volume) := by
  have hvol (x : E) : volume (Metric.closedBall x 1) = volume (unitBall E) := (show
    Metric.closedBall x 1 = x +ᵥ unitBall E by ext; simp [Metric.mem_closedBall, dist_eq_norm,
    sub_eq_neg_add]) ▸ measure_vadd volume x _
  have hset : setLIntegralMarkedShift W f μ = (volume (unitBall E))⁻¹ * ∫⁻ p,
      (W ×ˢ (univ : Set M)).indicator (fun p ↦ f (p.2, μ.markedShift p.1) *
        volume (Metric.closedBall p.1 1)) p ∂μ := by
    rw [setLIntegralMarkedShift, ← lintegral_indicator (hWc.isClosed.measurableSet.prod
      MeasurableSet.univ), ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr unitBall_vol_pos.ne')]
    refine lintegral_congr fun p ↦ ?_; by_cases hp : p ∈ W ×ˢ (univ : Set M)
    · simp [hp, hvol, mul_left_comm, ENNReal.inv_mul_cancel unitBall_vol_pos.ne'
        (isCompact_closedBall (0 : E) 1).measure_lt_top.ne]
    · simp [hp]
  rw [lintegral_set_smearedObsMeas hf hμ, lintegral_set_smearedObsMeas hf hμ, hset]
  refine ⟨mul_le_mul_of_nonneg_left (lintegral_mono fun p ↦ ?_) (by simp),
    mul_le_mul_of_nonneg_left (lintegral_mono fun p ↦ ?_) (by simp)⟩ <;> by_cases hp : p.1 ∈ W
  · simp [hp, mul_le_mul_of_nonneg_left (measure_mono inter_subset_right)]
  · simp [hp, show {y : E | Metric.closedBall y 1 ⊆ W} ∩ Metric.closedBall p.1 1 = ∅ from
      eq_empty_of_forall_notMem fun _ hy ↦ hp (hy.1 (by simpa [Metric.mem_closedBall, dist_comm]
        using hy.2))]
  · have hsub : (W + unitBall E) ∩ Metric.closedBall p.1 1 = Metric.closedBall p.1 1 :=
      inter_eq_self_of_subset_right fun y hy ↦ ⟨p.1, hp, y - p.1,
        by simpa [Metric.mem_closedBall, dist_eq_norm] using hy, add_sub_cancel p.1 y⟩
    simp [hp, hsub]
  · simp [hp]

private lemma lintegral_smearedObsMeas_poissonLaw_prod {Λ : Measure E}
    [IsFiniteMeasureOnCompacts Λ] [Λ.IsAddRightInvariant] {ν : Measure M} [SigmaFinite ν]
    {f : M × Measure (E × M) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ μ, smearedObsMeas ν f μ ∂(Λ.prod ν).poissonLaw = (Λ (unitBall E) / volume (unitBall E)) *
      ∫⁻ m, ∫⁻ η, f (m, η + Measure.dirac (0, m)) ∂(Λ.prod ν).poissonLaw ∂ν := by
  let Q := (Λ.prod ν).poissonLaw; have hae := ae_mem_goodConfigs_poissonLaw_prod (Λ := Λ) (ν := ν)
  let g (q : (E × M) × Measure (E × M)) :=
    (unitBall E).indicator (fun _ ↦ f (q.1.2, safeMarkedShift ν q.1.1 q.2)) q.1.1
  have hg : Measurable g := (hf.comp ((measurable_snd.comp measurable_fst).prodMk
    ((measurable_safeMarkedShift ν).comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)))).indicator (measurableSet_closedBall.preimage
        (measurable_fst.comp measurable_fst))
  have hL : ∫⁻ μ, smearedObsMeas ν f μ ∂Q =
      (volume (unitBall E))⁻¹ * ∫⁻ μ, ∫⁻ p, g (p, μ) ∂μ ∂Q := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr unitBall_vol_pos.ne')]
    exact lintegral_congr_ae (hae.mono fun μ hμ ↦ by
      rw [smearedObsMeas_eq ν f hμ, setLIntegralMarkedShift, ← lintegral_indicator
        (measurableSet_closedBall.prod MeasurableSet.univ)]
      exact congrArg _ (lintegral_congr fun p ↦ by
        by_cases hp : p.1 ∈ unitBall E <;> simp [g, hp, safeMarkedShift_eq ν hμ]))
  have hR_pt (p : E × M) : ∫⁻ μ, g (p, μ + Measure.dirac p) ∂Q =
      (unitBall E).indicator (fun _ ↦ ∫⁻ η, f (p.2, η + Measure.dirac (0, p.2)) ∂Q) p.1 := by
    rcases p with ⟨x, m⟩; by_cases hp : x ∈ unitBall E
    · rw [indicator_of_mem hp, lintegral_congr_ae (hae.mono fun μ hμ ↦ (by
        have hg_d : μ + Measure.dirac (x, m) ∈ goodConfigs E ν := fun n ↦ ENNReal.add_lt_top.mpr
          ⟨hμ n, (measure_mono (subset_univ _)).trans_lt (by simp)⟩
        simp [g, hp, safeMarkedShift_eq ν hg_d] :
          g ((x, m), μ + Measure.dirac (x, m)) = f (m, μ.markedShift x + Measure.dirac (0, m))))]
      exact (mp_markedShift x).lintegral_comp
        (hf.comp (measurable_const.prodMk (measurable_id.add measurable_const)))
    · simp [g, hp]
  have hH_m : Measurable fun p : E × M ↦ ∫⁻ η, f (p.2, η + Measure.dirac (0, p.2)) ∂Q :=
    ((measurable_insertZero hf).lintegral_prod_right' (ν := Q)).comp measurable_snd
  have hind_eq : (fun p : E × M ↦ (unitBall E).indicator (fun _ ↦ ∫⁻ η, f (p.2, η + Measure.dirac
      (0, p.2)) ∂Q) p.1) = (unitBall E ×ˢ (univ : Set M)).indicator (fun p : E × M ↦ ∫⁻ η,
      f (p.2, η + Measure.dirac (0, p.2)) ∂Q) := funext fun p ↦ by
    by_cases hp : p.1 ∈ unitBall E <;> simp [hp]
  have hmecke : ∫⁻ μ, ∫⁻ p, g (p, μ) ∂μ ∂Q =
      ∫⁻ p, ∫⁻ μ, g (p, μ + Measure.dirac p) ∂Q ∂Λ.prod ν :=
    (isPoissonRandomMeasure_poissonLaw (Λ.prod ν)).lintegral_mecke hg
  rw [hL, hmecke]; simp_rw [hR_pt]
  rw [hind_eq, lintegral_indicator (measurableSet_closedBall.prod MeasurableSet.univ),
    ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hH_m.aemeasurable]
  simp only [setLIntegral_const, div_eq_mul_inv, unitBall]; ring

private lemma ae_lintegral_smearedObsMeas_lt_top {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    [Λ.IsAddRightInvariant] {ν : Measure M} [SigmaFinite ν] {W : ℕ → Set E}
    (hW : ∀ n, IsCompact (W n)) {f : M × Measure (E × M) → ℝ≥0∞} (hf : Measurable f)
    (hI : (Λ (unitBall E) / volume (unitBall E)) *
      ∫⁻ m, ∫⁻ η, f (m, η + Measure.dirac (0, m)) ∂(Λ.prod ν).poissonLaw ∂ν < ∞) :
    ∀ᵐ μ ∂(Λ.prod ν).poissonLaw,
      ∀ n : ℕ, ∫⁻ y in W n + unitBall E, smearedObsMeas ν f (safeMarkedShift ν y μ) ∂volume < ∞ :=
  ae_all_iff.mpr fun n ↦ by
    have hm_j : Measurable fun q : Measure (E × M) × E ↦
        smearedObsMeas ν f (safeMarkedShift ν q.2 q.1) :=
      (measurable_smearedObsMeas ν hf).comp ((measurable_safeMarkedShift ν).comp measurable_swap)
    have hton : ∫⁻ μ, ∫⁻ y in W n + unitBall E, smearedObsMeas ν f (safeMarkedShift ν y μ)
        ∂volume ∂(Λ.prod ν).poissonLaw = volume (W n + unitBall E) * ((Λ (unitBall E) / volume
        (unitBall E)) * ∫⁻ m, ∫⁻ η, f (m, η + Measure.dirac (0, m)) ∂(Λ.prod ν).poissonLaw ∂ν) :=
      by rw [lintegral_lintegral_swap hm_j.aemeasurable]; simp_rw [fun y : E ↦
        (((isMeasurePreservingAddAction_safeMarkedShift (E := E) (M := M) (Λ := Λ)
        (ν := ν)).measurePreserving y).lintegral_comp (measurable_smearedObsMeas ν hf)).trans
        (lintegral_smearedObsMeas_poissonLaw_prod hf), setLIntegral_const, mul_comm]
    exact ae_lt_top (Measurable.lintegral_prod_right' hm_j)
      (hton ▸ ENNReal.mul_ne_top ((hW n).add (isCompact_closedBall 0 1)).measure_lt_top.ne hI.ne)

private lemma ratio_mul_spatialBirkhoffAvg_smeared (ν : Measure M) [SigmaFinite ν]
    {f : M × Measure (E × M) → ℝ≥0∞} (hf : Measurable f) (W V : Set E) (μ : Measure (E × M))
    (hWp : volume.real W ≠ 0) (hVp : volume.real V ≠ 0)
    (hfin : ∫⁻ y in V, smearedObsMeas ν f (safeMarkedShift ν y μ) ∂volume < ∞) :
    (volume.real V / volume.real W) * spatialBirkhoffAvg V (safeMarkedShift ν)
        (fun η ↦ (smearedObsMeas ν f η).toReal) μ =
      ((volume W)⁻¹ * ∫⁻ y in V, smearedObsMeas ν f (safeMarkedShift ν y μ) ∂volume).toReal := by
  have hm_y : Measurable fun y : E ↦ smearedObsMeas ν f (safeMarkedShift ν y μ) :=
    (measurable_smearedObsMeas ν hf).comp
      ((measurable_safeMarkedShift ν).comp (measurable_id.prodMk measurable_const))
  rw [spatialBirkhoffAvg_def, setAverage_eq, smul_eq_mul, integral_toReal hm_y.aemeasurable
    (ae_lt_top hm_y hfin.ne), ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def]
  field_simp [hWp, hVp]

private theorem tendsto_spatialAvg_markedShift_poissonLaw_ennreal_of_lt_top [Nontrivial E]
    {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ] [Λ.IsAddRightInvariant] {ν : Measure M}
    [SigmaFinite ν] {W : ℕ → Set E} (hW : Convex.IsAveragingSeq W)
    {f : M × Measure (E × M) → ℝ≥0∞} (hf : Measurable f)
    (hI : (Λ (unitBall E) / volume (unitBall E)) *
      ∫⁻ m, ∫⁻ η, f (m, η + Measure.dirac (0, m)) ∂(Λ.prod ν).poissonLaw ∂ν < ∞) :
    ∀ᵐ μ ∂(Λ.prod ν).poissonLaw,
      Tendsto (fun n ↦ (volume (W n))⁻¹ * setLIntegralMarkedShift (W n) f μ) atTop
        (𝓝 ((Λ (unitBall E) / volume (unitBall E)) *
          ∫⁻ m, ∫⁻ η, f (m, η + Measure.dirac (0, m)) ∂(Λ.prod ν).poissonLaw ∂ν)) := by
  let Q := (Λ.prod ν).poissonLaw; let hm_sm := measurable_smearedObsMeas ν hf
  let I := (Λ (unitBall E) / volume (unitBall E)) *
    ∫⁻ m, ∫⁻ η, f (m, η + Measure.dirac (0, m)) ∂Q ∂ν
  have hmp := isMeasurePreservingAddAction_safeMarkedShift (E := E) (M := M) (Λ := Λ) (ν := ν)
  have herg := isErgodicAddAction_safeMarkedShift (E := E) (M := M) (Λ := Λ) (ν := ν)
  let g (μ : Measure (E × M)) := (smearedObsMeas ν f μ).toReal
  have hI_eq : ∫⁻ μ, smearedObsMeas ν f μ ∂Q = I := lintegral_smearedObsMeas_poissonLaw_prod hf
  have hI_m : ∫⁻ μ, smearedObsMeas ν f μ ∂Q < ∞ := hI_eq.symm ▸ hI
  have hg_int : Integrable g Q := ⟨hm_sm.ennreal_toReal.aestronglyMeasurable, (lintegral_mono
    fun _ ↦ (Real.eNorm_eq_ofReal_abs _ ▸ abs_of_nonneg ENNReal.toReal_nonneg ▸
      ENNReal.ofReal_toReal_le)).trans_lt hI_m⟩
  have hg_mean : ∫ μ, g μ ∂Q = I.toReal :=
    hI_eq ▸ integral_toReal hm_sm.aemeasurable (ae_lt_top hm_sm hI_m.ne)
  let Wdil (n : ℕ) := W n + unitBall E; have hWdil := hW.add_closedBall zero_le_one
  obtain ⟨N₀, hWer, hWer_body⟩ := hW.eroded_shift zero_le_one
  let Wer (k : ℕ) := {y : E | Metric.closedBall y 1 ⊆ W (k + N₀)}
  filter_upwards [ae_mem_goodConfigs_poissonLaw_prod, ae_lintegral_smearedObsMeas_lt_top (Λ := Λ)
    (ν := ν) hW.isCompact hf hI, hWdil.ae_tendsto_spatialBirkhoffAvg_integral hmp herg hg_int,
    hWer.ae_tendsto_spatialBirkhoffAvg_integral hmp herg hg_int] with μ hμ hfin_μ hdil_μ her_μ
  rw [hg_mean] at hdil_μ her_μ; have hbnd := fun n ↦ lintegral_smearedObsMeas_bounds hf hμ
    (hW.isCompact n)
  let F (n : ℕ) := (volume (W n))⁻¹ * setLIntegralMarkedShift (W n) f μ
  have hsand : ∀ᶠ k in atTop, (volume.real (Wer k) / volume.real (W (k + N₀))) *
      spatialBirkhoffAvg (Wer k) (safeMarkedShift ν) g μ ≤ (F (k + N₀)).toReal ∧
      (F (k + N₀)).toReal ≤ (volume.real (Wdil (k + N₀)) / volume.real (W (k + N₀))) *
        spatialBirkhoffAvg (Wdil (k + N₀)) (safeMarkedShift ν) g μ := by
    filter_upwards [(tendsto_add_atTop_nat N₀).eventually hW.volumeReal_pos,
      (tendsto_add_atTop_nat N₀).eventually hWdil.volume_pos,
      (tendsto_add_atTop_nat N₀).eventually hW.volume_pos] with k hWp hWdn hW0
    have hfin_W := (hbnd (k + N₀)).2.trans_lt (hfin_μ _)
    rw [ratio_mul_spatialBirkhoffAvg_smeared ν hf _ _ μ hWp.ne' (hWer_body k).volumeReal_pos.ne'
      ((hbnd _).1.trans_lt hfin_W), ratio_mul_spatialBirkhoffAvg_smeared ν hf _ _ μ hWp.ne'
      (ENNReal.toReal_pos hWdn.ne' (hWdil.volume_ne_top _)).ne' (hfin_μ _)]
    exact ⟨ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hW0.ne') hfin_W.ne)
      (mul_le_mul_of_nonneg_left (hbnd _).1 (by simp)), ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr hW0.ne') (hfin_μ _).ne) (mul_le_mul_of_nonneg_left (hbnd _).2
      (by simp))⟩
  have ht := ENNReal.tendsto_ofReal ((tendsto_add_atTop_iff_nat N₀ (f := fun n ↦ (F n).toReal)).mp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa [Wer, Function.comp_def, one_mul] using
      ((hW.tendsto_volumeReal_eroded_ratio zero_le_one).comp (tendsto_add_atTop_nat N₀)).mul her_μ)
      (by simpa [Wdil, unitBall, Function.comp_def, one_mul] using
        (((hW.tendsto_volumeReal_add_closedBall_ratio zero_le_one).mul hdil_μ).comp
          (tendsto_add_atTop_nat N₀))) (hsand.mono fun _ h ↦ h.1) (hsand.mono fun _ h ↦ h.2)))
  exact (ENNReal.ofReal_toReal hI.ne ▸ ht).congr' (hW.volume_pos.mono fun n hWn ↦
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hWn.ne')
      ((hbnd n).2.trans_lt (hfin_μ n)).ne))

/-- **Daley–Vere-Jones Proposition 13.4.I (nonnegative `ℝ≥0∞` form, Poisson law)**: for any
convex averaging sequence `W` on `E`, locally finite translation-invariant `Λ`, `SigmaFinite`
mark measure `ν`, and measurable `f : M × Measure (E × M) → ℝ≥0∞`, the spatial average
converges `(Λ.prod ν).poissonLaw`-a.e. -/
theorem ae_tendsto_spatialAvg_markedShift_poissonLaw_ennreal [Nontrivial E] {Λ : Measure E}
    [IsFiniteMeasureOnCompacts Λ] [Λ.IsAddRightInvariant] {ν : Measure M} [SigmaFinite ν]
    {W : ℕ → Set E} (hW : Convex.IsAveragingSeq W) {f : M × Measure (E × M) → ℝ≥0∞}
    (hf : Measurable f) :
    ∀ᵐ μ ∂(Λ.prod ν).poissonLaw,
      Tendsto (fun n ↦ (volume (W n))⁻¹ *
        ∫⁻ p in W n ×ˢ (univ : Set M), f (p.2, μ.markedShift p.1) ∂μ) atTop
        (𝓝 ((Λ (Metric.closedBall (0 : E) 1) / volume (Metric.closedBall (0 : E) 1)) *
          ∫⁻ m, ∫⁻ η, f (m, η + Measure.dirac (0, m)) ∂(Λ.prod ν).poissonLaw ∂ν)) := by
  let Q := (Λ.prod ν).poissonLaw
  let I := (Λ (unitBall E) / volume (unitBall E)) *
    ∫⁻ m, ∫⁻ η, f (m, η + Measure.dirac (0, m)) ∂Q ∂ν
  by_cases hI : I < ∞; · exact tendsto_spatialAvg_markedShift_poissonLaw_ennreal_of_lt_top hW hf hI
  let fK (K : ℕ) (q : M × Measure (E × M)) :=
    (spanningSets ν K).indicator (fun _ ↦ min (f q) (K : ℝ≥0∞)) q.1
  have hfK_m (K : ℕ) : Measurable (fK K) :=
    (hf.min measurable_const).indicator ((measurableSet_spanningSets ν K).preimage measurable_fst)
  have hfK_fin (K : ℕ) : (Λ (unitBall E) / volume (unitBall E)) *
      ∫⁻ m, ∫⁻ η, fK K (m, η + Measure.dirac (0, m)) ∂Q ∂ν < ∞ := ENNReal.mul_lt_top
    (ENNReal.div_lt_top (isCompact_closedBall (0 : E) 1).measure_lt_top.ne unitBall_vol_pos.ne')
    ((lintegral_mono (g := (spanningSets ν K).indicator (fun _ ↦ (K : ℝ≥0∞))) fun m ↦ by
      by_cases hm : m ∈ spanningSets ν K
      · simpa [fK, hm] using (lintegral_mono fun _ ↦ min_le_right _ _).trans_eq (by simp)
      · simp [fK, hm]).trans_lt <| by
        rw [lintegral_indicator (measurableSet_spanningSets ν K), setLIntegral_const]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top K) (measure_spanningSets_lt_top ν K))
  let F_K (K : ℕ) (z : M × Measure (E × M)) := fK K (z.1, z.2 + Measure.dirac (0, z.1))
  have hsup_I : ⨆ K : ℕ, (Λ (unitBall E) / volume (unitBall E)) *
      ∫⁻ m, ∫⁻ η, fK K (m, η + Measure.dirac (0, m)) ∂Q ∂ν = ∞ := by
    have hmono : Monotone F_K := fun i j hij z ↦ by
      by_cases hm : z.1 ∈ spanningSets ν i
      · simp only [F_K, fK, hm, indicator_of_mem, monotone_spanningSets ν hij hm]
        exact min_le_min_left _ (Nat.cast_le.mpr hij)
      · simp [F_K, fK, hm]
    have hsupF : (fun z ↦ ⨆ K, F_K K z) = fun z ↦ f (z.1, z.2 + Measure.dirac (0, z.1)) :=
      funext fun ⟨m, η⟩ ↦ le_antisymm (iSup_le fun K ↦ by by_cases hm : m ∈ spanningSets ν K <;>
        simp [F_K, fK, hm]) (le_of_forall_lt fun b hb ↦ by
          obtain ⟨K₀, hK₀⟩ := mem_iUnion.mp (iUnion_spanningSets ν ▸ mem_univ m)
          obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hb.ne_top
          exact (lt_min hb hK).trans_le (le_iSup_of_le (max K K₀) <| by
            simp only [F_K, fK, monotone_spanningSets ν (le_max_right K K₀) hK₀, indicator_of_mem]
            exact min_le_min_left _ (Nat.cast_le.mpr (le_max_left K K₀))))
    rw [show (fun K : ℕ ↦ (Λ (unitBall E) / volume (unitBall E)) * ∫⁻ m, ∫⁻ η, fK K (m, η +
          Measure.dirac (0, m)) ∂Q ∂ν) = fun K ↦ (Λ (unitBall E) / volume (unitBall E)) *
          ∫⁻ z, F_K K z ∂ν.prod Q from funext fun K ↦ congrArg _ (lintegral_prod _
          (measurable_insertZero (hfK_m K)).aemeasurable).symm, ← ENNReal.mul_iSup,
      ← lintegral_iSup (fun K ↦ measurable_insertZero (hfK_m K)) hmono, hsupF,
      lintegral_prod _ (measurable_insertZero hf).aemeasurable]
    exact eq_top_iff.mpr (not_lt.mp hI)
  filter_upwards [ae_all_iff.mpr fun K ↦
    tendsto_spatialAvg_markedShift_poissonLaw_ennreal_of_lt_top hW (hfK_m K) (hfK_fin K)] with μ hμ
  change Tendsto (fun n ↦ (volume (W n))⁻¹ * setLIntegralMarkedShift (W n) f μ) atTop (𝓝 I)
  rw [eq_top_iff.mpr (not_lt.mp hI), ENNReal.tendsto_nhds_top_iff_nnreal]; intro b
  obtain ⟨K, hK⟩ := lt_iSup_iff.mp (hsup_I ▸ (ENNReal.coe_lt_top : (b : ℝ≥0∞) < ∞))
  filter_upwards [(hμ K).eventually (eventually_gt_nhds hK)] with n hn
  refine hn.trans_le (mul_le_mul_of_nonneg_left (lintegral_mono fun p ↦ ?_) (by positivity))
  by_cases hp : p.2 ∈ spanningSets ν K <;> simp [fK, hp]

/-- **Matthes–Mecke marked Palm measure equivalence** for product-marked Poisson random measures
with `SigmaFinite` mark measure `ν`. -/
theorem lintegral_markedPalmMeasure_poissonLaw_prod {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    [Λ.IsAddRightInvariant] {ν : Measure M} [SigmaFinite ν]
    {f : M × Measure (E × M) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂markedPalmMeasure (Λ.prod ν).poissonLaw id volume (Metric.closedBall (0 : E) 1) =
      (Λ (Metric.closedBall (0 : E) 1) / volume (Metric.closedBall (0 : E) 1)) *
        ∫⁻ m, ∫⁻ η, f (m, η + Measure.dirac (0, m)) ∂(Λ.prod ν).poissonLaw ∂ν := by
  let Q := (Λ.prod ν).poissonLaw
  let ψ (μ : Measure (E × M)) (p : E × M) := (p.2, μ.markedShift p.1)
  let ψ_tr (μ : Measure (E × M)) (p : E × M) := (p.2, safeMarkedShift ν p.1 μ)
  have hψ_m : Measurable (Function.uncurry ψ_tr) := (measurable_snd.comp measurable_snd).prodMk
    ((measurable_safeMarkedShift ν).comp
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
  let K := (goodConfigs E ν).indicator fun μ ↦ ((μ.restrict (unitBall E ×ˢ univ)).map (ψ μ))
  have hK_m : Measurable K := Measure.measurable_indicator_cover_map (measurableSet_coverSet E ν)
    (iUnion_coverSet E ν) (measurableSet_closedBall.prod MeasurableSet.univ) measurable_id
    (ψ := ψ) (ψ_trunc := ψ_tr) hψ_m fun _ p hμ ↦
      congrArg (Prod.mk p.2) (safeMarkedShift_eq ν hμ p.1)
  rw [markedPalmMeasure_def, lintegral_smul_measure, smul_eq_mul]
  change (volume (unitBall E))⁻¹ * ∫⁻ q, f q ∂Q.bind (fun μ ↦ (μ.restrict (unitBall E ×ˢ univ)).map
    (ψ μ)) = _
  rw [Measure.bind_congr_right (ae_mem_goodConfigs_poissonLaw_prod.mono fun μ hμ ↦ (indicator_of_mem
      hμ (f := fun μ ↦ ((μ.restrict (unitBall E ×ˢ univ)).map (ψ μ)))).symm),
    Measure.lintegral_bind hK_m.aemeasurable hf.aemeasurable,
    ← lintegral_smearedObsMeas_poissonLaw_prod hf,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr unitBall_vol_pos.ne')]
  refine lintegral_congr_ae (ae_mem_goodConfigs_poissonLaw_prod.mono fun μ hμ ↦ ?_)
  have hmap_m : Measurable (ψ μ) := (funext fun p ↦ by simp [ψ_tr, ψ, safeMarkedShift_eq ν hμ] :
    ψ μ = ψ_tr μ) ▸ hψ_m.comp (measurable_const.prodMk measurable_id)
  dsimp only [K]; rw [indicator_of_mem hμ, lintegral_map hf hmap_m, smearedObsMeas_eq ν f hμ]
end PoissonErgodicBody
end MarkedPoissonErgodic
end ProbabilityTheory
namespace TauCeti.Probability
section PoissonRandomMeasureSpatialErgodic
variable {Ω E M : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [MeasurableSpace M]
  {P : Measure Ω} {N : Ω → Measure (E × M)} {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
  [Λ.IsAddRightInvariant] {ν : Measure M} [SigmaFinite ν]
/-- **Daley–Vere-Jones Proposition 13.4.I (nonnegative `ℝ≥0∞` form, Poisson random measure)**
with `[SigmaFinite ν]`. -/
theorem IsPoissonRandomMeasure.ae_tendsto_spatialAvg_markedShift_ennreal
    (hN : IsPoissonRandomMeasure P N (Λ.prod ν)) {W : ℕ → Set E} (hW : Convex.IsAveragingSeq W)
    {f : M × Measure (E × M) → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (volume (W n))⁻¹ *
        ∫⁻ p in W n ×ˢ (univ : Set M), f (p.2, (N ω).markedShift p.1) ∂N ω) atTop
      (𝓝 ((Λ (Metric.closedBall (0 : E) 1) / volume (Metric.closedBall (0 : E) 1)) *
        ∫⁻ m, ∫⁻ η, f (m, η + Measure.dirac (0, m)) ∂(Λ.prod ν).poissonLaw ∂ν)) :=
  ae_of_ae_map hN.measurable.aemeasurable <| congrArg ae hN.map_eq_poissonLaw ▸
    ae_tendsto_spatialAvg_markedShift_poissonLaw_ennreal (Λ := Λ) (ν := ν) hW hf

/-- **Daley–Vere-Jones Proposition 13.4.I (signed `ℝ` pointwise form)** with `[SigmaFinite ν]`. -/
theorem IsPoissonRandomMeasure.ae_tendsto_spatialAvg_markedShift
    (hN : IsPoissonRandomMeasure P N (Λ.prod ν)) {W : ℕ → Set E} (hW : Convex.IsAveragingSeq W)
    {f : M × Measure (E × M) → ℝ} (hf : Measurable f)
    (hf_int : ∫⁻ m, ∫⁻ η, ‖f (m, η + Measure.dirac (0, m))‖ₑ ∂(Λ.prod ν).poissonLaw ∂ν < ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (volume.real (W n))⁻¹ *
        ∫ p in W n ×ˢ (univ : Set M), f (p.2, (N ω).markedShift p.1) ∂N ω) atTop
      (𝓝 ((Λ.real (Metric.closedBall (0 : E) 1) / volume.real (Metric.closedBall (0 : E) 1)) *
        ∫ m, ∫ η, f (m, η + Measure.dirac (0, m)) ∂(Λ.prod ν).poissonLaw ∂ν)) := by
  let Q := (Λ.prod ν).poissonLaw; let B₁ := Metric.closedBall (0 : E) 1
  let fPart (s : ℝ) (q : M × Measure (E × M)) := ENNReal.ofReal (s * f q)
  have hc_fin : Λ B₁ / volume B₁ < ∞ := ENNReal.div_lt_top
    (isCompact_closedBall 0 1).measure_lt_top.ne
    (Convex.isConvexBody_closedBall (0 : E) zero_lt_one).volume_pos.ne'
  have hpart_m (s : ℝ) : Measurable (fPart s) := (measurable_const.mul hf).ennreal_ofReal
  have hpart_fin (s : ℝ) (hs : |s| = 1) : (Λ B₁ / volume B₁) *
      ∫⁻ m, ∫⁻ η, fPart s (m, η + Measure.dirac (0, m)) ∂Q ∂ν < ∞ := ENNReal.mul_lt_top hc_fin
    ((lintegral_mono fun _ ↦ lintegral_mono fun _ ↦ (ENNReal.ofReal_le_ofReal
      (le_abs_self _)).trans_eq (by rw [abs_mul, hs, one_mul, ← Real.eNorm_eq_ofReal_abs])).trans_lt
      hf_int)
  have hPos_fin := hpart_fin 1 (by norm_num); have hNeg_fin := hpart_fin (-1) (by norm_num)
  let F (q : M × Measure (E × M)) := f (q.1, q.2 + Measure.dirac (0, q.1))
  have hF_m : Measurable F := measurable_insertZero hf
  have hF_int : Integrable F (ν.prod Q) := ⟨hF_m.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF_m.eNorm.aemeasurable]; exact hf_int⟩
  have hI_diff : ((Λ B₁ / volume B₁) * ∫⁻ m, ∫⁻ η, fPart 1 (m, η + Measure.dirac (0, m))
      ∂Q ∂ν).toReal - ((Λ B₁ / volume B₁) * ∫⁻ m, ∫⁻ η, fPart (-1) (m, η + Measure.dirac (0, m))
      ∂Q ∂ν).toReal = (Λ.real B₁ / volume.real B₁) * ∫ m, ∫ η, F (m, η) ∂Q ∂ν := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, show ∫⁻ m, ∫⁻ η, fPart 1 (m, η +
        Measure.dirac (0, m)) ∂Q ∂ν = ∫⁻ z, ENNReal.ofReal (F z) ∂ν.prod Q from by simpa [fPart,
        F] using (lintegral_prod _ hF_m.ennreal_ofReal.aemeasurable).symm, show ∫⁻ m, ∫⁻ η,
        fPart (-1) (m, η + Measure.dirac (0, m)) ∂Q ∂ν = ∫⁻ z, ENNReal.ofReal (-F z) ∂ν.prod Q
        from by simpa [fPart, F, neg_one_mul] using
          (lintegral_prod _ hF_m.neg.ennreal_ofReal.aemeasurable).symm,
      ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF_int, integral_prod _ hF_int,
      ENNReal.toReal_div, ← measureReal_def, ← measureReal_def]
  have hae_norm_fin : ∀ᵐ μ ∂Q, ∀ n : ℕ, setLIntegralMarkedShift (W n) (fun q ↦ ‖f q‖ₑ) μ < ∞ :=
    (ae_mem_goodConfigs_poissonLaw_prod.and (ae_lintegral_smearedObsMeas_lt_top (Λ := Λ) (ν := ν)
      hW.isCompact hf.eNorm (ENNReal.mul_lt_top hc_fin hf_int))).mono fun μ ⟨hμ, h⟩ n ↦
      ((lintegral_smearedObsMeas_bounds hf.eNorm hμ (hW.isCompact n)).2).trans_lt (h n)
  have hlaw : ∀ᵐ μ ∂Q, Tendsto (fun n ↦ (volume.real (W n))⁻¹ *
      ∫ p in W n ×ˢ (univ : Set M), f (p.2, μ.markedShift p.1) ∂μ) atTop
      (𝓝 ((Λ.real B₁ / volume.real B₁) * ∫ m, ∫ η, F (m, η) ∂Q ∂ν)) := by
    filter_upwards [ae_mem_goodConfigs_poissonLaw_prod, hae_norm_fin,
      tendsto_spatialAvg_markedShift_poissonLaw_ennreal_of_lt_top hW (hpart_m 1) hPos_fin,
      tendsto_spatialAvg_markedShift_poissonLaw_ennreal_of_lt_top hW (hpart_m (-1)) hNeg_fin]
      with μ hgood hfin hPp hNp
    rw [← hI_diff]; refine (((ENNReal.tendsto_toReal hPos_fin.ne).comp hPp).sub
      ((ENNReal.tendsto_toReal hNeg_fin.ne).comp hNp)).congr fun n ↦ ?_
    have hfn_m : Measurable fun p : E × M ↦ f (p.2, μ.markedShift p.1) := (funext fun p ↦ by
      simp [safeMarkedShift_eq ν hgood] : (fun p : E × M ↦ f (p.2, μ.markedShift p.1)) =
      fun p ↦ f (p.2, safeMarkedShift ν p.1 μ)) ▸ hf.comp (measurable_snd.prodMk
        ((measurable_safeMarkedShift ν).comp (measurable_fst.prodMk measurable_const)))
    have hsub := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (⟨hfn_m.aestronglyMeasurable,
      hfin n⟩ : Integrable (fun p : E × M ↦ f (p.2, μ.markedShift p.1))
        (μ.restrict (W n ×ˢ (univ : Set M))))
    dsimp only [Function.comp_def, fPart] at *; simp only [one_mul, neg_one_mul] at *
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← mul_sub]
    exact congrArg (_ * ·) hsub.symm
  exact ae_of_ae_map hN.measurable.aemeasurable (by rwa [hN.map_eq_poissonLaw])

/-- **Reduced-Palm spatial ergodic theorem** for stationary marked Poisson random measures with
`SigmaFinite` mark measure `ν`. -/
theorem IsPoissonRandomMeasure.ae_tendsto_reduced_spatialAvg_markedShift_ennreal
    (hN : IsPoissonRandomMeasure P N (Λ.prod ν)) {W : ℕ → Set E} (hW : Convex.IsAveragingSeq W)
    {g : M × Measure (E × M) → ℝ≥0∞} (hg : Measurable g) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (volume (W n))⁻¹ *
        ∫⁻ p in W n ×ˢ (univ : Set M),
          g (p.2, ((N ω).markedShift p.1).restrict (({(0 : E)}ᶜ) ×ˢ univ)) ∂N ω) atTop
      (𝓝 ((Λ (Metric.closedBall (0 : E) 1) / volume (Metric.closedBall (0 : E) 1)) *
        ∫⁻ m, ∫⁻ η, g (m, η) ∂(Λ.prod ν).poissonLaw ∂ν)) := by
  let S : Set (E × M) := ({(0 : E)}ᶜ) ×ˢ univ
  have hS : MeasurableSet S := (measurableSet_singleton (0 : E)).compl.prod MeasurableSet.univ
  have hm_rest : Measurable fun η : Measure (E × M) ↦ η.restrict S :=
    Measure.measurable_of_measurable_coe _ fun _ hA ↦ by
      simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hS)
  have hΛ0 : Λ {(0 : E)} = 0 := by
    have : Λ.IsAddLeftInvariant := ⟨fun x ↦ by simpa [add_comm] using map_add_right_eq_self Λ x⟩
    rw [Measure.isAddLeftInvariant_eq_smul Λ (volume : Measure E), smul_apply]; simp
  have hae_slice : ∀ᵐ η ∂(Λ.prod ν).poissonLaw, η (({(0 : E)}) ×ˢ (univ : Set M)) = 0 :=
    (lintegral_eq_zero_iff (Measure.measurable_coe
      ((measurableSet_singleton (0 : E)).prod MeasurableSet.univ))).mp <| by
      simpa only [id_eq, Measure.prod_prod, hΛ0, zero_mul] using (Measure.bind_apply
        ((measurableSet_singleton (0 : E)).prod MeasurableSet.univ)
        measurable_id.aemeasurable).symm.trans (congrArg (· (({(0 : E)}) ×ˢ (univ : Set M)))
        (isPoissonRandomMeasure_poissonLaw (Λ.prod ν)).bind_eq)
  have hrhs_eq : (∫⁻ m, ∫⁻ η, g (m, (η + Measure.dirac (0, m)).restrict S)
      ∂(Λ.prod ν).poissonLaw ∂ν) = ∫⁻ m, ∫⁻ η, g (m, η) ∂(Λ.prod ν).poissonLaw ∂ν :=
    lintegral_congr fun m ↦ lintegral_congr_ae (hae_slice.mono fun η hη ↦ congrArg (g ⟨m, ·⟩) <| by
      rw [Measure.restrict_add, (Measure.restrict_eq_zero (μ := Measure.dirac (0, m))).mpr
        (by rw [Measure.dirac_apply' _ hS]; simp [S]), add_zero]
      ext A hA; rw [Measure.restrict_apply hA]
      have h0 : η (A \ S) = 0 := measure_mono_null (fun ⟨_, _⟩ ⟨_, hnot⟩ ↦ by
        simp only [S, mem_prod, mem_compl_iff, mem_singleton_iff, mem_univ, and_true, not_not]
          at hnot; exact ⟨hnot, mem_univ _⟩) hη
      simpa [h0] using measure_inter_add_sdiff A hS (μ := η))
  exact (hN.ae_tendsto_spatialAvg_markedShift_ennreal hW
    (hg.comp (measurable_fst.prodMk (hm_rest.comp measurable_snd)))).mono fun ω hω ↦ by
      simpa only [Function.comp_def, hrhs_eq] using hω
end PoissonRandomMeasureSpatialErgodic
end TauCeti.Probability
/-! ### 4. Concrete benchmarks on `ℝ` and `ℝ²` -/
namespace Convex
/-- Concentric closed balls `Metric.closedBall 0 (n + 1)` form a convex averaging sequence on any
proper real normed space `E`. -/
theorem isAveragingSeq_closedBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] : IsAveragingSeq (fun n : ℕ ↦ Metric.closedBall (0 : E) ((n : ℝ) + 1)) :=
  ⟨fun _ ↦ convex_closedBall _ _, fun _ ↦ isCompact_closedBall _ _,
    fun _ _ _ ↦ Metric.closedBall_subset_closedBall (by gcongr),
    fun R ↦ let ⟨n, _⟩ := exists_nat_ge R
      ⟨n, 0, Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))⟩⟩
end Convex
namespace ProbabilityTheory
private lemma ae_tendsto_count_div_volume_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    ∀ᵐ μ ∂((volume : Measure E).prod (Measure.dirac (1 : ℝ))).poissonLaw,
      Tendsto (fun n : ℕ ↦ (volume (Metric.closedBall (0 : E) ((n : ℝ) + 1)))⁻¹ *
        μ (Metric.closedBall (0 : E) ((n : ℝ) + 1) ×ˢ (univ : Set ℝ))) atTop (𝓝 1) := by
  have h := ae_tendsto_spatialAvg_markedShift_poissonLaw_ennreal (Λ := (volume : Measure E))
    (ν := Measure.dirac (1 : ℝ)) (Convex.isAveragingSeq_closedBall E) (f := fun _ ↦ (1 : ℝ≥0∞))
    measurable_const
  rw [ENNReal.div_self (Convex.isConvexBody_closedBall (0 : E) zero_lt_one).volume_pos.ne'
    (Convex.isConvexBody_closedBall (0 : E) zero_lt_one).volume_ne_top, one_mul] at h
  simp only [lintegral_const, measure_univ, mul_one] at h
  exact h.mono fun μ hμ ↦ by simpa only [setLIntegral_const, MeasurableSet.univ,
    Measure.restrict_apply, univ_inter, one_mul] using hμ

/-- Concrete spatial ergodic benchmark on `ℝ`: the empirical point density on `[-n-1, n+1]` of a
unit-rate marked Poisson process converges almost surely to `1`. -/
theorem ae_tendsto_count_div_volume_poissonLaw_real :
    ∀ᵐ μ ∂((volume : Measure ℝ).prod (Measure.dirac (1 : ℝ))).poissonLaw,
      Tendsto (fun n : ℕ ↦ (volume (Metric.closedBall (0 : ℝ) ((n : ℝ) + 1)))⁻¹ *
        μ (Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) ×ˢ (univ : Set ℝ))) atTop (𝓝 1) :=
  ae_tendsto_count_div_volume_unit

/-- Concrete spatial ergodic benchmark on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`): the empirical point
density on closed disks `closedBall 0 (n + 1)` converges almost surely to `1`. -/
theorem ae_tendsto_count_div_volume_poissonLaw_plane :
    ∀ᵐ μ ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.dirac (1 : ℝ))).poissonLaw,
      Tendsto (fun n : ℕ ↦ (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
        ((n : ℝ) + 1)))⁻¹ * μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1) ×ˢ
        (univ : Set ℝ))) atTop (𝓝 1) :=
  ae_tendsto_count_div_volume_unit
end ProbabilityTheory
end
