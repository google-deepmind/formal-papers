module

public import PaperLib.Analysis.SemilinearEllipticSplitting.KwongSobolevTools
public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Energy
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Laplacian.ExponentialDecay
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Topology.MetricSpace.Holder

/-!
# Elliptic Regularity, Positivity, Decay, and 1D Classification

Moser $L^s$ bootstrap, De Giorgi--Schauder $C^2$ regularity, strong positivity, exponential decay
for positive whole-space weak solutions of $-\Delta u + u = |u|^{p-2} u$ in the energy-subcritical
regime, together with the explicit hyperbolic-secant classification in dimension $N = 1$.

## Main declarations

* `TauCeti.kwong_classical_regularity_one`: every nonzero a.e.-nonnegative weak solution at
  $\lambda = 1$ admits a globally positive $C^2$ representative solving $-\Delta g + g = g^{p-1}$
  classically with exponential decay at infinity.
* `TauCeti.kwongSechProfile`: the explicit 1D ground-state radial profile
  $r \mapsto (p/2)^{1/(p-2)} \cosh\bigl(\tfrac{p-2}{2} r\bigr)^{-2/(p-2)}$.
* `TauCeti.kwong_unique_one_dim`: in dimension $N = 1$, every positive decaying $C^2$ solution of
  $-\Delta g + g = g^{p-1}$ is a translate of `kwongSechProfile`.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric PDE Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Laplacian NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup

/-! ### Truncated power test functions and Moser $L^s$ iteration -/

section MoserBootstrap

private lemma bernoulli_rpow {r s : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ s) :
    1 + r * s ≤ (1 + s) ^ r := by
  let h : ℝ → ℝ := fun t ↦ (1 + t) ^ r - (1 + r * t)
  have hder : ∀ t ∈ interior (Ici (0 : ℝ)), HasDerivAt h (r * (1 + t) ^ (r - 1) - r) t := by
    intro t ht
    have h1t : 0 < 1 + t := by simp only [interior_Ici, mem_Ioi] at ht; linarith
    have hd1 : HasDerivAt (fun x ↦ (1 + x) ^ r) (r * (1 + t) ^ (r - 1)) t := by
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id t).const_add 1).rpow_const (p := r) (Or.inl h1t.ne')
    have hd2 : HasDerivAt (fun x ↦ 1 + r * x) r t := by
      simpa using ((hasDerivAt_id t).const_mul r).const_add 1
    exact hd1.sub hd2
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_
      (fun t ht ↦ (hder t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    · exact (((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).sub
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    · have ht0 : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
      rw [(hder t ht).deriv]
      have hpow : 1 ≤ (1 + t) ^ (r - 1) := Real.one_le_rpow (by linarith) (by linarith)
      nlinarith
  have h0 : h 0 ≤ h s := hmono (mem_Ici.mpr le_rfl) hs hs
  simp only [h, add_zero, Real.one_rpow, mul_zero, sub_self] at h0
  linarith

private def truncPowPos (m L t : ℝ) : ℝ :=
  if t ≤ L then t ^ m else L ^ m + m * L ^ (m - 1) * (t - L)

private def truncPow (m L t : ℝ) : ℝ :=
  if 0 ≤ t then truncPowPos m L t else -truncPowPos m L (-t)

private def truncPowDeriv (m L t : ℝ) : ℝ :=
  m * (min |t| L) ^ (m - 1)

private lemma truncPow_zero {m L : ℝ} (hm : 0 < m) (hL : 0 < L) : truncPow m L 0 = 0 := by
  simp [truncPow, truncPowPos, hL.le, Real.zero_rpow hm.ne']

private lemma truncPow_neg (m L t : ℝ) (hm : 0 < m) (hL : 0 < L) :
    truncPow m L (-t) = -truncPow m L t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [truncPow, le_of_lt (neg_pos.mpr ht), not_le.mpr ht]
  · simp [truncPow_zero hm hL]
  · simp [truncPow, not_le.mpr (neg_lt_zero.mpr ht), ht.le]

private lemma hasDerivAt_truncPow_pos {m L t : ℝ} (_hm : 1 < m) (hL : 0 < L) (ht : 0 < t) :
    HasDerivAt (truncPow m L) (truncPowDeriv m L t) t := by
  rcases lt_trichotomy t L with htL | hEq | htL
  · have hev : truncPow m L =ᶠ[𝓝 t] fun s ↦ s ^ m := by
      filter_upwards [Ioo_mem_nhds ht htL] with s hs
      simp [truncPow, truncPowPos, hs.1.le, hs.2.le]
    have hd : HasDerivAt (fun s ↦ s ^ m) (m * t ^ (m - 1)) t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).rpow_const (p := m) (Or.inl ht.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [truncPowDeriv, abs_of_pos ht, min_eq_left htL.le]
  · rw [hEq]
    have hleft : HasDerivWithinAt (truncPow m L) (m * L ^ (m - 1)) (Iic L) L := by
      have hd : HasDerivWithinAt (fun s ↦ s ^ m) (m * L ^ (m - 1)) (Iic L) L := by
        simpa only [id_eq, one_mul] using
          ((hasDerivAt_id L).rpow_const (p := m) (Or.inl hL.ne')).hasDerivWithinAt
      refine hd.congr_of_eventuallyEq ?_ (by simp [truncPow, truncPowPos, hL.le])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hL), self_mem_nhdsWithin] with s hs0 hsL
      simp [truncPow, truncPowPos, hs0.le, show s ≤ L from hsL]
    have hright : HasDerivWithinAt (truncPow m L) (m * L ^ (m - 1)) (Ici L) L := by
      have hd : HasDerivWithinAt (fun s ↦ L ^ m + m * L ^ (m - 1) * (s - L))
          (m * L ^ (m - 1)) (Ici L) L := by
        have h1 : HasDerivAt (fun s ↦ L ^ m + m * L ^ (m - 1) * (s - L)) (m * L ^ (m - 1)) L := by
          simpa using (((hasDerivAt_id L).sub_const L).const_mul (m * L ^ (m - 1))).const_add
            (L ^ m)
        exact h1.hasDerivWithinAt
      refine hd.congr_of_eventuallyEq ?_ (by simp [truncPow, truncPowPos, hL.le])
      filter_upwards [self_mem_nhdsWithin] with s hsL
      have hs0 : 0 ≤ s := hL.le.trans hsL
      by_cases hle : s ≤ L
      · have hs : s = L := le_antisymm hle hsL
        rw [hs]; simp [truncPow, truncPowPos, hL.le]
      · simp [truncPow, truncPowPos, hs0, hle]
    have hunion : HasDerivWithinAt (truncPow m L) (m * L ^ (m - 1)) (Iic L ∪ Ici L) L :=
      hleft.union hright
    rw [Iic_union_Ici] at hunion
    refine (hunion.hasDerivAt Filter.univ_mem).congr_deriv ?_
    simp [truncPowDeriv, abs_of_pos hL]
  · have hev : truncPow m L =ᶠ[𝓝 t] fun s ↦ L ^ m + m * L ^ (m - 1) * (s - L) := by
      filter_upwards [Ioi_mem_nhds htL] with s hs
      have hs0 : 0 ≤ s := hL.le.trans hs.le
      simp [truncPow, truncPowPos, hs0, not_le.mpr hs]
    have hd : HasDerivAt (fun s ↦ L ^ m + m * L ^ (m - 1) * (s - L)) (m * L ^ (m - 1)) t := by
      simpa using (((hasDerivAt_id t).sub_const L).const_mul (m * L ^ (m - 1))).const_add (L ^ m)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [truncPowDeriv, abs_of_pos ht, min_eq_right htL.le]

private lemma hasDerivAt_truncPow {m L : ℝ} (hm : 1 < m) (hL : 0 < L) (t : ℝ) :
    HasDerivAt (truncPow m L) (truncPowDeriv m L t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos := hasDerivAt_truncPow_pos hm hL (neg_pos.mpr ht)
    have h1 : HasDerivAt (fun s ↦ truncPow m L (-s)) (-(truncPowDeriv m L (-t))) t := by
      simpa only [Function.comp_def, mul_neg, mul_one] using hpos.comp t (hasDerivAt_neg t)
    have hcomp : HasDerivAt (fun s ↦ -truncPow m L (-s)) (truncPowDeriv m L (-t)) t := by
      simpa only [Function.comp_def, neg_mul, one_mul, neg_neg] using
        (hasDerivAt_neg (truncPow m L (-t))).comp t h1
    have heq : (fun s ↦ -truncPow m L (-s)) = truncPow m L := funext fun s ↦ by
      rw [truncPow_neg m L s (by linarith) hL, neg_neg]
    rw [heq] at hcomp
    refine hcomp.congr_deriv ?_
    simp [truncPowDeriv, abs_neg]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (m - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun h : ℝ ↦ |h| ^ (m - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      simpa [abs_zero, Real.zero_rpow (by linarith : m - 1 ≠ 0)] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hz0 : truncPow m L 0 = 0 := truncPow_zero (by linarith) hL
    have hev : (fun h : ℝ ↦ h⁻¹ • (truncPow m L (0 + h) - truncPow m L 0))
        =ᶠ[𝓝[≠] 0] fun h : ℝ ↦ |h| ^ (m - 1) := by
      have hmem : Ioo (-L) L ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hL) hL
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with h hh hne
      simp only [zero_add, hz0, sub_zero, smul_eq_mul]
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hle : -h ≤ L := by linarith [hh.1]
        have hval : truncPow m L h = -((-h) ^ m) := by
          simp [truncPow, truncPowPos, not_le.mpr hneg, hle]
        rw [hval, abs_of_neg hneg]
        have hnh : 0 < -h := neg_pos.mpr hneg
        calc h⁻¹ * -((-h) ^ m) = (-h)⁻¹ * (-h) ^ m := by ring
          _ = (-h) ^ (-1 : ℝ) * (-h) ^ m := by rw [Real.rpow_neg_one]
          _ = (-h) ^ (m - 1) := by rw [← Real.rpow_add hnh]; congr 1; ring
      · have hval : truncPow m L h = h ^ m := by
          simp [truncPow, truncPowPos, hpos.le, hh.2.le]
        rw [hval, abs_of_pos hpos]
        calc h⁻¹ * h ^ m = h ^ (-1 : ℝ) * h ^ m := by rw [Real.rpow_neg_one]
          _ = h ^ (m - 1) := by rw [← Real.rpow_add hpos]; congr 1; ring
    simpa [truncPowDeriv, abs_zero, min_eq_left hL.le, Real.zero_rpow (by linarith : m - 1 ≠ 0)]
      using hlim.congr' hev.symm
  · exact hasDerivAt_truncPow_pos hm hL ht

private lemma contDiff_one_truncPow {m L : ℝ} (hm : 1 < m) (hL : 0 < L) :
    ContDiff ℝ 1 (truncPow m L) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_truncPow hm hL t).differentiableAt, ?_⟩
  have heq : deriv (truncPow m L) = truncPowDeriv m L :=
    funext fun t ↦ (hasDerivAt_truncPow hm hL t).deriv
  rw [heq]
  exact continuous_const.mul
    ((continuous_abs.min continuous_const).rpow_const fun _ ↦ Or.inr (by linarith))

private lemma deriv_truncPow_nnnorm_le {m L : ℝ} (hm : 1 < m) (hL : 0 < L) (t : ℝ) :
    ‖deriv (truncPow m L) t‖₊ ≤ (m * L ^ (m - 1)).toNNReal := by
  rw [(hasDerivAt_truncPow hm hL t).deriv]
  change ‖m * (min |t| L) ^ (m - 1)‖ ≤ ((m * L ^ (m - 1)).toNNReal : ℝ)
  have hnn : 0 ≤ m * (min |t| L) ^ (m - 1) := by
    have : 0 ≤ min |t| L := le_min (abs_nonneg t) hL.le
    positivity
  rw [Real.norm_of_nonneg hnn, Real.coe_toNNReal _ (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_min (abs_nonneg t) hL.le) (min_le_right _ _) (by linarith))
    (by linarith)

private lemma truncPow_mul_bounds {β L : ℝ} (hβ : 1 < β) (hL : 0 < L) (t : ℝ) :
    0 ≤ t * truncPow (2 * β - 1) L t ∧
    t * truncPow (2 * β - 1) L t ≤ |t| ^ (2 * β) ∧
    (truncPow β L t) ^ 2 ≤ β ^ 2 * (t * truncPow (2 * β - 1) L t) ∧
    (truncPowDeriv β L t) ^ 2 ≤ β ^ 2 * truncPowDeriv (2 * β - 1) L t := by
  have hm1 : 1 < 2 * β - 1 := by linarith
  have hderiv_bd : (truncPowDeriv β L t) ^ 2 ≤ β ^ 2 * truncPowDeriv (2 * β - 1) L t := by
    dsimp only [truncPowDeriv]
    have hmin_nn : 0 ≤ min |t| L := le_min (abs_nonneg t) hL.le
    have hpow : ((min |t| L) ^ (β - 1)) ^ 2 = (min |t| L) ^ (2 * β - 1 - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmin_nn]; congr 1; push_cast; ring
    rw [mul_pow, hpow]
    have hnonneg : 0 ≤ β ^ 2 * (min |t| L) ^ (2 * β - 1 - 1) := by positivity
    nlinarith
  suffices hpos : ∀ a : ℝ, 0 ≤ a →
      0 ≤ a * truncPowPos (2 * β - 1) L a ∧
      a * truncPowPos (2 * β - 1) L a ≤ a ^ (2 * β) ∧
      (truncPowPos β L a) ^ 2 ≤ β ^ 2 * (a * truncPowPos (2 * β - 1) L a) by
    rcases le_or_gt 0 t with ht | ht
    · have h := hpos t ht
      refine ⟨?_, ?_, ?_, hderiv_bd⟩
      · simpa [truncPow, ht] using h.1
      · simpa [truncPow, ht, abs_of_nonneg ht] using h.2.1
      · simpa [truncPow, ht] using h.2.2
    · have h := hpos (-t) (neg_pos.mpr ht).le
      have h1 : t * truncPow (2 * β - 1) L t = (-t) * truncPowPos (2 * β - 1) L (-t) := by
        simp [truncPow, not_le.mpr ht]
      have h2 : (truncPow β L t) ^ 2 = (truncPowPos β L (-t)) ^ 2 := by
        simp [truncPow, not_le.mpr ht]
      refine ⟨h1 ▸ h.1, ?_, h1 ▸ h2 ▸ h.2.2, hderiv_bd⟩
      rw [h1, abs_of_neg ht]; exact h.2.1
  intro a ha
  by_cases haL : a ≤ L
  · simp only [truncPowPos, haL, ↓reduceIte]
    have hprod : a * a ^ (2 * β - 1) = a ^ (2 * β) := by
      rcases eq_or_lt_of_le ha with rfl | hap
      · simp [Real.zero_rpow (by linarith : 2 * β - 1 ≠ 0),
          Real.zero_rpow (by linarith : 2 * β ≠ 0)]
      · calc a * a ^ (2 * β - 1) = a ^ (1 : ℝ) * a ^ (2 * β - 1) := by rw [Real.rpow_one]
          _ = a ^ (1 + (2 * β - 1)) := (Real.rpow_add hap _ _).symm
          _ = a ^ (2 * β) := by congr 1; ring
    have hsq : (a ^ β) ^ 2 = a ^ (2 * β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; push_cast; ring
    rw [hprod, hsq]
    exact ⟨Real.rpow_nonneg ha _, le_rfl,
      le_mul_of_one_le_left (Real.rpow_nonneg ha _) (by nlinarith)⟩
  · push Not at haL
    simp only [truncPowPos, not_le.mpr haL, ↓reduceIte]
    set s : ℝ := a / L - 1
    have hs : 0 < s := sub_pos.mpr ((one_lt_div hL).mpr haL)
    have ha_eq : a = L * (1 + s) := by dsimp only [s]; field_simp [hL.ne']; ring
    have hL2b : L ^ (2 * β - 1) * L = L ^ (2 * β) := by
      calc L ^ (2 * β - 1) * L = L ^ (2 * β - 1) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (2 * β - 1 + 1) := (Real.rpow_add hL _ _).symm
        _ = L ^ (2 * β) := by congr 1; ring
    have hLm1 : L ^ (2 * β - 1 - 1) * L = L ^ (2 * β - 1) := by
      calc L ^ (2 * β - 1 - 1) * L = L ^ (2 * β - 1 - 1) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (2 * β - 1 - 1 + 1) := (Real.rpow_add hL _ _).symm
        _ = L ^ (2 * β - 1) := by congr 1; ring
    have hLbm1 : L ^ (β - 1) * L = L ^ β := by
      calc L ^ (β - 1) * L = L ^ (β - 1) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (β - 1 + 1) := (Real.rpow_add hL _ _).symm
        _ = L ^ β := by congr 1; ring
    have hphi : L ^ (2 * β - 1) + (2 * β - 1) * L ^ (2 * β - 1 - 1) * (a - L) =
        L ^ (2 * β - 1) * (1 + (2 * β - 1) * s) := by
      have haL_eq : a - L = L * s := by rw [ha_eq]; ring
      rw [haL_eq]; calc L ^ (2 * β - 1) + (2 * β - 1) * L ^ (2 * β - 1 - 1) * (L * s)
          = L ^ (2 * β - 1) + (2 * β - 1) * (L ^ (2 * β - 1 - 1) * L) * s := by ring
        _ = L ^ (2 * β - 1) + (2 * β - 1) * L ^ (2 * β - 1) * s := by rw [hLm1]
        _ = L ^ (2 * β - 1) * (1 + (2 * β - 1) * s) := by ring
    have hpsi : L ^ β + β * L ^ (β - 1) * (a - L) = L ^ β * (1 + β * s) := by
      have haL_eq : a - L = L * s := by rw [ha_eq]; ring
      rw [haL_eq]; calc L ^ β + β * L ^ (β - 1) * (L * s)
          = L ^ β + β * (L ^ (β - 1) * L) * s := by ring
        _ = L ^ β + β * L ^ β * s := by rw [hLbm1]
        _ = L ^ β * (1 + β * s) := by ring
    have hprod_eq : a * (L ^ (2 * β - 1) + (2 * β - 1) * L ^ (2 * β - 1 - 1) * (a - L)) =
        L ^ (2 * β) * ((1 + s) * (1 + (2 * β - 1) * s)) := by
      rw [hphi, ha_eq]
      calc L * (1 + s) * (L ^ (2 * β - 1) * (1 + (2 * β - 1) * s))
          = (L ^ (2 * β - 1) * L) * ((1 + s) * (1 + (2 * β - 1) * s)) := by ring
        _ = L ^ (2 * β) * ((1 + s) * (1 + (2 * β - 1) * s)) := by rw [hL2b]
    rw [hprod_eq, hpsi]
    have hL2b_pos : 0 < L ^ (2 * β) := Real.rpow_pos_of_pos hL _
    refine ⟨by positivity, ?_, ?_⟩
    · rw [ha_eq, Real.mul_rpow hL.le (by linarith)]
      refine mul_le_mul_of_nonneg_left ?_ hL2b_pos.le
      have hbern := bernoulli_rpow (by linarith : 1 ≤ 2 * β - 1) hs.le
      calc (1 + s) * (1 + (2 * β - 1) * s)
          ≤ (1 + s) * (1 + s) ^ (2 * β - 1) := by gcongr
        _ = (1 + s) ^ (1 : ℝ) * (1 + s) ^ (2 * β - 1) := by rw [Real.rpow_one]
        _ = (1 + s) ^ (1 + (2 * β - 1)) := (Real.rpow_add (by linarith) _ _).symm
        _ = (1 + s) ^ (2 * β) := by congr 1; ring
    · have hLsq : (L ^ β) ^ 2 = L ^ (2 * β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; congr 1; push_cast; ring
      rw [mul_pow, hLsq]
      have halg : (1 + β * s) ^ 2 ≤ β ^ 2 * ((1 + s) * (1 + (2 * β - 1) * s)) := by
        have h1 : 0 ≤ (β ^ 2 - 1) := by nlinarith
        have h2 : 0 ≤ 2 * β * (β ^ 2 - 1) * s := by positivity
        have h3 : 0 ≤ β ^ 2 * (2 * β - 2) * s ^ 2 := by
          have : 0 ≤ 2 * β - 2 := by linarith
          positivity
        nlinarith
      nlinarith

private lemma moser_step_dim_ge_three {N : ℕ} {p s : ℝ} (hN : 3 ≤ N)
    (hp2 : 2 < p) (hpstar : p < sobolevCriticalExp N)
    (hs : sobolevCriticalExp N ≤ s) {u : H₀¹(⊤Ω[N])} (hu_sol : IsAutonomousLimitSol p 1 u)
    (hu_s : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ s) volume) :
    Integrable (fun x : ℝ^[N] ↦
      |W1p.value (u : H¹(⊤Ω[N])) x| ^ (((s - (p - 2)) / 2) * sobolevCriticalExp N)) volume := by
  set q : ℝ := sobolevCriticalExp N
  have hq2 : 2 ≤ q := le_trans hp2.le hpstar.le
  have hqpos : 0 < q := by linarith
  set β : ℝ := (s - (p - 2)) / 2
  have hβ : 1 < β := by dsimp only [β]; linarith
  have hm1 : 1 < 2 * β - 1 := by linarith
  have h2b_p : 2 * β + p - 2 = s := by dsimp only [β]; ring
  have hsobo := kwong_memLp_of_le_sobolevCritical (by omega : 1 ≤ N) hq2 (fun _ ↦ le_rfl)
  rcases hsobo with ⟨Cs, hCs_pos, hCs⟩
  let uH : H¹(⊤Ω[N]) := (u : H¹(⊤Ω[N]))
  have hbound_L : ∀ L : ℝ, 0 < L →
      (∫⁻ x : ℝ^[N], ‖truncPow β L (W1p.value uH x)‖ₑ ^ q) ≤
        ENNReal.ofReal ((Cs * (β * √(∫ x : ℝ^[N], |W1p.value uH x| ^ s))) ^ q) := fun L hL ↦ by
    let φ := truncPow (2 * β - 1) L
    let ψ := truncPow β L
    let vφH : H¹(⊤Ω[N]) := W1p.contDiffComp ENNReal.ofNat_ne_top
      (contDiff_one_truncPow hm1 hL) (deriv_truncPow_nnnorm_le hm1 hL)
      (truncPow_zero (by linarith) hL) uH
    let vφ : H₀¹(⊤Ω[N]) := ⟨vφH, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top vφH⟩
    let vψH : H¹(⊤Ω[N]) := W1p.contDiffComp ENNReal.ofNat_ne_top
      (contDiff_one_truncPow hβ hL) (deriv_truncPow_nnnorm_le hβ hL)
      (truncPow_zero (by linarith) hL) uH
    let vψ : H₀¹(⊤Ω[N]) := ⟨vψH, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top vψH⟩
    have hvφ_val : (W1p.value vφH : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ φ (W1p.value uH x) :=
      (W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top _ _ _ uH).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    have hvφ_grad : (W1p.gradient vφH : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        fun x ↦ truncPowDeriv (2 * β - 1) L (W1p.value uH x) • W1p.gradient uH x := by
      filter_upwards [(W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top _ _ _ uH).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))] with x hx
      rw [hx, (hasDerivAt_truncPow hm1 hL _).deriv]
    have hvψ_val : (W1p.value vψH : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ ψ (W1p.value uH x) :=
      (W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top _ _ _ uH).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    have hvψ_grad : (W1p.gradient vψH : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        fun x ↦ truncPowDeriv β L (W1p.value uH x) • W1p.gradient uH x := by
      filter_upwards [(W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top _ _ _ uH).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))] with x hx
      rw [hx, (hasDerivAt_truncPow hβ hL _).deriv]
    have hu_weak := isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hu_sol)
    have hweak := (hu_weak vφ).2.2
    have hweak_int := (hu_weak vφ).2.1
    have hgrad_inner : ⟪W1p.gradient uH, W1p.gradient vφH⟫_ℝ =
        ∫ x : ℝ^[N], truncPowDeriv (2 * β - 1) L (W1p.value uH x) * ‖W1p.gradient uH x‖ ^ 2 := by
      rw [L2.inner_def]
      simp only [Opens.coe_top, setIntegral_univ]
      refine integral_congr_ae (hvφ_grad.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [hx, real_inner_comm, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hval_inner : ⟪W1p.value uH, W1p.value vφH⟫_ℝ =
        ∫ x : ℝ^[N], W1p.value uH x * φ (W1p.value uH x) := by
      rw [L2.inner_def]
      simp only [Opens.coe_top, setIntegral_univ]
      refine integral_congr_ae (hvφ_val.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [hx]; exact mul_comm (φ (W1p.value uH x)) (W1p.value uH x)
    have hrhs_eq : (∫ x in ⊤Ω[N], |W1p.value uH x| ^ (p - 2) * W1p.value uH x *
        W1p.value vφH x) = ∫ x : ℝ^[N], |W1p.value uH x| ^ (p - 2) *
        (W1p.value uH x * φ (W1p.value uH x)) := by
      simp only [Opens.coe_top, setIntegral_univ]
      refine integral_congr_ae (hvφ_val.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [hx]; ring
    have hrhs_le : (∫ x : ℝ^[N], |W1p.value uH x| ^ (p - 2) *
        (W1p.value uH x * φ (W1p.value uH x))) ≤ ∫ x : ℝ^[N], |W1p.value uH x| ^ s := by
      have hint_lhs : Integrable (fun x : ℝ^[N] ↦ |W1p.value uH x| ^ (p - 2) *
          (W1p.value uH x * φ (W1p.value uH x))) volume := by
        have h1 : Integrable (fun x : ℝ^[N] ↦ |W1p.value uH x| ^ (p - 2) * W1p.value uH x *
            W1p.value vφH x) volume := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using hweak_int
        exact h1.congr (hvφ_val.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; ring)
      refine integral_mono hint_lhs hu_s fun x ↦ ?_
      have hbd := (truncPow_mul_bounds hβ hL (W1p.value uH x)).2.1
      calc |W1p.value uH x| ^ (p - 2) * (W1p.value uH x * φ (W1p.value uH x))
          ≤ |W1p.value uH x| ^ (p - 2) * |W1p.value uH x| ^ (2 * β) := by gcongr
        _ = |W1p.value uH x| ^ s := by
            by_cases h0 : W1p.value uH x = 0
            · simp [h0, Real.zero_rpow (by linarith : p - 2 ≠ 0),
                Real.zero_rpow (by linarith : s ≠ 0)]
            · rw [← Real.rpow_add (abs_pos.mpr h0), show p - 2 + 2 * β = s by linarith]
    have hψ_val_sq : ‖W1p.value vψH‖ ^ 2 = ∫ x : ℝ^[N], (ψ (W1p.value uH x)) ^ 2 := by
      rw [← W1p.integral_value_sq_eq_norm_value_sq]
      simp only [Opens.coe_top, setIntegral_univ]
      exact integral_congr_ae (hvψ_val.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
    have hψ_grad_sq : ‖W1p.gradient vψH‖ ^ 2 =
        ∫ x : ℝ^[N], (truncPowDeriv β L (W1p.value uH x)) ^ 2 * ‖W1p.gradient uH x‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      simp only [Opens.coe_top, setIntegral_univ]
      refine integral_congr_ae (hvψ_grad.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hval_le : ‖W1p.value vψH‖ ^ 2 ≤ β ^ 2 * ⟪W1p.value uH, W1p.value vφH⟫_ℝ := by
      rw [hψ_val_sq, hval_inner, ← integral_const_mul]
      have hint_l : Integrable (fun x : ℝ^[N] ↦ (ψ (W1p.value uH x)) ^ 2) volume :=
        ((Lp.memLp (W1p.value vψH)).integrable_sq.mono_measure
          (by rw [Opens.coe_top, Measure.restrict_univ])).congr
          (hvψ_val.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
      have hint_r : Integrable (fun x : ℝ^[N] ↦ W1p.value uH x * φ (W1p.value uH x)) volume := by
        have h1 := ((Lp.memLp (W1p.value uH)).integrable_mul (Lp.memLp (W1p.value vφH))
          |>.mono_measure (by rw [Opens.coe_top, Measure.restrict_univ]))
        exact h1.congr (hvφ_val.mono fun _ hx ↦ by dsimp only [Pi.mul_apply] at hx ⊢; rw [hx])
      exact integral_mono hint_l (hint_r.const_mul _)
        fun x ↦ (truncPow_mul_bounds hβ hL (W1p.value uH x)).2.2.1
    have hgrad_le : ‖W1p.gradient vψH‖ ^ 2 ≤ β ^ 2 * ⟪W1p.gradient uH, W1p.gradient vφH⟫_ℝ := by
      rw [hψ_grad_sq, hgrad_inner, ← integral_const_mul]
      have hint_l : Integrable (fun x : ℝ^[N] ↦
          (truncPowDeriv β L (W1p.value uH x)) ^ 2 * ‖W1p.gradient uH x‖ ^ 2) volume :=
        (((Lp.memLp (W1p.gradient vψH)).norm.integrable_sq).mono_measure
          (by rw [Opens.coe_top, Measure.restrict_univ])).congr
          (hvψ_grad.mono fun _ hx ↦ by
            dsimp only at hx ⊢; rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])
      have hint_r : Integrable (fun x : ℝ^[N] ↦
          truncPowDeriv (2 * β - 1) L (W1p.value uH x) * ‖W1p.gradient uH x‖ ^ 2) volume := by
        have h1 := (L2.integrable_inner (𝕜 := ℝ) (W1p.gradient uH) (W1p.gradient vφH)).mono_measure
          (by rw [Opens.coe_top, Measure.restrict_univ])
        exact h1.congr (hvφ_grad.mono fun x hx ↦ by
          dsimp only at hx ⊢
          rw [hx, real_inner_comm, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq])
      exact integral_mono hint_l (hint_r.const_mul _) fun x ↦ by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (truncPow_mul_bounds hβ hL (W1p.value uH x)).2.2.2
          (sq_nonneg _)
    have hnorm_sq : ‖vψ‖ ^ 2 ≤ β ^ 2 * ∫ x : ℝ^[N], |W1p.value uH x| ^ s := by
      simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, one_mul] at hweak
      rw [W1p0.norm_sq_eq vψ]
      have hsum : ⟪W1p.gradient uH, W1p.gradient vφH⟫_ℝ + ⟪W1p.value uH, W1p.value vφH⟫_ℝ ≤
          ∫ x : ℝ^[N], |W1p.value uH x| ^ s := by
        linarith [hweak, hrhs_eq, hrhs_le]
      nlinarith
    have hnorm_le : ‖vψ‖ ≤ β * √(∫ x : ℝ^[N], |W1p.value uH x| ^ s) := by
      have h1 := Real.sqrt_le_sqrt hnorm_sq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg β),
        Real.sqrt_sq (by linarith)] at h1
      exact h1
    have hsob := (hCs vψ).2
    have hlint_eq : (∫⁻ x : ℝ^[N], ‖ψ (W1p.value uH x)‖ₑ ^ q) =
        ENNReal.ofReal (∫ x : ℝ^[N], |W1p.value vψH x| ^ q) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsob.1 (Eventually.of_forall fun _ ↦ by positivity)]
      refine lintegral_congr_ae (hvψ_val.symm.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [hx, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqpos.le,
        ← Real.norm_eq_abs, ofReal_norm]
    rw [hlint_eq]
    refine ENNReal.ofReal_le_ofReal (hsob.2.trans ?_)
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hnorm_le hCs_pos.le) hqpos.le
  let B : ℝ := (Cs * (β * √(∫ x : ℝ^[N], |W1p.value uH x| ^ s))) ^ q
  have hmeas_uH : AEStronglyMeasurable (W1p.value uH) volume :=
    (Lp.aestronglyMeasurable (W1p.value uH)).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])
  have hmeas_n : ∀ n : ℕ, AEMeasurable
      (fun x : ℝ^[N] ↦ ‖truncPow β (n + 1 : ℝ) (W1p.value uH x)‖ₑ ^ q) volume := fun n ↦
    (((contDiff_one_truncPow hβ (Nat.cast_add_one_pos n)).continuous.comp_aestronglyMeasurable
      hmeas_uH).eNorm).pow_const q
  have hlim_pt : ∀ x : ℝ^[N], ‖W1p.value uH x‖ₑ ^ (β * q) ≤
      liminf (fun n : ℕ ↦ ‖truncPow β (n + 1 : ℝ) (W1p.value uH x)‖ₑ ^ q) atTop := fun x ↦ by
    have hev : ∀ᶠ n : ℕ in atTop,
        ‖truncPow β (n + 1 : ℝ) (W1p.value uH x)‖ₑ ^ q = ‖W1p.value uH x‖ₑ ^ (β * q) := by
      refine eventually_atTop.mpr ⟨Nat.ceil |W1p.value uH x|, fun n hn ↦ ?_⟩
      have hle : |W1p.value uH x| ≤ (n + 1 : ℝ) := by
        have h1 : |W1p.value uH x| ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
        linarith
      have hval : |truncPow β (n + 1 : ℝ) (W1p.value uH x)| = |W1p.value uH x| ^ β := by
        rcases le_or_gt 0 (W1p.value uH x) with hx | hx
        · rw [abs_of_nonneg hx] at hle ⊢
          simp [truncPow, truncPowPos, hx, hle, abs_of_nonneg (Real.rpow_nonneg hx _)]
        · rw [abs_of_neg hx] at hle ⊢
          simp [truncPow, truncPowPos, not_le.mpr hx, hle,
            abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hx).le _)]
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs, hval,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hqpos.le,
        ← Real.rpow_mul (abs_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
    exact (Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))).ge
  have hfatou : (∫⁻ x : ℝ^[N], ‖W1p.value uH x‖ₑ ^ (β * q)) ≤ ENNReal.ofReal B := by
    calc (∫⁻ x : ℝ^[N], ‖W1p.value uH x‖ₑ ^ (β * q))
        ≤ ∫⁻ x : ℝ^[N], liminf (fun n : ℕ ↦ ‖truncPow β (n + 1 : ℝ) (W1p.value uH x)‖ₑ ^ q)
            atTop := lintegral_mono hlim_pt
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x : ℝ^[N], ‖truncPow β (n + 1 : ℝ) (W1p.value uH x)‖ₑ ^ q)
            atTop := lintegral_liminf_le' hmeas_n
      _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Eventually.frequently
          (Eventually.of_forall fun n ↦ hbound_L (n + 1 : ℝ) (Nat.cast_add_one_pos n)))
  refine ⟨(hmeas_uH.norm.aemeasurable.pow_const (β * q)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hcongr : (∫⁻ x : ℝ^[N], ‖|W1p.value uH x| ^ (β * q)‖ₑ) =
      ∫⁻ x : ℝ^[N], ‖W1p.value uH x‖ₑ ^ (β * q) := lintegral_congr fun x ↦ by
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
  rw [hcongr]
  exact hfatou.trans_lt ENNReal.ofReal_lt_top

private def moserExp (N : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => sobolevCriticalExp N
  | k + 1 => ((moserExp N p k - (p - 2)) / 2) * sobolevCriticalExp N

private lemma moserExp_ge {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hpstar : p < sobolevCriticalExp N) :
    ∀ k : ℕ, sobolevCriticalExp N + (k : ℝ) * (((N : ℝ) / ((N : ℝ) - 2)) *
      (sobolevCriticalExp N - p)) ≤ moserExp N p k := by
  set θ : ℝ := (N : ℝ) / ((N : ℝ) - 2)
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hθ1 : 1 < θ := by
    dsimp only [θ]; rw [one_lt_div hN2]; linarith
  have hq_eq : sobolevCriticalExp N = 2 * θ := by
    rw [sobolevCriticalExp_def]; dsimp only [θ]; ring
  intro k
  induction k with
  | zero => simp [moserExp]
  | succ k ih =>
    have hstep_eq : moserExp N p (k + 1) = θ * (moserExp N p k - (p - 2)) := by
      simp only [moserExp, hq_eq]; ring
    have hbase : sobolevCriticalExp N ≤ moserExp N p k := by
      have : 0 ≤ (k : ℝ) * (θ * (sobolevCriticalExp N - p)) := by
        have : 0 < sobolevCriticalExp N - p := sub_pos.mpr hpstar
        positivity
      linarith
    rw [hstep_eq, Nat.cast_succ]
    have h1 : (θ - 1) * sobolevCriticalExp N - θ * (p - 2) = θ * (sobolevCriticalExp N - p) := by
      rw [hq_eq]; ring
    nlinarith

private lemma kwong_memLp_all_ge_two {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {u : H₀¹(⊤Ω[N])} (hu_sol : IsAutonomousLimitSol p 1 u) {S : ℝ} (hS : 2 ≤ S) :
    Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ S) volume ∧
      MemLp (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal S) volume := by
  have hhp := isEnergySubcritical_iff.mp hp
  have hp2 : 2 < p := hhp.2.1
  have hSpos : 0 < S := by linarith
  have hmeas_u : AEStronglyMeasurable (W1p.value (u : H¹(⊤Ω[N]))) volume :=
    (Lp.aestronglyMeasurable (W1p.value (u : H¹(⊤Ω[N])))).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])
  have hint_to_memLp : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ S) volume →
      MemLp (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal S) volume := fun hint ↦ by
    have hne0 : ENNReal.ofReal S ≠ 0 := by positivity
    rw [memLp_iff_eLpNorm_of_ne_zero hne0,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 ENNReal.ofReal_ne_top hmeas_u,
      ENNReal.toReal_ofReal hSpos.le]
    have hlt : (∫⁻ x : ℝ^[N], ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ S) < ∞ := by
      have h1 := hint.2
      rw [hasFiniteIntegral_iff_eNorm] at h1
      have hcongr : (∫⁻ x : ℝ^[N], ‖|W1p.value (u : H¹(⊤Ω[N])) x| ^ S‖ₑ) =
          ∫⁻ x : ℝ^[N], ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ S := lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hSpos.le]
      rwa [← hcongr]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne
  by_cases hN3 : 3 ≤ N
  · have hpstar : p < sobolevCriticalExp N := hhp.2.2 hN3
    have hstep_pos : 0 < ((N : ℝ) / ((N : ℝ) - 2)) * (sobolevCriticalExp N - p) := by
      have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
        have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
        linarith
      have : 0 < sobolevCriticalExp N - p := sub_pos.mpr hpstar
      positivity
    have hmoser : ∀ k : ℕ,
        Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ moserExp N p k) volume := by
      intro k
      induction k with
      | zero =>
        exact ((kwong_memLp_of_le_sobolevCritical hhp.1 (le_trans hp2.le hpstar.le)
          (fun _ ↦ le_rfl)).choose_spec.2 u).2.1
      | succ k ih =>
        have hge : sobolevCriticalExp N ≤ moserExp N p k := by
          have := moserExp_ge hN3 hpstar k
          have : 0 ≤ (k : ℝ) * (((N : ℝ) / ((N : ℝ) - 2)) * (sobolevCriticalExp N - p)) :=
            by positivity
          linarith
        exact moser_step_dim_ge_three hN3 hp2 hpstar hge hu_sol ih
    obtain ⟨k, hk⟩ := exists_nat_gt ((S - sobolevCriticalExp N) /
      (((N : ℝ) / ((N : ℝ) - 2)) * (sobolevCriticalExp N - p)))
    have hSle : S ≤ moserExp N p k := by
      have h1 : S - sobolevCriticalExp N <
          (k : ℝ) * (((N : ℝ) / ((N : ℝ) - 2)) * (sobolevCriticalExp N - p)) :=
        (div_lt_iff₀ hstep_pos).mp hk
      linarith [moserExp_ge hN3 hpstar k]
    have hint2 : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (2 : ℝ)) volume := by
      have h2 := (Lp.memLp (W1p.value (u : H¹(⊤Ω[N])))).integrable_sq.mono_measure
        (by rw [Opens.coe_top, Measure.restrict_univ])
      exact h2.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
    have hintS : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ S) volume := by
      refine (hint2.add (hmoser k)).mono'
        (hmeas_u.norm.aemeasurable.pow_const S).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rcases le_total |W1p.value (u : H¹(⊤Ω[N])) x| 1 with hle1 | hge1
      · calc |W1p.value (u : H¹(⊤Ω[N])) x| ^ S
            ≤ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hle1 (by norm_num) hS
          _ ≤ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (2 : ℝ) +
              |W1p.value (u : H¹(⊤Ω[N])) x| ^ moserExp N p k :=
              le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
      · calc |W1p.value (u : H¹(⊤Ω[N])) x| ^ S
            ≤ |W1p.value (u : H¹(⊤Ω[N])) x| ^ moserExp N p k :=
              Real.rpow_le_rpow_of_exponent_le hge1 hSle
          _ ≤ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (2 : ℝ) +
              |W1p.value (u : H¹(⊤Ω[N])) x| ^ moserExp N p k :=
              le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    exact ⟨hintS, hint_to_memLp hintS⟩
  · have h := (kwong_memLp_of_le_sobolevCritical hhp.1 hS (fun h3 ↦ absurd h3 hN3)).choose_spec.2 u
    exact ⟨h.2.1, h.1⟩

end MoserBootstrap

/-! ### De Giorgi--Schauder $C^2$ regularity, strong positivity, and exponential decay -/

section ClassicalRegularity

private lemma lip_abs_rpow_sub_one {p M : ℝ} (hp2 : 2 < p) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |a| ≤ M → |b| ≤ M →
      |(|a| ^ (p - 2) * a - a) - (|b| ^ (p - 2) * b - b)| ≤ L * |a - b| := by
  let φ : ℝ → ℝ := fun t ↦ |t| ^ (p - 2) * t - t
  have hder : ∀ t : ℝ, HasDerivAt φ ((p - 1) * |t| ^ (p - 2) - 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ |s| ^ (p - 2) * s) ((p - 1) * |t| ^ (p - 2)) t := by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have hev : (fun s : ℝ ↦ |s| ^ (p - 2) * s) =ᶠ[𝓝 t] fun s ↦ -((-s) ^ (p - 1)) := by
          filter_upwards [Iio_mem_nhds ht] with s hs
          have hns : 0 < -s := neg_pos.mpr hs
          rw [abs_of_neg hs]
          calc (-s) ^ (p - 2) * s = -((-s) ^ (p - 2) * (-s) ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = -((-s) ^ (p - 2 + 1)) := by rw [← Real.rpow_add hns]
            _ = -((-s) ^ (p - 1)) := by congr 2; ring
        have hd : HasDerivAt (fun s ↦ -((-s) ^ (p - 1))) ((p - 1) * (-t) ^ (p - 2)) t := by
          have h := ((hasDerivAt_neg t).rpow_const (p := p - 1)
            (Or.inl (neg_pos.mpr ht).ne')).neg
          refine h.congr_deriv ?_
          rw [show p - 1 - 1 = p - 2 by ring]; ring
        exact (hd.congr_of_eventuallyEq hev).congr_deriv (by rw [abs_of_neg ht])
      · rw [hasDerivAt_iff_tendsto_slope_zero]
        have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
          simpa [abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0)] using
            ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p - 2)).tendsto 0
              |>.mono_left nhdsWithin_le_nhds)
        have hev : (fun h : ℝ ↦ h⁻¹ • (|0 + h| ^ (p - 2) * (0 + h) - |0| ^ (p - 2) * 0))
            =ᶠ[𝓝[≠] 0] fun h : ℝ ↦ |h| ^ (p - 2) := by
          filter_upwards [self_mem_nhdsWithin] with h hne
          simp only [zero_add, mul_zero, sub_zero, smul_eq_mul]
          rw [mul_left_comm, inv_mul_cancel₀ hne, mul_one]
        simpa [abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0)] using hlim.congr' hev.symm
      · have hev : (fun s : ℝ ↦ |s| ^ (p - 2) * s) =ᶠ[𝓝 t] fun s ↦ s ^ (p - 1) := by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          rw [abs_of_pos hs]
          calc s ^ (p - 2) * s = s ^ (p - 2) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = s ^ (p - 2 + 1) := (Real.rpow_add hs _ _).symm
            _ = s ^ (p - 1) := by congr 1; ring
        have hd : HasDerivAt (fun s ↦ s ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t := by
          have h := (hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl ht.ne')
          refine h.congr_deriv ?_
          dsimp only [id_eq]
          rw [show p - 1 - 1 = p - 2 by ring]; ring
        exact (hd.congr_of_eventuallyEq hev).congr_deriv (by rw [abs_of_pos ht])
    exact h1.sub (hasDerivAt_id t)
  have hp1_nn : 0 ≤ p - 1 := by linarith
  have hp2_nn : 0 ≤ p - 2 := by linarith
  let L : ℝ := (p - 1) * M ^ (p - 2) + 1
  have hL : 0 ≤ L := by positivity
  refine ⟨L, hL, fun a b ha hb ↦ ?_⟩
  have hlip : LipschitzOnWith L.toNNReal φ (Icc (-M) M) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun t _ ↦ (hder t).differentiableAt)
      (fun t ht ↦ ?_) (convex_Icc (-M) M)
    rw [(hder t).deriv]
    change ‖(p - 1) * |t| ^ (p - 2) - 1‖ ≤ (L.toNNReal : ℝ)
    rw [Real.coe_toNNReal L hL, Real.norm_eq_abs]
    have htM : |t| ≤ M := abs_le.mpr ht
    calc |(p - 1) * |t| ^ (p - 2) - 1|
        ≤ |(p - 1) * |t| ^ (p - 2)| + |1| := abs_sub _ _
      _ = (p - 1) * |t| ^ (p - 2) + 1 := by
          rw [abs_of_nonneg (by positivity), abs_one]
      _ ≤ (p - 1) * M ^ (p - 2) + 1 := by gcongr
  have hdist := hlip.dist_le_mul a (abs_le.mp ha) b (abs_le.mp hb)
  simpa only [Real.dist_eq, Real.coe_toNNReal L hL] using hdist

private lemma tail_integral_tendsto_zero {N : ℕ} {h : ℝ^[N] → ℝ} (hh : Integrable h volume) :
    Tendsto (fun n : ℕ ↦ ∫ x in (ball (0 : ℝ^[N]) (n : ℝ))ᶜ, h x) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ ∫ x in (ball (0 : ℝ^[N]) (n : ℝ))ᶜ, h x) =
      fun n : ℕ ↦ ∫ x : ℝ^[N], (ball (0 : ℝ^[N]) (n : ℝ))ᶜ.indicator h x :=
    funext fun n ↦ (integral_indicator isOpen_ball.isClosed_compl.measurableSet).symm
  rw [heq]
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun (n : ℕ) (x : ℝ^[N]) ↦ (ball (0 : ℝ^[N]) (n : ℝ))ᶜ.indicator h x)
    (f := fun _ : ℝ^[N] ↦ (0 : ℝ))
    (fun x ↦ ‖h x‖)
    (fun n ↦ hh.aestronglyMeasurable.indicator isOpen_ball.isClosed_compl.measurableSet)
    hh.norm
    (fun n ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (ball (0 : ℝ^[N]) (n : ℝ))ᶜ
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx])
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨Nat.floor ‖x‖ + 1, fun n hn ↦ by
        have hmem : x ∈ ball (0 : ℝ^[N]) (n : ℝ) := by
          rw [mem_ball_zero_iff]
          have h1 : ‖x‖ < (Nat.floor ‖x‖ + 1 : ℝ) := Nat.lt_floor_add_one ‖x‖
          have h2 : (Nat.floor ‖x‖ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) h).symm⟩))
  simpa only [integral_zero] using hlim

private lemma le_of_ae_le_ball {N : ℕ} {g : ℝ^[N] → ℝ} (hg : Continuous g) {x₀ : ℝ^[N]} {R B : ℝ}
    (hR : 0 < R) (hae : ∀ᵐ x ∂volume.restrict (ball x₀ R), |g x| ≤ B) :
    |g x₀| ≤ B := by
  by_contra hlt; push Not at hlt
  have hopen : IsOpen {x : ℝ^[N] | x ∈ ball x₀ R ∧ B < |g x|} :=
    isOpen_ball.inter (isOpen_lt continuous_const hg.abs)
  have hne : {x : ℝ^[N] | x ∈ ball x₀ R ∧ B < |g x|}.Nonempty := ⟨x₀, mem_ball_self hR, hlt⟩
  have hpos : 0 < volume {x : ℝ^[N] | x ∈ ball x₀ R ∧ B < |g x|} := hopen.measure_pos volume hne
  have hsub : {x : ℝ^[N] | x ∈ ball x₀ R ∧ B < |g x|} ⊆
      {x : ℝ^[N] | B < |g x|} ∩ ball x₀ R := fun x hx ↦ ⟨hx.2, hx.1⟩
  have hle : volume {x : ℝ^[N] | x ∈ ball x₀ R ∧ B < |g x|} ≤ 0 := by
    calc volume {x : ℝ^[N] | x ∈ ball x₀ R ∧ B < |g x|}
        ≤ volume ({x : ℝ^[N] | B < |g x|} ∩ ball x₀ R) := measure_mono hsub
      _ = 0 := by
          rw [← Measure.restrict_apply (isOpen_lt continuous_const hg.abs).measurableSet]
          have h0 : (volume.restrict (ball x₀ R)) {x : ℝ^[N] | ¬ |g x| ≤ B} = 0 := ae_iff.mp hae
          simpa only [not_le] using h0
  exact hpos.not_ge hle

private lemma bdd_of_continuous_tendsto_cocompact {N : ℕ} {g : ℝ^[N] → ℝ}
    (hg_cont : Continuous g) (hg_lim : Tendsto g (cocompact ℝ^[N]) (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ^[N], |g x| ≤ M := by
  have hev := (cobounded_eq_cocompact (α := ℝ^[N]) ▸ hg_lim).eventually
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  obtain ⟨R1, -, hR1⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  obtain ⟨xK, _, hxK⟩ := (isCompact_closedBall (0 : ℝ^[N]) (max R1 1)).exists_isMaxOn
    (nonempty_closedBall.mpr (by positivity)) hg_cont.abs.continuousOn
  refine ⟨max |g xK| 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ max R1 1
  · exact (hxK (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
  · push Not at hx
    have h1 : |g x| < 1 := by
      have := hR1 (show R1 ≤ ‖x‖ from le_of_lt (lt_of_le_of_lt (le_max_left R1 1) hx))
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using this
    exact h1.le.trans (le_max_right _ _)

private lemma tendsto_zero_of_local_L2_Lp_bound {m : ℕ} {g uval fu : ℝ^[m] → ℝ} {r0 : ℝ≥0}
    {D c1 c2 : ℝ} (hr1 : 1 < r0) (hDpos : 0 < D) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hu2_int : Integrable (fun x : ℝ^[m] ↦ uval x ^ 2) volume)
    (hfu_int : Integrable (fun x : ℝ^[m] ↦ |fu x| ^ (r0 : ℝ)) volume)
    (hfu_r0 : MemLp fu r0 volume)
    (hpt_bd : ∀ x₀ : ℝ^[m], |g x₀| ≤ D * (c1 * √(∫ y in ball x₀ 2, uval y ^ 2) +
      c2 * (eLpNorm fu r0 (volume.restrict (ball x₀ 2))).toReal)) :
    Tendsto g (cocompact ℝ^[m]) (𝓝 0) := by
  rw [← cobounded_eq_cocompact, Metric.tendsto_nhds]
  intro ε hε
  rw [hasBasis_cobounded_norm.eventually_iff]
  have hlim1 : Tendsto (fun k : ℕ ↦
      √(∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, uval x ^ 2)) atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ fun k : ℕ ↦
      ∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, uval x ^ 2) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tail_integral_tendsto_zero hu2_int)
  have hlim2 : Tendsto (fun k : ℕ ↦
      (∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, |fu x| ^ (r0 : ℝ)) ^ (1 / (r0 : ℝ))) atTop (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ t ^ (1 / (r0 : ℝ))) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
    change Tendsto ((fun t : ℝ ↦ t ^ (1 / (r0 : ℝ))) ∘ fun k : ℕ ↦
      ∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, |fu x| ^ (r0 : ℝ)) atTop (𝓝 0)
    simpa only [Real.zero_rpow (by positivity : (1 / (r0 : ℝ)) ≠ 0)] using
      (hc.tendsto 0).comp (tail_integral_tendsto_zero hfu_int)
  have hlim_tot : Tendsto (fun k : ℕ ↦
      D * (c1 * √(∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, uval x ^ 2) +
        c2 * (∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, |fu x| ^ (r0 : ℝ)) ^ (1 / (r0 : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hlim1.const_mul c1).add (hlim2.const_mul c2)).const_mul D
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim_tot ε hε)
  have hk_lt : D * (c1 * √(∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, uval x ^ 2) +
      c2 * (∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, |fu x| ^ (r0 : ℝ)) ^ (1 / (r0 : ℝ))) < ε := by
    have h := hk k le_rfl
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  refine ⟨(k : ℝ) + 2, trivial, fun x₀ hx₀ ↦ ?_⟩
  have hx₀' : (k : ℝ) + 2 ≤ ‖x₀‖ := hx₀
  rw [Real.dist_eq, sub_zero]
  have hsub_ball : ball x₀ 2 ⊆ (ball (0 : ℝ^[m]) (k : ℝ))ᶜ := fun y hy ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    rw [mem_ball, dist_eq_norm] at hy
    have htri : ‖x₀‖ - ‖y‖ ≤ ‖y - x₀‖ := by
      have := norm_sub_norm_le x₀ y; rwa [norm_sub_rev] at this
    linarith
  have hI1 : √(∫ y in ball x₀ 2, uval y ^ 2) ≤
      √(∫ y in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, uval y ^ 2) :=
    Real.sqrt_le_sqrt (setIntegral_mono_set hu2_int.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_ball))
  have hI2 : (eLpNorm fu r0 (volume.restrict (ball x₀ 2))).toReal ≤
      (∫ y in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, |fu y| ^ (r0 : ℝ)) ^ (1 / (r0 : ℝ)) := by
    have hmono := eLpNorm_mono_measure (f := fu) (p := (r0 : ℝ≥0∞))
      (Measure.restrict_mono hsub_ball (le_refl volume))
    have hne0 : (r0 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hr1).ne'
    have hfu_compl : MemLp fu r0 (volume.restrict (ball (0 : ℝ^[m]) (k : ℝ))ᶜ) :=
      hfu_r0.restrict _
    have hto : (eLpNorm fu r0 (volume.restrict (ball x₀ 2))).toReal ≤
        (eLpNorm fu r0 (volume.restrict (ball (0 : ℝ^[m]) (k : ℝ))ᶜ)).toReal :=
      ENNReal.toReal_mono hfu_compl.eLpNorm_lt_top.ne hmono
    refine hto.trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 ENNReal.coe_ne_top
      hfu_compl.aestronglyMeasurable, ENNReal.coe_toReal, ← ENNReal.toReal_rpow]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
      hfu_int.integrableOn.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun y ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
  calc |g x₀| ≤ D * (c1 * √(∫ y in ball x₀ 2, uval y ^ 2) +
        c2 * (eLpNorm fu r0 (volume.restrict (ball x₀ 2))).toReal) := hpt_bd x₀
    _ ≤ D * (c1 * √(∫ y in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, uval y ^ 2) +
        c2 * (∫ y in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, |fu y| ^ (r0 : ℝ)) ^ (1 / (r0 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hI1 hc1)
        (mul_le_mul_of_nonneg_left hI2 hc2)) hDpos.le
    _ < ε := hk_lt

private lemma schauder_pos_exp_of_holder {n : ℕ} {p : ℝ} (hp2 : 2 < p)
    {u : H₀¹(⊤Ω[n + 1])} (hu_ne : u ≠ 0)
    (hu_nn : ∀ᵐ x : ℝ^[n + 1], 0 ≤ W1p.value (u : H¹(⊤Ω[n + 1])) x)
    {g fg : ℝ^[n + 1] → ℝ}
    (hg_def : g = TauCeti.MeasureTheory.preciseRepresentative volume
      (W1p.value (u : H¹(⊤Ω[n + 1]))))
    (hfg_def : fg = fun x ↦ |g x| ^ (p - 2) * g x - g x)
    {Cα α : ℝ≥0} (hαpos : 0 < α) (hα1 : α ≤ 1)
    (hg_holder : HolderWith Cα α g) (hg_tendsto0 : Tendsto g (cocompact ℝ^[n + 1]) (𝓝 0))
    (hfg_2 : MemLp fg 2 (volume.restrict ⊤Ω[n + 1]))
    (hweak_fg : ∀ v : H₀¹(⊤Ω[n + 1]),
      energyFormH1 (fun _ ↦ 1) 0 0 (u : H¹(⊤Ω[n + 1])) (v : H¹(⊤Ω[n + 1])) =
        ∫ x in ⊤Ω[n + 1], fg x * W1p.value (v : H¹(⊤Ω[n + 1])) x) :
    ContDiff ℝ 2 g ∧ (∀ x : ℝ^[n + 1], 0 < g x) ∧
      (∀ x : ℝ^[n + 1], -Δ g x + g x = (g x) ^ (p - 1)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ^[n + 1], g x ≤ C * Real.exp (-(1 / 2) * ‖x‖) := by
  let uH : H¹(⊤Ω[n + 1]) := (u : H¹(⊤Ω[n + 1]))
  have hg_cont : Continuous g := hg_holder.continuous hαpos
  have hug : (W1p.value uH : ℝ^[n + 1] → ℝ) =ᵐ[volume] g := by
    rw [hg_def]
    exact (W1p.ae_eq_preciseRepresentative uH).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  obtain ⟨M, hM0, hg_bdd⟩ := bdd_of_continuous_tendsto_cocompact hg_cont hg_tendsto0
  obtain ⟨L, hL0, hLip⟩ := lip_abs_rpow_sub_one hp2 hM0
  let β : ℝ≥0 := α / 2
  have hβpos : 0 < β := half_pos hαpos
  have hβlt1 : β < 1 := (half_lt_self hαpos).trans_le hα1
  have hfg_loc : ∀ x ∈ (⊤Ω[n + 1] : Set ℝ^[n + 1]),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K β fg T := fun x _ ↦ by
    let K : ℝ≥0 := (L * (Cα : ℝ) * (2 : ℝ) ^ (β : ℝ)).toNNReal
    refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, K, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
    have hdist_le2 : dist y z ≤ 2 := by
      calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
        _ = dist y x + dist z x := by rw [dist_comm x z]
        _ ≤ 1 + 1 := add_le_add (le_of_lt hy) (le_of_lt hz)
        _ = 2 := by norm_num
    have hdg_yz : dist (g y) (g z) ≤ (Cα : ℝ) * dist y z ^ (α : ℝ) :=
      (hg_holder.holderOnWith Set.univ).dist_le (mem_univ y) (mem_univ z)
    have hα_eq : (α : ℝ) = (β : ℝ) + (β : ℝ) := by dsimp only [β]; push_cast; ring
    have hrpow_split : dist y z ^ (α : ℝ) ≤ (2 : ℝ) ^ (β : ℝ) * dist y z ^ (β : ℝ) := by
      by_cases h0 : dist y z = 0
      · rw [h0, Real.zero_rpow (NNReal.coe_pos.mpr hαpos).ne',
          Real.zero_rpow (NNReal.coe_pos.mpr hβpos).ne', mul_zero]
      · have hdpos : 0 < dist y z := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
        rw [hα_eq, Real.rpow_add hdpos]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow dist_nonneg hdist_le2 β.coe_nonneg) (by positivity)
    rw [Real.dist_eq] at hdg_yz ⊢
    rw [Real.coe_toNNReal _ (by positivity)]
    have hlip_yz : |fg y - fg z| ≤ L * |g y - g z| := by
      rw [hfg_def]; exact hLip (g y) (g z) (hg_bdd y) (hg_bdd z)
    calc |fg y - fg z| ≤ L * |g y - g z| := hlip_yz
      _ ≤ L * ((Cα : ℝ) * dist y z ^ (α : ℝ)) := by gcongr
      _ ≤ L * ((Cα : ℝ) * ((2 : ℝ) ^ (β : ℝ) * dist y z ^ (β : ℝ))) := by gcongr
      _ = L * (Cα : ℝ) * (2 : ℝ) ^ (β : ℝ) * dist y z ^ (β : ℝ) := by ring
  have hschauder := TauCeti.PDE.contDiffOn_preciseRepresentative_and_neg_laplacian_eq hβpos hβlt1
    hfg_2 hweak_fg le_rfl hfg_loc
  rw [← hg_def] at hschauder
  have hg_cd : ContDiff ℝ 2 g := contDiffOn_univ.mp (by simpa using hschauder.1)
  have hg_nn : ∀ x : ℝ^[n + 1], 0 ≤ g x := fun x ↦ by
    by_contra hlt; push Not at hlt
    have hpos : 0 < volume {y : ℝ^[n + 1] | g y < 0} :=
      (isOpen_lt hg_cont continuous_const).measure_pos volume ⟨x, hlt⟩
    have hae_g : ∀ᵐ y : ℝ^[n + 1], 0 ≤ g y := by
      filter_upwards [hu_nn, hug] with y hy hgy; rwa [← hgy]
    have hzero : volume {y : ℝ^[n + 1] | g y < 0} = 0 := by
      have h1 : volume {y : ℝ^[n + 1] | ¬ 0 ≤ g y} = 0 := ae_iff.mp hae_g
      simpa only [not_le] using h1
    exact hpos.ne' hzero
  have hg_pde : ∀ x : ℝ^[n + 1], -Δ g x + g x = (g x) ^ (p - 1) := fun x ↦ by
    have h1 := hschauder.2 x (mem_univ x)
    rw [hfg_def] at h1
    have hpow : |g x| ^ (p - 2) * g x = (g x) ^ (p - 1) := by
      rw [abs_of_nonneg (hg_nn x)]
      rcases eq_or_lt_of_le (hg_nn x) with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
    linarith
  have hg_pos : ∀ x : ℝ^[n + 1], 0 < g x := fun a ↦ by
    rcases eq_or_lt_of_le (hg_nn a) with ha0 | hpos
    · exfalso
      have hconst := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
        (u := g) (b := fun _ ↦ (0 : ℝ^[n + 1])) (c := fun _ ↦ (1 : ℝ))
        isOpen_univ (mem_univ a) isPreconnected_univ (fun x _ ↦ hg_cd.contDiffAt)
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ isBoundedUnder_const) (fun _ _ ↦ isBoundedUnder_const)
        (fun x _ ↦ by
          simp only [map_zero, add_zero, one_mul]
          linarith [hg_pde x, Real.rpow_nonneg (hg_nn x) (p - 1)])
        ha0.symm.le (fun x _ ↦ ha0 ▸ hg_nn x)
      refine hu_ne (Subtype.ext (W1p.ext_value_ae (u := uH) (v := 0) ?_))
      filter_upwards [W1p.ae_eq_preciseRepresentative uH,
        W1p.value_zero_ae (mu := volume) (Omega := ⊤Ω[n + 1]) (p := 2)] with x hgx hzx
      rw [hgx, hzx, Pi.zero_apply]
      change TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value uH) x = 0
      rw [← hg_def, hconst (mem_univ x), Function.const_apply, ← ha0]
    · exact hpos
  have hexp : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ^[n + 1], g x ≤ C * Real.exp (-(1 / 2) * ‖x‖) := by
    have hpow0 : Tendsto (fun x : ℝ^[n + 1] ↦ (g x) ^ (p - 2)) (cocompact ℝ^[n + 1]) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t ^ (p - 2)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
      change Tendsto ((fun t : ℝ ↦ t ^ (p - 2)) ∘ g) (cocompact ℝ^[n + 1]) (𝓝 0)
      simpa only [Real.zero_rpow (by linarith : p - 2 ≠ 0)] using (hc.tendsto 0).comp hg_tendsto0
    have hev := (cobounded_eq_cocompact (α := ℝ^[n + 1]) ▸ hpow0).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 3 / 4 by norm_num))
    obtain ⟨R0, -, hR0⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
    let R : ℝ := max R0 1
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
    let C : ℝ := max M 1 * Real.exp (R / 2)
    refine ⟨C, by positivity, fun x ↦ ?_⟩
    by_cases hx : R ≤ ‖x‖
    · have hdec := le_mul_exp_of_mul_le_laplacian (u := g)
        (V := fun y ↦ 1 - (g y) ^ (p - 2)) (R := R) (c := 1 / 2) (M := max M 1)
        hRpos (by norm_num) (by positivity) hg_cont.continuousOn (fun y _ ↦ hg_cd.contDiffAt)
        (fun y hy ↦ by
          have hlt : (g y) ^ (p - 2) < 3 / 4 :=
            hR0 (show R0 ≤ ‖y‖ from le_of_lt (lt_of_le_of_lt (le_max_left R0 1) hy))
          linarith)
        (fun y _ ↦ by
          have hp_eq : (g y) ^ (p - 2) * g y = (g y) ^ (p - 1) := by
            rw [← Real.rpow_add_one (hg_pos y).ne']; congr 1; ring
          linarith [hg_pde y])
        (fun y _ ↦ (le_abs_self (g y)).trans ((hg_bdd y).trans (le_max_left M 1)))
        hg_tendsto0 hx
      refine hdec.trans_eq ?_; dsimp only [C]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    · push Not at hx
      have h1 : g x ≤ max M 1 := (le_abs_self (g x)).trans ((hg_bdd x).trans (le_max_left M 1))
      have h2 : (1 : ℝ) ≤ Real.exp (R / 2) * Real.exp (-(1 / 2) * ‖x‖) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc g x ≤ max M 1 * 1 := by linarith
        _ ≤ max M 1 * (Real.exp (R / 2) * Real.exp (-(1 / 2) * ‖x‖)) := by gcongr
        _ = C * Real.exp (-(1 / 2) * ‖x‖) := by dsimp only [C]; ring
  exact ⟨hg_cd, hg_pos, hg_pde, hexp⟩

private lemma degiorgi_holder_and_decay {n : ℕ} {u : H₀¹(⊤Ω[n + 1])} {fu : ℝ^[n + 1] → ℝ}
    {r0 : ℝ≥0} (hr1 : (1 : ℝ≥0) < r0) (hrn : (Fintype.card (Fin (n + 1)) : ℝ) < 2 * (r0 : ℝ))
    (hfu_int : Integrable (fun x : ℝ^[n + 1] ↦ |fu x| ^ (r0 : ℝ)) volume)
    (hfu_r0 : MemLp fu r0 (volume.restrict ⊤Ω[n + 1]))
    (hweak_fu : ∀ v : H₀¹(⊤Ω[n + 1]),
      energyFormH1 (fun _ ↦ 1) 0 0 (u : H¹(⊤Ω[n + 1])) (v : H¹(⊤Ω[n + 1])) =
        ∫ x in ⊤Ω[n + 1], fu x * W1p.value (v : H¹(⊤Ω[n + 1])) x) :
    ∃ (Cα α : ℝ≥0), 0 < α ∧ α ≤ 1 ∧
      HolderWith Cα α
        (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : H¹(⊤Ω[n + 1])))) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : H¹(⊤Ω[n + 1]))))
        (cocompact ℝ^[n + 1]) (𝓝 0) := by
  let uH : H¹(⊤Ω[n + 1]) := u
  let g : ℝ^[n + 1] → ℝ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value uH)
  have hug : (W1p.value uH : ℝ^[n + 1] → ℝ) =ᵐ[volume] g :=
    (W1p.ae_eq_preciseRepresentative uH).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  obtain ⟨α₀, hα₀_pos, hα₀_le1, hdg_all⟩ := exists_holderOnWith_preciseRepresentative_of_memLp
    (ι := Fin (n + 1)) (mu := (volume : Measure ℝ^[n + 1])) (lam := 1) (Lam := 1)
  have hgain : 0 < 2 - (Fintype.card (Fin (n + 1)) : ℝ) / (r0 : ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (NNReal.coe_pos.mpr (zero_lt_one.trans hr1))).mpr hrn)
  set αr : ℝ := min (α₀ / 2) (2 - (Fintype.card (Fin (n + 1)) : ℝ) / (r0 : ℝ))
  have hαr : 0 < αr := lt_min (half_pos hα₀_pos) hgain
  let α : ℝ≥0 := αr.toNNReal
  have hαpos : 0 < α := Real.toNNReal_pos.mpr hαr
  have hα_coe : (α : ℝ) = αr := Real.coe_toNNReal _ hαr.le
  have hα_lt : (α : ℝ) < α₀ := hα_coe ▸ (min_le_left _ _).trans_lt (half_lt_self hα₀_pos)
  have hα1 : α ≤ 1 := by exact_mod_cast hα_lt.le.trans hα₀_le1
  obtain ⟨Cdg, -, hHolder⟩ := hdg_all hr1 hrn hαpos hα_lt (hα_coe ▸ min_le_right _ _)
  have hHolderUniv := hHolder (Omega := ⊤Ω[n + 1]) (K := Set.univ) (R := 1)
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const hfu_r0 hweak_fu
    zero_lt_one (by simp)
  let Cα : ℝ≥0 := (Cdg * (1 : ℝ) ^ (-(α : ℝ)) *
    ((1 : ℝ) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
        √(∫ y in ⊤Ω[n + 1], W1p.value uH y ^ 2) +
      (1 : ℝ) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / (r0 : ℝ)) *
        (eLpNorm fu r0 (volume.restrict ⊤Ω[n + 1])).toReal / 1)).toNNReal
  have hg_holder : HolderWith Cα α g := fun x y ↦ hHolderUniv x (mem_univ x) y (mem_univ y)
  have hg_cont : Continuous g := hg_holder.continuous hαpos
  obtain ⟨D, hDpos, hD⟩ := exists_ae_abs_value_le_mul_add_of_memLp (ι := Fin (n + 1))
    (mu := (volume : Measure ℝ^[n + 1])) (lam := 1) (Lam := 1) hr1 hrn
  have hpt_bd : ∀ x₀ : ℝ^[n + 1], |g x₀| ≤
      D * ((2 : ℝ) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
          √(∫ x in ball x₀ 2, W1p.value uH x ^ 2) +
        (2 : ℝ) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / (r0 : ℝ)) *
          (eLpNorm fu r0 (volume.restrict (ball x₀ 2))).toReal / 1) := fun x₀ ↦ by
    have hae := hD (Omega := ⊤Ω[n + 1]) (x₀ := x₀) (R := 2)
      (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const
      (hfu_r0.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl))
      hweak_fu zero_lt_two (subset_univ _)
    have hae_g : ∀ᵐ x ∂volume.restrict (ball x₀ (2 / 2)), |g x| ≤
        D * ((2 : ℝ) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
            √(∫ y in ball x₀ 2, W1p.value uH y ^ 2) +
          (2 : ℝ) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / (r0 : ℝ)) *
            (eLpNorm fu r0 (volume.restrict (ball x₀ 2))).toReal / 1) := by
      filter_upwards [hae, ae_restrict_of_ae hug] with x hx hgx; rwa [← hgx]
    exact le_of_ae_le_ball hg_cont (by norm_num) hae_g
  exact ⟨Cα, α, hαpos, hα1, hg_holder, tendsto_zero_of_local_L2_Lp_bound (g := g)
    (c1 := (2 : ℝ) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2))
    (c2 := (2 : ℝ) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / (r0 : ℝ)))
    hr1 hDpos (by positivity) (by positivity)
    ((Lp.memLp (W1p.value uH)).integrable_sq.mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ]))
    hfu_int (by simpa only [Opens.coe_top, Measure.restrict_univ] using hfu_r0)
    fun x₀ ↦ by simpa only [div_one] using hpt_bd x₀⟩

private lemma memLp_and_weak_fu {n : ℕ} {p : ℝ} (hp : IsEnergySubcritical (n + 1) p)
    {u : H₀¹(⊤Ω[n + 1])} (hu_sol : IsAutonomousLimitSol p 1 u)
    {fu : ℝ^[n + 1] → ℝ}
    (hfu_def : fu = fun x ↦ |W1p.value (u : H¹(⊤Ω[n + 1])) x| ^ (p - 2) *
      W1p.value (u : H¹(⊤Ω[n + 1])) x - W1p.value (u : H¹(⊤Ω[n + 1])) x) :
    (∀ r : ℝ, 2 ≤ r →
      Integrable (fun x : ℝ^[n + 1] ↦ |fu x| ^ r) volume ∧
        MemLp fu (ENNReal.ofReal r) volume) ∧
    (∀ v : H₀¹(⊤Ω[n + 1]),
      energyFormH1 (fun _ ↦ 1) 0 0 (u : H¹(⊤Ω[n + 1])) (v : H¹(⊤Ω[n + 1])) =
        ∫ x in ⊤Ω[n + 1], fu x * W1p.value (v : H¹(⊤Ω[n + 1])) x) := by
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  let uH : H¹(⊤Ω[n + 1]) := u
  have hmeas_uH : AEStronglyMeasurable (W1p.value uH) volume :=
    (Lp.aestronglyMeasurable (W1p.value uH)).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])
  constructor
  · intro r hr
    have hu_r := kwong_memLp_all_ge_two hp hu_sol hr
    have hu_rp := kwong_memLp_all_ge_two hp hu_sol (show 2 ≤ r * (p - 1) by nlinarith)
    have hpow_meas : AEStronglyMeasurable
        (fun x ↦ |W1p.value uH x| ^ (p - 2) * W1p.value uH x) volume :=
      ((hmeas_uH.norm.aemeasurable.pow_const (p - 2)).mul
        hmeas_uH.aemeasurable).aestronglyMeasurable
    have hpow_mem : MemLp (fun x ↦ |W1p.value uH x| ^ (p - 2) * W1p.value uH x)
        (ENNReal.ofReal r) volume := by
      rw [memLp_iff_eLpNorm_of_ne_zero (by positivity), eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (by positivity) ENNReal.ofReal_ne_top hpow_meas, ENNReal.toReal_ofReal (by linarith)]
      have hlt : (∫⁻ x : ℝ^[n + 1], ‖|W1p.value uH x| ^ (p - 2) * W1p.value uH x‖ₑ ^ r) < ∞ := by
        have h1 := hu_rp.1.2; rw [hasFiniteIntegral_iff_eNorm] at h1
        have hcongr : (∫⁻ x : ℝ^[n + 1], ‖|W1p.value uH x| ^ (r * (p - 1))‖ₑ) =
            ∫⁻ x : ℝ^[n + 1], ‖|W1p.value uH x| ^ (p - 2) * W1p.value uH x‖ₑ ^ r :=
          lintegral_congr fun x ↦ by
            have hprod : |(|W1p.value uH x| ^ (p - 2) * W1p.value uH x)| =
                |W1p.value uH x| ^ (p - 1) := by
              rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
              by_cases h0 : W1p.value uH x = 0
              · simp [h0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
              · rw [← Real.rpow_add_one (abs_pos.mpr h0).ne']; congr 1; ring
            rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs, hprod,
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by linarith),
              ← Real.rpow_mul (abs_nonneg _), mul_comm (p - 1) r]
        rwa [← hcongr]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne
    have hsub : MemLp fu (ENNReal.ofReal r) volume := by
      rw [hfu_def]; exact hpow_mem.sub hu_r.2
    refine ⟨?_, hsub⟩
    have hfin := hsub.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hsub.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith)] at hfin
    have hlint_lt : (∫⁻ x : ℝ^[n + 1], ‖fu x‖ₑ ^ r) < ∞ := by
      by_contra htop; push Not at htop
      change (∫⁻ x : ℝ^[n + 1], ‖fu x‖ₑ ^ r) ^ (1 / r) < ∞ at hfin
      rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by positivity)] at hfin
      exact lt_irrefl ∞ hfin
    refine ⟨(hsub.aestronglyMeasurable.norm.aemeasurable.pow_const r).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr : (∫⁻ x : ℝ^[n + 1], ‖|fu x| ^ r‖ₑ) = ∫⁻ x : ℝ^[n + 1], ‖fu x‖ₑ ^ r :=
      lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
    rwa [hcongr]
  · intro v
    have hu_weak := isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hu_sol)
    let vH : H¹(⊤Ω[n + 1]) := v
    rw [energyFormH1_one_zero_zero_eq_inner]
    have hw : ⟪W1p.gradient uH, W1p.gradient vH⟫_ℝ + ⟪W1p.value uH, W1p.value vH⟫_ℝ =
        ∫ x in ⊤Ω[n + 1], |W1p.value uH x| ^ (p - 2) * W1p.value uH x * W1p.value vH x := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero, add_zero, one_mul] using (hu_weak v).2.2
    have hval_in : ⟪W1p.value uH, W1p.value vH⟫_ℝ =
        ∫ x in ⊤Ω[n + 1], W1p.value uH x * W1p.value vH x := by
      rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hint_u : Integrable (fun x ↦ W1p.value uH x * W1p.value vH x)
        (volume.restrict ⊤Ω[n + 1]) :=
      (Lp.memLp (W1p.value uH)).integrable_mul (Lp.memLp (W1p.value vH))
    have hsub_int : (∫ x in ⊤Ω[n + 1], fu x * W1p.value vH x) =
        (∫ x in ⊤Ω[n + 1], |W1p.value uH x| ^ (p - 2) * W1p.value uH x * W1p.value vH x) -
        ∫ x in ⊤Ω[n + 1], W1p.value uH x * W1p.value vH x := by
      rw [← integral_sub (hu_weak v).2.1 hint_u]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by rw [hfu_def]; ring)
    change ⟪W1p.gradient uH, W1p.gradient vH⟫_ℝ = ∫ x in ⊤Ω[n + 1], fu x * W1p.value vH x
    linarith

/-- **Classical $C^2$ regularity, strict positivity, and exponential decay** for every nonzero
a.e.-nonnegative weak solution of $-\Delta u + u = |u|^{p-2} u$ on $\mathbb{R}^N$. -/
theorem kwong_classical_regularity_one {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {u : H₀¹(⊤Ω[N])} (hu_ne : u ≠ 0)
    (hu_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (u : H¹(⊤Ω[N])) x)
    (hu_sol : IsAutonomousLimitSol p 1 u) :
    ∃ g : ℝ^[N] → ℝ,
      ContDiff ℝ 2 g ∧
      ((W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] g) ∧
      (∀ x : ℝ^[N], 0 < g x) ∧
      (∀ x : ℝ^[N], -Δ g x + g x = (g x) ^ (p - 1)) ∧
      Tendsto g (cocompact ℝ^[N]) (𝓝 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ^[N], g x ≤ C * Real.exp (-(1 / 2) * ‖x‖) := by
  have hhp := isEnergySubcritical_iff.mp hp
  cases N with
  | zero => exact absurd hhp.1 (by omega)
  | succ n =>
    let g : ℝ^[n + 1] → ℝ :=
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : H¹(⊤Ω[n + 1])))
    have hug : (W1p.value (u : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ) =ᵐ[volume] g :=
      (W1p.ae_eq_preciseRepresentative (u : H¹(⊤Ω[n + 1]))).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    let fu : ℝ^[n + 1] → ℝ := fun x ↦
      |W1p.value (u : H¹(⊤Ω[n + 1])) x| ^ (p - 2) * W1p.value (u : H¹(⊤Ω[n + 1])) x -
        W1p.value (u : H¹(⊤Ω[n + 1])) x
    let fg : ℝ^[n + 1] → ℝ := fun x ↦ |g x| ^ (p - 2) * g x - g x
    have hfug : fu =ᵐ[volume] fg := hug.mono fun x hx ↦ by dsimp only [fu, fg]; rw [hx]
    obtain ⟨hmem_fu, hweak_fu⟩ := memLp_and_weak_fu hp hu_sol (fu := fu) rfl
    let r0 : ℝ≥0 := ((n + 2 : ℕ) : ℝ≥0)
    have hr1 : (1 : ℝ≥0) < r0 := by dsimp only [r0]; exact_mod_cast (show 1 < n + 2 by omega)
    have hrn : (Fintype.card (Fin (n + 1)) : ℝ) < 2 * (r0 : ℝ) := by
      simp only [Fintype.card_fin, r0, NNReal.coe_natCast]; push_cast; linarith
    have hr2 : (2 : ℝ) ≤ (r0 : ℝ) := by
      simp only [r0, NNReal.coe_natCast]; exact_mod_cast (show 2 ≤ n + 2 by omega)
    have hfu_r0 : MemLp fu r0 (volume.restrict ⊤Ω[n + 1]) := by
      simpa only [Opens.coe_top, Measure.restrict_univ, ENNReal.ofReal_coe_nnreal] using
        (hmem_fu (r0 : ℝ) hr2).2
    have hfu_2 : MemLp fu 2 (volume.restrict ⊤Ω[n + 1]) := by
      simpa only [Opens.coe_top, Measure.restrict_univ, ENNReal.ofReal_ofNat] using
        (hmem_fu 2 le_rfl).2
    have hfg_2 : MemLp fg 2 (volume.restrict ⊤Ω[n + 1]) :=
      hfu_2.ae_eq (hfug.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ])))
    have hweak_fg : ∀ v : H₀¹(⊤Ω[n + 1]),
        energyFormH1 (fun _ ↦ 1) 0 0 (u : H¹(⊤Ω[n + 1])) (v : H¹(⊤Ω[n + 1])) =
          ∫ x in ⊤Ω[n + 1], fg x * W1p.value (v : H¹(⊤Ω[n + 1])) x := fun v ↦ by
      rw [hweak_fu v]
      exact integral_congr_ae ((hfug.filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))).mono fun x hx ↦ by
          dsimp only; rw [hx])
    obtain ⟨Cα, α, hαpos, hα1, hg_holder, hg_tendsto0⟩ :=
      degiorgi_holder_and_decay hr1 hrn (hmem_fu (r0 : ℝ) hr2).1 hfu_r0 hweak_fu
    obtain ⟨hg_cd, hg_pos, hg_pde, hexp⟩ := schauder_pos_exp_of_holder hhp.2.1 hu_ne hu_nn
      (g := g) (fg := fg) rfl rfl hαpos hα1 hg_holder hg_tendsto0 hfg_2 hweak_fg
    exact ⟨g, hg_cd, hug, hg_pos, hg_pde, hg_tendsto0, hexp⟩

end ClassicalRegularity

/-! ### Explicit 1D ground-state classification -/

section OneDimClassification

/-- Explicit positive radial ground-state profile in dimension $N = 1$ at frequency $\lambda = 1$:
$w_{\mathrm{rad}}(r) = (p / 2)^{1/(p-2)} \cosh\bigl(\frac{p-2}{2} r\bigr)^{-2/(p-2)}$. -/
def kwongSechProfile (p r : ℝ) : ℝ :=
  (p / 2) ^ (1 / (p - 2)) * (Real.cosh ((p - 2) / 2 * r)) ^ (-(2 / (p - 2)))

/-- `kwongSechProfile p` is $C^2$ on $\mathbb{R}$. -/
theorem kwong_sechProfile_contDiff {p : ℝ} : ContDiff ℝ 2 (kwongSechProfile p) :=
  contDiff_const.mul <| contDiff_iff_contDiffAt.mpr fun _ ↦
    ((Real.contDiff_cosh (n := 2)).comp
      (contDiff_const.mul contDiff_id)).contDiffAt.rpow_const_of_ne
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)))

/-- `kwongSechProfile p` is strictly positive everywhere on $\mathbb{R}$. -/
theorem kwong_sechProfile_pos {p : ℝ} (hp2 : 2 < p) (r : ℝ) : 0 < kwongSechProfile p r := by
  have : 0 < Real.cosh ((p - 2) / 2 * r) := lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)
  dsimp only [kwongSechProfile]; positivity

/-- `kwongSechProfile p` is strictly decreasing on $[0, \infty)$. -/
theorem kwong_sechProfile_strictAntiOn {p : ℝ} (hp2 : 2 < p) :
    StrictAntiOn (kwongSechProfile p) (Ici 0) := by
  have hα : 0 < (p - 2) / 2 := by linarith
  have hcosh_mono : StrictMonoOn Real.cosh (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn fun t ht ↦ by
      rw [Real.deriv_cosh]
      exact Real.sinh_pos_iff.mpr (by simpa only [interior_Ici, mem_Ioi] using ht)
  intro r₁ hr₁ r₂ hr₂ hlt; dsimp only [kwongSechProfile]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _))
      (hcosh_mono (mul_nonneg hα.le hr₁) (mul_nonneg hα.le hr₂) (mul_lt_mul_of_pos_left hlt hα))
      (neg_lt_zero.mpr (div_pos zero_lt_two (sub_pos.mpr hp2)))) (by positivity)

private lemma laplacian_dim_one_eq_deriv_deriv {g : ℝ^[1] → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ) :
    Δ g (EuclideanSpace.single 0 t) =
      deriv (deriv (fun s : ℝ ↦ g (EuclideanSpace.single 0 s))) t := by
  let e0 : ℝ^[1] := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have hsingle : ∀ s : ℝ, EuclideanSpace.single (0 : Fin 1) s = s • e0 := fun s ↦ by
    ext i; fin_cases i; simp [e0]
  have hf_eq : (fun s : ℝ ↦ g (EuclideanSpace.single 0 s)) = fun s ↦ g (s • e0) :=
    funext fun s ↦ congrArg g (hsingle s)
  rw [hsingle t, hf_eq]
  have hfd_diff : ∀ x : ℝ^[1], DifferentiableAt ℝ (fderiv ℝ g) x := fun x ↦
    (hg.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 1) ℝ) (hfd_diff _),
    Fin.sum_univ_one]
  have hlin : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ s • e0) e0 r := fun r ↦
    ((hasDerivAt_id r).smul_const e0).congr_deriv (one_smul ℝ e0)
  have hd1 : ∀ s : ℝ, deriv (fun r : ℝ ↦ g (r • e0)) s = fderiv ℝ g (s • e0) e0 := fun s ↦
    ((hg.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hlin s)).deriv
  have hd2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (s • e0) e0)
      (fderiv ℝ (fun y ↦ fderiv ℝ g y e0) (t • e0) e0) t := by
    have h2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y e0) (t • e0) :=
      (hfd_diff (t • e0)).clm_apply (differentiableAt_const e0)
    exact h2.hasFDerivAt.comp_hasDerivAt t (hlin t)
  rw [funext hd1, hd2.deriv]

/-- **1D uniqueness**: every positive decaying $C^2$ solution of $-\Delta g + g = g^{p-1}$ on
$\mathbb{R}^1$ ($p > 2$) is a translate of `kwongSechProfile p ‖·‖`. -/
theorem kwong_unique_one_dim {p : ℝ} (hp2 : 2 < p) {g : ℝ^[1] → ℝ} (hg_cd : ContDiff ℝ 2 g)
    (hg_pos : ∀ x : ℝ^[1], 0 < g x) (hg_pde : ∀ x : ℝ^[1], -Δ g x + g x = (g x) ^ (p - 1))
    (hg_lim : Tendsto g (cocompact ℝ^[1]) (𝓝 0)) :
    ∃ y : ℝ^[1], ∀ x : ℝ^[1], g x = kwongSechProfile p ‖x - y‖ := by
  let f : ℝ → ℝ := fun t ↦ g (EuclideanSpace.single 0 t)
  have hf_cd : ContDiff ℝ 2 f := by
    let e0 : ℝ^[1] := EuclideanSpace.single 0 1
    have hfeq : f = fun t ↦ g (t • e0) := funext fun t ↦ congrArg g (by
      ext i; fin_cases i; simp [e0])
    rw [hfeq]
    exact hg_cd.comp (contDiff_id.smul contDiff_const)
  have hf_pos : ∀ t : ℝ, 0 < f t := fun t ↦ hg_pos _
  have hf_ode : ∀ t : ℝ, deriv (deriv f) t = f t - (f t) ^ (p - 1) := fun t ↦ by
    have h := hg_pde (EuclideanSpace.single 0 t)
    rw [laplacian_dim_one_eq_deriv_deriv hg_cd t] at h
    linarith
  have hf_lim : Tendsto f (cocompact ℝ) (𝓝 0) := by
    refine hg_lim.comp ?_
    rw [← cobounded_eq_cocompact, ← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hnorm : ∀ t : ℝ, ‖EuclideanSpace.single (0 : Fin 1) t‖ = ‖t‖ := fun t ↦ by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    exact (tendsto_norm_atTop_iff_cobounded.mpr tendsto_id).congr fun t ↦ (hnorm t).symm
  have hf_lim_top : Tendsto f atTop (𝓝 0) := hf_lim.mono_left atTop_le_cocompact
  have hf_d1 : ∀ t, HasDerivAt f (deriv f t) t := fun t ↦
    (hf_cd.differentiable (by norm_num) t).hasDerivAt
  have hf_d2 : ∀ t, HasDerivAt (deriv f) (f t - (f t) ^ (p - 1)) t := fun t ↦ by
    have hcd1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf_cd).2.2
    simpa only [hf_ode t] using (hcd1.differentiable one_ne_zero t).hasDerivAt
  -- First integral E(t) = (f'(t))^2 - f(t)^2 + (2/p) f(t)^p is identically 0
  let E : ℝ → ℝ := fun t ↦ (deriv f t) ^ 2 - (f t) ^ 2 + (2 / p) * (f t) ^ p
  have hE_deriv : ∀ t, HasDerivAt E 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ (deriv f s) ^ 2) (2 * deriv f t * (f t - (f t) ^ (p - 1))) t :=
      ((hf_d2 t).pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f t * deriv f t) t :=
      ((hf_d1 t).pow 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s ↦ (2 / p) * (f s) ^ p) (2 * (f t) ^ (p - 1) * deriv f t) t := by
      have hp0 : p ≠ 0 := by linarith
      have hrp := ((hf_d1 t).rpow_const (p := p) (Or.inl (hf_pos t).ne')).const_mul (2 / p)
      refine hrp.congr_deriv ?_
      field_simp [hp0]
    exact ((h1.sub h2).add h3).congr_deriv (by ring)
  have hE_const : ∀ t₁ t₂ : ℝ, E t₁ = E t₂ := fun t₁ t₂ ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hE_deriv t).differentiableAt)
      (fun t ↦ (hE_deriv t).deriv) t₁ t₂
  have hE_zero : ∀ t : ℝ, E t = 0 := by
    set c : ℝ := E 0
    have hc_eq : ∀ t, E t = c := fun t ↦ hE_const t 0
    have hpot_lim : Tendsto (fun t ↦ (f t) ^ 2 - (2 / p) * (f t) ^ p) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ (f t) ^ 2) atTop (𝓝 0) := by
        simpa using hf_lim_top.pow 2
      have h2 : Tendsto (fun t ↦ (2 / p) * (f t) ^ p) atTop (𝓝 0) := by
        have hc : Continuous (fun x : ℝ ↦ x ^ p) :=
          continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
        simpa [Real.zero_rpow (by linarith : p ≠ 0)] using
          ((hc.tendsto 0).comp hf_lim_top).const_mul (2 / p)
      simpa using h1.sub h2
    have hc0 : c = 0 := by
      rcases lt_trichotomy c 0 with hc | hc | hc
      · exfalso
        have hev := hpot_lim.eventually (Iio_mem_nhds (neg_pos.mpr hc))
        obtain ⟨t, ht⟩ := hev.exists
        have hsq : (deriv f t) ^ 2 = c + ((f t) ^ 2 - (2 / p) * (f t) ^ p) := by
          have := hc_eq t; dsimp only [E] at this; linarith
        nlinarith [sq_nonneg (deriv f t)]
      · exact hc
      · exfalso
        have hev := hpot_lim.eventually (Ioi_mem_nhds (show -(c / 2) < 0 by linarith))
        obtain ⟨T0, hT0⟩ := eventually_atTop.mp hev
        have hsq_ge : ∀ t ≥ T0, c / 2 < (deriv f t) ^ 2 := fun t ht ↦ by
          have := hc_eq t; dsimp only [E] at this; linarith [hT0 t ht]
        have hne0 : ∀ t ≥ T0, deriv f t ≠ 0 := fun t ht h0 ↦ by
          have := hsq_ge t ht; rw [h0, zero_pow two_ne_zero] at this; linarith
        have hcd_df : Continuous (deriv f) :=
          ((contDiff_succ_iff_deriv (n := 1)).mp hf_cd).2.2.continuous
        have hsign : (∀ t ≥ T0, √(c / 2) ≤ deriv f t) ∨ (∀ t ≥ T0, deriv f t ≤ -√(c / 2)) := by
          rcases lt_or_gt_of_ne (hne0 T0 le_rfl) with hneg | hpos
          · right; intro t ht
            have hlt0 : deriv f t < 0 := by
              by_contra hge; push Not at hge
              obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht hcd_df.continuousOn
                ⟨hneg.le, hge⟩
              exact hne0 s hs.1 hs0
            have h1 : √(c / 2) ≤ |deriv f t| := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hsq_ge t ht).le
            rw [abs_of_neg hlt0] at h1; linarith
          · left; intro t ht
            have hgt0 : 0 < deriv f t := by
              by_contra hle; push Not at hle
              obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hcd_df.continuousOn
                ⟨hle, hpos.le⟩
              exact hne0 s hs.1 hs0
            have h1 : √(c / 2) ≤ |deriv f t| := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hsq_ge t ht).le
            rw [abs_of_pos hgt0] at h1; exact h1
        have hrt : 0 < √(c / 2) := Real.sqrt_pos.mpr (by linarith)
        rcases hsign with hpos | hneg
        · have hev1 := hf_lim_top.eventually (Iio_mem_nhds (show (0 : ℝ) < f T0 + 1 by
            linarith [hf_pos T0]))
          obtain ⟨T1, hT1⟩ := eventually_atTop.mp hev1
          let t : ℝ := max T0 T1 + 2 / √(c / 2)
          have hT0t : T0 < t := by
            have : 0 < 2 / √(c / 2) := by positivity
            linarith [le_max_left T0 T1]
          have hT1t : T1 ≤ t := by
            have : 0 < 2 / √(c / 2) := by positivity
            linarith [le_max_right T0 T1]
          obtain ⟨s, hs, hmv⟩ := exists_hasDerivAt_eq_slope f (deriv f) hT0t
            hf_cd.continuous.continuousOn (fun r _ ↦ hf_d1 r)
          have hslope : √(c / 2) * (t - T0) ≤ f t - f T0 := by
            have h1 : √(c / 2) ≤ (f t - f T0) / (t - T0) := hmv ▸ hpos s hs.1.le
            exact (le_div_iff₀ (sub_pos.mpr hT0t)).mp h1
          have hge2 : 2 ≤ √(c / 2) * (t - T0) := by
            have h1 : 2 / √(c / 2) ≤ t - T0 := by linarith [le_max_left T0 T1]
            calc (2 : ℝ) = √(c / 2) * (2 / √(c / 2)) := by field_simp [hrt.ne']
              _ ≤ √(c / 2) * (t - T0) := by gcongr
          linarith [hT1 t hT1t]
        · let t : ℝ := T0 + (f T0 + 1) / √(c / 2)
          have hT0lt : T0 < t := by
            have : 0 < (f T0 + 1) / √(c / 2) := by
              have := hf_pos T0; positivity
            linarith
          obtain ⟨s, hs, hmv⟩ := exists_hasDerivAt_eq_slope f (deriv f) hT0lt
            hf_cd.continuous.continuousOn (fun r _ ↦ hf_d1 r)
          have hslope : f t - f T0 ≤ -√(c / 2) * (t - T0) := by
            have h1 : (f t - f T0) / (t - T0) ≤ -√(c / 2) := hmv ▸ hneg s hs.1.le
            exact (div_le_iff₀ (sub_pos.mpr hT0lt)).mp h1
          have hval : -√(c / 2) * (t - T0) = -(f T0 + 1) := by
            have : t - T0 = (f T0 + 1) / √(c / 2) := by dsimp only [t]; ring
            rw [this]; field_simp [hrt.ne']
          linarith [hf_pos t]
    intro t; rw [hc_eq t, hc0]
  -- Global maximum r₀ of f
  obtain ⟨r0, hr0_max⟩ : ∃ r0 : ℝ, ∀ t : ℝ, f t ≤ f r0 := by
    have hev := (cobounded_eq_cocompact (α := ℝ) ▸ hf_lim).eventually
      (Iio_mem_nhds (hf_pos 0))
    obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
    obtain ⟨r0, _, hr0⟩ := (isCompact_Icc (a := -(max R 1)) (b := max R 1)).exists_isMaxOn
      (nonempty_Icc.mpr (by linarith [le_max_right R 1])) hf_cd.continuous.continuousOn
    refine ⟨r0, fun t ↦ ?_⟩
    by_cases ht : |t| ≤ max R 1
    · exact hr0 (abs_le.mp ht)
    · push Not at ht
      have h1 : f t < f 0 := hR (by
        change R ≤ ‖t‖; rw [Real.norm_eq_abs]; linarith [le_max_left R 1])
      exact h1.le.trans (hr0 (abs_le.mp (by rw [abs_zero]; positivity)))
  have hfr0_deriv : deriv f r0 = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall hr0_max)
  have hfr0_pow : (f r0) ^ (p - 2) = p / 2 := by
    have h0 := hE_zero r0
    dsimp only [E] at h0
    rw [hfr0_deriv, zero_pow two_ne_zero, zero_sub] at h0
    have hfp : (f r0) ^ p = (f r0) ^ 2 * (f r0) ^ (p - 2) := by
      calc (f r0) ^ p = (f r0) ^ ((2 : ℝ) + (p - 2)) := by congr 1; ring
        _ = (f r0) ^ (2 : ℝ) * (f r0) ^ (p - 2) := Real.rpow_add (hf_pos r0) _ _
        _ = (f r0) ^ 2 * (f r0) ^ (p - 2) := by rw [Real.rpow_two]
    rw [hfp] at h0
    have hsq_pos : 0 < (f r0) ^ 2 := sq_pos_of_pos (hf_pos r0)
    have h1 : (f r0) ^ 2 * ((2 / p) * (f r0) ^ (p - 2) - 1) = 0 := by linarith
    have h2 : (2 / p) * (f r0) ^ (p - 2) - 1 = 0 :=
      (mul_eq_zero.mp h1).resolve_left hsq_pos.ne'
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0] at h2 ⊢; linarith
  -- Linearization ψ(t) = √(p/2) * f(t)^(-α) satisfies ψ'' = α^2 ψ
  set α : ℝ := (p - 2) / 2
  have hα : 0 < α := by dsimp only [α]; linarith
  let ψ : ℝ → ℝ := fun t ↦ √(p / 2) * (f t) ^ (-α)
  let ψ' : ℝ → ℝ := fun t ↦ -α * √(p / 2) * (f t) ^ (-α - 1) * deriv f t
  have hψ_d1 : ∀ t, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have h := ((hf_d1 t).rpow_const (p := -α) (Or.inl (hf_pos t).ne')).const_mul (√(p / 2))
    refine h.congr_deriv ?_; dsimp only [ψ']; ring
  have hψ_d2 : ∀ t, HasDerivAt ψ' (α ^ 2 * ψ t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ (f s) ^ (-α - 1))
        ((-α - 1) * (f t) ^ (-α - 2) * deriv f t) t := by
      have h := (hf_d1 t).rpow_const (p := -α - 1) (Or.inl (hf_pos t).ne')
      refine h.congr_deriv ?_; rw [show -α - 1 - 1 = -α - 2 by ring]; ring
    have hprod := (h1.const_mul (-α * √(p / 2))).mul (hf_d2 t)
    refine hprod.congr_deriv ?_
    have hft : 0 < f t := hf_pos t
    have hdf_sq : (deriv f t) ^ 2 = (f t) ^ 2 - (2 / p) * (f t) ^ p := by
      have := hE_zero t; dsimp only [E] at this; linarith
    have hpow1 : (f t) ^ (-α - 2) * (f t) ^ 2 = (f t) ^ (-α) := by
      rw [← Real.rpow_two, ← Real.rpow_add hft]; congr 1; ring
    have hpow2 : (f t) ^ (-α - 2) * (f t) ^ p = (f t) ^ (p - 2 - α) := by
      rw [← Real.rpow_add hft]; congr 1; ring
    have hpow3 : (f t) ^ (-α - 1) * f t = (f t) ^ (-α) := by
      rw [← Real.rpow_add_one hft.ne']; congr 1; ring
    have hpow4 : (f t) ^ (-α - 1) * (f t) ^ (p - 1) = (f t) ^ (p - 2 - α) := by
      rw [← Real.rpow_add hft]; congr 1; ring
    have hcoef : (α + 1) * (2 / p) = 1 := by
      dsimp only [α]; field_simp [show p ≠ 0 by linarith]; ring
    dsimp only [ψ]
    calc -α * √(p / 2) * ((-α - 1) * (f t) ^ (-α - 2) * deriv f t) * deriv f t +
          -α * √(p / 2) * (f t) ^ (-α - 1) * (f t - (f t) ^ (p - 1))
        = -α * √(p / 2) * (((-α - 1) * (f t) ^ (-α - 2) * (deriv f t) ^ 2) +
            ((f t) ^ (-α - 1) * f t - (f t) ^ (-α - 1) * (f t) ^ (p - 1))) := by ring
      _ = -α * √(p / 2) * (((-α - 1) * ((f t) ^ (-α - 2) * (f t) ^ 2) +
            ((α + 1) * (2 / p)) * ((f t) ^ (-α - 2) * (f t) ^ p)) +
            ((f t) ^ (-α) - (f t) ^ (p - 2 - α))) := by rw [hdf_sq, hpow3, hpow4]; ring
      _ = -α * √(p / 2) * (((-α - 1) * (f t) ^ (-α) + 1 * (f t) ^ (p - 2 - α)) +
            ((f t) ^ (-α) - (f t) ^ (p - 2 - α))) := by rw [hpow1, hpow2, hcoef]
      _ = α ^ 2 * (√(p / 2) * (f t) ^ (-α)) := by ring
  have hψ_r0 : ψ r0 = 1 := by
    have h1 : (f r0) ^ α = √(p / 2) := by
      rw [← Real.sqrt_sq (Real.rpow_nonneg (hf_pos r0).le α), ← Real.rpow_natCast,
        ← Real.rpow_mul (hf_pos r0).le,
        show α * (2 : ℕ) = p - 2 by dsimp only [α]; push_cast; ring, hfr0_pow]
    dsimp only [ψ]
    rw [Real.rpow_neg (hf_pos r0).le, h1, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne']
  have hψ'_r0 : ψ' r0 = 0 := by dsimp only [ψ']; rw [hfr0_deriv, mul_zero]
  let A : ℝ → ℝ := fun t ↦ (ψ' t - α * ψ t) * Real.exp (α * t)
  let B : ℝ → ℝ := fun t ↦ (ψ' t + α * ψ t) * Real.exp (-(α * t))
  have hA_d : ∀ s, HasDerivAt A 0 s := fun s ↦ (((hψ_d2 s).sub ((hψ_d1 s).const_mul α)).mul
    (((hasDerivAt_id s).const_mul α).exp)).congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring)
  have hB_d : ∀ s, HasDerivAt B 0 s := fun s ↦ (((hψ_d2 s).add ((hψ_d1 s).const_mul α)).mul
    ((((hasDerivAt_id s).const_mul α).neg).exp)).congr_deriv
      (by dsimp only [Pi.add_apply, Pi.neg_apply, id_eq]; ring)
  have hψ_eq : ∀ t : ℝ, ψ t = Real.cosh (α * (t - r0)) := fun t ↦ by
    have hAt : A t = A r0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hA_d s).differentiableAt) (fun s ↦ (hA_d s).deriv) t r0
    have hBt : B t = B r0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hB_d s).differentiableAt) (fun s ↦ (hB_d s).deriv) t r0
    dsimp only [A, B] at hAt hBt
    rw [hψ_r0, hψ'_r0, mul_one, zero_sub] at hAt; rw [hψ_r0, hψ'_r0, mul_one, zero_add] at hBt
    have he1 : ψ' t - α * ψ t = -α * Real.exp (-(α * (t - r0))) := by
      have h := congrArg (· * Real.exp (-(α * t))) hAt
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, mul_assoc,
        ← Real.exp_add] at h; exact h.trans (by congr 2; ring)
    have he2 : ψ' t + α * ψ t = α * Real.exp (α * (t - r0)) := by
      have h := congrArg (· * Real.exp (α * t)) hBt
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, mul_assoc,
        ← Real.exp_add] at h; exact h.trans (by congr 2; ring)
    exact mul_left_cancel₀ (by positivity : 2 * α ≠ 0) (by rw [Real.cosh_eq]; linarith)
  refine ⟨EuclideanSpace.single 0 r0, fun x ↦ ?_⟩
  have hx_eq : x = EuclideanSpace.single 0 (x 0) := by ext i; fin_cases i; simp
  have hnorm_eq : ‖x - EuclideanSpace.single 0 r0‖ = |x 0 - r0| := by
    have hsub : x - EuclideanSpace.single (0 : Fin 1) r0 = EuclideanSpace.single 0 (x 0 - r0) := by
      ext i; fin_cases i; simp
    rw [hsub, EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hcosh_abs : Real.cosh (α * |x 0 - r0|) = Real.cosh (α * (x 0 - r0)) := by
    rcases le_total 0 (x 0 - r0) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cosh_neg]
  have hψx := hψ_eq (x 0); dsimp only [ψ, kwongSechProfile] at hψx ⊢
  rw [hnorm_eq, show (p - 2) / 2 * |x 0 - r0| = α * |x 0 - r0| from rfl, hcosh_abs, ← hψx]
  have hft : 0 < f (x 0) := hf_pos (x 0)
  have hsqrt : 0 < √(p / 2) := Real.sqrt_pos.mpr (by linarith)
  rw [Real.mul_rpow hsqrt.le (Real.rpow_nonneg hft.le _), ← Real.rpow_mul hft.le,
    show -α * -(2 / (p - 2)) = 1 by dsimp only [α]; field_simp [show p - 2 ≠ 0 by linarith],
    Real.rpow_one, show (√(p / 2)) ^ (-(2 / (p - 2))) = (p / 2) ^ (-(1 / (p - 2))) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring,
    ← mul_assoc, ← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero, one_mul]
  exact congrArg g hx_eq

end OneDimClassification
end TauCeti
end
end
