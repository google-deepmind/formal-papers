module

public import PaperLib.Dynamics.CenterManifoldReduction.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cubic-Hermite Radial Cutoff and Hilbert-Space Local `C¹` Center Manifolds

Scalar cubic-Hermite radial cutoff `Dynamics.cubicHermiteCutoff` (`∈ C¹(ℝ, ℝ)`) and local `C¹`
center manifold existence on real Hilbert spaces `Ec × Eh` via smooth radial localization and
two-scale Lyapunov--Perron theory.

## Main declarations

* `Dynamics.cubicHermiteCutoff`, `Dynamics.cubicHermiteCutoff_def`,
  `Dynamics.cubicHermiteCutoff_of_le_one`, `Dynamics.cubicHermiteCutoff_of_four_le`,
  `Dynamics.cubicHermiteCutoff_of_mem_Icc`, `Dynamics.cubicHermiteCutoff_nonneg`,
  `Dynamics.cubicHermiteCutoff_le_one`, `Dynamics.hasDerivAt_cubicHermiteCutoff`,
  `Dynamics.abs_deriv_cubicHermiteCutoff_le`, `Dynamics.contDiff_cubicHermiteCutoff`:
  scalar cubic-Hermite cutoff `χ₁ : ℝ → ℝ` equal to `1` on `(-∞, 1]` and `0` on `[4, ∞)`, with
  global derivative bound `|χ₁'| ≤ 1 / 2` and `C¹` regularity.
* `Dynamics.exists_local_c1_centerManifold_on_scales`, `Dynamics.exists_local_c1_centerManifold`:
  local `C¹` center manifold existence on real Hilbert spaces via cubic-Hermite radial cutoff at
  prescribed weights `γ < ν < η' < α` (with auxiliary scale allowance `Cextra : ℝ`), producing
  `r > 0`, globally `C¹` cutoff nonlinearities agreeing with `(fc, fh)` on
  `{z | ‖z.1‖² + ‖z.2‖² ≤ r²}`, a globally `C¹` graph map `h : Ec → Eh` with `h 0 = 0` and
  `HasFDerivAt h 0 0`, and an open neighborhood `U` of `0` on which
  `invarianceDefect Ac Ah fc fh h (fderiv ℝ h x) x = 0`.

## References

* Christoffer R. Heckman, Ira B. Schwartz, *Stochastic switching in slow-fast systems: a large
  fluctuation approach*, arXiv:1307.7581 (2013) (source licensed under CC-PDDC).
-/

namespace Dynamics

open Filter Set Topology
open scoped NNReal

section CubicHermiteCutoff

/-- The scalar **cubic-Hermite radial cutoff** `χ₁ : ℝ → ℝ`: equal to `1` on `(-∞, 1]`,
`(4 - s)^2 * (2 * s + 1) / 27` on `(1, 4)`, and `0` on `[4, ∞)`. -/
@[expose] public noncomputable def cubicHermiteCutoff (s : ℝ) : ℝ :=
  if s ≤ 1 then 1 else if s < 4 then (4 - s) ^ 2 * (2 * s + 1) / 27 else 0

/-- Definitional expansion of `Dynamics.cubicHermiteCutoff`. -/
public theorem cubicHermiteCutoff_def (s : ℝ) :
    cubicHermiteCutoff s =
      if s ≤ 1 then 1 else if s < 4 then (4 - s) ^ 2 * (2 * s + 1) / 27 else 0 := rfl

/-- `cubicHermiteCutoff s = 1` for `s ≤ 1`. -/
@[simp, grind =]
public theorem cubicHermiteCutoff_of_le_one {s : ℝ} (hs : s ≤ 1) :
    cubicHermiteCutoff s = 1 := by
  rw [cubicHermiteCutoff]; split_ifs; rfl

/-- `cubicHermiteCutoff s = 0` for `4 ≤ s`. -/
@[simp, grind =]
public theorem cubicHermiteCutoff_of_four_le {s : ℝ} (hs : 4 ≤ s) :
    cubicHermiteCutoff s = 0 := by
  rw [cubicHermiteCutoff]; split_ifs <;> first | rfl | linarith

/-- Formula for `cubicHermiteCutoff` on `[1, 4]`. -/
public theorem cubicHermiteCutoff_of_mem_Icc {s : ℝ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    cubicHermiteCutoff s = (4 - s) ^ 2 * (2 * s + 1) / 27 := by
  by_cases h1 : s = 1
  · subst h1; rw [cubicHermiteCutoff_of_le_one le_rfl]; norm_num
  · by_cases h4 : s = 4
    · subst h4; rw [cubicHermiteCutoff_of_four_le le_rfl]; norm_num
    · rw [cubicHermiteCutoff]; split_ifs with hlt1 hlt4
      · exact False.elim (h1 (le_antisymm hlt1 hs1))
      · rfl
      · exact False.elim (h4 (le_antisymm hs4 (not_lt.1 hlt4)))

/-- Nonnegativity `0 ≤ cubicHermiteCutoff s` for all `s : ℝ`. -/
public theorem cubicHermiteCutoff_nonneg (s : ℝ) : 0 ≤ cubicHermiteCutoff s := by
  by_cases h1 : s ≤ 1
  · rw [cubicHermiteCutoff_of_le_one h1]; norm_num
  · by_cases h4 : s < 4
    · rw [cubicHermiteCutoff_of_mem_Icc (le_of_not_ge h1) h4.le]
      have : 0 ≤ 2 * s + 1 := by linarith
      positivity
    · rw [cubicHermiteCutoff_of_four_le (le_of_not_gt h4)]

/-- Upper bound `cubicHermiteCutoff s ≤ 1` for all `s : ℝ`. -/
public theorem cubicHermiteCutoff_le_one (s : ℝ) : cubicHermiteCutoff s ≤ 1 := by
  by_cases h1 : s ≤ 1
  · rw [cubicHermiteCutoff_of_le_one h1]
  · by_cases h4 : s < 4
    · rw [cubicHermiteCutoff_of_mem_Icc (le_of_not_ge h1) h4.le]
      have hdiff : 1 - (4 - s) ^ 2 * (2 * s + 1) / 27 = (s - 1) ^ 2 * (11 - 2 * s) / 27 := by
        ring
      have hpos : 0 ≤ 11 - 2 * s := by linarith
      have hnonneg : 0 ≤ (s - 1) ^ 2 * (11 - 2 * s) / 27 := by positivity
      linarith
    · rw [cubicHermiteCutoff_of_four_le (le_of_not_gt h4)]; norm_num

/-- Exact everywhere derivative of `Dynamics.cubicHermiteCutoff`. -/
public theorem hasDerivAt_cubicHermiteCutoff (s : ℝ) :
    HasDerivAt cubicHermiteCutoff
      (if s ≤ 1 then 0 else if s < 4 then -(2 / 9 : ℝ) * (4 - s) * (s - 1) else 0) s := by
  let p : ℝ → ℝ := fun x ↦ (4 - x) ^ 2 * (2 * x + 1) / 27
  have hp (x : ℝ) : HasDerivAt p (-(2 / 9 : ℝ) * (4 - x) * (x - 1)) x := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 4 - x) (0 - 1) x :=
      (hasDerivAt_const x (4 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun x : ℝ ↦ (4 - x) ^ 2) (2 * (4 - x) ^ 1 * (0 - 1)) x := h1.pow 2
    have h3 : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) (2 * 1 + 0) x :=
      ((hasDerivAt_id x).const_mul (2 : ℝ)).add (hasDerivAt_const x (1 : ℝ))
    exact ((h2.mul h3).div_const 27).congr_deriv (by ring)
  rcases lt_trichotomy s 1 with hs1 | rfl | hs1
  · simp only [hs1.le, ↓reduceIte]
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs1] with x hx using cubicHermiteCutoff_of_le_one hx.le
  · simp only [le_rfl, ↓reduceIte]
    have hleft : HasDerivWithinAt cubicHermiteCutoff 0 (Iic (1 : ℝ)) 1 :=
      (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
        (fun _ hx ↦ cubicHermiteCutoff_of_le_one hx) (cubicHermiteCutoff_of_le_one le_rfl)
    have hright : HasDerivWithinAt cubicHermiteCutoff 0 (Ici (1 : ℝ)) 1 := by
      have hp1 : HasDerivWithinAt p 0 (Ici (1 : ℝ)) 1 := by simpa using (hp 1).hasDerivWithinAt
      refine hp1.congr_of_eventuallyEq ?_ (cubicHermiteCutoff_of_mem_Icc le_rfl (by norm_num))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (1 : ℝ) < 4 by norm_num)),
        self_mem_nhdsWithin] with x hx4 hx1 using cubicHermiteCutoff_of_mem_Icc hx1 hx4.le
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rcases lt_trichotomy s 4 with hs4 | rfl | hs4
    · simp only [not_le.2 hs1, ↓reduceIte, hs4]
      refine (hp s).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs1 hs4] with x hx
        using cubicHermiteCutoff_of_mem_Icc hx.1.le hx.2.le
    · simp only [show ¬((4 : ℝ) ≤ 1) by norm_num, ↓reduceIte, lt_irrefl (4 : ℝ)]
      have hleft : HasDerivWithinAt cubicHermiteCutoff 0 (Iic (4 : ℝ)) 4 := by
        have hp4 : HasDerivWithinAt p 0 (Iic (4 : ℝ)) 4 := by simpa using (hp 4).hasDerivWithinAt
        refine hp4.congr_of_eventuallyEq ?_ (cubicHermiteCutoff_of_mem_Icc (by norm_num) le_rfl)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (1 : ℝ) < 4 by norm_num)),
          self_mem_nhdsWithin] with x hx1 hx4 using cubicHermiteCutoff_of_mem_Icc hx1.le hx4
      have hright : HasDerivWithinAt cubicHermiteCutoff 0 (Ici (4 : ℝ)) 4 :=
        (hasDerivAt_const (4 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
          (fun _ hx ↦ cubicHermiteCutoff_of_four_le hx) (cubicHermiteCutoff_of_four_le le_rfl)
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · simp only [not_le.2 hs1, ↓reduceIte, not_lt.2 hs4.le]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs4] with x hx using cubicHermiteCutoff_of_four_le hx.le

/-- Derivative bound `|deriv cubicHermiteCutoff s| ≤ 1 / 2` for all `s : ℝ`. -/
public theorem abs_deriv_cubicHermiteCutoff_le (s : ℝ) :
    |deriv cubicHermiteCutoff s| ≤ 1 / 2 := by
  rw [(hasDerivAt_cubicHermiteCutoff s).deriv]
  split_ifs with h1 h4
  · rw [abs_zero]; norm_num
  · have hprod : (4 - s) * (s - 1) ≤ 9 / 4 := by nlinarith [sq_nonneg (s - 5 / 2)]
    have hnonneg : 0 ≤ (4 - s) * (s - 1) := by nlinarith
    rw [abs_le]; constructor <;> nlinarith
  · rw [abs_zero]; norm_num

/-- Global `C¹` regularity of `Dynamics.cubicHermiteCutoff`. -/
public theorem contDiff_cubicHermiteCutoff : ContDiff ℝ 1 cubicHermiteCutoff := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_cubicHermiteCutoff s).differentiableAt, ?_⟩
  have hderiv_eq : deriv cubicHermiteCutoff =
      fun s ↦ -(2 / 9 : ℝ) * max 0 (4 - s) * max 0 (s - 1) := by
    funext s
    rw [(hasDerivAt_cubicHermiteCutoff s).deriv]
    split_ifs with h1 h4
    · rw [max_eq_left (by linarith : s - 1 ≤ 0)]; ring
    · rw [max_eq_right (by linarith : 0 ≤ 4 - s), max_eq_right (by linarith : 0 ≤ s - 1)]
    · rw [max_eq_left (by linarith : 4 - s ≤ 0)]; ring
  rw [hderiv_eq]; fun_prop

end CubicHermiteCutoff

section LocalHilbertCutoffHelpers

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [InnerProductSpace ℝ Ec]
  [NormedAddCommGroup Eh] [InnerProductSpace ℝ Eh]

private noncomputable def hilbertCutoffMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℝ) (f : Ec × Eh → F) (z : Ec × Eh) : F :=
  cubicHermiteCutoff ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / r ^ 2) • f z

private theorem contDiff_hilbertCutoffMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U₀ : Set (Ec × Eh)} {r : ℝ} (hr : 0 < r) {f : Ec × Eh → F}
    (hf : ContDiffOn ℝ 1 f U₀)
    (hball : ∀ z : Ec × Eh, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ (2 * r) ^ 2 → z ∈ U₀)
    (hU₀ : IsOpen U₀) :
    ContDiff ℝ 1 (hilbertCutoffMap r f) := by
  have hchi : ContDiff ℝ 1
      (fun z : Ec × Eh ↦ cubicHermiteCutoff ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / r ^ 2)) :=
    contDiff_cubicHermiteCutoff.comp <|
      (((contDiff_norm_sq ℝ).comp contDiff_fst).add
        ((contDiff_norm_sq ℝ).comp contDiff_snd)).div_const (r ^ 2)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hgt : (2 * r) ^ 2 < ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  · have hopen : IsOpen {w : Ec × Eh | (2 * r) ^ 2 < ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2} :=
      isOpen_lt continuous_const (((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2))
    refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hgt] with w hw
    have h4 : 4 ≤ (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / r ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr)]; linarith
    simp [hilbertCutoffMap, cubicHermiteCutoff_of_four_le h4]
  · exact hchi.contDiffAt.smul (hf.contDiffAt (hU₀.mem_nhds (hball z (not_lt.1 hgt))))

private theorem convex_hilbertBall (r : ℝ) :
    Convex ℝ {w : Ec × Eh | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ (2 * r) ^ 2} := by
  intro x hx y hy a b ha hb hab
  change ‖a • x.1 + b • y.1‖ ^ 2 + ‖a • x.2 + b • y.2‖ ^ 2 ≤ (2 * r) ^ 2
  have htr1 : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ :=
    (norm_add_le (a • x.1) (b • y.1)).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have htr2 : ‖a • x.2 + b • y.2‖ ≤ a * ‖x.2‖ + b * ‖y.2‖ :=
    (norm_add_le (a • x.2) (b • y.2)).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hid1 : (a + b) * (a * ‖x.1‖ ^ 2 + b * ‖y.1‖ ^ 2) - (a * ‖x.1‖ + b * ‖y.1‖) ^ 2 =
      a * b * (‖x.1‖ - ‖y.1‖) ^ 2 := by ring
  have hid2 : (a + b) * (a * ‖x.2‖ ^ 2 + b * ‖y.2‖ ^ 2) - (a * ‖x.2‖ + b * ‖y.2‖) ^ 2 =
      a * b * (‖x.2‖ - ‖y.2‖) ^ 2 := by ring
  rw [hab, one_mul] at hid1 hid2
  have h1 : ‖a • x.1 + b • y.1‖ ^ 2 ≤ a * ‖x.1‖ ^ 2 + b * ‖y.1‖ ^ 2 :=
    (sq_le_sq' (by linarith [norm_nonneg (a • x.1 + b • y.1)]) htr1).trans
      (by linarith [show 0 ≤ a * b * (‖x.1‖ - ‖y.1‖) ^ 2 by positivity])
  have h2 : ‖a • x.2 + b • y.2‖ ^ 2 ≤ a * ‖x.2‖ ^ 2 + b * ‖y.2‖ ^ 2 :=
    (sq_le_sq' (by linarith [norm_nonneg (a • x.2 + b • y.2)]) htr2).trans
      (by linarith [show 0 ≤ a * b * (‖x.2‖ - ‖y.2‖) ^ 2 by positivity])
  calc ‖a • x.1 + b • y.1‖ ^ 2 + ‖a • x.2 + b • y.2‖ ^ 2
      ≤ a * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) + b * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) := by linarith
    _ ≤ a * (2 * r) ^ 2 + b * (2 * r) ^ 2 := add_le_add
        (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * (2 * r) ^ 2 := by ring
    _ = (2 * r) ^ 2 := by rw [hab, one_mul]

private theorem norm_fderiv_hilbertCutoffMap_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U₀ : Set (Ec × Eh)} {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    {f : Ec × Eh → F} (hf : ContDiffOn ℝ 1 f U₀) (hf0 : f 0 = 0)
    (hball : ∀ z : Ec × Eh, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ (2 * r) ^ 2 → z ∈ U₀)
    (hU₀ : IsOpen U₀)
    (hDf : ∀ z : Ec × Eh, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ (2 * r) ^ 2 → ‖fderiv ℝ f z‖ ≤ δ)
    (z : Ec × Eh) :
    ‖fderiv ℝ (hilbertCutoffMap r f) z‖ ≤ 9 * δ := by
  by_cases hgt : (2 * r) ^ 2 < ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  · have hopen : IsOpen {w : Ec × Eh | (2 * r) ^ 2 < ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2} :=
      isOpen_lt continuous_const (((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2))
    have hzero : HasFDerivAt (hilbertCutoffMap r f) (0 : (Ec × Eh) →L[ℝ] F) z := by
      refine (hasFDerivAt_const (0 : F) z).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hgt] with w hw
      have h4 : 4 ≤ (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / r ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hr)]; linarith
      simp [hilbertCutoffMap, cubicHermiteCutoff_of_four_le h4]
    rw [hzero.fderiv, norm_zero]; positivity
  · push Not at hgt
    set s : ℝ := (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / r ^ 2
    have hsq1 : HasFDerivAt (fun w : Ec × Eh ↦ ‖w.1‖ ^ 2)
        ((2 • innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Ec Eh)) z :=
      (hasStrictFDerivAt_norm_sq z.1).hasFDerivAt.comp z
        (ContinuousLinearMap.fst ℝ Ec Eh).hasFDerivAt
    have hsq2 : HasFDerivAt (fun w : Ec × Eh ↦ ‖w.2‖ ^ 2)
        ((2 • innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Ec Eh)) z :=
      (hasStrictFDerivAt_norm_sq z.2).hasFDerivAt.comp z
        (ContinuousLinearMap.snd ℝ Ec Eh).hasFDerivAt
    set dsq : (Ec × Eh) →L[ℝ] ℝ :=
      (r ^ 2)⁻¹ • ((2 • innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Ec Eh) +
        (2 • innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Ec Eh))
    have hdsq : HasFDerivAt (fun w : Ec × Eh ↦ (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / r ^ 2) dsq z := by
      have hraw := (hsq1.add hsq2).const_smul (r ^ 2)⁻¹
      exact hraw.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ div_eq_inv_mul _ _)
    have hchi_deriv : HasFDerivAt
        (fun w : Ec × Eh ↦ cubicHermiteCutoff ((‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / r ^ 2))
        (deriv cubicHermiteCutoff s • dsq) z := by
      have hd := (hasDerivAt_cubicHermiteCutoff s).hasFDerivAt.comp z hdsq
      rw [← (hasDerivAt_cubicHermiteCutoff s).deriv] at hd
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [mul_comm]
    have hf_at : HasFDerivAt f (fderiv ℝ f z) z :=
      ((hf.contDiffAt (hU₀.mem_nhds (hball z hgt))).differentiableAt one_ne_zero).hasFDerivAt
    have hprod : HasFDerivAt (hilbertCutoffMap r f)
        (cubicHermiteCutoff s • fderiv ℝ f z +
          (deriv cubicHermiteCutoff s • dsq).smulRight (f z)) z := hchi_deriv.smul hf_at
    rw [hprod.fderiv]
    have hchi_le : |cubicHermiteCutoff s| ≤ 1 := by
      rw [abs_of_nonneg (cubicHermiteCutoff_nonneg s)]; exact cubicHermiteCutoff_le_one s
    have hdsq_norm : ‖dsq‖ ≤ 8 / r := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      have hval : dsq w = (r ^ 2)⁻¹ * (2 * @inner ℝ Ec _ z.1 w.1 + 2 * @inner ℝ Eh _ z.2 w.2) := by
        simp [dsq, innerSL_apply_apply]; ring
      rw [hval, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg r))]
      have hz1 : ‖z.1‖ ≤ 2 * r := by nlinarith [sq_nonneg ‖z.2‖, norm_nonneg z.1]
      have hz2 : ‖z.2‖ ≤ 2 * r := by nlinarith [sq_nonneg ‖z.1‖, norm_nonneg z.2]
      have h1 : ‖2 * @inner ℝ Ec _ z.1 w.1‖ ≤ 2 * (2 * r) * ‖w‖ := by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
        calc 2 * ‖@inner ℝ Ec _ z.1 w.1‖ ≤ 2 * (‖z.1‖ * ‖w.1‖) := by
              gcongr; exact norm_inner_le_norm z.1 w.1
          _ ≤ 2 * ((2 * r) * ‖w‖) := by gcongr; exact norm_fst_le w
          _ = 2 * (2 * r) * ‖w‖ := by ring
      have h2 : ‖2 * @inner ℝ Eh _ z.2 w.2‖ ≤ 2 * (2 * r) * ‖w‖ := by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
        calc 2 * ‖@inner ℝ Eh _ z.2 w.2‖ ≤ 2 * (‖z.2‖ * ‖w.2‖) := by
              gcongr; exact norm_inner_le_norm z.2 w.2
          _ ≤ 2 * ((2 * r) * ‖w‖) := by gcongr; exact norm_snd_le w
          _ = 2 * (2 * r) * ‖w‖ := by ring
      calc (r ^ 2)⁻¹ * ‖2 * @inner ℝ Ec _ z.1 w.1 + 2 * @inner ℝ Eh _ z.2 w.2‖
          ≤ (r ^ 2)⁻¹ * (2 * (2 * r) * ‖w‖ + 2 * (2 * r) * ‖w‖) := by
            gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = 8 / r * ‖w‖ := by field_simp [hr.ne']; ring
    have hfz_bound : ‖f z‖ ≤ 2 * δ * r := by
      have hz_norm : ‖z‖ ≤ 2 * r := (Prod.norm_def z).symm ▸ max_le
        (by nlinarith [sq_nonneg ‖z.2‖, norm_nonneg z.1])
        (by nlinarith [sq_nonneg ‖z.1‖, norm_nonneg z.2])
      have h0ball : (0 : Ec × Eh) ∈ {w : Ec × Eh | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ (2 * r) ^ 2} := by
        change ‖(0 : Ec)‖ ^ 2 + ‖(0 : Eh)‖ ^ 2 ≤ (2 * r) ^ 2
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        positivity
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (s := {w : Ec × Eh | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ (2 * r) ^ 2})
        (fun w hw ↦ (hf.contDiffAt (hU₀.mem_nhds (hball w hw))).differentiableAt one_ne_zero)
        hDf (convex_hilbertBall r) h0ball hgt
      rw [hf0, sub_zero, sub_zero] at hmvt
      exact (hmvt.trans (mul_le_mul_of_nonneg_left hz_norm hδ)).trans_eq (by ring)
    have htri : ‖cubicHermiteCutoff s • fderiv ℝ f z +
        (deriv cubicHermiteCutoff s • dsq).smulRight (f z)‖ ≤
        ‖cubicHermiteCutoff s‖ * ‖fderiv ℝ f z‖ +
          ‖deriv cubicHermiteCutoff s • dsq‖ * ‖f z‖ := by
      calc ‖cubicHermiteCutoff s • fderiv ℝ f z +
              (deriv cubicHermiteCutoff s • dsq).smulRight (f z)‖
          ≤ ‖cubicHermiteCutoff s • fderiv ℝ f z‖ +
              ‖(deriv cubicHermiteCutoff s • dsq).smulRight (f z)‖ := norm_add_le _ _
        _ ≤ ‖cubicHermiteCutoff s‖ * ‖fderiv ℝ f z‖ +
              ‖deriv cubicHermiteCutoff s • dsq‖ * ‖f z‖ :=
            add_le_add (norm_smul_le _ _) (by rw [ContinuousLinearMap.norm_smulRight_apply])
    calc ‖cubicHermiteCutoff s • fderiv ℝ f z +
            (deriv cubicHermiteCutoff s • dsq).smulRight (f z)‖
        ≤ ‖cubicHermiteCutoff s‖ * ‖fderiv ℝ f z‖ +
            ‖deriv cubicHermiteCutoff s • dsq‖ * ‖f z‖ := htri
      _ ≤ 1 * δ + ((1 / 2 : ℝ) * (8 / r)) * (2 * δ * r) := by
          refine add_le_add (mul_le_mul hchi_le (hDf z hgt) (norm_nonneg _) zero_le_one)
            (mul_le_mul ?_ hfz_bound (norm_nonneg _) (by positivity))
          rw [norm_smul]
          exact mul_le_mul (abs_deriv_cubicHermiteCutoff_le s) hdsq_norm (norm_nonneg _)
            (by norm_num)
      _ = 9 * δ := by field_simp [hr.ne']; ring

end LocalHilbertCutoffHelpers

section LocalHilbertCenterManifold

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [InnerProductSpace ℝ Ec] [CompleteSpace Ec]
  [NormedAddCommGroup Eh] [InnerProductSpace ℝ Eh] [CompleteSpace Eh]

/-- **Hilbert-space local `C¹` center manifold on prescribed weights via cubic-Hermite cutoff**:
given bounded operators `Ac, Ah, Ps` on real Hilbert spaces `Ec, Eh` with `Commute Ah Ps`,
center growth `Kc, γ`, hyperbolic dichotomy `Kh, α`, weights `0 ≤ γ < ν < η' < α`, auxiliary
scale constant `Cextra : ℝ`, and `C¹` nonlinearities `fc, fh` on an open neighborhood `U₀` of `0`
vanishing to first order at `0`, there exist `r > 0`, Lipschitz bound `L : ℝ≥0`, globally `C¹`
cutoff nonlinearities `fcTilde, fhTilde` agreeing with `fc, fh` on
`{z | ‖z.1‖² + ‖z.2‖² ≤ r²}` with `Cextra * L ≤ 1 / 2`, `θ_ν ≤ 1 / 2`, `θ_{η'} < 1`, a globally
`C¹` graph map `h : Ec → Eh` agreeing with `centerManifoldGraph` at weight `ν`, and an open
neighborhood `U` of `0` in `Ec` such that `(x, h x) ∈ U₀` and
`invarianceDefect Ac Ah fc fh h (fderiv ℝ h x) x = 0` for all `x ∈ U`. -/
public theorem exists_local_c1_centerManifold_on_scales
    (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh) (hAhPs : Commute Ah Ps)
    {Kc Kh γ ν η' α Cextra : ℝ} (hKc : 0 < Kc) (hKh : 0 < Kh)
    (hγ : 0 ≤ γ) (hγν : γ < ν) (hνη' : ν < η') (hη'α : η' < α)
    (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    {U₀ : Set (Ec × Eh)} (hU₀ : IsOpen U₀) (h0U₀ : (0 : Ec × Eh) ∈ U₀)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    (hfc_c1 : ContDiffOn ℝ 1 fc U₀) (hfh_c1 : ContDiffOn ℝ 1 fh U₀)
    (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0)
    (hfc' : HasFDerivAt fc (0 : (Ec × Eh) →L[ℝ] Ec) 0)
    (hfh' : HasFDerivAt fh (0 : (Ec × Eh) →L[ℝ] Eh) 0) :
    ∃ (r : ℝ) (L : ℝ≥0) (fcTilde : Ec × Eh → Ec) (fhTilde : Ec × Eh → Eh)
      (h : Ec → Eh) (U : Set Ec),
      0 < r ∧
      ContDiff ℝ 1 fcTilde ∧ ContDiff ℝ 1 fhTilde ∧
      fcTilde 0 = 0 ∧ fhTilde 0 = 0 ∧
      HasFDerivAt fhTilde (0 : (Ec × Eh) →L[ℝ] Eh) 0 ∧
      (∀ z : Ec × Eh, ‖fderiv ℝ fcTilde z‖ ≤ (L : ℝ)) ∧
      (∀ z : Ec × Eh, ‖fderiv ℝ fhTilde z‖ ≤ (L : ℝ)) ∧
      (∀ z : Ec × Eh, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ r ^ 2 → fcTilde z = fc z ∧ fhTilde z = fh z) ∧
      Cextra * (L : ℝ) ≤ 1 / 2 ∧
      max (Kc * (L : ℝ) / (ν - γ)) (2 * Kh * (L : ℝ) / (α - ν)) ≤ 1 / 2 ∧
      max (Kc * (L : ℝ) / (η' - γ)) (2 * Kh * (L : ℝ) / (α - η')) < 1 ∧
      (∀ (hfc_lip : LipschitzWith L fcTilde) (hfh_lip : LipschitzWith L fhTilde)
        (hθ : max (Kc * (L : ℝ) / (ν - γ)) (2 * Kh * (L : ℝ) / (α - ν)) < 1),
        h = centerManifoldGraph Ac Ah Ps hKc.le hc hKh.le hs hu hγ hγν (hνη'.trans hη'α)
          hfc_lip hfh_lip hθ) ∧
      ContDiff ℝ 1 h ∧ h 0 = 0 ∧ HasFDerivAt h (0 : Ec →L[ℝ] Eh) 0 ∧
      IsOpen U ∧ (0 : Ec) ∈ U ∧
      ∀ x ∈ U, (x, h x) ∈ U₀ ∧
        invarianceDefect Ac Ah fc fh h (fderiv ℝ h x) x = 0 := by
  have hνα : ν < α := hνη'.trans hη'α
  set Cscale : ℝ := max
    (max (max (Kc / (ν - γ)) (2 * Kh / (α - ν)))
         (max (Kc / (η' - γ)) (2 * Kh / (α - η'))))
    Cextra
  have hCscale_pos : 0 < Cscale :=
    lt_of_lt_of_le (div_pos hKc (sub_pos.2 hγν))
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  set δ : ℝ := 1 / (18 * Cscale)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.1 hU₀ 0 h0U₀
  obtain ⟨r₁, hr₁_pos, hr₁_bound⟩ := Metric.continuousAt_iff.1
    ((hfc_c1.contDiffAt (hU₀.mem_nhds h0U₀)).continuousAt_fderiv one_ne_zero) δ hδ_pos
  obtain ⟨r₂, hr₂_pos, hr₂_bound⟩ := Metric.continuousAt_iff.1
    ((hfh_c1.contDiffAt (hU₀.mem_nhds h0U₀)).continuousAt_fderiv one_ne_zero) δ hδ_pos
  set r : ℝ := min (min r₀ r₁) r₂ / 3
  have hmin_pos : 0 < min (min r₀ r₁) r₂ := lt_min (lt_min hr₀_pos hr₁_pos) hr₂_pos
  have hr_pos : 0 < r := by positivity
  have hball_lt {z : Ec × Eh} (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ (2 * r) ^ 2) :
      dist z 0 < min (min r₀ r₁) r₂ := by
    rw [dist_zero_right, Prod.norm_def]
    have hmax : max ‖z.1‖ ‖z.2‖ ≤ 2 * r := max_le
      (by nlinarith [sq_nonneg ‖z.2‖, norm_nonneg z.1])
      (by nlinarith [sq_nonneg ‖z.1‖, norm_nonneg z.2])
    dsimp only [r] at hmax; linarith
  have hball_U₀ (z : Ec × Eh) (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ (2 * r) ^ 2) : z ∈ U₀ :=
    hr₀_ball ((hball_lt hz).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hDfc_ball (z : Ec × Eh) (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ (2 * r) ^ 2) :
      ‖fderiv ℝ fc z‖ ≤ δ := by
    have hlt := hr₁_bound ((hball_lt hz).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rw [hfc'.fderiv, dist_zero_right] at hlt
    exact hlt.le
  have hDfh_ball (z : Ec × Eh) (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ (2 * r) ^ 2) :
      ‖fderiv ℝ fh z‖ ≤ δ := by
    have hlt := hr₂_bound ((hball_lt hz).trans_le (min_le_right _ _))
    rw [hfh'.fderiv, dist_zero_right] at hlt
    exact hlt.le
  set fcTilde : Ec × Eh → Ec := hilbertCutoffMap r fc
  set fhTilde : Ec × Eh → Eh := hilbertCutoffMap r fh
  have hfcTilde_c1 : ContDiff ℝ 1 fcTilde := contDiff_hilbertCutoffMap hr_pos hfc_c1 hball_U₀ hU₀
  have hfhTilde_c1 : ContDiff ℝ 1 fhTilde := contDiff_hilbertCutoffMap hr_pos hfh_c1 hball_U₀ hU₀
  set L : ℝ≥0 := ⟨9 * δ, by positivity⟩
  have hDfcTilde (z : Ec × Eh) : ‖fderiv ℝ fcTilde z‖ ≤ (L : ℝ) :=
    norm_fderiv_hilbertCutoffMap_le hr_pos hδ_pos.le hfc_c1 hfc0 hball_U₀ hU₀ hDfc_ball z
  have hDfhTilde (z : Ec × Eh) : ‖fderiv ℝ fhTilde z‖ ≤ (L : ℝ) :=
    norm_fderiv_hilbertCutoffMap_le hr_pos hδ_pos.le hfh_c1 hfh0 hball_U₀ hU₀ hDfh_ball z
  have hagree (z : Ec × Eh) (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ r ^ 2) :
      fcTilde z = fc z ∧ fhTilde z = fh z := by
    have hle1 : (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr_pos)).2 hz
    simp [fcTilde, fhTilde, hilbertCutoffMap, cubicHermiteCutoff_of_le_one hle1]
  have h_le_half {a : ℝ} (ha : a ≤ Cscale) : a * (L : ℝ) ≤ 1 / 2 := by
    calc a * (L : ℝ) ≤ Cscale * (9 * δ) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 1 / 2 := by dsimp [δ]; field_simp [hCscale_pos.ne']; ring
  have hCextra_half : Cextra * (L : ℝ) ≤ 1 / 2 := h_le_half (le_max_right _ _)
  have hθν_half : max (Kc * (L : ℝ) / (ν - γ)) (2 * Kh * (L : ℝ) / (α - ν)) ≤ 1 / 2 := by
    simpa only [mul_div_right_comm] using max_le
      (h_le_half (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)))
      (h_le_half (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)))
  have hθν : max (Kc * (L : ℝ) / (ν - γ)) (2 * Kh * (L : ℝ) / (α - ν)) < 1 :=
    lt_of_le_of_lt hθν_half (by norm_num)
  have hθη' : max (Kc * (L : ℝ) / (η' - γ)) (2 * Kh * (L : ℝ) / (α - η')) < 1 := by
    have hbd : max (Kc / (η' - γ) * (L : ℝ)) (2 * Kh / (α - η') * (L : ℝ)) ≤ 1 / 2 := max_le
      (h_le_half (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
      (h_le_half (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
    simpa only [mul_div_right_comm] using lt_of_le_of_lt hbd (by norm_num)
  have hfcTilde_lip := lipschitzWith_of_contDiff_one_norm_fderiv_le hfcTilde_c1 hDfcTilde
  have hfhTilde_lip := lipschitzWith_of_contDiff_one_norm_fderiv_le hfhTilde_c1 hDfhTilde
  let h : Ec → Eh := centerManifoldGraph Ac Ah Ps hKc.le hc hKh.le hs hu hγ hγν hνα
    hfcTilde_lip hfhTilde_lip hθν
  have hh_eq : centerManifoldGraph Ac Ah Ps hKc.le hc hKh.le hs hu hγ (hγν.trans hνη') hη'α
      hfcTilde_lip hfhTilde_lip hθη' = h := funext fun x ↦ by
    have hcast := castLE_centerManifoldTrajectory Ac Ah Ps hKc.le hc hKh.le hs hu hγ hγν hνη' hη'α
      hfcTilde_lip hfhTilde_lip hθν hθη' x
    exact (congrArg (fun w : ExpWeightedMap η' (Ec × Eh) ↦ (w 0).2) hcast).symm
  have hh_c1 : ContDiff ℝ 1 h := hh_eq ▸
    contDiff_centerManifoldGraph Ac Ah Ps hKc.le hc hKh.le hs hu hγ hγν hνη' hη'α
      hfcTilde_c1 hfhTilde_c1 hDfcTilde hDfhTilde hθν hθη'
  have hzero_ball : ‖(0 : Ec × Eh).1‖ ^ 2 + ‖(0 : Ec × Eh).2‖ ^ 2 ≤ r ^ 2 := by
    simp only [Prod.fst_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Prod.snd_zero, add_zero]
    positivity
  have hfcTilde0 : fcTilde 0 = 0 := hfc0 ▸ (hagree 0 hzero_ball).1
  have hfhTilde0 : fhTilde 0 = 0 := hfh0 ▸ (hagree 0 hzero_ball).2
  have hh0 : h 0 = 0 :=
    centerManifoldGraph_zero Ac Ah Ps hKc.le hc hKh.le hs hu hγ hγν hνα
      hfcTilde_lip hfhTilde_lip hθν hfcTilde0 hfhTilde0
  have hfhTilde' : HasFDerivAt fhTilde (0 : (Ec × Eh) →L[ℝ] Eh) 0 := by
    have hopen : IsOpen {w : Ec × Eh | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r ^ 2} :=
      isOpen_lt (((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    refine hfh'.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (by
      change ‖(0 : Ec)‖ ^ 2 + ‖(0 : Eh)‖ ^ 2 < r ^ 2; simp [sq_pos_of_pos hr_pos])] with w hw
      using (hagree w hw.le).2
  have hh' : HasFDerivAt h (0 : Ec →L[ℝ] Eh) 0 :=
    hasFDerivAt_centerManifoldGraph_zero Ac Ah Ps hKc.le hc hKh.le hs hu hγ hγν hνα
      hfcTilde_lip hfhTilde_lip hθν hfcTilde0 hfhTilde0 hfhTilde'
  set U : Set Ec := {x : Ec | ‖x‖ ^ 2 + ‖h x‖ ^ 2 < r ^ 2}
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_norm.pow 2).add ((continuous_norm.comp hh_c1.continuous).pow 2))
      continuous_const
  have h0U : (0 : Ec) ∈ U := by
    change ‖(0 : Ec)‖ ^ 2 + ‖h 0‖ ^ 2 < r ^ 2; simp [hh0, sq_pos_of_pos hr_pos]
  refine ⟨r, L, fcTilde, fhTilde, h, U, hr_pos, hfcTilde_c1, hfhTilde_c1, hfcTilde0, hfhTilde0,
    hfhTilde', hDfcTilde, hDfhTilde, hagree, hCextra_half, hθν_half, hθη', fun _ _ _ ↦ rfl,
    hh_c1, hh0, hh', hU_open, h0U, fun x hxU ↦ ?_⟩
  have hle_r : ‖x‖ ^ 2 + ‖h x‖ ^ 2 ≤ r ^ 2 := hxU.le
  refine ⟨hball_U₀ (x, h x) (by nlinarith [sq_nonneg r]), ?_⟩
  have hpde := invarianceDefect_centerManifoldGraph_eq_zero Ac Ah Ps hAhPs
    hKc.le hc hKh.le hs hu hγ hγν hνη' hη'α hfcTilde_c1 hfhTilde_c1 hDfcTilde hDfhTilde
    hθν hθη' x
  have hag := hagree (x, h x) hle_r
  rw [hh_eq] at hpde
  simpa only [invarianceDefect_apply, hag.1, hag.2] using hpde

/-- **Hilbert-space local `C¹` center manifold via cubic-Hermite radial cutoff**:
given bounded operators `Ac, Ah, Ps` on real Hilbert spaces `Ec, Eh` with `Commute Ah Ps`,
center growth `Kc, γ` (`0 ≤ γ < α`), hyperbolic dichotomy `Kh, α`, and `C¹` nonlinearities
`fc, fh` on an open neighborhood `U₀` of `0` vanishing to first order at `0`, there exist
`r > 0`, globally `C¹` cutoff nonlinearities `fcTilde, fhTilde` agreeing with `fc, fh` on the
Hilbert ball `{z | ‖z.1‖² + ‖z.2‖² ≤ r²}`, a globally `C¹` graph map `h : Ec → Eh` with `h 0 = 0`
and `HasFDerivAt h 0 0`, and an open neighborhood `U` of `0` in `Ec` such that `(x, h x) ∈ U₀`
and `invarianceDefect Ac Ah fc fh h (fderiv ℝ h x) x = 0` for all `x ∈ U`. -/
public theorem exists_local_c1_centerManifold
    (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh) (hAhPs : Commute Ah Ps)
    {Kc Kh γ α : ℝ} (hKc : 0 < Kc) (hKh : 0 < Kh) (hγ : 0 ≤ γ) (hγα : γ < α)
    (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    {U₀ : Set (Ec × Eh)} (hU₀ : IsOpen U₀) (h0U₀ : (0 : Ec × Eh) ∈ U₀)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    (hfc_c1 : ContDiffOn ℝ 1 fc U₀) (hfh_c1 : ContDiffOn ℝ 1 fh U₀)
    (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0)
    (hfc' : HasFDerivAt fc (0 : (Ec × Eh) →L[ℝ] Ec) 0)
    (hfh' : HasFDerivAt fh (0 : (Ec × Eh) →L[ℝ] Eh) 0) :
    ∃ (r : ℝ) (fcTilde : Ec × Eh → Ec) (fhTilde : Ec × Eh → Eh)
      (h : Ec → Eh) (U : Set Ec),
      0 < r ∧
      ContDiff ℝ 1 fcTilde ∧ ContDiff ℝ 1 fhTilde ∧
      (∀ z : Ec × Eh, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ r ^ 2 → fcTilde z = fc z ∧ fhTilde z = fh z) ∧
      ContDiff ℝ 1 h ∧ h 0 = 0 ∧ HasFDerivAt h (0 : Ec →L[ℝ] Eh) 0 ∧
      IsOpen U ∧ (0 : Ec) ∈ U ∧
      ∀ x ∈ U, (x, h x) ∈ U₀ ∧
        invarianceDefect Ac Ah fc fh h (fderiv ℝ h x) x = 0 := by
  obtain ⟨r, _, fcTilde, fhTilde, h, U, hr, hfcTilde, hfhTilde, _, _, _, _, _, hagree,
      _, _, _, _, hh_c1, hh0, hh', hU_open, h0U, hU⟩ :=
    exists_local_c1_centerManifold_on_scales Ac Ah Ps hAhPs hKc hKh hγ
      (by linarith : γ < (2 * γ + α) / 3) (by linarith : (2 * γ + α) / 3 < (γ + 2 * α) / 3)
      (by linarith : (γ + 2 * α) / 3 < α) (Cextra := 0) hc hs hu hU₀ h0U₀ hfc_c1 hfh_c1
      hfc0 hfh0 hfc' hfh'
  exact ⟨r, fcTilde, fhTilde, h, U, hr, hfcTilde, hfhTilde, hagree,
    hh_c1, hh0, hh', hU_open, h0U, hU⟩

end LocalHilbertCenterManifold

end Dynamics
