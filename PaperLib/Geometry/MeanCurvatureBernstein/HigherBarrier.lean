module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import PaperLib.Geometry.MeanCurvatureBernstein.HigherODE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bombieri–De Giorgi–Giusti Subsolution and Supersolution Barriers on `ℝ⁸`

Constructs the explicit `O(4) × O(4)`-symmetric strict minimal-graph subsolution `barrierSub` and
strict minimal-graph supersolution `barrierSuper` on the positive Simons sector
`barrierSector = {z ∈ ℝ⁸ | halfSqB z < halfSqA z}` using the global smooth barrier ODE solution
`PaperLib.Geometry.MeanCurvatureBernstein.barrierW` from `HigherODE.lean`.

## Main declarations
- `TauCeti.halfSqA`, `TauCeti.halfSqB`, `TauCeti.barrierSector`, `TauCeti.barrierClosedSector`.
- `TauCeti.graphAreaElement_cube_mul_graphMeanCurvature_comp_halfSq`: universal `O(4) × O(4)`
  graphical mean curvature identity on `ℝ⁸` (valid everywhere, including `halfSqB z = 0`).
- `TauCeti.barrierSub`: explicit subsolution `(1 / 4) * (R - S) * √(R + S)` with
  `0 < graphMeanCurvature barrierSub z` on `barrierSector`.
- `TauCeti.barrierH1`, `TauCeti.barrierG`, `TauCeti.barrierSuper`: smooth supersolution
  `Φ(G) + 10 (R - S)` with `barrierSub ≤ barrierSuper` on `barrierClosedSector` and
  `graphMeanCurvature barrierSuper z < 0` on `barrierSector`.
-/

public section

open Filter MeasureTheory Set Topology PaperLib.Geometry.MeanCurvatureBernstein
open scoped ContDiff Gradient RealInnerProductSpace

namespace TauCeti

/-! ### Part 1: `O(4) × O(4)` Quadratic Coordinates and Universal Mean Curvature Identity -/

/-- Sum of squares of the first four coordinates of `z ∈ ℝ⁸`. -/
@[expose] def halfSqA (z : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2

/-- Sum of squares of the last four coordinates of `z ∈ ℝ⁸`. -/
@[expose] def halfSqB (z : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  (z 4) ^ 2 + (z 5) ^ 2 + (z 6) ^ 2 + (z 7) ^ 2

theorem halfSqA_def (z : EuclideanSpace ℝ (Fin 8)) :
    halfSqA z = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := rfl

theorem halfSqB_def (z : EuclideanSpace ℝ (Fin 8)) :
    halfSqB z = (z 4) ^ 2 + (z 5) ^ 2 + (z 6) ^ 2 + (z 7) ^ 2 := rfl

/-- Open positive Simons sector `{z ∈ ℝ⁸ | halfSqB z < halfSqA z}`. -/
@[expose] def barrierSector : Set (EuclideanSpace ℝ (Fin 8)) :=
  {z | halfSqB z < halfSqA z}

/-- Closed nonnegative Simons sector `{z ∈ ℝ⁸ | halfSqB z ≤ halfSqA z}`. -/
@[expose] def barrierClosedSector : Set (EuclideanSpace ℝ (Fin 8)) :=
  {z | halfSqB z ≤ halfSqA z}

theorem halfSqA_nonneg (z : EuclideanSpace ℝ (Fin 8)) : 0 ≤ halfSqA z :=
  by unfold halfSqA; positivity

theorem halfSqB_nonneg (z : EuclideanSpace ℝ (Fin 8)) : 0 ≤ halfSqB z :=
  by unfold halfSqB; positivity

theorem halfSqA_add_halfSqB (z : EuclideanSpace ℝ (Fin 8)) :
    halfSqA z + halfSqB z = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_eight]
  unfold halfSqA halfSqB
  ring

theorem halfSqA_pos_of_mem {z : EuclideanSpace ℝ (Fin 8)} (hz : z ∈ barrierSector) :
    0 < halfSqA z := lt_of_le_of_lt (halfSqB_nonneg z) hz

theorem halfSqA_add_halfSqB_pos_of_mem {z : EuclideanSpace ℝ (Fin 8)} (hz : z ∈ barrierSector) :
    0 < halfSqA z + halfSqB z := by linarith [halfSqA_pos_of_mem hz, halfSqB_nonneg z]

theorem contDiff_halfSqA : ContDiff ℝ ∞ halfSqA := by
  have hc (i : Fin 8) : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 8) ↦ (z i) ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2
  unfold halfSqA
  exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)

theorem contDiff_halfSqB : ContDiff ℝ ∞ halfSqB := by
  have hc (i : Fin 8) : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 8) ↦ (z i) ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2
  unfold halfSqB
  exact (((hc 4).add (hc 5)).add (hc 6)).add (hc 7)

theorem isOpen_barrierSector : IsOpen barrierSector :=
  isOpen_lt contDiff_halfSqB.continuous contDiff_halfSqA.continuous

theorem isClosed_barrierClosedSector : IsClosed barrierClosedSector :=
  isClosed_le contDiff_halfSqB.continuous contDiff_halfSqA.continuous

theorem barrierSector_subset_closed : barrierSector ⊆ barrierClosedSector :=
  fun _ hz ↦ le_of_lt (show halfSqB _ < halfSqA _ from hz)

private def halfSqPair (z : EuclideanSpace ℝ (Fin 8)) : ℝ × ℝ :=
  (halfSqA z, halfSqB z)

private lemma contDiff_halfSqPair : ContDiff ℝ ∞ halfSqPair :=
  contDiff_halfSqA.prodMk contDiff_halfSqB

private lemma hasFDerivAt_coord_sq (i : Fin 8) (z : EuclideanSpace ℝ (Fin 8)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 8) ↦ (y i) ^ 2)
      ((2 * z i) • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z)
  simpa [sq, two_mul, add_smul] using h.fun_mul h

private lemma fderiv_halfSqPair_single (z : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    fderiv ℝ halfSqPair z (EuclideanSpace.single i 1) =
      if i.val < 4 then (2 * z i, 0) else (0, 2 * z i) := by
  have hA : HasFDerivAt halfSqA
      (((2 * z 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * z 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) +
        (2 * z 2) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
        (2 * z 3) • EuclideanSpace.proj (𝕜 := ℝ) 3) z :=
    (((hasFDerivAt_coord_sq 0 z).add (hasFDerivAt_coord_sq 1 z)).add
      (hasFDerivAt_coord_sq 2 z)).add (hasFDerivAt_coord_sq 3 z)
  have hB : HasFDerivAt halfSqB
      (((2 * z 4) • EuclideanSpace.proj (𝕜 := ℝ) 4 +
        (2 * z 5) • EuclideanSpace.proj (𝕜 := ℝ) 5) +
        (2 * z 6) • EuclideanSpace.proj (𝕜 := ℝ) 6 +
        (2 * z 7) • EuclideanSpace.proj (𝕜 := ℝ) 7) z :=
    (((hasFDerivAt_coord_sq 4 z).add (hasFDerivAt_coord_sq 5 z)).add
      (hasFDerivAt_coord_sq 6 z)).add (hasFDerivAt_coord_sq 7 z)
  rw [show halfSqPair = fun x ↦ (halfSqA x, halfSqB x) from rfl, (hA.prodMk hB).fderiv]
  fin_cases i <;> simp

private lemma fderiv_comp_halfSqPair_single {ψ : ℝ × ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 8)}
    (hψ : DifferentiableAt ℝ ψ (halfSqPair y)) (i : Fin 8) :
    fderiv ℝ (fun x ↦ ψ (halfSqPair x)) y (EuclideanSpace.single i 1) =
      if i.val < 4 then 2 * y i * fderiv ℝ ψ (halfSqPair y) (1, 0)
      else 2 * y i * fderiv ℝ ψ (halfSqPair y) (0, 1) := by
  have hΦ : DifferentiableAt ℝ halfSqPair y :=
    contDiff_halfSqPair.differentiable (by norm_num) y
  have hcomp : HasFDerivAt (fun x ↦ ψ (halfSqPair x))
      ((fderiv ℝ ψ (halfSqPair y)).comp (fderiv ℝ halfSqPair y)) y :=
    hψ.hasFDerivAt.comp y hΦ.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_halfSqPair_single]
  split_ifs
  · have : (2 * y i, (0 : ℝ)) = (2 * y i) • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [this, map_smul, smul_eq_mul]
  · have : ((0 : ℝ), 2 * y i) = (2 * y i) • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_smul, smul_eq_mul]

private lemma sndFDeriv_comp_halfSqPair_single {ψ : ℝ × ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 8)}
    (hψ : ContDiffAt ℝ 2 ψ (halfSqPair z)) (i j : Fin 8) :
    fderiv ℝ (fderiv ℝ (fun x ↦ ψ (halfSqPair x))) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (if i = j then
          (if i.val < 4 then 2 * fderiv ℝ ψ (halfSqPair z) (1, 0)
           else 2 * fderiv ℝ ψ (halfSqPair z) (0, 1))
        else 0) +
      4 * z i * z j *
        (if i.val < 4 then
          (if j.val < 4 then fderiv ℝ (fderiv ℝ ψ) (halfSqPair z) (1, 0) (1, 0)
           else fderiv ℝ (fderiv ℝ ψ) (halfSqPair z) (1, 0) (0, 1))
         else
          (if j.val < 4 then fderiv ℝ (fderiv ℝ ψ) (halfSqPair z) (1, 0) (0, 1)
           else fderiv ℝ (fderiv ℝ ψ) (halfSqPair z) (0, 1) (0, 1))) := by
  set f : EuclideanSpace ℝ (Fin 8) → ℝ := fun x ↦ ψ (halfSqPair x)
  have hf2 : ContDiffAt ℝ 2 f z :=
    hψ.comp z (contDiff_halfSqPair.contDiffAt.of_le (by simp))
  have hsymm_f : fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) :=
    hf2.isSymmSndFDerivAt (by simp) _ _
  have hsymm_ψ : fderiv ℝ (fderiv ℝ ψ) (halfSqPair z) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ ψ) (halfSqPair z) (1, 0) (0, 1) :=
    hψ.isSymmSndFDerivAt (by simp) _ _
  have hfd_apply : HasFDerivAt (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1))
      ((fderiv ℝ (fderiv ℝ f) z).flip (EuclideanSpace.single i 1)) z :=
    hf2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
  have hev_ψ : ∀ᶠ p in 𝓝 (halfSqPair z), DifferentiableAt ℝ ψ p := by
    filter_upwards [hψ.eventually (by simp)] with p hp
    exact hp.differentiableAt (by simp)
  have hev : (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) =ᶠ[𝓝 z]
      fun x ↦ 2 * x i * fderiv ℝ ψ (halfSqPair x) (if i.val < 4 then (1, 0) else (0, 1)) := by
    have hcont : ContinuousAt halfSqPair z := contDiff_halfSqPair.continuous.continuousAt
    filter_upwards [hcont.preimage_mem_nhds hev_ψ] with x hx
    rw [fderiv_comp_halfSqPair_single hx i]
    split_ifs <;> rfl
  set v : ℝ × ℝ := if i.val < 4 then (1, 0) else (0, 1)
  have hd_left : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 8) ↦ 2 * x i)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z) |>.const_mul (2 : ℝ)
  have hd_ψv : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ ψ p v)
      ((fderiv ℝ (fderiv ℝ ψ) (halfSqPair z)).flip v) (halfSqPair z) :=
    hψ.hasFDerivAt_fderiv_apply le_rfl v
  have hd_right : HasFDerivAt (fun x ↦ fderiv ℝ ψ (halfSqPair x) v)
      (((fderiv ℝ (fderiv ℝ ψ) (halfSqPair z)).flip v).comp (fderiv ℝ halfSqPair z)) z :=
    hd_ψv.comp z (contDiff_halfSqPair.differentiable (by norm_num) z).hasFDerivAt
  have hd_prod := hd_left.fun_mul hd_right
  have heq_fderiv : fderiv ℝ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) z =
      fderiv ℝ (fun x ↦ 2 * x i * fderiv ℝ ψ (halfSqPair x) v) z :=
    hev.fderiv_eq
  have heval := congrArg (fun L ↦ L (EuclideanSpace.single j 1)) heq_fderiv
  rw [hfd_apply.fderiv, hd_prod.fderiv] at heval
  simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul] at heval
  rw [hsymm_f, heval, fderiv_halfSqPair_single z j]
  have hproj : EuclideanSpace.proj (𝕜 := ℝ) i (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
    change (EuclideanSpace.single j (1 : ℝ)) i = if i = j then 1 else 0
    simp
  rw [hproj]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < 4
    · have hv : v = (1, 0) := by simp [v, hi]
      have hsm : (2 * z i, (0 : ℝ)) = (2 * z i) • ((1 : ℝ), (0 : ℝ)) := by simp
      simp only [↓reduceIte, hi]
      rw [hv, hsm, map_smul, smul_apply, smul_eq_mul]; ring
    · have hv : v = (0, 1) := by simp [v, hi]
      have hsm : ((0 : ℝ), 2 * z i) = (2 * z i) • ((0 : ℝ), (1 : ℝ)) := by simp
      simp only [↓reduceIte, hi]
      rw [hv, hsm, map_smul, smul_apply, smul_eq_mul]; ring
  · by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · have hv : v = (1, 0) := by simp [v, hi]
      have hsm : (2 * z j, (0 : ℝ)) = (2 * z j) • ((1 : ℝ), (0 : ℝ)) := by simp
      simp only [hij, ↓reduceIte, hi, hj]
      rw [hv, hsm, map_smul, smul_apply, smul_eq_mul]; ring
    · have hv : v = (1, 0) := by simp [v, hi]
      have hsm : ((0 : ℝ), 2 * z j) = (2 * z j) • ((0 : ℝ), (1 : ℝ)) := by simp
      simp only [hij, ↓reduceIte, hi, hj]
      rw [hv, hsm, map_smul, smul_apply, smul_eq_mul, hsymm_ψ]; ring
    · have hv : v = (0, 1) := by simp [v, hi]
      have hsm : (2 * z j, (0 : ℝ)) = (2 * z j) • ((1 : ℝ), (0 : ℝ)) := by simp
      simp only [hij, ↓reduceIte, hi, hj]
      rw [hv, hsm, map_smul, smul_apply, smul_eq_mul]; ring
    · have hv : v = (0, 1) := by simp [v, hi]
      have hsm : ((0 : ℝ), 2 * z j) = (2 * z j) • ((0 : ℝ), (1 : ℝ)) := by simp
      simp only [hij, ↓reduceIte, hi, hj]
      rw [hv, hsm, map_smul, smul_apply, smul_eq_mul]; ring

/-- Universal `O(4) × O(4)` graphical mean curvature identity on `ℝ⁸`, valid at every point `z`
where `ψ` is `C²` at `(halfSqA z, halfSqB z)` (including along `halfSqB z = 0`). -/
theorem graphAreaElement_cube_mul_graphMeanCurvature_comp_halfSq
    {ψ : ℝ × ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 8)}
    (hψ : ContDiffAt ℝ 2 ψ (halfSqA z, halfSqB z)) :
    graphAreaElement (fun y ↦ ψ (halfSqA y, halfSqB y)) z ^ 3 *
        graphMeanCurvature (fun y ↦ ψ (halfSqA y, halfSqB y)) z =
      let R := halfSqA z
      let S := halfSqB z
      let dR := fderiv ℝ ψ (R, S) (1, 0)
      let dS := fderiv ℝ ψ (R, S) (0, 1)
      let dRR := fderiv ℝ (fderiv ℝ ψ) (R, S) (1, 0) (1, 0)
      let dRS := fderiv ℝ (fderiv ℝ ψ) (R, S) (1, 0) (0, 1)
      let dSS := fderiv ℝ (fderiv ℝ ψ) (R, S) (0, 1) (0, 1)
      8 * (dR + dS) + 4 * (R * dRR + S * dSS) +
        24 * (R * dR ^ 3 + S * dS ^ 3) +
        32 * (R * dR ^ 2 * dS + S * dS ^ 2 * dR) +
        16 * R * S * (dR ^ 2 * dSS + dS ^ 2 * dRR - 2 * dR * dS * dRS) := by
  set f : EuclideanSpace ℝ (Fin 8) → ℝ := fun y ↦ ψ (halfSqPair y)
  have hf2 : ContDiffAt ℝ 2 f z :=
    hψ.comp z (contDiff_halfSqPair.contDiffAt.of_le (by simp))
  have hψd : DifferentiableAt ℝ ψ (halfSqPair z) := hψ.differentiableAt (by simp)
  have hv_ne : graphAreaElement f z ≠ 0 := graphAreaElement_ne_zero f z
  have hv2 : graphAreaElement f z ^ 2 = 1 + ‖∇ f z‖ ^ 2 := sq_graphAreaElement f z
  have h1p_ne : 1 + ‖∇ f z‖ ^ 2 ≠ 0 := by positivity
  change graphAreaElement f z ^ 3 * graphMeanCurvature f z = _
  rw [graphMeanCurvature_eq_sum hf2]
  have hmul : graphAreaElement f z ^ 3 * ((graphAreaElement f z)⁻¹ *
      ∑ i : Fin 8, ∑ j : Fin 8, invGraphMetricMatrix (∇ f z) i j *
        fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      (1 + ‖∇ f z‖ ^ 2) * (∑ i : Fin 8,
        fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) -
      ∑ i : Fin 8, ∑ j : Fin 8, (∇ f z) i * (∇ f z) j *
        fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have hpow : graphAreaElement f z ^ 3 * (graphAreaElement f z)⁻¹ = 1 + ‖∇ f z‖ ^ 2 := by
      rw [← hv2]; field_simp [hv_ne]
    rw [← mul_assoc, hpow, Finset.mul_sum]
    have hrow : ∀ i : Fin 8,
        (1 + ‖∇ f z‖ ^ 2) * (∑ j : Fin 8, invGraphMetricMatrix (∇ f z) i j *
          fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        (1 + ‖∇ f z‖ ^ 2) *
            fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) -
          ∑ j : Fin 8, (∇ f z) i * (∇ f z) j *
            fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      intro i
      rw [Finset.mul_sum]
      have hterm : ∀ j : Fin 8, (1 + ‖∇ f z‖ ^ 2) * (invGraphMetricMatrix (∇ f z) i j *
          fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
          (if i = j then (1 + ‖∇ f z‖ ^ 2) *
            fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
           else 0) -
          (∇ f z) i * (∇ f z) j *
            fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        intro j
        rw [invGraphMetricMatrix_apply]
        by_cases h : i = j
        · simp only [h, ↓reduceIte]; field_simp [h1p_ne]
        · simp only [h, ↓reduceIte]; field_simp [h1p_ne]; ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hmul, EuclideanSpace.real_norm_sq_eq]
  have hgrad (i : Fin 8) : (∇ f z) i =
      if i.val < 4 then 2 * z i * fderiv ℝ ψ (halfSqA z, halfSqB z) (1, 0)
      else 2 * z i * fderiv ℝ ψ (halfSqA z, halfSqB z) (0, 1) := by
    rw [gradient_euclidean_apply]
    exact fderiv_comp_halfSqPair_single hψd i
  have hhess (i j : Fin 8) := sndFDeriv_comp_halfSqPair_single hψ i j
  simp_rw [hgrad, show ∀ i j, fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1) = _ from hhess]
  simp only [Fin.sum_univ_eight, halfSqPair, halfSqA, halfSqB]
  norm_num
  ring

/-! ### Part 2: Explicit Subsolution `barrierSub` -/

/-- Explicit `O(4) × O(4)`-symmetric strict minimal-graph subsolution
`w̲(z) = (1 / 4) * (halfSqA z - halfSqB z) * √(halfSqA z + halfSqB z)`. -/
noncomputable def barrierSub (z : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  (1 / 4 : ℝ) * (halfSqA z - halfSqB z) * √(halfSqA z + halfSqB z)

private noncomputable def psiSub (p : ℝ × ℝ) : ℝ :=
  (1 / 4 : ℝ) * (p.1 - p.2) * √(p.1 + p.2)

theorem barrierSub_continuous : Continuous barrierSub := by
  unfold barrierSub
  exact ((continuous_const.mul (contDiff_halfSqA.continuous.sub contDiff_halfSqB.continuous)).mul
    (Real.continuous_sqrt.comp (contDiff_halfSqA.continuous.add contDiff_halfSqB.continuous)))

theorem barrierSub_contDiffOn : ContDiffOn ℝ ∞ barrierSub barrierSector := by
  intro z hz
  have hsum : 0 < halfSqA z + halfSqB z := halfSqA_add_halfSqB_pos_of_mem hz
  have hsqrt : ContDiffAt ℝ ∞ (fun y ↦ √(halfSqA y + halfSqB y)) z :=
    (Real.contDiffAt_sqrt hsum.ne').comp z
      (contDiff_halfSqA.add contDiff_halfSqB).contDiffAt
  have hsub : ContDiffAt ℝ ∞ (fun y ↦ (1 / 4 : ℝ) * (halfSqA y - halfSqB y)) z :=
    (contDiff_const.mul (contDiff_halfSqA.sub contDiff_halfSqB)).contDiffAt
  exact (hsub.mul hsqrt).contDiffWithinAt

theorem barrierSub_eq_zero_of_eq {z : EuclideanSpace ℝ (Fin 8)} (h : halfSqA z = halfSqB z) :
    barrierSub z = 0 := by
  unfold barrierSub; rw [h, sub_self]; ring

@[simp] theorem barrierSub_zero : barrierSub 0 = 0 :=
  barrierSub_eq_zero_of_eq (by unfold halfSqA halfSqB; simp)

theorem barrierSub_nonneg {z : EuclideanSpace ℝ (Fin 8)} (hz : z ∈ barrierClosedSector) :
    0 ≤ barrierSub z := by
  unfold barrierSub
  have h1 : 0 ≤ halfSqA z - halfSqB z := sub_nonneg.mpr hz
  have h2 : 0 ≤ √(halfSqA z + halfSqB z) := Real.sqrt_nonneg _
  positivity

theorem barrierSub_on_sphere {R : ℝ} (hR : 0 ≤ R) {z : EuclideanSpace ℝ (Fin 8)}
    (hz : ‖z‖ = R) :
    barrierSub z = (1 / 4 : ℝ) * R * (halfSqA z - halfSqB z) := by
  unfold barrierSub
  rw [halfSqA_add_halfSqB, hz, Real.sqrt_sq hR]
  ring

theorem barrierSub_single_zero :
    barrierSub (EuclideanSpace.single 0 (1 : ℝ)) = 1 / 4 := by
  unfold barrierSub halfSqA halfSqB
  simp

private lemma psiSub_contDiffAt {p : ℝ × ℝ} (hp : 0 < p.1 + p.2) :
    ContDiffAt ℝ ∞ psiSub p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ (1 / 4 : ℝ) * (q.1 - q.2)) p :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_snd)).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ √(q.1 + q.2)) p :=
    (Real.contDiffAt_sqrt hp.ne').comp p (contDiff_fst.add contDiff_snd).contDiffAt
  exact h1.mul h2

private lemma psiSub_fderiv_eval {p : ℝ × ℝ} (hp : 0 < p.1 + p.2) (v : ℝ × ℝ) :
    fderiv ℝ psiSub p v =
      (1 / 4 : ℝ) * (v.1 - v.2) * √(p.1 + p.2) +
        (1 / 8 : ℝ) * (p.1 - p.2) * (v.1 + v.2) / √(p.1 + p.2) := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 4 : ℝ) * (q.1 - q.2))
      ((1 / 4 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hfst.sub hsnd).const_mul (1 / 4 : ℝ)
  have hsum : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hfst.add hsnd
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ √(q.1 + q.2))
      ((1 / (2 * √(p.1 + p.2))) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (Real.hasDerivAt_sqrt hp.ne').comp_hasFDerivAt p hsum
  have hprod := h1.fun_mul h2
  rw [show psiSub = fun q ↦ ((1 / 4 : ℝ) * (q.1 - q.2)) * √(q.1 + q.2) from rfl, hprod.fderiv]
  simp [smul_eq_mul]
  ring

private lemma psiSub_sndFDeriv_eval {p : ℝ × ℝ} (hp : 0 < p.1 + p.2) :
    let ρ := √(p.1 + p.2)
    fderiv ℝ (fderiv ℝ psiSub) p (1, 0) (1, 0) = (3 * p.1 + 5 * p.2) / (16 * ρ ^ 3) ∧
    fderiv ℝ (fderiv ℝ psiSub) p (1, 0) (0, 1) = (-p.1 + p.2) / (16 * ρ ^ 3) ∧
    fderiv ℝ (fderiv ℝ psiSub) p (0, 1) (0, 1) = -(5 * p.1 + 3 * p.2) / (16 * ρ ^ 3) := by
  intro ρ
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hp
  have hρ2 : ρ ^ 2 = p.1 + p.2 := Real.sq_sqrt hp.le
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 + q.2} :=
    isOpen_lt continuous_const (continuous_fst.add continuous_snd)
  have hnhds : {q : ℝ × ℝ | 0 < q.1 + q.2} ∈ 𝓝 p := hopen.mem_nhds hp
  have h2 : ContDiffAt ℝ 2 psiSub p := (psiSub_contDiffAt hp).of_le (by simp)
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hsqrt_d : HasFDerivAt (fun q : ℝ × ℝ ↦ √(q.1 + q.2))
      ((1 / (2 * ρ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (Real.hasDerivAt_sqrt hp.ne').comp_hasFDerivAt p (hfst.add hsnd)
  have hinv_d : HasFDerivAt (fun q : ℝ × ℝ ↦ (√(q.1 + q.2))⁻¹)
      ((-(1 / (2 * ρ ^ 3))) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have hinv := (hasDerivAt_inv hρ_pos.ne').comp_hasFDerivAt p hsqrt_d
    refine hinv.congr_fderiv ?_
    rw [smul_smul]; congr 1; field_simp [hρ_pos.ne']
  have hR_eq : (fun q ↦ fderiv ℝ psiSub q (1, 0)) =ᶠ[𝓝 p]
      fun q ↦ ((3 * q.1 + q.2) / 8) * (√(q.1 + q.2))⁻¹ := by
    filter_upwards [hnhds] with q hq
    rw [psiSub_fderiv_eval hq]
    have hsq : √(q.1 + q.2) ^ 2 = q.1 + q.2 := Real.sq_sqrt hq.le
    have hne : √(q.1 + q.2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    field_simp [hne]; nlinarith [hsq]
  have hS_eq : (fun q ↦ fderiv ℝ psiSub q (0, 1)) =ᶠ[𝓝 p]
      fun q ↦ (-(q.1 + 3 * q.2) / 8) * (√(q.1 + q.2))⁻¹ := by
    filter_upwards [hnhds] with q hq
    rw [psiSub_fderiv_eval hq]
    have hsq : √(q.1 + q.2) ^ 2 = q.1 + q.2 := Real.sq_sqrt hq.le
    have hne : √(q.1 + q.2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    field_simp [hne]; nlinarith [hsq]
  have hR_d : HasFDerivAt (fun q : ℝ × ℝ ↦ (3 * q.1 + q.2) / 8)
      ((1 / 8 : ℝ) • ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h := (hfst.const_mul (3 : ℝ)).add hsnd
    simpa [div_eq_inv_mul] using h.const_mul (1 / 8 : ℝ)
  have hS_d : HasFDerivAt (fun q : ℝ × ℝ ↦ -(q.1 + 3 * q.2) / 8)
      ((-(1 / 8 : ℝ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ +
        (3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h := (hfst.fun_add (hsnd.const_mul (3 : ℝ))).const_mul (-(1 / 8 : ℝ))
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by dsimp only; ring)
  have hfdR := h2.hasFDerivAt_fderiv_apply le_rfl (1, 0)
  have hfdS := h2.hasFDerivAt_fderiv_apply le_rfl (0, 1)
  have hRR_eval := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) hR_eq.fderiv_eq
  have hRS_eval := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hR_eq.fderiv_eq
  have hSS_eval := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hS_eq.fderiv_eq
  have hsymm := h2.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  rw [hfdR.fderiv, (hR_d.fun_mul hinv_d).fderiv] at hRR_eval hRS_eval
  rw [hfdS.fderiv, (hS_d.fun_mul hinv_d).fderiv] at hSS_eval
  simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] at hRR_eval hRS_eval hSS_eval
  refine ⟨?_, ?_, ?_⟩
  · rw [hRR_eval]; field_simp [hρ_pos.ne']; nlinarith [hρ2]
  · rw [hsymm, hRS_eval]; field_simp [hρ_pos.ne']; nlinarith [hρ2]
  · rw [hSS_eval]; field_simp [hρ_pos.ne']; nlinarith [hρ2]

/-- `barrierSub` is a strict minimal-graph subsolution on the open positive Simons sector. -/
theorem graphMeanCurvature_barrierSub_pos {z : EuclideanSpace ℝ (Fin 8)}
    (hz : z ∈ barrierSector) :
    0 < graphMeanCurvature barrierSub z := by
  have hsum : 0 < halfSqA z + halfSqB z := halfSqA_add_halfSqB_pos_of_mem hz
  have hψ2 : ContDiffAt ℝ 2 psiSub (halfSqA z, halfSqB z) :=
    (psiSub_contDiffAt hsum).of_le (by simp)
  have hEq := graphAreaElement_cube_mul_graphMeanCurvature_comp_halfSq hψ2
  have hfun : (fun y ↦ psiSub (halfSqA y, halfSqB y)) = barrierSub := rfl
  rw [hfun] at hEq
  set R := halfSqA z
  set S := halfSqB z
  set ρ := √(R + S)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hsum
  have hρ2 : ρ ^ 2 = R + S := Real.sq_sqrt hsum.le
  have hdR : fderiv ℝ psiSub (R, S) (1, 0) = (3 * R + S) / (8 * ρ) := by
    rw [psiSub_fderiv_eval hsum]; field_simp [hρ_pos.ne']; nlinarith [hρ2]
  have hdS : fderiv ℝ psiSub (R, S) (0, 1) = -(R + 3 * S) / (8 * ρ) := by
    rw [psiSub_fderiv_eval hsum]; field_simp [hρ_pos.ne']; nlinarith [hρ2]
  have ⟨hdRR, hdRS, hdSS⟩ := psiSub_sndFDeriv_eval (p := (R, S)) hsum
  dsimp only at hdRR hdRS hdSS
  have hM : graphAreaElement barrierSub z ^ 3 * graphMeanCurvature barrierSub z =
      (11 / 4 : ℝ) * (R - S) / ρ + (45 / 64 : ℝ) * (R - S) ^ 3 / ρ := by
    rw [hEq]
    dsimp only
    rw [hdR, hdS, hdRR, hdRS, hdSS]
    have hρ_eq : √(R + S) = ρ := rfl
    rw [hρ_eq]
    field_simp [hρ_pos.ne']
    have hρ4 : ρ ^ 4 = (R + S) ^ 2 := by rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ2]
    rw [hρ4, hρ2]; ring
  have hRS : 0 < R - S := sub_pos.mpr hz
  have hpos : 0 < graphAreaElement barrierSub z ^ 3 * graphMeanCurvature barrierSub z := by
    rw [hM]; positivity
  have hv3 : 0 < graphAreaElement barrierSub z ^ 3 := pow_pos (graphAreaElement_pos _ _) 3
  nlinarith only [hpos, hv3]

/-! ### Part 3: Supersolution Profile `barrierH1`, `barrierG`, and `barrierSuper` -/

private noncomputable def barrierExtRadius : ℝ := barrierW_exists_contDiffOn.choose

private lemma barrierExtRadius_pos : 0 < barrierExtRadius :=
  barrierW_exists_contDiffOn.choose_spec.1

private lemma barrierW_contDiffOn_ext :
    ContDiffOn ℝ ∞ barrierW (Set.Ioo (0 : ℝ) (1 + barrierExtRadius)) :=
  barrierW_exists_contDiffOn.choose_spec.2

private noncomputable def h1Integrand (τ : ℝ) : ℝ := barrierW τ / (2 * τ)

/-- Auxiliary radial profile `h₁(c) = exp (∫ τ in c..1, barrierW τ / (2 * τ))` for `c > 0`,
extended by `0` for `c ≤ 0`. -/
noncomputable def barrierH1 (c : ℝ) : ℝ :=
  if 0 < c then Real.exp (∫ τ in c..1, h1Integrand τ) else 0

private lemma h1Integrand_contDiffOn :
    ContDiffOn ℝ ∞ h1Integrand (Set.Ioo (0 : ℝ) (1 + barrierExtRadius)) := by
  unfold h1Integrand
  exact barrierW_contDiffOn_ext.div (contDiffOn_const.mul contDiffOn_id) fun τ hτ ↦ by
    linarith [hτ.1]

private lemma h1Integral_hasDerivAt {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) (1 + barrierExtRadius)) :
    HasDerivAt (fun s ↦ ∫ τ in s..1, h1Integrand τ) (-h1Integrand c) c := by
  have hsub : Set.uIcc (1 : ℝ) c ⊆ Set.Ioo (0 : ℝ) (1 + barrierExtRadius) := by
    intro τ hτ; rw [Set.mem_uIcc] at hτ
    have hrad : 0 < barrierExtRadius := barrierExtRadius_pos
    rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith [hc.2]⟩
    · exact ⟨by linarith [hc.1], by linarith⟩
  have hcont : ContinuousOn h1Integrand (Set.Ioo (0 : ℝ) (1 + barrierExtRadius)) :=
    h1Integrand_contDiffOn.continuousOn
  have hball_mem : Set.Ioo (0 : ℝ) (1 + barrierExtRadius) ∈ 𝓝 c :=
    isOpen_Ioo.mem_nhds hc
  have hmeas : StronglyMeasurableAtFilter h1Integrand (𝓝 c) volume :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioo c hc
  have hint : IntervalIntegrable h1Integrand volume 1 c :=
    (hcont.mono hsub).intervalIntegrable
  have hftc : HasDerivAt (fun s ↦ ∫ τ in (1 : ℝ)..s, h1Integrand τ) (h1Integrand c) c :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas (hcont.continuousAt hball_mem)
  have hneg := hftc.neg
  refine hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [Pi.neg_apply, intervalIntegral.integral_symm]

private lemma barrierH1_contDiffOn :
    ContDiffOn ℝ ∞ barrierH1 (Set.Ioo (0 : ℝ) (1 + barrierExtRadius)) := by
  have hI_cont : ContDiffOn ℝ ∞ (fun s ↦ ∫ τ in s..1, h1Integrand τ)
      (Set.Ioo (0 : ℝ) (1 + barrierExtRadius)) := by
    rw [contDiffOn_infty]
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun c hc ↦ (h1Integral_hasDerivAt hc).continuousAt.continuousWithinAt
    | succ m _ =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun c hc ↦ (h1Integral_hasDerivAt hc).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      exact (h1Integrand_contDiffOn.neg.of_le (by simp)).congr fun c hc ↦
        (h1Integral_hasDerivAt hc).deriv
  have hexp : ContDiffOn ℝ ∞ (fun s ↦ Real.exp (∫ τ in s..1, h1Integrand τ))
      (Set.Ioo (0 : ℝ) (1 + barrierExtRadius)) :=
    Real.contDiff_exp.comp_contDiffOn hI_cont
  exact hexp.congr fun c hc ↦ by unfold barrierH1; simp [hc.1]

private lemma barrierH1_pos {c : ℝ} (hc : 0 < c) : 0 < barrierH1 c := by
  unfold barrierH1; simp [hc, Real.exp_pos]

private lemma barrierH1_hasDerivAt {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) (1 + barrierExtRadius)) :
    HasDerivAt barrierH1 (-barrierW c / (2 * c) * barrierH1 c) c := by
  have heq : barrierH1 =ᶠ[𝓝 c] fun s ↦ Real.exp (∫ τ in s..1, h1Integrand τ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun s hs ↦ by unfold barrierH1; simp [hs.1]
  have hd : HasDerivAt (fun s ↦ Real.exp (∫ τ in s..1, h1Integrand τ))
      (Real.exp (∫ τ in c..1, h1Integrand τ) * -h1Integrand c) c :=
    (h1Integral_hasDerivAt hc).exp
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold barrierH1 h1Integrand; simp [hc.1]; ring

private lemma barrierH1_sndDeriv {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) (1 + barrierExtRadius)) :
    HasDerivAt (deriv barrierH1)
      ((-2 * c * deriv barrierW c + 2 * barrierW c + barrierW c ^ 2) /
        (4 * c ^ 2) * barrierH1 c) c := by
  have hopen : Set.Ioo (0 : ℝ) (1 + barrierExtRadius) ∈ 𝓝 c := isOpen_Ioo.mem_nhds hc
  have heq : deriv barrierH1 =ᶠ[𝓝 c] fun s ↦ (-barrierW s / (2 * s)) * barrierH1 s :=
    Filter.eventually_of_mem hopen fun s hs ↦ (barrierH1_hasDerivAt hs).deriv
  have hw_d : HasDerivAt barrierW (deriv barrierW c) c :=
    (barrierW_contDiffOn_ext.contDiffAt hopen).differentiableAt (by simp) |>.hasDerivAt
  have h2s_d : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 c := by simpa using (hasDerivAt_id c).const_mul 2
  have hq_d : HasDerivAt (fun s : ℝ ↦ -barrierW s / (2 * s))
      ((-deriv barrierW c * (2 * c) - -barrierW c * 2) / (2 * c) ^ 2) c :=
    hw_d.neg.div h2s_d (by linarith [hc.1])
  have hh_d := barrierH1_hasDerivAt hc
  refine ((hq_d.mul hh_d).congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hc.1.ne']; ring

private lemma barrierH1_bounds {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    Real.exp (-(3 / 8 : ℝ)) * c ^ ((1 : ℝ) / 3) ≤ barrierH1 c ∧
      barrierH1 c ≤ c ^ ((1 : ℝ) / 3) := by
  have hsub : Set.Icc c 1 ⊆ Set.Ioo (0 : ℝ) (1 + barrierExtRadius) := fun τ hτ ↦
    ⟨lt_of_lt_of_le hc.1 hτ.1, by linarith [hτ.2, barrierExtRadius_pos]⟩
  have hcont_h : ContinuousOn h1Integrand (Set.Icc c 1) :=
    h1Integrand_contDiffOn.continuousOn.mono hsub
  have hint_h : IntervalIntegrable h1Integrand volume c 1 :=
    hcont_h.intervalIntegrable_of_Icc hc.2
  have hcont_inv : ContinuousOn (fun τ : ℝ ↦ -(1 / 3 : ℝ) * τ⁻¹) (Set.Icc c 1) :=
    continuousOn_const.mul (continuousOn_inv₀.mono fun τ hτ ↦ (lt_of_lt_of_le hc.1 hτ.1).ne')
  have hint_inv : IntervalIntegrable (fun τ : ℝ ↦ -(1 / 3 : ℝ) * τ⁻¹) volume c 1 :=
    hcont_inv.intervalIntegrable_of_Icc hc.2
  have hint_rpow :
      IntervalIntegrable (fun τ : ℝ ↦ -(1 / 8 : ℝ) * τ ^ (-(2 / 3 : ℝ))) volume c 1 := by
    have h1 : IntervalIntegrable (fun τ : ℝ ↦ τ ^ (-(2 / 3 : ℝ))) volume c 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact h1.const_mul (-(1 / 8 : ℝ))
  have hlog_int : ∫ τ in c..1, -(1 / 3 : ℝ) * τ⁻¹ = (1 / 3 : ℝ) * Real.log c := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hc.1 one_pos,
      Real.log_div one_ne_zero hc.1.ne', Real.log_one]; ring
  have hrpow_int : ∫ τ in c..1, -(1 / 8 : ℝ) * τ ^ (-(2 / 3 : ℝ)) =
      -(3 / 8 : ℝ) * (1 - c ^ ((1 : ℝ) / 3)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have hexp : (-(2 / 3 : ℝ)) + 1 = (1 : ℝ) / 3 := by norm_num
    rw [hexp, Real.one_rpow]; ring
  have hupper : ∫ τ in c..1, h1Integrand τ ≤ (1 / 3 : ℝ) * Real.log c := by
    rw [← hlog_int]
    refine intervalIntegral.integral_mono_on hc.2 hint_h hint_inv fun τ hτ ↦ ?_
    have hτ_pos : 0 < τ := lt_of_lt_of_le hc.1 hτ.1
    have hw := (barrierW_mem_bounds ⟨hτ_pos, hτ.2⟩).2
    unfold h1Integrand; rw [div_le_iff₀ (by positivity : 0 < 2 * τ)]
    have hmul : -(1 / 3 : ℝ) * τ⁻¹ * (2 * τ) = -(2 / 3 : ℝ) := by field_simp [hτ_pos.ne']
    linarith
  have hlower : (1 / 3 : ℝ) * Real.log c - 3 / 8 ≤ ∫ τ in c..1, h1Integrand τ := by
    have hstep1 : ∫ τ in c..1, (-(1 / 3 : ℝ) * τ⁻¹ + -(1 / 8 : ℝ) * τ ^ (-(2 / 3 : ℝ))) ≤
        ∫ τ in c..1, h1Integrand τ := by
      refine intervalIntegral.integral_mono_on hc.2 (hint_inv.add hint_rpow) hint_h fun τ hτ ↦ ?_
      have hτ_pos : 0 < τ := lt_of_lt_of_le hc.1 hτ.1
      have hw := barrierW_lower_sharp ⟨hτ_pos, hτ.2⟩
      unfold h1Integrand; rw [le_div_iff₀ (by positivity : 0 < 2 * τ)]
      have hpow : τ ^ (-(2 / 3 : ℝ)) * τ = τ ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add_one hτ_pos.ne']; congr 1; norm_num
      have hcalc : (-(1 / 3 : ℝ) * τ⁻¹ + -(1 / 8 : ℝ) * τ ^ (-(2 / 3 : ℝ))) * (2 * τ) =
          -(2 / 3 : ℝ) - (1 / 4 : ℝ) * τ ^ ((1 : ℝ) / 3) := by
        have : τ⁻¹ * τ = 1 := inv_mul_cancel₀ hτ_pos.ne'
        linear_combination -(2 / 3 : ℝ) * this - (1 / 4 : ℝ) * hpow
      linarith
    rw [intervalIntegral.integral_add hint_inv hint_rpow, hlog_int, hrpow_int] at hstep1
    have hc13 : 0 ≤ c ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hc.1.le _
    linarith
  have hpow_eq : Real.exp ((1 / 3 : ℝ) * Real.log c) = c ^ ((1 : ℝ) / 3) := by
    rw [Real.rpow_def_of_pos hc.1, mul_comm]
  unfold barrierH1; simp only [hc.1, ↓reduceIte]; refine ⟨?_, ?_⟩
  · calc Real.exp (-(3 / 8 : ℝ)) * c ^ ((1 : ℝ) / 3)
        = Real.exp ((1 / 3 : ℝ) * Real.log c - 3 / 8) := by
          rw [← hpow_eq, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (∫ τ in c..1, h1Integrand τ) := Real.exp_le_exp.mpr hlower
  · calc Real.exp (∫ τ in c..1, h1Integrand τ)
        ≤ Real.exp ((1 / 3 : ℝ) * Real.log c) := Real.exp_le_exp.mpr hupper
      _ = c ^ ((1 : ℝ) / 3) := hpow_eq

/-- Auxiliary homogeneous-like barrier potential `G(z) = √(R + S) * h₁((R - S)/(R + S))` on
`barrierSector`, extended by `0` outside. -/
noncomputable def barrierG (z : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  if halfSqB z < halfSqA z then
    √(halfSqA z + halfSqB z) * barrierH1 ((halfSqA z - halfSqB z) / (halfSqA z + halfSqB z))
  else 0

/-- Explicit smooth `O(4) × O(4)`-symmetric strict minimal-graph supersolution
`w̄(z) = G(z)³ + 20 G(z)² + 500 G(z) + 10 (R - S)`. -/
noncomputable def barrierSuper (z : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  barrierG z ^ 3 + 20 * barrierG z ^ 2 + 500 * barrierG z + 10 * (halfSqA z - halfSqB z)

private noncomputable def psiG (p : ℝ × ℝ) : ℝ :=
  √(p.1 + p.2) * barrierH1 ((p.1 - p.2) / (p.1 + p.2))

private noncomputable def psiSuper (p : ℝ × ℝ) : ℝ :=
  psiG p ^ 3 + 20 * psiG p ^ 2 + 500 * psiG p + 10 * (p.1 - p.2)

private lemma c_mem_Ioc_of_sector {R S : ℝ} (hS : 0 ≤ S) (hRS : S < R) :
    (R - S) / (R + S) ∈ Set.Ioc (0 : ℝ) 1 := by
  have hsum : 0 < R + S := by linarith
  exact ⟨div_pos (by linarith) hsum, (div_le_one hsum).mpr (by linarith)⟩

private lemma c_mem_Ioo_of_sector {R S : ℝ} (hS : 0 ≤ S) (hRS : S < R) :
    (R - S) / (R + S) ∈ Set.Ioo (0 : ℝ) (1 + barrierExtRadius) := by
  have hc := c_mem_Ioc_of_sector hS hRS
  exact ⟨hc.1, by linarith [hc.2, barrierExtRadius_pos]⟩

private lemma psiG_contDiffAt {p : ℝ × ℝ} (hpS : 0 ≤ p.2) (hpRS : p.2 < p.1) :
    ContDiffAt ℝ ∞ psiG p := by
  have hsum : 0 < p.1 + p.2 := by linarith
  have hc : (p.1 - p.2) / (p.1 + p.2) ∈ Set.Ioo (0 : ℝ) (1 + barrierExtRadius) :=
    c_mem_Ioo_of_sector hpS hpRS
  have hsqrt : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ √(q.1 + q.2)) p :=
    (Real.contDiffAt_sqrt hsum.ne').comp p (contDiff_fst.add contDiff_snd).contDiffAt
  have hcf : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ (q.1 - q.2) / (q.1 + q.2)) p :=
    (contDiff_fst.sub contDiff_snd).contDiffAt.div
      (contDiff_fst.add contDiff_snd).contDiffAt hsum.ne'
  have hh1 : ContDiffAt ℝ ∞ barrierH1 ((p.1 - p.2) / (p.1 + p.2)) :=
    barrierH1_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds hc)
  have hcomp : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ barrierH1 ((q.1 - q.2) / (q.1 + q.2))) p :=
    (hh1.comp p hcf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact hsqrt.mul hcomp

private lemma psiSuper_contDiffAt {p : ℝ × ℝ} (hpS : 0 ≤ p.2) (hpRS : p.2 < p.1) :
    ContDiffAt ℝ ∞ psiSuper p := by
  have hG := psiG_contDiffAt hpS hpRS
  unfold psiSuper
  exact (((hG.pow 3).add (contDiffAt_const.mul (hG.pow 2))).add (contDiffAt_const.mul hG)).add
    (contDiffAt_const.mul (contDiff_fst.sub contDiff_snd).contDiffAt)

theorem barrierSuper_contDiffOn : ContDiffOn ℝ ∞ barrierSuper barrierSector := by
  intro z hz
  have hopen : barrierSector ∈ 𝓝 z := isOpen_barrierSector.mem_nhds hz
  have hψ : ContDiffAt ℝ ∞ psiSuper (halfSqPair z) := psiSuper_contDiffAt (halfSqB_nonneg z) hz
  have hcomp : ContDiffAt ℝ ∞ (fun y ↦ psiSuper (halfSqPair y)) z :=
    (hψ.comp z contDiff_halfSqPair.contDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have heq : barrierSuper =ᶠ[𝓝 z] fun y ↦ psiSuper (halfSqPair y) :=
    Filter.eventually_of_mem hopen fun y hy ↦ by
      unfold barrierSuper barrierG psiSuper psiG halfSqPair
      simp [show halfSqB y < halfSqA y from hy]
  exact (hcomp.congr_of_eventuallyEq heq).contDiffWithinAt

theorem barrierG_nonneg (z : EuclideanSpace ℝ (Fin 8)) : 0 ≤ barrierG z := by
  unfold barrierG
  split_ifs with h
  · exact mul_nonneg (Real.sqrt_nonneg _) (barrierH1_pos (div_pos (by linarith)
      (by linarith [halfSqB_nonneg z]))).le
  · exact le_rfl

private lemma barrierG_cube_bounds {z : EuclideanSpace ℝ (Fin 8)}
    (hz : z ∈ barrierClosedSector) :
    barrierSub z ≤ barrierG z ^ 3 ∧ barrierG z ^ 3 ≤ 4 * barrierSub z := by
  have hz' : halfSqB z ≤ halfSqA z := hz
  rcases eq_or_lt_of_le hz' with heq | hlt
  · have hG0 : barrierG z = 0 := by unfold barrierG; simp [heq]
    have hS0 : barrierSub z = 0 := barrierSub_eq_zero_of_eq heq.symm
    rw [hG0, hS0]; norm_num
  · have hS0 : 0 ≤ halfSqB z := halfSqB_nonneg z
    have hsum : 0 < halfSqA z + halfSqB z := halfSqA_add_halfSqB_pos_of_mem hlt
    have hc := c_mem_Ioc_of_sector hS0 hlt
    set R := halfSqA z
    set S := halfSqB z
    set c := (R - S) / (R + S)
    have ⟨hlo, hhi⟩ := barrierH1_bounds hc
    have hG_eq : barrierG z = √(R + S) * barrierH1 c := by
      unfold barrierG; simp [hlt, R, S, c]
    have hρ_pos : 0 < √(R + S) := Real.sqrt_pos.mpr hsum
    have hpow3 : (c ^ ((1 : ℝ) / 3)) ^ 3 = c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc.1.le]; norm_num
    have hρ3c : √(R + S) ^ 3 * c = (R - S) * √(R + S) := by
      have hsq : √(R + S) ^ 2 = R + S := Real.sq_sqrt hsum.le
      calc √(R + S) ^ 3 * ((R - S) / (R + S))
          = (√(R + S) ^ 2) * √(R + S) * ((R - S) / (R + S)) := by ring
        _ = (R + S) * √(R + S) * ((R - S) / (R + S)) := by rw [hsq]
        _ = (R - S) * √(R + S) := by field_simp [hsum.ne']
    have hG3_hi : barrierG z ^ 3 ≤ (R - S) * √(R + S) := by
      rw [hG_eq, mul_pow]
      calc √(R + S) ^ 3 * barrierH1 c ^ 3
          ≤ √(R + S) ^ 3 * (c ^ ((1 : ℝ) / 3)) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (barrierH1_pos hc.1).le hhi 3) (by positivity)
        _ = (R - S) * √(R + S) := by rw [hpow3, hρ3c]
    have hexp_gt : (1 / 4 : ℝ) < Real.exp (-(9 / 8 : ℝ)) := by
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hlt_exp : Real.exp (9 / 8 : ℝ) < 4 := by
        have h4 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
          rw [two_mul, Real.exp_add, Real.exp_log (by norm_num)]; norm_num
        rw [h4]
        exact Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg]
      have hpos_e : 0 < Real.exp (9 / 8 : ℝ) := Real.exp_pos _
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm, ← div_eq_mul_inv, one_lt_div hpos_e]
      exact hlt_exp
    have hG3_lo : (1 / 4 : ℝ) * (R - S) * √(R + S) ≤ barrierG z ^ 3 := by
      rw [hG_eq, mul_pow]
      have hexp3 : Real.exp (-(3 / 8 : ℝ)) ^ 3 = Real.exp (-(9 / 8 : ℝ)) := by
        rw [show Real.exp (-(3 / 8 : ℝ)) ^ 3 =
          Real.exp (-(3 / 8 : ℝ)) * Real.exp (-(3 / 8 : ℝ)) * Real.exp (-(3 / 8 : ℝ)) by ring,
          ← Real.exp_add, ← Real.exp_add]
        congr 1; norm_num
      calc (1 / 4 : ℝ) * (R - S) * √(R + S)
          ≤ Real.exp (-(9 / 8 : ℝ)) * ((R - S) * √(R + S)) := by
            have : 0 ≤ (R - S) * √(R + S) := mul_nonneg (by linarith) hρ_pos.le
            nlinarith
        _ = √(R + S) ^ 3 * (Real.exp (-(3 / 8 : ℝ)) * c ^ ((1 : ℝ) / 3)) ^ 3 := by
            rw [mul_pow, hexp3, hpow3, ← hρ3c]; ring
        _ ≤ √(R + S) ^ 3 * barrierH1 c ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hlo 3) (by positivity)
    unfold barrierSub
    exact ⟨hG3_lo, by linarith⟩

theorem barrierSub_le_barrierSuper {z : EuclideanSpace ℝ (Fin 8)}
    (hz : z ∈ barrierClosedSector) :
    barrierSub z ≤ barrierSuper z := by
  have h1 := (barrierG_cube_bounds hz).1
  have hG : 0 ≤ barrierG z := barrierG_nonneg z
  have hRS : 0 ≤ halfSqA z - halfSqB z := sub_nonneg.mpr hz
  unfold barrierSuper
  nlinarith [sq_nonneg (barrierG z)]

theorem barrierSuper_eq_zero_of_eq {z : EuclideanSpace ℝ (Fin 8)} (h : halfSqA z = halfSqB z) :
    barrierSuper z = 0 := by
  have hG : barrierG z = 0 := by unfold barrierG; simp [h]
  unfold barrierSuper
  rw [hG, h, sub_self]; ring

theorem barrierSuper_le_poly {z : EuclideanSpace ℝ (Fin 8)} (_hz : z ∈ barrierClosedSector) :
    barrierSuper z ≤ ‖z‖ ^ 3 + 30 * ‖z‖ ^ 2 + 500 * ‖z‖ := by
  have hG_nonneg : 0 ≤ barrierG z := barrierG_nonneg z
  have hG_le : barrierG z ≤ ‖z‖ := by
    unfold barrierG
    split_ifs with h
    · have hc := c_mem_Ioc_of_sector (halfSqB_nonneg z) h
      have hh1 : barrierH1 ((halfSqA z - halfSqB z) / (halfSqA z + halfSqB z)) ≤ 1 :=
        (barrierH1_bounds hc).2.trans (Real.rpow_le_one hc.1.le hc.2 (by norm_num))
      rw [halfSqA_add_halfSqB] at hh1 ⊢
      rw [Real.sqrt_sq (norm_nonneg z)]
      nlinarith [norm_nonneg z]
    · exact norm_nonneg z
  have hRS : halfSqA z - halfSqB z ≤ ‖z‖ ^ 2 := by
    linarith [halfSqA_add_halfSqB z, halfSqB_nonneg z]
  unfold barrierSuper
  have h1 : barrierG z ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ hG_nonneg hG_le 3
  have h2 : barrierG z ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hG_nonneg hG_le 2
  nlinarith

theorem barrierSuper_continuousOn : ContinuousOn barrierSuper barrierClosedSector := by
  have hG_cont : ContinuousOn barrierG barrierClosedSector := by
    intro z hz
    have hz' : halfSqB z ≤ halfSqA z := hz
    rcases eq_or_lt_of_le hz' with heq | hlt
    · have hGz : barrierG z = 0 := by unfold barrierG; simp [heq]
      rw [ContinuousWithinAt, hGz, Metric.tendsto_nhds]
      intro ε hε
      have hSub_zero : barrierSub z = 0 := barrierSub_eq_zero_of_eq heq.symm
      have hcont_fn : Continuous (fun y ↦ (4 : ℝ) * barrierSub y) :=
        continuous_const.mul barrierSub_continuous
      have hcont_sub : Tendsto (fun y ↦ (4 : ℝ) * barrierSub y) (𝓝 z) (𝓝 0) := by
        simpa [hSub_zero] using (hcont_fn.continuousAt (x := z)).tendsto
      have hev : ∀ᶠ y in 𝓝 z, 4 * barrierSub y < ε ^ 3 :=
        hcont_sub.eventually (Iio_mem_nhds (pow_pos hε 3))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy hy_mem
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (barrierG_nonneg y)]
      have hcube : barrierG y ^ 3 < ε ^ 3 := (barrierG_cube_bounds hy_mem).2.trans_lt hy
      by_contra hge
      push Not at hge
      have : ε ^ 3 ≤ barrierG y ^ 3 := pow_le_pow_left₀ hε.le hge 3
      linarith
    · have hopen : barrierSector ∈ 𝓝 z := isOpen_barrierSector.mem_nhds hlt
      have hψ : ContinuousAt (fun y ↦ psiG (halfSqPair y)) z :=
        ((psiG_contDiffAt (halfSqB_nonneg z) hlt).comp z
          contDiff_halfSqPair.contDiffAt).continuousAt
      have heq : barrierG =ᶠ[𝓝 z] fun y ↦ psiG (halfSqPair y) :=
        Filter.eventually_of_mem hopen fun y hy ↦ by
          unfold barrierG psiG halfSqPair; simp [show halfSqB y < halfSqA y from hy]
      exact (hψ.congr heq.symm).continuousWithinAt
  unfold barrierSuper
  exact (((hG_cont.pow 3).add (continuousOn_const.mul (hG_cont.pow 2))).add
    (continuousOn_const.mul hG_cont)).add
    (continuousOn_const.mul
      (contDiff_halfSqA.continuous.sub contDiff_halfSqB.continuous).continuousOn)

/-! ### Part 4: Strict Supersolution Inequality `graphMeanCurvature barrierSuper z < 0` -/

private lemma hasFDerivAt_div_real {f g : ℝ × ℝ → ℝ} {f' g' : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f f' p) (hg : HasFDerivAt g g' p) (hg0 : g p ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x)
      ((g p)⁻¹ • f' + (-(f p / g p ^ 2)) • g') p := by
  have hinv : HasFDerivAt (fun x ↦ (g x)⁻¹) ((-(g p ^ 2)⁻¹) • g') p :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt p hg
  have hmul := hf.fun_mul hinv
  have hfun : (fun x ↦ f x * (g x)⁻¹) = (fun x ↦ f x / g x) := by
    ext x; exact (div_eq_mul_inv (f x) (g x)).symm
  rw [hfun] at hmul
  refine hmul.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp [hg0]; ring

private lemma psiG_fderiv_eval {q : ℝ × ℝ} (hq_sum : 0 < q.1 + q.2)
    (hqc : (q.1 - q.2) / (q.1 + q.2) ∈ Set.Ioo (0 : ℝ) (1 + barrierExtRadius)) (v : ℝ × ℝ) :
    fderiv ℝ psiG q v =
      ((v.1 + v.2) / (2 * √(q.1 + q.2))) * barrierH1 ((q.1 - q.2) / (q.1 + q.2)) +
      √(q.1 + q.2) * deriv barrierH1 ((q.1 - q.2) / (q.1 + q.2)) *
        (2 * (q.2 * v.1 - q.1 * v.2) / (q.1 + q.2) ^ 2) := by
  have hsum_d : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 + x.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have hsub_d : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 - x.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have hsqrt_d : HasFDerivAt (fun x : ℝ × ℝ ↦ √(x.1 + x.2))
      ((1 / (2 * √(q.1 + q.2))) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (Real.hasDerivAt_sqrt hq_sum.ne').comp_hasFDerivAt q hsum_d
  have hcf_d := hasFDerivAt_div_real hsub_d hsum_d hq_sum.ne'
  have hh1_d : HasDerivAt barrierH1 (deriv barrierH1 ((q.1 - q.2) / (q.1 + q.2)))
      ((q.1 - q.2) / (q.1 + q.2)) :=
    (barrierH1_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds hqc)).differentiableAt
      (by simp) |>.hasDerivAt
  have hcomp_d := hh1_d.comp_hasFDerivAt q hcf_d
  have hprod_d := hsqrt_d.fun_mul hcomp_d
  dsimp only [Function.comp_def] at hprod_d
  rw [show psiG = fun x ↦ √(x.1 + x.2) * barrierH1 ((x.1 - x.2) / (x.1 + x.2)) from rfl,
    hprod_d.fderiv]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hq_sum.ne', (Real.sqrt_pos.mpr hq_sum).ne']
  ring

private lemma psiG_derivs {R S : ℝ} (hS : 0 ≤ S) (hRS : S < R) :
    let p : ℝ × ℝ := (R, S)
    let ρ := √(R + S)
    let c := (R - S) / (R + S)
    let h1 := barrierH1 c
    let w := barrierW c
    let wp := deriv barrierW c
    let h1p := -w / (2 * c) * h1
    let h1pp := (-2 * c * wp + 2 * w + w ^ 2) / (4 * c ^ 2) * h1
    fderiv ℝ psiG p (1, 0) = (1 / (2 * ρ)) * h1 + ρ * h1p * ((1 - c) / ρ ^ 2) ∧
    fderiv ℝ psiG p (0, 1) = (1 / (2 * ρ)) * h1 + ρ * h1p * (-(1 + c) / ρ ^ 2) ∧
    fderiv ℝ (fderiv ℝ psiG) p (1, 0) (1, 0) =
      (-1 / (4 * ρ ^ 3)) * h1 + 2 * (1 / (2 * ρ)) * h1p * ((1 - c) / ρ ^ 2) +
        ρ * h1pp * ((1 - c) / ρ ^ 2) ^ 2 + ρ * h1p * (-2 * (1 - c) / ρ ^ 4) ∧
    fderiv ℝ (fderiv ℝ psiG) p (0, 1) (0, 1) =
      (-1 / (4 * ρ ^ 3)) * h1 + 2 * (1 / (2 * ρ)) * h1p * (-(1 + c) / ρ ^ 2) +
        ρ * h1pp * (-(1 + c) / ρ ^ 2) ^ 2 + ρ * h1p * (2 * (1 + c) / ρ ^ 4) ∧
    fderiv ℝ (fderiv ℝ psiG) p (1, 0) (0, 1) =
      (-1 / (4 * ρ ^ 3)) * h1 +
        ((1 / (2 * ρ)) * (-(1 + c) / ρ ^ 2) + (1 / (2 * ρ)) * ((1 - c) / ρ ^ 2)) * h1p +
        ρ * h1pp * ((1 - c) / ρ ^ 2) * (-(1 + c) / ρ ^ 2) + ρ * h1p * (2 * c / ρ ^ 4) := by
  intro p ρ c h1 w wp h1p h1pp
  have hsum : 0 < R + S := by linarith
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hsum
  have hρ2 : ρ ^ 2 = R + S := Real.sq_sqrt hsum.le
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) (1 + barrierExtRadius) := c_mem_Ioo_of_sector hS hRS
  have hG2 : ContDiffAt ℝ 2 psiG p := (psiG_contDiffAt hS hRS).of_le (by simp)
  have hh1_d : deriv barrierH1 c = h1p := (barrierH1_hasDerivAt hc_mem).deriv
  have hh1p_d : HasDerivAt (deriv barrierH1) h1pp c := barrierH1_sndDeriv hc_mem
  have hsum_d : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 + x.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have hsub_d : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 - x.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have hcf_d := hasFDerivAt_div_real hsub_d hsum_d hsum.ne'
  have hsqrt_d : HasFDerivAt (fun x : ℝ × ℝ ↦ √(x.1 + x.2))
      ((1 / (2 * ρ)) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (Real.hasDerivAt_sqrt hsum.ne').comp_hasFDerivAt p hsum_d
  have hinv_sqrt_d : HasFDerivAt (fun x : ℝ × ℝ ↦ (2 * √(x.1 + x.2))⁻¹)
      ((-(1 / (4 * ρ ^ 3))) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h1 := (hasDerivAt_inv (by positivity : 2 * ρ ≠ 0)).comp_hasFDerivAt p
      (hsqrt_d.const_mul (2 : ℝ))
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hρ_pos.ne']; ring
  have hcomp_h1 := (barrierH1_hasDerivAt hc_mem).comp_hasFDerivAt p hcf_d
  have hcomp_h1p := hh1p_d.comp_hasFDerivAt p hcf_d
  have hsum_sq_d : HasFDerivAt (fun x : ℝ × ℝ ↦ (x.1 + x.2) ^ 2)
      ((2 * (R + S)) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h := hsum_d.fun_mul hsum_d
    refine (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ sq (x.1 + x.2))).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  have hcoefA_d := hasFDerivAt_div_real (hsqrt_d.fun_mul (hasFDerivAt_snd.const_mul (2 : ℝ)))
    hsum_sq_d (pow_ne_zero 2 hsum.ne')
  have hcoefB_d := hasFDerivAt_div_real (hsqrt_d.fun_mul (hasFDerivAt_fst.const_mul (-2 : ℝ)))
    hsum_sq_d (pow_ne_zero 2 hsum.ne')
  have hnhds : ∀ᶠ q in 𝓝 p,
      0 < q.1 + q.2 ∧ (q.1 - q.2) / (q.1 + q.2) ∈ Set.Ioo (0 : ℝ) (1 + barrierExtRadius) := by
    have h1 : ∀ᶠ q in 𝓝 p, 0 < q.1 + q.2 :=
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd)).mem_nhds hsum
    have hcont_c : ContinuousAt (fun x : ℝ × ℝ ↦ (x.1 - x.2) / (x.1 + x.2)) p :=
      (continuousAt_fst.sub continuousAt_snd).div
        (continuousAt_fst.add continuousAt_snd) hsum.ne'
    exact h1.and (hcont_c.preimage_mem_nhds (isOpen_Ioo.mem_nhds hc_mem))
  have hGR_eq : (fun q ↦ fderiv ℝ psiG q (1, 0)) =ᶠ[𝓝 p]
      fun q ↦ (2 * √(q.1 + q.2))⁻¹ * barrierH1 ((q.1 - q.2) / (q.1 + q.2)) +
        (√(q.1 + q.2) * (2 * q.2) / (q.1 + q.2) ^ 2) *
          deriv barrierH1 ((q.1 - q.2) / (q.1 + q.2)) := by
    filter_upwards [hnhds] with q hq
    rw [psiG_fderiv_eval hq.1 hq.2]; ring
  have hGS_eq : (fun q ↦ fderiv ℝ psiG q (0, 1)) =ᶠ[𝓝 p]
      fun q ↦ (2 * √(q.1 + q.2))⁻¹ * barrierH1 ((q.1 - q.2) / (q.1 + q.2)) +
        (√(q.1 + q.2) * (-2 * q.1) / (q.1 + q.2) ^ 2) *
          deriv barrierH1 ((q.1 - q.2) / (q.1 + q.2)) := by
    filter_upwards [hnhds] with q hq
    rw [psiG_fderiv_eval hq.1 hq.2]; ring
  have hfdR := hG2.hasFDerivAt_fderiv_apply le_rfl (1, 0)
  have hfdS := hG2.hasFDerivAt_fderiv_apply le_rfl (0, 1)
  have hsymm := hG2.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  have hRR_ev := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) hGR_eq.fderiv_eq
  have hRS_ev := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hGR_eq.fderiv_eq
  have hSS_ev := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hGS_eq.fderiv_eq
  have hA_d := (hinv_sqrt_d.fun_mul hcomp_h1).fun_add (hcoefA_d.fun_mul hcomp_h1p)
  have hB_d := (hinv_sqrt_d.fun_mul hcomp_h1).fun_add (hcoefB_d.fun_mul hcomp_h1p)
  dsimp only [Function.comp_def] at hA_d hB_d
  rw [hfdR.fderiv, hA_d.fderiv] at hRR_ev hRS_ev
  rw [hfdS.fderiv, hB_d.fderiv] at hSS_ev
  simp only [ContinuousLinearMap.flip_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at hRR_ev hRS_ev hSS_ev
  have h1mc : 1 - c = 2 * S / (R + S) := by dsimp only [c]; field_simp [hsum.ne']; ring
  have h1pc : 1 + c = 2 * R / (R + S) := by dsimp only [c]; field_simp [hsum.ne']; ring
  have hS_eq : S = ρ ^ 2 - R := by linarith
  have hρ_def : √(R + S) = ρ := rfl
  have hc_def : (R - S) / (R + S) = c := rfl
  have hh1_def : barrierH1 c = h1 := rfl
  have hh1p_def : -barrierW c / (2 * c) * h1 = h1p := rfl
  dsimp only [p] at hRR_ev hRS_ev hSS_ev
  rw [hρ_def, hc_def, hh1_def, hh1_d, hh1p_def] at hRR_ev hRS_ev hSS_ev
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [p]
    rw [psiG_fderiv_eval hsum hc_mem, hρ_def, hc_def, hh1_def, hh1_d, h1mc, ← hρ2]
    field_simp [hρ_pos.ne']; rw [hS_eq]; ring
  · dsimp only [p]
    rw [psiG_fderiv_eval hsum hc_mem, hρ_def, hc_def, hh1_def, hh1_d, h1pc, ← hρ2]
    field_simp [hρ_pos.ne']; rw [hS_eq]; ring
  · rw [hRR_ev, h1mc, ← hρ2]
    field_simp [hρ_pos.ne']; rw [hS_eq]; ring
  · rw [hSS_ev, h1pc, ← hρ2]
    field_simp [hρ_pos.ne']; rw [hS_eq]; ring
  · rw [hsymm, hRS_ev, h1mc, h1pc]
    dsimp only [c]
    rw [← hρ2]
    field_simp [hρ_pos.ne']; rw [hS_eq]; ring

private lemma psiSuper_derivs {R S : ℝ} (hS : 0 ≤ S) (hRS : S < R) :
    let p : ℝ × ℝ := (R, S)
    let G := psiG p
    let P1 := 3 * G ^ 2 + 40 * G + 500
    let P2 := 6 * G + 40
    let GR := fderiv ℝ psiG p (1, 0)
    let GS := fderiv ℝ psiG p (0, 1)
    let GRR := fderiv ℝ (fderiv ℝ psiG) p (1, 0) (1, 0)
    let GRS := fderiv ℝ (fderiv ℝ psiG) p (1, 0) (0, 1)
    let GSS := fderiv ℝ (fderiv ℝ psiG) p (0, 1) (0, 1)
    fderiv ℝ psiSuper p (1, 0) = P1 * GR + 10 ∧
    fderiv ℝ psiSuper p (0, 1) = P1 * GS - 10 ∧
    fderiv ℝ (fderiv ℝ psiSuper) p (1, 0) (1, 0) = P2 * GR ^ 2 + P1 * GRR ∧
    fderiv ℝ (fderiv ℝ psiSuper) p (1, 0) (0, 1) = P2 * GR * GS + P1 * GRS ∧
    fderiv ℝ (fderiv ℝ psiSuper) p (0, 1) (0, 1) = P2 * GS ^ 2 + P1 * GSS := by
  intro p G P1 P2 GR GS GRR GRS GSS
  have hG2 : ContDiffAt ℝ 2 psiG p := (psiG_contDiffAt hS hRS).of_le (by simp)
  have hS2 : ContDiffAt ℝ 2 psiSuper p := (psiSuper_contDiffAt hS hRS).of_le (by simp)
  let Φ : ℝ → ℝ := fun t ↦ t ^ 3 + 20 * t ^ 2 + 500 * t
  let Φ' : ℝ → ℝ := fun t ↦ 3 * t ^ 2 + 40 * t + 500
  let Φ'' : ℝ → ℝ := fun t ↦ 6 * t + 40
  have hΦ_d (t : ℝ) : HasDerivAt Φ (Φ' t) t := by
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have h2 : HasDerivAt (fun s : ℝ ↦ 20 * s ^ 2) (20 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (20 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ ↦ 500 * s) 500 t := by
      simpa using (hasDerivAt_id t).const_mul (500 : ℝ)
    convert (h3.add h2).add h1 using 1; dsimp only [Φ']; ring
  have hΦ'_d (t : ℝ) : HasDerivAt Φ' (Φ'' t) t := by
    have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (3 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (3 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ ↦ 40 * s) 40 t := by
      simpa using (hasDerivAt_id t).const_mul (40 : ℝ)
    convert (h2.add h1).add (hasDerivAt_const t (500 : ℝ)) using 1; dsimp only [Φ'']; ring
  have hfd_eval : ∀ q : ℝ × ℝ, DifferentiableAt ℝ psiG q → ∀ v : ℝ × ℝ,
      fderiv ℝ psiSuper q v = Φ' (psiG q) * fderiv ℝ psiG q v + 10 * (v.1 - v.2) := by
    intro q hq v
    have hlin : HasFDerivAt (fun x : ℝ × ℝ ↦ 10 * (x.1 - x.2))
        ((10 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      (hasFDerivAt_fst.sub hasFDerivAt_snd).const_mul (10 : ℝ)
    have hΦc : HasFDerivAt (fun x ↦ Φ (psiG x)) (Φ' (psiG q) • fderiv ℝ psiG q) q :=
      (hΦ_d (psiG q)).comp_hasFDerivAt q hq.hasFDerivAt
    have htot := hΦc.fun_add hlin
    rw [show psiSuper = fun x ↦ Φ (psiG x) + 10 * (x.1 - x.2) from rfl, htot.fderiv]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hGd_p : DifferentiableAt ℝ psiG p := hG2.differentiableAt (by simp)
  have hev_Gd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ psiG q := by
    filter_upwards [hG2.eventually (by simp)] with q hq
    exact hq.differentiableAt (by simp)
  have hsnd (v w : ℝ × ℝ) :
      fderiv ℝ (fderiv ℝ psiSuper) p w v =
        Φ'' (psiG p) * fderiv ℝ psiG p w * fderiv ℝ psiG p v +
          Φ' (psiG p) * fderiv ℝ (fderiv ℝ psiG) p w v := by
    have heq : (fun q ↦ fderiv ℝ psiSuper q v) =ᶠ[𝓝 p]
        fun q ↦ Φ' (psiG q) * fderiv ℝ psiG q v + 10 * (v.1 - v.2) := by
      filter_upwards [hev_Gd] with q hq
      exact hfd_eval q hq v
    have h1 : HasFDerivAt (fun q ↦ Φ' (psiG q))
        (Φ'' (psiG p) • fderiv ℝ psiG p) p :=
      (hΦ'_d (psiG p)).comp_hasFDerivAt p hGd_p.hasFDerivAt
    have h2 : HasFDerivAt (fun q ↦ fderiv ℝ psiG q v)
        ((fderiv ℝ (fderiv ℝ psiG) p).flip v) p :=
      hG2.hasFDerivAt_fderiv_apply le_rfl v
    have h3 := (h1.fun_mul h2).fun_add (hasFDerivAt_const (𝕜 := ℝ) (10 * (v.1 - v.2)) p)
    have hfdS := hS2.hasFDerivAt_fderiv_apply le_rfl v
    have heval := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L w) heq.fderiv_eq
    rw [hfdS.fderiv, h3.fderiv] at heval
    simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul,
      add_zero] at heval
    rw [heval]; ring
  have hsymm_G := hG2.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  have hsymm_S := hS2.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfd_eval p hGd_p (1, 0)]; dsimp only [Φ', P1, G, GR]; ring
  · rw [hfd_eval p hGd_p (0, 1)]; dsimp only [Φ', P1, G, GS]; ring
  · rw [hsnd (1, 0) (1, 0)]; dsimp only [Φ', Φ'', P1, P2, G, GR, GRR]; ring
  · rw [hsymm_S, hsnd (1, 0) (0, 1), ← hsymm_G]
    dsimp only [Φ', Φ'', P1, P2, G, GR, GS, GRS]; ring
  · rw [hsnd (0, 1) (0, 1)]; dsimp only [Φ', Φ'', P1, P2, G, GS, GSS]; ring

private lemma super_M_identity {ρ c h1 w wp P1 P2 B : ℝ}
    (hρ : ρ ≠ 0) (hc : c ≠ 0) (hode : 2 * c * (1 - c ^ 2) * wp = barrierOdeRhs c w) :
    let h1p := -w / (2 * c) * h1
    let h1pp := (-2 * c * wp + 2 * w + w ^ 2) / (4 * c ^ 2) * h1
    let cR := (1 - c) / ρ ^ 2
    let cS := -(1 + c) / ρ ^ 2
    let GR := (1 / (2 * ρ)) * h1 + ρ * h1p * cR
    let GS := (1 / (2 * ρ)) * h1 + ρ * h1p * cS
    let GRR := (-1 / (4 * ρ ^ 3)) * h1 + 2 * (1 / (2 * ρ)) * h1p * cR +
      ρ * h1pp * cR ^ 2 + ρ * h1p * (-2 * (1 - c) / ρ ^ 4)
    let GSS := (-1 / (4 * ρ ^ 3)) * h1 + 2 * (1 / (2 * ρ)) * h1p * cS +
      ρ * h1pp * cS ^ 2 + ρ * h1p * (2 * (1 + c) / ρ ^ 4)
    let GRS := (-1 / (4 * ρ ^ 3)) * h1 +
      ((1 / (2 * ρ)) * cS + (1 / (2 * ρ)) * cR) * h1p +
      ρ * h1pp * cR * cS + ρ * h1p * (2 * c / ρ ^ 4)
    let dR := P1 * GR + B
    let dS := P1 * GS - B
    let dRR := P2 * GR ^ 2 + P1 * GRR
    let dSS := P2 * GS ^ 2 + P1 * GSS
    let dRS := P2 * GR * GS + P1 * GRS
    let Rv := ρ ^ 2 * (1 + c) / 2
    let Sv := ρ ^ 2 * (1 - c) / 2
    let G := ρ * h1
    8 * (dR + dS) + 4 * (Rv * dRR + Sv * dSS) +
        24 * (Rv * dR ^ 3 + Sv * dS ^ 3) +
        32 * (Rv * dR ^ 2 * dS + Sv * dS ^ 2 * dR) +
        16 * Rv * Sv * (dR ^ 2 * dSS + dS ^ 2 * dRR - 2 * dR * dS * dRS) =
      (-6 * h1 / (ρ * c ^ 2) * (1 - c ^ 2) * w ^ 2 * (1 + w) * P1 +
          h1 ^ 2 / c ^ 2 * (c ^ 2 + w ^ 2 * (1 - c ^ 2)) * P2) +
        (h1 ^ 2 / c * (-2 * c ^ 2 - 2 * w * (1 - c ^ 2) * (2 + 3 * w) * (5 + 4 * w)) *
          P1 ^ 2 * B) +
        (ρ * h1 * (-8 * c ^ 2 + 8 * (1 - c ^ 2) * ((2 + 3 * w) - 3 * w ^ 2 * (1 + w))) *
          P1 * B ^ 2) +
        (-8 * ρ ^ 2 * c * B ^ 3) +
        (4 * G ^ 2 * (1 - c ^ 2) * (1 + w) ^ 2 * P2 * B ^ 2) := by
  intro h1p h1pp cR cS GR GS GRR GSS GRS dR dS dRR dSS dRS Rv Sv G
  have huniv :
      (8 * (dR + dS) + 4 * (Rv * dRR + Sv * dSS) +
        24 * (Rv * dR ^ 3 + Sv * dS ^ 3) +
        32 * (Rv * dR ^ 2 * dS + Sv * dS ^ 2 * dR) +
        16 * Rv * Sv * (dR ^ 2 * dSS + dS ^ 2 * dRR - 2 * dR * dS * dRS)) -
      ((-6 * h1 / (ρ * c ^ 2) * (1 - c ^ 2) * w ^ 2 * (1 + w) * P1 +
          h1 ^ 2 / c ^ 2 * (c ^ 2 + w ^ 2 * (1 - c ^ 2)) * P2) +
        (h1 ^ 2 / c * (-2 * c ^ 2 - 2 * w * (1 - c ^ 2) * (2 + 3 * w) * (5 + 4 * w)) *
          P1 ^ 2 * B) +
        (ρ * h1 * (-8 * c ^ 2 + 8 * (1 - c ^ 2) * ((2 + 3 * w) - 3 * w ^ 2 * (1 + w))) *
          P1 * B ^ 2) +
        (-8 * ρ ^ 2 * c * B ^ 3) +
        (4 * G ^ 2 * (1 - c ^ 2) * (1 + w) ^ 2 * P2 * B ^ 2)) =
      -(h1 * P1) / (ρ * c ^ 2) * (1 + (P1 * h1 + 2 * B * c * ρ) ^ 2) *
        (2 * c * (1 - c ^ 2) * wp - barrierOdeRhs c w) := by
    dsimp only [h1p, h1pp, cR, cS, GR, GS, GRR, GSS, GRS, dR, dS, dRR, dSS, dRS, Rv, Sv, G]
    rw [barrierOdeRhs_apply]
    field_simp [hρ, hc]
    ring
  rw [hode, sub_self, mul_zero] at huniv
  linarith

private lemma super_M_neg {ρ c h1 w G P1 P2 : ℝ}
    (hρ : 0 < ρ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hh1_pos : 0 < h1) (hh1_le : h1 ≤ 1)
    (hw_lo : -(7 / 8 : ℝ) ≤ w) (hw_hi : w < -(2 / 3 : ℝ))
    (hw_sharp : -(2 / 3 : ℝ) - (1 / 4 : ℝ) * c ^ ((1 : ℝ) / 3) ≤ w)
    (hG_eq : G = ρ * h1)
    (hP1_eq : P1 = 3 * G ^ 2 + 40 * G + 500)
    (hP2_eq : P2 = 6 * G + 40) :
    (-6 * h1 / (ρ * c ^ 2) * (1 - c ^ 2) * w ^ 2 * (1 + w) * P1 +
        h1 ^ 2 / c ^ 2 * (c ^ 2 + w ^ 2 * (1 - c ^ 2)) * P2) +
      (h1 ^ 2 / c * (-2 * c ^ 2 - 2 * w * (1 - c ^ 2) * (2 + 3 * w) * (5 + 4 * w)) *
        P1 ^ 2 * 10) +
      (ρ * h1 * (-8 * c ^ 2 + 8 * (1 - c ^ 2) * ((2 + 3 * w) - 3 * w ^ 2 * (1 + w))) *
        P1 * 10 ^ 2) +
      (-8 * ρ ^ 2 * c * 10 ^ 3) +
      (4 * G ^ 2 * (1 - c ^ 2) * (1 + w) ^ 2 * P2 * 10 ^ 2) < 0 := by
  have hG_pos : 0 < G := by rw [hG_eq]; exact mul_pos hρ hh1_pos
  have h1mc2_nonneg : 0 ≤ 1 - c ^ 2 := by nlinarith only [hc0, hc1]
  have h1mc2_le : 1 - c ^ 2 ≤ 1 := by nlinarith only [hc0]
  have hh1_sq_le : h1 ^ 2 ≤ 1 := by nlinarith only [hh1_pos, hh1_le]
  obtain ⟨q, hq_eq⟩ : ∃ q : ℝ, q = -2 - 3 * w := ⟨_, rfl⟩
  have hq_pos : 0 < q := by linarith
  have h1pw_pos : 0 < 1 + w := by linarith
  have h1pw_sq : (1 + w) ^ 2 ≤ 1 / 9 := by nlinarith only [hw_lo, hw_hi]
  have hw_sq_ge : 4 / 9 ≤ w ^ 2 := by nlinarith only [hw_hi]
  have hw_sq_le : w ^ 2 ≤ 1 := by nlinarith only [hw_lo, hw_hi]
  have h3w2 : (1 / 6 : ℝ) ≤ 3 * w ^ 2 * (1 + w) := by
    have h1pw_lo : (1 / 8 : ℝ) ≤ 1 + w := by linarith
    nlinarith only [hw_sq_ge, h1pw_lo]
  have hcoef_p1 : (1 / 6 : ℝ) ≤ c ^ 2 + (1 - c ^ 2) * (q + 3 * w ^ 2 * (1 + w)) := by
    nlinarith only [h1mc2_nonneg, hq_pos, h3w2]
  have hP1_pos : 0 < P1 := by rw [hP1_eq]; positivity
  have hP2_pos : 0 < P2 := by rw [hP2_eq]; positivity
  -- Step 1: T_p2 + T_p1 ≤ -100 G^3 - 3000 G^2 - 60000 G
  have hTp1_Tp2 :
      (ρ * h1 * (-8 * c ^ 2 + 8 * (1 - c ^ 2) * ((2 + 3 * w) - 3 * w ^ 2 * (1 + w))) *
        P1 * 10 ^ 2) +
      (4 * G ^ 2 * (1 - c ^ 2) * (1 + w) ^ 2 * P2 * 10 ^ 2) ≤
      -100 * G ^ 3 - 3000 * G ^ 2 - 60000 * G := by
    have hTp2_le : 4 * G ^ 2 * (1 - c ^ 2) * (1 + w) ^ 2 * P2 * 10 ^ 2 ≤
        (400 / 9 : ℝ) * G ^ 2 * P2 := by
      have hprod_le : (1 - c ^ 2) * (1 + w) ^ 2 ≤ 1 / 9 := by
        nlinarith only [h1mc2_nonneg, h1mc2_le, h1pw_sq, sq_nonneg (1 + w)]
      have h2 : 0 ≤ 400 * G ^ 2 * P2 := by positivity
      calc 4 * G ^ 2 * (1 - c ^ 2) * (1 + w) ^ 2 * P2 * 10 ^ 2
          = (400 * G ^ 2 * P2) * ((1 - c ^ 2) * (1 + w) ^ 2) := by ring
        _ ≤ (400 * G ^ 2 * P2) * (1 / 9) := mul_le_mul_of_nonneg_left hprod_le h2
        _ = (400 / 9 : ℝ) * G ^ 2 * P2 := by ring
    have hTp1_eq : ρ * h1 *
        (-8 * c ^ 2 + 8 * (1 - c ^ 2) * ((2 + 3 * w) - 3 * w ^ 2 * (1 + w))) * P1 * 10 ^ 2 =
        -800 * G * (c ^ 2 + (1 - c ^ 2) * (q + 3 * w ^ 2 * (1 + w))) * P1 := by
      rw [hG_eq, hq_eq]; ring
    have hTp1_le : -800 * G * (c ^ 2 + (1 - c ^ 2) * (q + 3 * w ^ 2 * (1 + w))) * P1 ≤
        -(400 / 3 : ℝ) * G * P1 := by
      have hmul := mul_le_mul_of_nonneg_left hcoef_p1 (by positivity : 0 ≤ 800 * G * P1)
      linarith
    have hcomb : -(400 / 3 : ℝ) * G * P1 + (400 / 9 : ℝ) * G ^ 2 * P2 ≤
        -100 * G ^ 3 - 3000 * G ^ 2 - 60000 * G := by
      rw [hP1_eq, hP2_eq]
      nlinarith only [hG_pos, sq_nonneg G]
    rw [hTp1_eq]
    linarith
  -- Step 2: Split T_p12 = -A1 - A2 using opaque variables
  obtain ⟨A1, hA1_eq⟩ : ∃ A1 : ℝ, A1 = 20 * c * h1 ^ 2 * P1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨A2, hA2_eq⟩ : ∃ A2 : ℝ,
      A2 = 20 * (-w) * (5 + 4 * w) * q * (1 - c ^ 2) * (h1 ^ 2 / c) * P1 ^ 2 := ⟨_, rfl⟩
  have hTp12_eq :
      h1 ^ 2 / c * (-2 * c ^ 2 - 2 * w * (1 - c ^ 2) * (2 + 3 * w) * (5 + 4 * w)) *
        P1 ^ 2 * 10 = -A1 - A2 := by
    rw [hA1_eq, hA2_eq, hq_eq]; field_simp [hc0.ne']; ring
  have hA1_ge : 5000000 * c * h1 ^ 2 ≤ A1 := by
    have hP1_ge : 500 ≤ P1 := by rw [hP1_eq]; nlinarith only [hG_pos, sq_nonneg G]
    have hP1_sq : (250000 : ℝ) ≤ P1 ^ 2 := by nlinarith only [hP1_ge]
    rw [hA1_eq]
    have hmul := mul_le_mul_of_nonneg_left hP1_sq (by positivity : 0 ≤ 20 * c * h1 ^ 2)
    linarith
  have hA2_ge : 180 * q * (1 - c ^ 2) * (h1 ^ 2 / c) * G ^ 4 ≤ A2 := by
    have hwf : (1 : ℝ) ≤ (-w) * (5 + 4 * w) := by nlinarith only [hw_lo, hw_hi]
    have hP1_ge : 3 * G ^ 2 ≤ P1 := by rw [hP1_eq]; linarith
    have hP1_sq : 9 * G ^ 4 ≤ P1 ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * G ^ 2) hP1_ge 2
      linarith [show (3 * G ^ 2) ^ 2 = 9 * G ^ 4 by ring]
    have hfac : 0 ≤ q * (1 - c ^ 2) * (h1 ^ 2 / c) := by positivity
    rw [hA2_eq]
    calc 180 * q * (1 - c ^ 2) * (h1 ^ 2 / c) * G ^ 4
        = (20 * 1 * (q * (1 - c ^ 2) * (h1 ^ 2 / c))) * (9 * G ^ 4) := by ring
      _ ≤ (20 * ((-w) * (5 + 4 * w)) * (q * (1 - c ^ 2) * (h1 ^ 2 / c))) * P1 ^ 2 := by
          have hfac_le : 20 * 1 * (q * (1 - c ^ 2) * (h1 ^ 2 / c)) ≤
              20 * ((-w) * (5 + 4 * w)) * (q * (1 - c ^ 2) * (h1 ^ 2 / c)) := by
            have := mul_le_mul_of_nonneg_right hwf hfac; linarith
          exact mul_le_mul hfac_le hP1_sq (by positivity) (by positivity)
      _ = 20 * (-w) * (5 + 4 * w) * q * (1 - c ^ 2) * (h1 ^ 2 / c) * P1 ^ 2 := by ring
  have hA2_nonneg : 0 ≤ A2 := le_trans (by positivity) hA2_ge
  have hTv_neg : -8 * ρ ^ 2 * c * 10 ^ 3 < 0 := by
    have : 0 < 8 * ρ ^ 2 * c * 10 ^ 3 := by positivity
    linarith
  -- Step 3: Rewrite T_lap cleanly
  have hTlap_eq :
      -6 * h1 / (ρ * c ^ 2) * (1 - c ^ 2) * w ^ 2 * (1 + w) * P1 +
        h1 ^ 2 / c ^ 2 * (c ^ 2 + w ^ 2 * (1 - c ^ 2)) * P2 =
      h1 ^ 2 * P2 +
        (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) * (G * P2 - 6 * (1 + w) * P1) := by
    rw [hG_eq]; field_simp [hρ.ne', hc0.ne', hh1_pos.ne']; ring
  rw [hTlap_eq, hTp12_eq]
  have hG3 : 0 ≤ 100 * G ^ 3 := by positivity
  have hG2 : 0 ≤ 3000 * G ^ 2 := by positivity
  by_cases hc_big : (1 / 27 : ℝ) ≤ c
  · -- Case 1: c ≥ 1/27
    have hdrop : (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) * (G * P2 - 6 * (1 + w) * P1) ≤
        (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / c ^ 2) * P2 := by
      have hfac : 0 ≤ (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) := by positivity
      have hsub_le : G * P2 - 6 * (1 + w) * P1 ≤ G * P2 := by nlinarith only [h1pw_pos, hP1_pos]
      calc (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) * (G * P2 - 6 * (1 + w) * P1)
          ≤ (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) * (G * P2) :=
            mul_le_mul_of_nonneg_left hsub_le hfac
        _ = (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / c ^ 2) * P2 := by field_simp [hG_pos.ne']
    have hinv_c2 : 1 / c ^ 2 ≤ 729 := by
      rw [div_le_iff₀ (pow_pos hc0 2)]; nlinarith only [hc_big]
    have hTlap_le : h1 ^ 2 * P2 + (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / c ^ 2) * P2 ≤
        4380 * G + 29200 * h1 ^ 2 := by
      have hpart_le : (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / c ^ 2) ≤ 729 * h1 ^ 2 := by
        have h12 : (1 - c ^ 2) * w ^ 2 ≤ 1 := by
          nlinarith only [h1mc2_nonneg, h1mc2_le, hw_sq_le, sq_nonneg w]
        have h13 : h1 ^ 2 / c ^ 2 ≤ 729 * h1 ^ 2 := by
          rw [div_eq_mul_inv, show 729 * h1 ^ 2 = h1 ^ 2 * 729 by ring]
          exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hinv_c2) (sq_nonneg h1)
        calc (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / c ^ 2)
            ≤ 1 * (729 * h1 ^ 2) := mul_le_mul h12 h13 (by positivity) (by norm_num)
          _ = 729 * h1 ^ 2 := one_mul _
      have h2 : h1 ^ 2 * P2 + (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / c ^ 2) * P2 ≤
          730 * h1 ^ 2 * P2 := by
        have := mul_le_mul_of_nonneg_right hpart_le hP2_pos.le; linarith
      rw [hP2_eq] at h2 ⊢
      have h3 : 730 * h1 ^ 2 * (6 * G) ≤ 4380 * G := by
        have hmul := mul_le_mul_of_nonneg_right hh1_sq_le (by positivity : 0 ≤ 4380 * G)
        linarith only [hmul]
      linarith only [h2, h3]
    have hA1_kill : 29200 * h1 ^ 2 ≤ A1 := by
      have hmul := mul_le_mul_of_nonneg_right hc_big (by positivity : 0 ≤ 5000000 * h1 ^ 2)
      have hcomm : c * (5000000 * h1 ^ 2) = 5000000 * c * h1 ^ 2 := by ring
      linarith only [hmul, hcomm, hA1_ge, sq_nonneg h1]
    linarith only [hTp1_Tp2, hdrop, hTlap_le, hA1_kill, hA2_nonneg, hTv_neg, hG3, hG2, hG_pos]
  · -- Case 2: c < 1/27
    push Not at hc_big
    have hc13_lt : c ^ ((1 : ℝ) / 3) < 1 / 3 := by
      have hc13_step : c ^ ((1 : ℝ) / 3) < ((1 / 27 : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow hc0.le hc_big (by norm_num)
      have h2 : ((1 / 27 : ℝ)) ^ ((1 : ℝ) / 3) = 1 / 3 := by
        rw [show (1 / 27 : ℝ) = (1 / 3 : ℝ) ^ (3 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith only [hc13_step, h2]
    have hq_sharp : q ≤ (3 / 4 : ℝ) * c ^ ((1 : ℝ) / 3) := by linarith only [hw_sharp, hq_eq]
    have hq_lt : q < 1 / 4 := by linarith only [hq_sharp, hc13_lt]
    have h6w : 6 * (1 + w) = 2 - 2 * q := by linarith only [hq_eq]
    have hbrack : G * P2 - 6 * (1 + w) * P1 ≤ 6 * q * G ^ 2 - 20 * G - 750 := by
      rw [h6w, hP1_eq, hP2_eq]; nlinarith only [hG_pos, hq_pos, hq_lt]
    have hfac_nonneg : 0 ≤ (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) := by
      exact mul_nonneg (mul_nonneg h1mc2_nonneg (sq_nonneg w))
        (div_nonneg (sq_nonneg h1) (mul_nonneg (sq_nonneg c) hG_pos.le))
    have hTlap_split :
        (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) * (G * P2 - 6 * (1 + w) * P1) ≤
        (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) * (6 * q * G ^ 2 - 20 * G) -
          750 * (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) := by
      have hmul_brack := mul_le_mul_of_nonneg_left hbrack hfac_nonneg
      linarith only [hmul_brack]
    have hPieceA :
        h1 ^ 2 * P2 - 750 * (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) - 60000 * G ≤ 0 := by
      rw [hP2_eq]
      by_cases hG1 : G ≤ 1
      · have h1mc2_ge : (1 / 2 : ℝ) ≤ 1 - c ^ 2 := by nlinarith only [hc0, hc_big]
        have hinv_c2 : 729 ≤ 1 / c ^ 2 := by
          rw [le_div_iff₀ (pow_pos hc0 2)]; nlinarith only [hc0, hc_big]
        have hinv_G : 1 ≤ 1 / G := (one_le_div hG_pos).mpr hG1
        have hbig : 40 * h1 ^ 2 ≤ 750 * (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) := by
          have hinv_prod : 729 ≤ 1 / (c ^ 2 * G) := by
            rw [show 1 / (c ^ 2 * G) = (1 / c ^ 2) * (1 / G) by ring]
            nlinarith only [hinv_c2, hinv_G]
          have h2 : (2 / 9 : ℝ) ≤ (1 - c ^ 2) * w ^ 2 := by nlinarith only [h1mc2_ge, hw_sq_ge]
          rw [show 750 * (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) =
              750 * ((1 - c ^ 2) * w ^ 2) * (1 / (c ^ 2 * G)) * h1 ^ 2 by ring]
          have h4 : (40 : ℝ) ≤ 750 * ((1 - c ^ 2) * w ^ 2) * (1 / (c ^ 2 * G)) := by
            nlinarith only [hinv_prod, h2]
          exact mul_le_mul_of_nonneg_right h4 (sq_nonneg h1)
        have h6 : h1 ^ 2 * (6 * G) ≤ 6 * G := by
          have hmul := mul_le_mul_of_nonneg_right hh1_sq_le (by linarith only [hG_pos] : 0 ≤ 6 * G)
          linarith only [hmul]
        linarith only [hbig, h6, hG_pos]
      · push Not at hG1
        have h750_nonneg : 0 ≤ 750 * (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) := by
          have : 750 * (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) =
              750 * ((1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G))) := by ring
          linarith only [this, hfac_nonneg]
        have hP2_le : h1 ^ 2 * (6 * G + 40) ≤ 46 * G := by
          have hP2_step : h1 ^ 2 * (6 * G + 40) ≤ 1 * (6 * G + 40) :=
            mul_le_mul_of_nonneg_right hh1_sq_le (by linarith only [hG_pos])
          linarith only [hP2_step, hG1]
        linarith only [h750_nonneg, hP2_le, hG_pos]
    have hPieceB :
        (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) * (6 * q * G ^ 2 - 20 * G) - A2 ≤ 0 := by
      by_cases hqG : 3 * q * G ≤ 10
      · have hnonpos : 6 * q * G ^ 2 - 20 * G ≤ 0 := by nlinarith only [hqG, hG_pos]
        have hmul := mul_nonpos_of_nonneg_of_nonpos hfac_nonneg hnonpos
        linarith only [hmul, hA2_nonneg]
      · push Not at hqG
        have h40 : 40 < 9 * c ^ ((1 : ℝ) / 3) * G := by nlinarith only [hqG, hq_sharp, hG_pos]
        have hcG3 : 1 < c * G ^ 3 := by
          have hpow3 : (c ^ ((1 : ℝ) / 3)) ^ 3 = c := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
          have hcube : (40 : ℝ) ^ 3 < (9 * c ^ ((1 : ℝ) / 3) * G) ^ 3 :=
            pow_lt_pow_left₀ h40 (by norm_num) (by norm_num)
          have hcalc : (9 * c ^ ((1 : ℝ) / 3) * G) ^ 3 = 729 * (c * G ^ 3) := by
            calc (9 * c ^ ((1 : ℝ) / 3) * G) ^ 3
                = 729 * (c ^ ((1 : ℝ) / 3)) ^ 3 * G ^ 3 := by ring
              _ = 729 * (c * G ^ 3) := by rw [hpow3]; ring
          rw [hcalc] at hcube; linarith only [hcube]
        have hG_div : G / c ^ 2 ≤ G ^ 4 / c := by
          rw [div_le_div_iff₀ (pow_pos hc0 2) hc0]
          have hGc_step : G * c * 1 ≤ G * c * (c * G ^ 3) :=
            mul_le_mul_of_nonneg_left hcG3.le (mul_nonneg hG_pos.le hc0.le)
          linarith only [hGc_step]
        have hcoeff_nn : 0 ≤ 6 * q * (1 - c ^ 2) * h1 ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith only [hq_pos]) h1mc2_nonneg) (sq_nonneg h1)
        have hstep1 :
            (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) * (6 * q * G ^ 2 - 20 * G) ≤
            6 * q * (1 - c ^ 2) * h1 ^ 2 * (G / c ^ 2) := by
          have h6q_le : 6 * q * G ^ 2 - 20 * G ≤ 6 * q * G ^ 2 := by linarith only [hG_pos]
          have hterm_nn : 0 ≤ 6 * q * (1 - c ^ 2) * h1 ^ 2 * (G / c ^ 2) :=
            mul_nonneg hcoeff_nn (div_nonneg hG_pos.le (sq_nonneg c))
          calc (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) * (6 * q * G ^ 2 - 20 * G)
              ≤ (1 - c ^ 2) * w ^ 2 * (h1 ^ 2 / (c ^ 2 * G)) * (6 * q * G ^ 2) :=
                mul_le_mul_of_nonneg_left h6q_le hfac_nonneg
            _ = w ^ 2 * (6 * q * (1 - c ^ 2) * h1 ^ 2 * (G / c ^ 2)) := by
                field_simp [hG_pos.ne', hc0.ne']
            _ ≤ 1 * (6 * q * (1 - c ^ 2) * h1 ^ 2 * (G / c ^ 2)) :=
                mul_le_mul_of_nonneg_right hw_sq_le hterm_nn
            _ = 6 * q * (1 - c ^ 2) * h1 ^ 2 * (G / c ^ 2) := one_mul _
        have hstep2 : 6 * q * (1 - c ^ 2) * h1 ^ 2 * (G / c ^ 2) ≤ A2 := by
          have hpos_t : 0 ≤ q * (1 - c ^ 2) * (h1 ^ 2 / c) * G ^ 4 :=
            mul_nonneg (mul_nonneg (mul_nonneg hq_pos.le h1mc2_nonneg)
              (div_nonneg (sq_nonneg h1) hc0.le)) (pow_nonneg hG_pos.le 4)
          calc 6 * q * (1 - c ^ 2) * h1 ^ 2 * (G / c ^ 2)
              ≤ 6 * q * (1 - c ^ 2) * h1 ^ 2 * (G ^ 4 / c) :=
                mul_le_mul_of_nonneg_left hG_div hcoeff_nn
            _ = 6 * q * (1 - c ^ 2) * (h1 ^ 2 / c) * G ^ 4 := by ring
            _ ≤ 180 * q * (1 - c ^ 2) * (h1 ^ 2 / c) * G ^ 4 := by linarith only [hpos_t]
            _ ≤ A2 := hA2_ge
        linarith only [hstep1, hstep2]
    have hA1_pos : 0 < A1 := by
      rw [hA1_eq]
      exact mul_pos (mul_pos (mul_pos (by norm_num) hc0) (pow_pos hh1_pos 2)) (pow_pos hP1_pos 2)
    linarith only [hTp1_Tp2, hTlap_split, hPieceA, hPieceB, hA1_pos, hTv_neg, hG3, hG2]

/-- `barrierSuper` is a strict minimal-graph supersolution on the open positive Simons sector. -/
theorem graphMeanCurvature_barrierSuper_neg {z : EuclideanSpace ℝ (Fin 8)}
    (hz : z ∈ barrierSector) :
    graphMeanCurvature barrierSuper z < 0 := by
  have hz' : halfSqB z < halfSqA z := hz
  have hS : 0 ≤ halfSqB z := halfSqB_nonneg z
  have hsum : 0 < halfSqA z + halfSqB z := halfSqA_add_halfSqB_pos_of_mem hz
  have hψ2 : ContDiffAt ℝ 2 psiSuper (halfSqA z, halfSqB z) :=
    (psiSuper_contDiffAt hS hz').of_le (by simp)
  have hopen : barrierSector ∈ 𝓝 z := isOpen_barrierSector.mem_nhds hz
  have heq_f : barrierSuper =ᶠ[𝓝 z] fun y ↦ psiSuper (halfSqA y, halfSqB y) :=
    Filter.eventually_of_mem hopen fun y hy ↦ by
      unfold barrierSuper barrierG psiSuper psiG
      simp [show halfSqB y < halfSqA y from hy]
  have hH_eq : graphMeanCurvature barrierSuper z =
      graphMeanCurvature (fun y ↦ psiSuper (halfSqA y, halfSqB y)) z := by
    have h1 : ContDiffAt ℝ 2 barrierSuper z :=
      (barrierSuper_contDiffOn.contDiffAt hopen).of_le (by simp)
    have h2 : ContDiffAt ℝ 2 (fun y ↦ psiSuper (halfSqA y, halfSqB y)) z :=
      hψ2.comp z (contDiff_halfSqPair.contDiffAt.of_le (by simp))
    rw [graphMeanCurvature_eq_sum h1, graphMeanCurvature_eq_sum h2]
    have hgrad : ∇ barrierSuper z = ∇ (fun y ↦ psiSuper (halfSqA y, halfSqB y)) z := by
      ext i; rw [gradient_euclidean_apply, gradient_euclidean_apply, heq_f.fderiv_eq]
    have harea : graphAreaElement barrierSuper z =
        graphAreaElement (fun y ↦ psiSuper (halfSqA y, halfSqB y)) z := by
      rw [graphAreaElement_apply, graphAreaElement_apply, hgrad]
    have hfderiv_eq : fderiv ℝ barrierSuper =ᶠ[𝓝 z]
        fderiv ℝ (fun y ↦ psiSuper (halfSqA y, halfSqB y)) :=
      heq_f.fderiv
    rw [harea, hgrad, hfderiv_eq.fderiv_eq]
  rw [hH_eq]
  set f : EuclideanSpace ℝ (Fin 8) → ℝ := fun y ↦ psiSuper (halfSqA y, halfSqB y)
  have hEq := graphAreaElement_cube_mul_graphMeanCurvature_comp_halfSq hψ2
  set R := halfSqA z; set S := halfSqB z; set ρ := √(R + S); set c := (R - S) / (R + S)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hsum
  have hρ2 : ρ ^ 2 = R + S := Real.sq_sqrt hsum.le
  have hc_mem : c ∈ Set.Ioc (0 : ℝ) 1 := c_mem_Ioc_of_sector hS hz'
  have hh1_pos : 0 < barrierH1 c := barrierH1_pos hc_mem.1
  have hh1_le : barrierH1 c ≤ 1 :=
    (barrierH1_bounds hc_mem).2.trans (Real.rpow_le_one hc_mem.1.le hc_mem.2 (by norm_num))
  have ⟨hw_lo, hw_hi⟩ := barrierW_mem_bounds hc_mem
  have hw_sharp := barrierW_lower_sharp hc_mem
  have hode := barrierW_ode hc_mem
  have hR_eq : R = ρ ^ 2 * (1 + c) / 2 := by rw [hρ2]; dsimp only [c]; field_simp [hsum.ne']; ring
  have hS_eq : S = ρ ^ 2 * (1 - c) / 2 := by rw [hρ2]; dsimp only [c]; field_simp [hsum.ne']; ring
  have ⟨hGR, hGS, hGRR, hGSS, hGRS⟩ := psiG_derivs hS hz'
  have ⟨hdR, hdS, hdRR, hdRS, hdSS⟩ := psiSuper_derivs hS hz'
  have hρ_def : √(R + S) = ρ := rfl; have hc_def : (R - S) / (R + S) = c := rfl
  rw [hρ_def, hc_def] at hGR hGS hGRR hGSS hGRS
  have hG_val : psiG (R, S) = ρ * barrierH1 c := rfl
  set G := ρ * barrierH1 c; set P1 := 3 * G ^ 2 + 40 * G + 500; set P2 := 6 * G + 40
  have hM_eq : graphAreaElement f z ^ 3 * graphMeanCurvature f z =
      (-6 * barrierH1 c / (ρ * c ^ 2) * (1 - c ^ 2) * barrierW c ^ 2 * (1 + barrierW c) * P1 +
        barrierH1 c ^ 2 / c ^ 2 * (c ^ 2 + barrierW c ^ 2 * (1 - c ^ 2)) * P2) +
      (barrierH1 c ^ 2 / c * (-2 * c ^ 2 - 2 * barrierW c * (1 - c ^ 2) *
          (2 + 3 * barrierW c) * (5 + 4 * barrierW c)) * P1 ^ 2 * 10) +
      (ρ * barrierH1 c * (-8 * c ^ 2 + 8 * (1 - c ^ 2) *
          ((2 + 3 * barrierW c) - 3 * barrierW c ^ 2 * (1 + barrierW c))) * P1 * 10 ^ 2) +
      (-8 * ρ ^ 2 * c * 10 ^ 3) +
      (4 * G ^ 2 * (1 - c ^ 2) * (1 + barrierW c) ^ 2 * P2 * 10 ^ 2) := by
    have hid := super_M_identity (h1 := barrierH1 c) (P1 := P1) (P2 := P2) (B := 10)
      hρ_pos.ne' hc_mem.1.ne' hode
    rw [hEq]; dsimp only
    rw [hdR, hdS, hdRR, hdRS, hdSS, hG_val, hGR, hGS, hGRR, hGSS, hGRS, hR_eq, hS_eq]
    exact hid
  have hM_neg : graphAreaElement f z ^ 3 * graphMeanCurvature f z < 0 := by
    rw [hM_eq]
    exact super_M_neg hρ_pos hc_mem.1 hc_mem.2 hh1_pos hh1_le hw_lo hw_hi hw_sharp rfl rfl rfl
  have hv3 : 0 < graphAreaElement f z ^ 3 := pow_pos (graphAreaElement_pos f z) 3
  nlinarith only [hM_neg, hv3]

end TauCeti

