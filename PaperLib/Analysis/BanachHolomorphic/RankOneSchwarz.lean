module

public import PaperLib.Analysis.BanachHolomorphic.Analyticity
public import PaperLib.Analysis.BanachHolomorphic.Schwarz
public import PaperLib.Analysis.Normed.HomogeneousPoly.AronBerner

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Homogeneous Taylor Functoriality, Rescaled Schwarz Estimates, and Rank-One Extremals

Extends `PaperLib.Analysis.BanachHolomorphic.Analyticity` and
`PaperLib.Analysis.BanachHolomorphic.Schwarz` with:

1. Linear pre- and post-composition functoriality (`taylorHomogPoly_comp_clm`,
   `clm_comp_taylorHomogPoly`, `taylorHomogPoly_compCLM`, `taylorHomogPoly_apply_pi`), slice
   differentiation (`taylorHomogPoly_eq_iteratedDeriv_slice`), and global Taylor convergence on open
   balls of arbitrary radius `R > 0` (`hasSum_taylorHomogPoly_ball`) for `Complex.taylorHomogPoly`.
2. Closed-unit-ball Schwarz–Pick sharpness across `[0, 1]` without assuming domain nontriviality
   (`exists_mapsTo_closedBall_norm_zero_eq_and_norm_eq`), and general-bound `M ≥ 0` Graham–Kohr
   higher-order Schwarz estimates (`norm_le_mul_norm_pow_of_iteratedFDeriv_eq_zero`).
3. Constructive rank-one higher-order Schwarz self-maps `Complex.rankOneSchwarzMap l k`
   (`z ↦ (l z) ^ (k - 1) • z`), bridging to `Complex.IsBanachSchwarzMap`,
   `Complex.HasZeroOrderAt`, and radial sharpness `exists_rankOneSchwarzMap_eq_norm_pow`.

## Main declarations

- `Complex.taylorHomogPoly_zero_degree`, `Complex.taylorHomogPoly_comp_clm`,
  `Complex.clm_comp_taylorHomogPoly`, `Complex.taylorHomogPoly_compCLM`,
  `Complex.taylorHomogPoly_apply_pi`, `Complex.taylorHomogPoly_eq_iteratedDeriv_slice`,
  `Complex.hasSum_taylorHomogPoly_ball`.
- `Complex.exists_mapsTo_closedBall_norm_zero_eq_and_norm_eq`,
  `Complex.norm_le_mul_norm_pow_of_iteratedFDeriv_eq_zero`.
- `Complex.rankOneSchwarzMap`, `Complex.rankOneSchwarzMap_def`, `Complex.rankOneSchwarzMap_apply`,
  `Complex.rankOneSchwarzMap_zero`, `Complex.differentiable_rankOneSchwarzMap`,
  `Complex.mapsTo_ball_rankOneSchwarzMap`, `Complex.isBanachSchwarzMap_rankOneSchwarzMap`,
  `Complex.iteratedFDeriv_rankOneSchwarzMap_zero_eq_zero`,
  `Complex.hasZeroOrderAt_rankOneSchwarzMap`, `Complex.rankOneSchwarzMap_real_smul`,
  `Complex.exists_rankOneSchwarzMap_eq_norm_pow`.

## References

* Vasudevarao Allu, Raju Biswas, Rajib Mandal, *Bohr inequalities for holomorphic mappings in
  higher-dimensional complex Banach spaces*, arXiv:2511.18953 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Complex Filter Finset Metric Set
open scoped BigOperators ContDiff Topology

namespace Complex

section TaylorHomogPolyExtensions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The `0`-th Taylor homogeneous polynomial `Complex.taylorHomogPoly f 0` is constant equal
to `f 0`. -/
theorem taylorHomogPoly_zero_degree (f : E → F) (z : E) :
    taylorHomogPoly f 0 z = f 0 := by
  simp [taylorHomogPoly_apply]

/-- Pre-composition with a continuous `ℂ`-linear map commutes with `Complex.taylorHomogPoly`. -/
theorem taylorHomogPoly_comp_clm {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {s : Set E₂} (hs : s ∈ 𝓝 (0 : E₂)) {f : E₂ → G}
    (hf : DifferentiableOn ℂ f s) (L : E₁ →L[ℂ] E₂) (k : ℕ) (z : E₁) :
    taylorHomogPoly (f ∘ L) k z = taylorHomogPoly f k (L z) := by
  have hU : IsOpen (interior s) := isOpen_interior
  have h0U : (0 : E₂) ∈ interior s := mem_interior_iff_mem_nhds.mpr hs
  have hf_cd : ContDiffOn ℂ ω f (interior s) :=
    (hf.mono interior_subset).contDiffOn_of_completeSpace hU
  have hV : IsOpen (L ⁻¹' interior s) := hU.preimage L.continuous
  have hx : L (0 : E₁) ∈ interior s := by simpa using h0U
  have hcomp := L.iteratedFDerivWithin_comp_right hf_cd hU.uniqueDiffOn hV.uniqueDiffOn hx
    (le_top : (k : WithTop ℕ∞) ≤ ω)
  rw [iteratedFDerivWithin_of_isOpen k hV hx, iteratedFDerivWithin_of_isOpen k hU hx,
    map_zero] at hcomp
  simp [taylorHomogPoly_apply, hcomp]

/-- Post-composition with a continuous `ℂ`-linear map commutes pointwise with
`Complex.taylorHomogPoly`. -/
theorem clm_comp_taylorHomogPoly [CompleteSpace F] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {s : Set E} (hs : s ∈ 𝓝 (0 : E)) {f : E → F}
    (hf : DifferentiableOn ℂ f s) (T : F →L[ℂ] G) (k : ℕ) (z : E) :
    taylorHomogPoly (T ∘ f) k z = T (taylorHomogPoly f k z) := by
  have hcd : ContDiffAt ℂ ω f 0 := (hf.analyticAt_of_completeSpace hs).contDiffAt
  have hcomp := T.iteratedFDeriv_comp_left hcd (le_top : (k : WithTop ℕ∞) ≤ ω)
  simp [taylorHomogPoly_apply, hcomp, map_smul]

/-- Post-composition with a continuous `ℂ`-linear map yields `Complex.taylorHomogPoly (T ∘ f) k =`
`PaperLib.ContinuousHomogeneousPoly.compCLM T (Complex.taylorHomogPoly f k)`. -/
theorem taylorHomogPoly_compCLM [CompleteSpace F] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {s : Set E} (hs : s ∈ 𝓝 (0 : E)) {f : E → F}
    (hf : DifferentiableOn ℂ f s) (T : F →L[ℂ] G) (k : ℕ) :
    taylorHomogPoly (T ∘ f) k =
      PaperLib.ContinuousHomogeneousPoly.compCLM T (taylorHomogPoly f k) := by
  ext z
  rw [PaperLib.ContinuousHomogeneousPoly.compCLM_apply]
  exact clm_comp_taylorHomogPoly hs hf T k z

/-- Coordinatewise evaluation of `Complex.taylorHomogPoly` for finite-product-valued
holomorphic mappings. -/
theorem taylorHomogPoly_apply_pi {G : Type*} {ι : Type*} [Fintype ι]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {s : Set E} (hs : s ∈ 𝓝 (0 : E)) {f : E → ι → G}
    (hf : DifferentiableOn ℂ f s) (k : ℕ) (z : E) (i : ι) :
    taylorHomogPoly f k z i = taylorHomogPoly (fun w ↦ f w i) k z :=
  (clm_comp_taylorHomogPoly hs hf (ContinuousLinearMap.proj i) k z).symm

/-- Slice formula expressing `Complex.taylorHomogPoly f k z` as `(k!)⁻¹` times the
one-dimensional `k`-th derivative of `t ↦ f (t • z)` at `t = 0`. -/
theorem taylorHomogPoly_eq_iteratedDeriv_slice [CompleteSpace F]
    {s : Set E} (hs : s ∈ 𝓝 (0 : E)) {f : E → F}
    (hf : DifferentiableOn ℂ f s) (k : ℕ) (z : E) :
    taylorHomogPoly f k z =
      (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun t : ℂ ↦ f (t • z)) 0 := by
  have h := (hf.mono interior_subset).iteratedDeriv_comp_smul_eq_iteratedFDeriv
    isOpen_interior (mem_interior_iff_mem_nhds.mpr hs) z k
  simp only [zero_add] at h
  rw [taylorHomogPoly_apply, h]

/-- Global homogeneous Taylor series convergence on any open ball `Metric.ball (0 : E) R`
(`0 < R`) for a Banach-space-valued holomorphic mapping `f : E → F`. -/
theorem hasSum_taylorHomogPoly_ball [CompleteSpace F] {R : ℝ} (hR : 0 < R)
    {f : E → F} (hf : DifferentiableOn ℂ f (Metric.ball (0 : E) R))
    {z : E} (hz : z ∈ Metric.ball (0 : E) R) :
    HasSum (fun k : ℕ ↦ taylorHomogPoly f k z) (f z) := by
  let L : E →L[ℂ] E := (R : ℂ) • ContinuousLinearMap.id ℂ E
  have hL_maps : Set.MapsTo L (Metric.ball (0 : E) 1) (Metric.ball (0 : E) R) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    change ‖(R : ℂ) • w‖ < R
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    simpa using mul_lt_mul_of_pos_left hw hR
  have hg_diff : DifferentiableOn ℂ (f ∘ L) (Metric.ball (0 : E) 1) :=
    hf.comp L.differentiable.differentiableOn hL_maps
  let w : E := ((R⁻¹ : ℝ) : ℂ) • z
  have hw_ball : w ∈ Metric.ball (0 : E) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢
    dsimp only [w]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_lt_iff₀ hR, mul_one]
    exact hz
  have hLw : L w = z := by
    change (R : ℂ) • (((R⁻¹ : ℝ) : ℂ) • z) = z
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_smul]
  have hsum := hg_diff.hasSum_iteratedFDeriv_ball hw_ball
  simp only [Function.comp_apply, hLw] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hcomp := taylorHomogPoly_comp_clm (Metric.ball_mem_nhds 0 hR) hf L k w
  rw [hLw] at hcomp
  simpa [taylorHomogPoly_apply] using hcomp.symm

end TaylorHomogPolyExtensions

section ClosedBallSchwarzCorollaries

/-- Closed-ball sharpness of the Banach Schwarz–Pick inequality across `a ∈ [0, 1]` without
requiring nontriviality of the domain space `E`. -/
theorem exists_mapsTo_closedBall_norm_zero_eq_and_norm_eq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    ∃ f : E → F, DifferentiableOn ℂ f (Metric.ball (0 : E) 1) ∧
      Set.MapsTo f (Metric.ball (0 : E) 1) (Metric.closedBall (0 : F) 1) ∧
      ‖f 0‖ = a ∧ ‖f z‖ = (a + ‖z‖) / (1 + a * ‖z‖) := by
  by_cases htriv : z = 0 ∨ a = 1
  · obtain ⟨u, hu⟩ := exists_ne (0 : F)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let u₀ : F := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    have hu₀ : ‖u₀‖ = 1 := by
      simp [u₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
        inv_mul_cancel₀ hu_pos.ne']
    refine ⟨fun _ ↦ (a : ℂ) • u₀, differentiableOn_const _, fun _ _ ↦ ?_, ?_, ?_⟩
    · simp [norm_smul, Real.norm_of_nonneg ha.1, hu₀, ha.2]
    · simp [norm_smul, Real.norm_of_nonneg ha.1, hu₀]
    · rcases htriv with rfl | rfl
      · simp [norm_smul, Real.norm_of_nonneg ha.1, hu₀]
      · have hden : 1 + ‖z‖ ≠ 0 := by positivity
        simp only [Complex.ofReal_one, one_smul, hu₀, one_mul]
        exact (div_self hden).symm
  · push Not at htriv
    have : Nontrivial E := nontrivial_of_ne z 0 htriv.1
    have ha_lt : a < 1 := lt_of_le_of_ne ha.2 htriv.2
    obtain ⟨f, hf, hmaps, hf0, hfz⟩ :=
      Complex.exists_mapsTo_ball_norm_zero_eq_and_norm_eq (E := E) (F := F) ha.1 ha_lt hz
    exact ⟨f, hf, hmaps.mono_right Metric.ball_subset_closedBall, hf0, hfz⟩

/-- General-bound (`0 ≤ M`) Graham–Kohr higher-order Banach Schwarz lemma: if `f : E → F` is
complex differentiable on `Metric.ball (0 : E) 1` into a complex Banach space `F` with
`iteratedFDeriv ℂ j f 0 = 0` for all `j < k` and `‖f w‖ ≤ M` on `Metric.ball (0 : E) 1`, then
`‖f z‖ ≤ M * ‖z‖ ^ k` for every `z ∈ Metric.ball (0 : E) 1`. -/
theorem norm_le_mul_norm_pow_of_iteratedFDeriv_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {M : ℝ} (hM : 0 ≤ M) (k : ℕ) {f : E → F}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : E) 1))
    (hderiv : ∀ j < k, iteratedFDeriv ℂ j f 0 = 0)
    (hbound : ∀ w ∈ Metric.ball (0 : E) 1, ‖f w‖ ≤ M)
    {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖f z‖ ≤ M * ‖z‖ ^ k := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have h0 : ‖f z‖ = 0 := le_antisymm (hbound z hz) (norm_nonneg _)
    simp [h0]
  · let c : ℂ := ((M⁻¹ : ℝ) : ℂ)
    let μ : E → F := fun w ↦ c • f w
    have hμ_diff : DifferentiableOn ℂ μ (Metric.ball (0 : E) 1) := hf.const_smul c
    have hμ_maps : Set.MapsTo μ (Metric.ball (0 : E) 1) (Metric.closedBall (0 : F) 1) := by
      intro w hw
      rw [mem_closedBall_zero_iff]
      dsimp only [μ, c]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le),
        inv_mul_le_iff₀ hM_pos, mul_one]
      exact hbound w hw
    have hμ_deriv : ∀ j < k, iteratedFDeriv ℂ j μ 0 = 0 := fun j hj ↦ by
      have hf_cd : ContDiffAt ℂ j f 0 :=
        ((hf.contDiffOn_of_completeSpace isOpen_ball).contDiffAt
          (Metric.ball_mem_nhds 0 one_pos)).of_le le_top
      rw [show μ = c • f from rfl, iteratedFDeriv_const_smul_apply hf_cd, hderiv j hj, smul_zero]
    have hμ_le := norm_le_norm_pow_of_iteratedFDeriv_eq_zero hμ_diff hμ_maps k hμ_deriv hz
    dsimp only [μ, c] at hμ_le
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le),
      inv_mul_le_iff₀ hM_pos] at hμ_le
    exact hμ_le

end ClosedBallSchwarzCorollaries

section RankOneSchwarzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Constructive rank-one higher-order Schwarz self-map `(l z) ^ (k - 1) • z` on a complex
normed space `E`, induced by a continuous linear functional `l : StrongDual ℂ E`. -/
@[expose] def rankOneSchwarzMap (l : StrongDual ℂ E) (k : ℕ) (z : E) : E :=
  (l z) ^ (k - 1) • z

/-- Definitional expansion of `Complex.rankOneSchwarzMap`. -/
theorem rankOneSchwarzMap_def (l : StrongDual ℂ E) (k : ℕ) :
    rankOneSchwarzMap l k = fun z ↦ (l z) ^ (k - 1) • z := rfl

/-- Evaluation formula for `Complex.rankOneSchwarzMap`. -/
@[simp, grind =]
theorem rankOneSchwarzMap_apply (l : StrongDual ℂ E) (k : ℕ) (z : E) :
    rankOneSchwarzMap l k z = (l z) ^ (k - 1) • z := rfl

/-- `Complex.rankOneSchwarzMap l k` fixes the origin for every `l` and `k`. -/
theorem rankOneSchwarzMap_zero (l : StrongDual ℂ E) (k : ℕ) :
    rankOneSchwarzMap l k 0 = 0 := by
  simp [rankOneSchwarzMap_apply]

/-- `Complex.rankOneSchwarzMap l k` is everywhere Fréchet complex differentiable on `E`. -/
theorem differentiable_rankOneSchwarzMap (l : StrongDual ℂ E) (k : ℕ) :
    Differentiable ℂ (rankOneSchwarzMap l k) :=
  (l.differentiable.pow (k - 1)).smul differentiable_id

/-- If `‖l‖ ≤ 1`, then `Complex.rankOneSchwarzMap l k` maps `Metric.ball (0 : E) 1` into
`Metric.ball (0 : E) 1`. -/
theorem mapsTo_ball_rankOneSchwarzMap {l : StrongDual ℂ E} (hl : ‖l‖ ≤ 1) (k : ℕ) :
    Set.MapsTo (rankOneSchwarzMap l k) (Metric.ball (0 : E) 1) (Metric.ball (0 : E) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  rw [rankOneSchwarzMap_apply, norm_smul, norm_pow]
  have hlt : ‖l z‖ ≤ 1 := by
    calc ‖l z‖ ≤ ‖l‖ * ‖z‖ := l.le_opNorm z
      _ ≤ 1 * 1 := mul_le_mul hl hz.le (norm_nonneg z) zero_le_one
      _ = 1 := one_mul 1
  have hpow : ‖l z‖ ^ (k - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hlt
  calc ‖l z‖ ^ (k - 1) * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := hz

/-- Whenever `‖l‖ ≤ 1`, `Complex.rankOneSchwarzMap l k` is a Banach Schwarz mapping in the sense
of `Complex.IsBanachSchwarzMap`. -/
theorem isBanachSchwarzMap_rankOneSchwarzMap {l : StrongDual ℂ E} (hl : ‖l‖ ≤ 1) (k : ℕ) :
    IsBanachSchwarzMap (rankOneSchwarzMap l k) :=
  ⟨(differentiable_rankOneSchwarzMap l k).differentiableOn,
    mapsTo_ball_rankOneSchwarzMap hl k, rankOneSchwarzMap_zero l k⟩

/-- All iterated Fréchet derivatives of `Complex.rankOneSchwarzMap l k` at `0` of order `j < k`
vanish. -/
theorem iteratedFDeriv_rankOneSchwarzMap_zero_eq_zero (l : StrongDual ℂ E) (k : ℕ) :
    ∀ j < k, iteratedFDeriv ℂ j (rankOneSchwarzMap l k) 0 = 0 := by
  intro j hj
  have hle_m : j ≤ k - 1 := Nat.le_sub_one_of_lt hj
  have hpow_cd : ContDiff ℂ ω (fun t : ℂ ↦ t ^ (k - 1)) := contDiff_id.pow (k - 1)
  have hf1_cd : ContDiff ℂ ω (fun z : E ↦ (l z) ^ (k - 1)) := hpow_cd.comp l.contDiff
  have hbound := norm_iteratedFDeriv_smul_le hf1_cd (contDiff_id : ContDiff ℂ ω (id : E → E)) 0
    (le_top : (j : WithTop ℕ∞) ≤ ω)
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℂ i (fun z : E ↦ (l z) ^ (k - 1)) 0‖ *
        ‖iteratedFDeriv ℂ (j - i) (id : E → E) 0‖ = 0 := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases eq_or_lt_of_le (hij.trans hle_m) with him | him
    · have hji : j - i = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hji, norm_iteratedFDeriv_zero, id_eq, norm_zero, mul_zero]
    · have hcomp : iteratedFDeriv ℂ i ((fun t : ℂ ↦ t ^ (k - 1)) ∘ l) 0 =
          (iteratedFDeriv ℂ i (fun t : ℂ ↦ t ^ (k - 1)) (l 0)).compContinuousLinearMap
            (fun _ ↦ l) :=
        l.iteratedFDeriv_comp_right hpow_cd 0 le_top
      have hpow0 : iteratedFDeriv ℂ i (fun t : ℂ ↦ t ^ (k - 1)) 0 = 0 := by
        rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          iteratedDeriv_fun_pow_zero]
        simp [him.ne]
      have hf1_0 : iteratedFDeriv ℂ i (fun z : E ↦ (l z) ^ (k - 1)) 0 = 0 := by
        change iteratedFDeriv ℂ i ((fun t : ℂ ↦ t ^ (k - 1)) ∘ l) 0 = 0
        rw [hcomp, map_zero, hpow0]
        ext; simp
      simp [hf1_0]
  have hnorm_le : ‖iteratedFDeriv ℂ j (rankOneSchwarzMap l k) 0‖ ≤ 0 := by
    calc ‖iteratedFDeriv ℂ j (rankOneSchwarzMap l k) 0‖
        ≤ ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDeriv ℂ i (fun z : E ↦ (l z) ^ (k - 1)) 0‖ *
              ‖iteratedFDeriv ℂ (j - i) (id : E → E) 0‖ := hbound
      _ = 0 := Finset.sum_eq_zero hterm
  exact norm_le_zero_iff.mp hnorm_le

/-- When `1 ≤ k` and `l ≠ 0`, `Complex.rankOneSchwarzMap l k` has a zero of exact order `k` at
the origin (`Complex.HasZeroOrderAt`). -/
theorem hasZeroOrderAt_rankOneSchwarzMap {l : StrongDual ℂ E} (hl : l ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    HasZeroOrderAt (rankOneSchwarzMap l k) k := by
  rw [hasZeroOrderAt_iff]
  refine ⟨iteratedFDeriv_rankOneSchwarzMap_zero_eq_zero l k, fun hk0 ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : E, l z₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hl (ContinuousLinearMap.ext h)
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hz₀ (by simp [h0])
  let φ : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight z₀
  have hg_cd : ContDiff ℂ ω (rankOneSchwarzMap l k) :=
    ((l.contDiff.pow (k - 1)).smul contDiff_id)
  have hcomp := φ.iteratedFDeriv_comp_right hg_cd (0 : ℂ) (le_top : (k : WithTop ℕ∞) ≤ ω)
  have hslice_eq : rankOneSchwarzMap l k ∘ φ = fun t : ℂ ↦ (t ^ k * (l z₀) ^ (k - 1)) • z₀ := by
    ext t
    simp only [Function.comp_apply, φ, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, rankOneSchwarzMap_apply, map_smul, smul_eq_mul, mul_pow,
      smul_smul]
    have hpow : t ^ k = t ^ (k - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow]
    ring_nf
  have hderiv_k : iteratedDeriv k (fun t : ℂ ↦ (t ^ k * (l z₀) ^ (k - 1)) • z₀) 0 =
      ((k.factorial : ℂ) * (l z₀) ^ (k - 1)) • z₀ := by
    have hfun : (fun t : ℂ ↦ (t ^ k * (l z₀) ^ (k - 1)) • z₀) =
        fun t : ℂ ↦ t ^ k • ((l z₀) ^ (k - 1) • z₀) := by
      ext t; rw [smul_smul]
    rw [hfun, iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_fun_pow_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_smul]
  have happ := DFunLike.congr_fun hk0 (fun _ : Fin k ↦ z₀)
  have hcomp_eval := DFunLike.congr_fun hcomp (fun _ : Fin k ↦ (1 : ℂ))
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hcomp_eval
  simp only [φ, map_zero, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    one_smul, happ, hslice_eq] at hcomp_eval
  rw [← iteratedDeriv_eq_iteratedFDeriv, hderiv_k] at hcomp_eval
  have hscalar_ne : (k.factorial : ℂ) * (l z₀) ^ (k - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (pow_ne_zero _ hz₀)
  exact hz₀_ne ((smul_eq_zero.mp hcomp_eval).resolve_left hscalar_ne)

/-- Radial action of `Complex.rankOneSchwarzMap l k` along a unit-paired vector `z₀` (`l z₀ = 1`)
when `1 ≤ k`: `rankOneSchwarzMap l k ((r : ℂ) • z₀) = ((r ^ k : ℝ) : ℂ) • z₀`. -/
theorem rankOneSchwarzMap_real_smul {l : StrongDual ℂ E} {k : ℕ} (hk : 1 ≤ k)
    {z₀ : E} (hz₀ : l z₀ = 1) (r : ℝ) :
    rankOneSchwarzMap l k ((r : ℂ) • z₀) = ((r ^ k : ℝ) : ℂ) • z₀ := by
  rw [rankOneSchwarzMap_apply, map_smul, hz₀, smul_eq_mul, mul_one, smul_smul,
    ← pow_succ, Nat.sub_add_cancel hk, Complex.ofReal_pow]

/-- Non-vacuity and radial sharpness check for the higher-order Banach Schwarz lemma on any
nontrivial complex normed space `E`: for `1 ≤ k` and `0 ≤ r < 1`, `Complex.rankOneSchwarzMap`
produces a `Complex.IsBanachSchwarzMap` with `Complex.HasZeroOrderAt ν k` attaining equality
`‖ν z‖ = ‖z‖ ^ k` at `‖z‖ = r`. -/
theorem exists_rankOneSchwarzMap_eq_norm_pow [Nontrivial E] {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ (ν : E → E) (z : E), IsBanachSchwarzMap ν ∧ HasZeroOrderAt ν k ∧
      z ∈ Metric.ball (0 : E) 1 ∧ ‖z‖ = r ∧ ‖ν z‖ = ‖z‖ ^ k := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let z₀ : E := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have hz₀_norm : ‖z₀‖ = 1 := by
    simp [z₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_cancel₀ hu_pos.ne']
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₀_norm]; exact one_ne_zero)
  obtain ⟨l, hl_norm, hl_z₀_raw⟩ := exists_dual_vector ℂ z₀ (norm_ne_zero_iff.mpr hz₀_ne)
  have hl_z₀ : l z₀ = 1 := by simpa [hz₀_norm] using hl_z₀_raw
  have hl_ne : l ≠ 0 := fun h0 ↦ by simp [h0] at hl_z₀
  let z : E := (r : ℂ) • z₀
  have hz_norm : ‖z‖ = r := by
    simp [z, norm_smul, Real.norm_of_nonneg hr0, hz₀_norm]
  refine ⟨rankOneSchwarzMap l k, z, isBanachSchwarzMap_rankOneSchwarzMap hl_norm.le k,
    hasZeroOrderAt_rankOneSchwarzMap hl_ne hk,
    mem_ball_zero_iff.mpr (by rwa [hz_norm]), hz_norm, ?_⟩
  rw [show z = (r : ℂ) • z₀ from rfl, rankOneSchwarzMap_real_smul hk hl_z₀ r,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 k), hz₀_norm, mul_one,
    hz_norm]

end RankOneSchwarzMap

end Complex

end
