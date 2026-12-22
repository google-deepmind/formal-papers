/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.OrbitNormalFamily
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Model-Domain Envelopes, Simply-Connected Sectors, and Koebe Covering Bounds

Supplies the geometric model domains, univalent distortion estimates, and local-inverse gluing
theorem needed to construct an absorbing fundamental set in `ZeroStepModel.lean` and
`PositiveStepModel.lean`:

1. **Piecewise-linear monotone envelopes (`Complex.pwlEnv`)**: continuous monotone interpolation of
   any nondecreasing sequence `a : ℕ → ℝ`.
2. **Simply connected model domains**: explicit homeomorphisms onto convex products proving
   openness, connectedness, and simple connectedness of:
- `Complex.uhpRightGraph s M`: `{ζ ∈ UpperHalfPlane.upperHalfPlaneSet | M (max ζ.im ζ.im⁻¹) < s *
     ζ.re}` (`s = ±1`);
- `Complex.uhpPolarSector M`: `{ζ ∈ UpperHalfPlane.upperHalfPlaneSet | M (π / min ζ.arg (π - ζ.arg))
     < ‖ζ‖}`;
   - `Complex.complexRightEnv M`: `{ζ : ℂ | M |ζ.im| < ζ.re}`.
3. **Hyperbolic-ball conformal charts and Koebe covering bounds**:
   - `Complex.exists_bijOn_uhpBall_ball_zero_one`: conformal bijection `ball 0 1 → uhpBall c R`
     sending `0 ↦ c` and mapping `w` to modulus `tanh (dist w c / 2) / tanh (R / 2)`.
   - `Complex.koebe_bounds_of_injOn_ball_zero_one`: uniform Koebe growth bounds and `1/4`-covering
     radius for injective holomorphic maps `f : ball 0 1 → ℂ` with `f 0 = 0`, `f z₁ = 1`.
4. **Shared normal-family, Rouché covering, and chart-gluing helpers**:
   - `Complex.mapsTo_upperHalfPlaneSet_of_im_nonneg_of_exists_im_pos`,
     `Complex.tendstoLocallyUniformlyOn_of_subseq_unique_limit`,
     `Complex.iterate_tendsto_of_tendstoLocallyUniformlyOn`,
     `Complex.subset_image_of_tendstoLocallyUniformlyOn_id`,
     `Complex.exists_isFundamentalSet_of_chartFamily`.

## Main declarations

* `Complex.pwlEnv`, `Complex.continuous_pwlEnv`, `Complex.monotone_pwlEnv`,
  `Complex.pwlEnv_natCast`
* `Complex.uhpRightGraph`, `Complex.isOpen_uhpRightGraph`,
  `Complex.isConnected_uhpRightGraph`, `Complex.isSimplyConnected_uhpRightGraph`
* `Complex.uhpPolarSector`, `Complex.isOpen_uhpPolarSector`,
  `Complex.isConnected_uhpPolarSector`, `Complex.isSimplyConnected_uhpPolarSector`
* `Complex.complexRightEnv`, `Complex.isOpen_complexRightEnv`,
  `Complex.isConnected_complexRightEnv`, `Complex.isSimplyConnected_complexRightEnv`
* `Complex.exists_bijOn_uhpBall_ball_zero_one`, `Complex.koebe_bounds_of_injOn_ball_zero_one`
* `Complex.exists_isFundamentalSet_of_chartFamily`
-/

public section

open Filter Function Metric Set Topology
open scoped Real UpperHalfPlane
open UpperHalfPlane (upperHalfPlaneSet)

namespace Complex

/-! ### Section 1: Piecewise-Linear Monotone Envelopes -/

/-- Piecewise-linear interpolation of `a : ℕ → ℝ` over `[0, ∞)`, extended constantly as `a 0` on
`(-∞, 0]`. -/
noncomputable def pwlEnv (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  a 0 + ∑ n ∈ Finset.range (Nat.floor (max t 0) + 1),
    max (0 : ℝ) (min (1 : ℝ) (t - (n : ℝ))) * (a (n + 1) - a n)

/-- Definitional unfolding of `Complex.pwlEnv`. -/
theorem pwlEnv_def (a : ℕ → ℝ) (t : ℝ) :
    pwlEnv a t =
      a 0 + ∑ n ∈ Finset.range (Nat.floor (max t 0) + 1),
        max (0 : ℝ) (min (1 : ℝ) (t - (n : ℝ))) * (a (n + 1) - a n) := by rfl

private lemma pwlEnv_term_eq_zero_of_lt {a : ℕ → ℝ} {t : ℝ} {n : ℕ} (htn : t < (n : ℝ)) :
    max (0 : ℝ) (min (1 : ℝ) (t - (n : ℝ))) * (a (n + 1) - a n) = 0 := by
  have h1 : t - (n : ℝ) ≤ 0 := by linarith
  have h2 : min (1 : ℝ) (t - (n : ℝ)) ≤ 0 := (min_le_right _ _).trans h1
  rw [max_eq_left h2, zero_mul]

/-- Finite-sum representation of `pwlEnv a t` for any cutoff `t < N`. -/
theorem pwlEnv_eq_sum_of_lt (a : ℕ → ℝ) {t : ℝ} {N : ℕ} (ht : t < (N : ℝ)) :
    pwlEnv a t = a 0 + ∑ n ∈ Finset.range N,
      max (0 : ℝ) (min (1 : ℝ) (t - (n : ℝ))) * (a (n + 1) - a n) := by
  let K : ℕ := Nat.floor (max t 0) + 1
  let M : ℕ := max K N
  have hK_gt : t < (K : ℝ) := (le_max_left t 0).trans_lt
    (by simpa [K] using Nat.lt_floor_add_one (max t 0))
  have hM1 : ∑ n ∈ Finset.range K,
      max (0 : ℝ) (min (1 : ℝ) (t - (n : ℝ))) * (a (n + 1) - a n) =
      ∑ n ∈ Finset.range M,
        max (0 : ℝ) (min (1 : ℝ) (t - (n : ℝ))) * (a (n + 1) - a n) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left K N)) fun n _ hnK ↦ ?_
    have hKn : K ≤ n := by
      rw [Finset.mem_range, not_lt] at hnK
      exact hnK
    exact pwlEnv_term_eq_zero_of_lt (hK_gt.trans_le (by exact_mod_cast hKn))
  have hM2 : ∑ n ∈ Finset.range N,
      max (0 : ℝ) (min (1 : ℝ) (t - (n : ℝ))) * (a (n + 1) - a n) =
      ∑ n ∈ Finset.range M,
        max (0 : ℝ) (min (1 : ℝ) (t - (n : ℝ))) * (a (n + 1) - a n) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right K N)) fun n _ hnN ↦ ?_
    have hNn : N ≤ n := by
      rw [Finset.mem_range, not_lt] at hnN
      exact hnN
    exact pwlEnv_term_eq_zero_of_lt (ht.trans_le (by exact_mod_cast hNn))
  dsimp only [pwlEnv]
  rw [show Nat.floor (max t 0) + 1 = K from rfl, hM1, ← hM2]

/-- Continuity of the piecewise-linear envelope `pwlEnv a`. -/
theorem continuous_pwlEnv (a : ℕ → ℝ) : Continuous (pwlEnv a) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨N, hN⟩ := exists_nat_gt t₀
  have hev : pwlEnv a =ᶠ[𝓝 t₀] fun t ↦ a 0 + ∑ n ∈ Finset.range N,
      max (0 : ℝ) (min (1 : ℝ) (t - (n : ℝ))) * (a (n + 1) - a n) := by
    filter_upwards [isOpen_Iio.mem_nhds hN] with t ht
    exact pwlEnv_eq_sum_of_lt a ht
  have hcont : Continuous (fun t : ℝ ↦ a 0 + ∑ n ∈ Finset.range N,
      max (0 : ℝ) (min (1 : ℝ) (t - (n : ℝ))) * (a (n + 1) - a n)) := by
    fun_prop
  exact hcont.continuousAt.congr hev.symm

/-- Monotonicity of `pwlEnv a` when `a : ℕ → ℝ` is monotone. -/
theorem monotone_pwlEnv {a : ℕ → ℝ} (ha : Monotone a) : Monotone (pwlEnv a) := by
  intro t₁ t₂ hle
  obtain ⟨N, hN⟩ := exists_nat_gt t₂
  rw [pwlEnv_eq_sum_of_lt a (hle.trans_lt hN), pwlEnv_eq_sum_of_lt a hN]
  refine add_le_add_right (Finset.sum_le_sum fun n _ ↦ ?_) _
  have hdiff : 0 ≤ a (n + 1) - a n := sub_nonneg.mpr (ha (Nat.le_succ n))
  refine mul_le_mul_of_nonneg_right ?_ hdiff
  exact max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right hle _))

/-- Evaluation of `pwlEnv a` at integer points `k : ℕ`. -/
theorem pwlEnv_natCast (a : ℕ → ℝ) (k : ℕ) : pwlEnv a (k : ℝ) = a k := by
  rw [pwlEnv_eq_sum_of_lt a (by exact_mod_cast Nat.lt_succ_self k)]
  have hterm : ∑ n ∈ Finset.range (k + 1),
      max (0 : ℝ) (min (1 : ℝ) ((k : ℝ) - (n : ℝ))) * (a (n + 1) - a n) =
      ∑ n ∈ Finset.range k, (a (n + 1) - a n) := by
    rw [Finset.sum_range_succ, show ((k : ℝ) - (k : ℝ)) = 0 by ring, min_eq_right (by norm_num),
      max_self, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnk : n + 1 ≤ k := Finset.mem_range.mp hn
    have hge1 : (1 : ℝ) ≤ (k : ℝ) - (n : ℝ) := by
      have : ((n : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hnk
      linarith
    rw [min_eq_left hge1, max_eq_right zero_le_one, one_mul]
  rw [hterm, Finset.sum_range_sub a k, add_sub_cancel]

/-! ### Section 2: Simply Connected Model Domains -/

private lemma simplyConnectedSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) [hsc : SimplyConnectedSpace X] :
    SimplyConnectedSpace Y :=
  @ContinuousMap.HomotopyEquiv.simplyConnectedSpace _ _ _ _ hsc e.symm.toHomotopyEquiv

/-- Right-graph region `{ζ ∈ UpperHalfPlane.upperHalfPlaneSet | M (max ζ.im ζ.im⁻¹) < s * ζ.re}` for
`T(ζ) = ζ + s`. -/
def uhpRightGraph (s : ℝ) (M : ℝ → ℝ) : Set ℂ :=
  {ζ : ℂ | 0 < ζ.im ∧ M (max ζ.im ζ.im⁻¹) < s * ζ.re}

/-- Definitional unfolding of `Complex.uhpRightGraph`. -/
theorem uhpRightGraph_def (s : ℝ) (M : ℝ → ℝ) :
    uhpRightGraph s M = {ζ : ℂ | 0 < ζ.im ∧ M (max ζ.im ζ.im⁻¹) < s * ζ.re} := by rfl

@[simp, grind =]
theorem mem_uhpRightGraph_iff {s : ℝ} {M : ℝ → ℝ} {ζ : ℂ} :
    ζ ∈ uhpRightGraph s M ↔ 0 < ζ.im ∧ M (max ζ.im ζ.im⁻¹) < s * ζ.re := Iff.rfl

/-- `uhpRightGraph s M` lies in `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem uhpRightGraph_subset_upperHalfPlaneSet (s : ℝ) (M : ℝ → ℝ) : uhpRightGraph s M ⊆
    upperHalfPlaneSet :=
  fun _ h ↦ h.1

/-- `uhpRightGraph s M` is open when `M` is continuous. -/
theorem isOpen_uhpRightGraph {s : ℝ} {M : ℝ → ℝ} (hM : Continuous M) :
    IsOpen (uhpRightGraph s M) := by
  have heq : uhpRightGraph s M =
      upperHalfPlaneSet ∩ ((Subtype.val : ↥upperHalfPlaneSet → ℂ) ''
        {ζ : ↥upperHalfPlaneSet | M (max ζ.val.im ζ.val.im⁻¹) < s * ζ.val.re}) := by
    ext ζ; constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, ⟨⟨ζ, h1⟩, h2, rfl⟩⟩
    · rintro ⟨h1, ⟨⟨ζ', _⟩, h2, rfl⟩⟩
      exact ⟨h1, h2⟩
  rw [heq]
  refine UpperHalfPlane.isOpen_upperHalfPlaneSet.inter
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.isOpenMap_subtypeVal _ ?_)
  have hcont_im : Continuous (fun ζ : ↥upperHalfPlaneSet ↦ ζ.val.im) :=
    Complex.continuous_im.comp continuous_subtypeVal
  have hcont_re : Continuous (fun ζ : ↥upperHalfPlaneSet ↦ ζ.val.re) :=
    Complex.continuous_re.comp continuous_subtypeVal
  have hcont_inv : Continuous (fun ζ : ↥upperHalfPlaneSet ↦ ζ.val.im⁻¹) :=
    hcont_im.inv₀ fun ζ ↦ ne_of_gt (ζ.property)
  have hcont_lhs : Continuous (fun ζ : ↥upperHalfPlaneSet ↦ M (max ζ.val.im ζ.val.im⁻¹)) :=
    hM.comp (hcont_im.max hcont_inv)
  exact isOpen_lt hcont_lhs (continuous_const.mul hcont_re)

private noncomputable def uhpRightGraphHomeomorph {s : ℝ} (hs : s ^ 2 = 1) {M : ℝ → ℝ}
    (hM : Continuous M) :
    (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ≃ₜ uhpRightGraph s M where
  toFun p :=
    ⟨((s * (p.val.1 + M (max p.val.2 p.val.2⁻¹)) : ℝ) : ℂ) + (p.val.2 : ℂ) * I, by
      have hu : 0 < p.val.1 := p.property.1
      have hy : 0 < p.val.2 := p.property.2
      simp only [mem_uhpRightGraph_iff, Complex.add_im, Complex.ofReal_im, zero_add,
        Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, sub_zero]
      refine ⟨hy, ?_⟩
      rw [← mul_assoc, ← sq, hs, one_mul]
      linarith⟩
  invFun ζ :=
    ⟨(s * ζ.val.re - M (max ζ.val.im ζ.val.im⁻¹), ζ.val.im),
      ⟨sub_pos.mpr (mem_uhpRightGraph_iff.mp ζ.property).2,
          (mem_uhpRightGraph_iff.mp ζ.property).1⟩⟩
  left_inv p := by
    apply Subtype.ext
    ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        zero_add, mul_one]
      rw [← mul_assoc, ← sq, hs, one_mul]; ring
    · simp
  right_inv ζ := by
    apply Subtype.ext
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero, sub_add_cancel]
      rw [← mul_assoc, ← sq, hs, one_mul]
    · simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun p : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ p.val.1) :=
      continuous_fst.comp continuous_subtypeVal
    have h2 : Continuous (fun p : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ p.val.2) :=
      continuous_snd.comp continuous_subtypeVal
    have hinv : Continuous (fun p : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ p.val.2⁻¹) :=
      h2.inv₀ fun p ↦ (mem_Ioi.mp p.property.2).ne'
    have hre : Continuous fun p : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦
        s * (p.val.1 + M (max p.val.2 p.val.2⁻¹)) :=
      (h1.add (hM.comp (h2.max hinv))).const_mul s
    exact (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp h2).mul continuous_const)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have him : Continuous (fun ζ : uhpRightGraph s M ↦ ζ.val.im) :=
      Complex.continuous_im.comp continuous_subtypeVal
    have hre : Continuous (fun ζ : uhpRightGraph s M ↦ ζ.val.re) :=
      Complex.continuous_re.comp continuous_subtypeVal
    have hinv : Continuous (fun ζ : uhpRightGraph s M ↦ ζ.val.im⁻¹) :=
      him.inv₀ fun ζ ↦ (mem_uhpRightGraph_iff.mp ζ.property).1.ne'
    exact ((hre.const_mul s).sub (hM.comp (him.max hinv))).prodMk him

/-- `uhpRightGraph s M` is connected for `s = ±1` and continuous `M`. -/
theorem isConnected_uhpRightGraph {s : ℝ} (hs : s = 1 ∨ s = -1) {M : ℝ → ℝ} (hM : Continuous M) :
    IsConnected (uhpRightGraph s M) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hc : IsConnected (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    ((convex_Ioi (0 : ℝ)).isConnected ⟨1, mem_Ioi.mpr one_pos⟩).prod
      ((convex_Ioi (0 : ℝ)).isConnected ⟨1, mem_Ioi.mpr one_pos⟩)
  have : ConnectedSpace (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isConnected_iff_connectedSpace.mp hc
  have : ConnectedSpace (uhpRightGraph s M) :=
    (uhpRightGraphHomeomorph hs2 hM).surjective.connectedSpace
      (uhpRightGraphHomeomorph hs2 hM).continuous
  exact isConnected_iff_connectedSpace.mpr inferInstance

/-- `uhpRightGraph s M` is simply connected for `s = ±1` and continuous `M`. -/
theorem isSimplyConnected_uhpRightGraph {s : ℝ} (hs : s = 1 ∨ s = -1) {M : ℝ → ℝ}
    (hM : Continuous M) : IsSimplyConnected (uhpRightGraph s M) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hprod : ContractibleSpace (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    ((convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ))).contractibleSpace
      ⟨(1, 1), mem_prod.mpr ⟨mem_Ioi.mpr one_pos, mem_Ioi.mpr one_pos⟩⟩
  have hsc : SimplyConnectedSpace (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    @SimplyConnectedSpace.ofContractible _ _ hprod
  exact simplyConnectedSpace_of_homeomorph (uhpRightGraphHomeomorph hs2 hM)

/-- Polar-sector region `{ζ ∈ UpperHalfPlane.upperHalfPlaneSet | M (π / min ζ.arg (π - ζ.arg)) <
‖ζ‖}` for
`T(ζ) = l * ζ` (`1 < l`). -/
def uhpPolarSector (M : ℝ → ℝ) : Set ℂ :=
  {ζ : ℂ | 0 < ζ.im ∧ M (π / min ζ.arg (π - ζ.arg)) < ‖ζ‖}

/-- Definitional unfolding of `Complex.uhpPolarSector`. -/
theorem uhpPolarSector_def (M : ℝ → ℝ) :
    uhpPolarSector M = {ζ : ℂ | 0 < ζ.im ∧ M (π / min ζ.arg (π - ζ.arg)) < ‖ζ‖} := by rfl

@[simp, grind =]
theorem mem_uhpPolarSector_iff {M : ℝ → ℝ} {ζ : ℂ} :
    ζ ∈ uhpPolarSector M ↔ 0 < ζ.im ∧ M (π / min ζ.arg (π - ζ.arg)) < ‖ζ‖ := Iff.rfl

/-- `uhpPolarSector M` lies in `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem uhpPolarSector_subset_upperHalfPlaneSet (M : ℝ → ℝ) : uhpPolarSector M ⊆
    upperHalfPlaneSet :=
  fun _ h ↦ h.1

private lemma arg_mem_Ioo_pi_of_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) : ζ.arg ∈ Ioo 0 π := by
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ ζ.arg := Complex.arg_nonneg_iff.mpr hζ.le
    refine hnn.lt_of_ne' fun h0 ↦ ?_
    have him0 := (Complex.arg_eq_zero_iff.mp h0).2
    linarith
  · exact Complex.arg_lt_pi_iff.mpr (Or.inr hζ.ne')

/-- `uhpPolarSector M` is open when `M` is continuous. -/
theorem isOpen_uhpPolarSector {M : ℝ → ℝ} (hM : Continuous M) : IsOpen (uhpPolarSector M) := by
  have heq : uhpPolarSector M =
      upperHalfPlaneSet ∩ ((Subtype.val : ↥upperHalfPlaneSet → ℂ) ''
        {ζ : ↥upperHalfPlaneSet | M (π / min ζ.val.arg (π - ζ.val.arg)) < ‖ζ.val‖}) := by
    ext ζ; constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, ⟨⟨ζ, h1⟩, h2, rfl⟩⟩
    · rintro ⟨h1, ⟨⟨ζ', _⟩, h2, rfl⟩⟩
      exact ⟨h1, h2⟩
  rw [heq]
  refine UpperHalfPlane.isOpen_upperHalfPlaneSet.inter
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.isOpenMap_subtypeVal _ ?_)
  have harg : Continuous (fun ζ : ↥upperHalfPlaneSet ↦ ζ.val.arg) :=
    Complex.continuousOn_arg.comp_continuous continuous_subtypeVal fun ζ ↦
      Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt ζ.property))
  have hmin : Continuous (fun ζ : ↥upperHalfPlaneSet ↦ min ζ.val.arg (π - ζ.val.arg)) :=
    harg.min (continuous_const.sub harg)
  have hmin_ne : ∀ ζ : ↥upperHalfPlaneSet, min ζ.val.arg (π - ζ.val.arg) ≠ 0 := fun ζ ↦ by
    have hIoo := arg_mem_Ioo_pi_of_im_pos (ζ.property)
    exact (lt_min hIoo.1 (sub_pos.mpr hIoo.2)).ne'
  have hlhs : Continuous (fun ζ : ↥upperHalfPlaneSet ↦ M (π / min ζ.val.arg (π - ζ.val.arg))) :=
    hM.comp (continuous_const.div hmin hmin_ne)
  exact isOpen_lt hlhs (continuous_norm.comp continuous_subtypeVal)

private noncomputable def uhpPolarSectorHomeomorph {M : ℝ → ℝ} (hM : Continuous M)
    (hM_pos : ∀ t : ℝ, 0 < M t) :
    (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) ≃ₜ uhpPolarSector M where
  toFun p :=
    ⟨(((p.val.1 + M (π / min p.val.2 (π - p.val.2))) : ℝ) : ℂ) * Complex.exp ((p.val.2 : ℂ) * I), by
      have hu : 0 < p.val.1 := p.property.1
      have hθ : p.val.2 ∈ Ioo 0 π := p.property.2
      have hR_pos : 0 < p.val.1 + M (π / min p.val.2 (π - p.val.2)) :=
        add_pos hu (hM_pos _)
      have hIoc : p.val.2 ∈ Ioc (-π) π := ⟨(neg_lt_zero.mpr Real.pi_pos).trans hθ.1, hθ.2.le⟩
      have hexp_eq : Complex.exp ((p.val.2 : ℂ) * I) =
          Real.cos p.val.2 + Real.sin p.val.2 * I := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have him_pos : 0 < ((((p.val.1 + M (π / min p.val.2 (π - p.val.2))) : ℝ) : ℂ) *
          Complex.exp ((p.val.2 : ℂ) * I)).im := by
        rw [Complex.im_ofReal_mul, hexp_eq]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
          Complex.I_im, mul_one, add_zero, Complex.ofReal_re, zero_add]
        exact mul_pos hR_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
      have harg_eq : ((((p.val.1 + M (π / min p.val.2 (π - p.val.2))) : ℝ) : ℂ) *
          Complex.exp ((p.val.2 : ℂ) * I)).arg = p.val.2 := by
        rw [Complex.exp_mul_I]
        exact Complex.arg_mul_cos_add_sin_mul_I hR_pos hIoc
      have hnorm_eq : ‖(((p.val.1 + M (π / min p.val.2 (π - p.val.2))) : ℝ) : ℂ) *
          Complex.exp ((p.val.2 : ℂ) * I)‖ = p.val.1 + M (π / min p.val.2 (π - p.val.2)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨him_pos, ?_⟩
      rw [harg_eq, hnorm_eq]
      linarith⟩
  invFun ζ :=
    ⟨(‖ζ.val‖ - M (π / min ζ.val.arg (π - ζ.val.arg)), ζ.val.arg),
      ⟨sub_pos.mpr (mem_uhpPolarSector_iff.mp ζ.property).2,
        arg_mem_Ioo_pi_of_im_pos (mem_uhpPolarSector_iff.mp ζ.property).1⟩⟩
  left_inv p := by
    have hu : 0 < p.val.1 := p.property.1
    have hθ : p.val.2 ∈ Ioo 0 π := p.property.2
    have hR_pos : 0 < p.val.1 + M (π / min p.val.2 (π - p.val.2)) := add_pos hu (hM_pos _)
    have hIoc : p.val.2 ∈ Ioc (-π) π := ⟨(neg_lt_zero.mpr Real.pi_pos).trans hθ.1, hθ.2.le⟩
    have harg_eq : ((((p.val.1 + M (π / min p.val.2 (π - p.val.2))) : ℝ) : ℂ) *
        Complex.exp ((p.val.2 : ℂ) * I)).arg = p.val.2 := by
      rw [Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I hR_pos hIoc
    have hnorm_eq : ‖(((p.val.1 + M (π / min p.val.2 (π - p.val.2))) : ℝ) : ℂ) *
        Complex.exp ((p.val.2 : ℂ) * I)‖ = p.val.1 + M (π / min p.val.2 (π - p.val.2)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    ext <;> dsimp
    · rw [hnorm_eq, harg_eq]; ring
    · exact harg_eq
  right_inv ζ := by
    apply Subtype.ext
    dsimp
    have hnorm_add : ‖ζ.val‖ - M (π / min ζ.val.arg (π - ζ.val.arg)) +
        M (π / min ζ.val.arg (π - ζ.val.arg)) = ‖ζ.val‖ := sub_add_cancel _ _
    rw [hnorm_add]
    exact Complex.norm_mul_exp_arg_mul_I ζ.val
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun p : (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) ↦ p.val.1) :=
      continuous_fst.comp continuous_subtypeVal
    have h2 : Continuous (fun p : (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) ↦ p.val.2) :=
      continuous_snd.comp continuous_subtypeVal
    have hmin : Continuous (fun p : (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) ↦
        min p.val.2 (π - p.val.2)) := h2.min (continuous_const.sub h2)
    have hmin_ne : ∀ p : (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π), min p.val.2 (π - p.val.2) ≠ 0 :=
      fun p ↦ (lt_min p.property.2.1 (sub_pos.mpr p.property.2.2)).ne'
    have hrad : Continuous fun p : (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) ↦
        ((p.val.1 + M (π / min p.val.2 (π - p.val.2)) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (h1.add (hM.comp (Continuous.div continuous_const hmin hmin_ne)))
    have hexp : Continuous fun p : (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) ↦
        Complex.exp ((p.val.2 : ℂ) * I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h2).mul continuous_const)
    exact hrad.mul hexp
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have harg : Continuous (fun ζ : uhpPolarSector M ↦ ζ.val.arg) :=
      Complex.continuousOn_arg.comp_continuous continuous_subtypeVal fun ζ ↦
        Complex.mem_slitPlane_iff.mpr (Or.inr (mem_uhpPolarSector_iff.mp ζ.property).1.ne')
    have hmin : Continuous (fun ζ : uhpPolarSector M ↦ min ζ.val.arg (π - ζ.val.arg)) :=
      harg.min (continuous_const.sub harg)
    have hmin_ne : ∀ ζ : uhpPolarSector M, min ζ.val.arg (π - ζ.val.arg) ≠ 0 := fun ζ ↦ by
      have hIoo := arg_mem_Ioo_pi_of_im_pos (mem_uhpPolarSector_iff.mp ζ.property).1
      exact (lt_min hIoo.1 (sub_pos.mpr hIoo.2)).ne'
    exact ((continuous_norm.comp continuous_subtypeVal).sub
      (hM.comp (Continuous.div continuous_const hmin hmin_ne))).prodMk harg

/-- `uhpPolarSector M` is connected when `M` is continuous and strictly positive. -/
theorem isConnected_uhpPolarSector {M : ℝ → ℝ} (hM : Continuous M) (hM_pos : ∀ t : ℝ, 0 < M t) :
    IsConnected (uhpPolarSector M) := by
  have hc : IsConnected (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) :=
    ((convex_Ioi (0 : ℝ)).isConnected ⟨1, mem_Ioi.mpr one_pos⟩).prod
      ((convex_Ioo (0 : ℝ) π).isConnected ⟨π / 2, Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩)
  have : ConnectedSpace (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) := isConnected_iff_connectedSpace.mp hc
  have : ConnectedSpace (uhpPolarSector M) :=
    (uhpPolarSectorHomeomorph hM hM_pos).surjective.connectedSpace
      (uhpPolarSectorHomeomorph hM hM_pos).continuous
  exact isConnected_iff_connectedSpace.mpr inferInstance

/-- `uhpPolarSector M` is simply connected when `M` is continuous and strictly positive. -/
theorem isSimplyConnected_uhpPolarSector {M : ℝ → ℝ} (hM : Continuous M)
    (hM_pos : ∀ t : ℝ, 0 < M t) : IsSimplyConnected (uhpPolarSector M) := by
  have hprod : ContractibleSpace (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) :=
    ((convex_Ioi (0 : ℝ)).prod (convex_Ioo (0 : ℝ) π)).contractibleSpace
      ⟨(1, π / 2), mem_prod.mpr
        ⟨mem_Ioi.mpr one_pos, Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩⟩
  have hsc : SimplyConnectedSpace (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) :=
    @SimplyConnectedSpace.ofContractible _ _ hprod
  exact simplyConnectedSpace_of_homeomorph (uhpPolarSectorHomeomorph hM hM_pos)

/-- Right-envelope region `{ζ : ℂ | M |ζ.im| < ζ.re}` in `ℂ` for `T(ζ) = ζ + 1`. -/
def complexRightEnv (M : ℝ → ℝ) : Set ℂ :=
  {ζ : ℂ | M |ζ.im| < ζ.re}

/-- Definitional unfolding of `Complex.complexRightEnv`. -/
theorem complexRightEnv_def (M : ℝ → ℝ) :
    complexRightEnv M = {ζ : ℂ | M |ζ.im| < ζ.re} := by rfl

@[simp, grind =]
theorem mem_complexRightEnv_iff {M : ℝ → ℝ} {ζ : ℂ} :
    ζ ∈ complexRightEnv M ↔ M |ζ.im| < ζ.re := Iff.rfl

/-- `complexRightEnv M` is open when `M` is continuous. -/
theorem isOpen_complexRightEnv {M : ℝ → ℝ} (hM : Continuous M) : IsOpen (complexRightEnv M) :=
  isOpen_lt (hM.comp (Complex.continuous_im.abs)) Complex.continuous_re

private noncomputable def complexRightEnvHomeomorph {M : ℝ → ℝ} (hM : Continuous M) :
    (Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) ≃ₜ complexRightEnv M where
  toFun p :=
    ⟨((p.val.1 + M |p.val.2| : ℝ) : ℂ) + (p.val.2 : ℂ) * I, by
      simp only [mem_complexRightEnv_iff, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.ofReal_im, sub_zero, add_zero,
        Complex.add_im, zero_add]
      simpa using mem_Ioi.mp p.property.1⟩
  invFun ζ := ⟨(ζ.val.re - M |ζ.val.im|, ζ.val.im), ⟨sub_pos.mpr ζ.property, trivial⟩⟩
  left_inv p := by ext <;> simp
  right_inv ζ := by
    apply Subtype.ext; apply Complex.ext <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun p : (Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) ↦ p.val.1) :=
      continuous_fst.comp continuous_subtypeVal
    have h2 : Continuous (fun p : (Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) ↦ p.val.2) :=
      continuous_snd.comp continuous_subtypeVal
    exact (Complex.continuous_ofReal.comp (h1.add (hM.comp h2.abs))).add
      ((Complex.continuous_ofReal.comp h2).mul continuous_const)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((Complex.continuous_re.comp continuous_subtypeVal).sub
      (hM.comp (Complex.continuous_im.comp continuous_subtypeVal).abs)).prodMk
      (Complex.continuous_im.comp continuous_subtypeVal)

/-- `complexRightEnv M` is connected when `M` is continuous. -/
theorem isConnected_complexRightEnv {M : ℝ → ℝ} (hM : Continuous M) :
    IsConnected (complexRightEnv M) := by
  have hc : IsConnected (Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    ((convex_Ioi (0 : ℝ)).isConnected ⟨1, mem_Ioi.mpr one_pos⟩).prod isConnected_univ
  have : ConnectedSpace (Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    isConnected_iff_connectedSpace.mp hc
  have : ConnectedSpace (complexRightEnv M) :=
    (complexRightEnvHomeomorph hM).surjective.connectedSpace
      (complexRightEnvHomeomorph hM).continuous
  exact isConnected_iff_connectedSpace.mpr inferInstance

/-- `complexRightEnv M` is simply connected when `M` is continuous. -/
theorem isSimplyConnected_complexRightEnv {M : ℝ → ℝ} (hM : Continuous M) :
    IsSimplyConnected (complexRightEnv M) := by
  have hprod : ContractibleSpace (Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    ((convex_Ioi (0 : ℝ)).prod convex_univ).contractibleSpace
      ⟨(1, 0), mem_prod.mpr ⟨mem_Ioi.mpr one_pos, trivial⟩⟩
  have hsc : SimplyConnectedSpace (Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    @SimplyConnectedSpace.ofContractible _ _ hprod
  exact simplyConnectedSpace_of_homeomorph (complexRightEnvHomeomorph hM)

/-! ### Section 3: Hyperbolic-Ball Conformal Charts and Koebe Covering Bounds -/

/-- Real affine maps `u ↦ β * u + α` (`0 < β`, `α ∈ ℝ`) are isometries of the hyperbolic
metric on `ℍ`. -/
theorem dist_uhp_mul_add {β : ℝ} (α : ℝ) (hβ : 0 < β) (u v : ℍ)
    (hu : 0 < ((β : ℂ) * (u : ℂ) + (α : ℂ)).im)
    (hv : 0 < ((β : ℂ) * (v : ℂ) + (α : ℂ)).im) :
    dist (⟨(β : ℂ) * (u : ℂ) + (α : ℂ), hu⟩ : ℍ)
      ⟨(β : ℂ) * (v : ℂ) + (α : ℂ), hv⟩ = dist u v := by
  let a : {x : ℝ // 0 < x} := ⟨β, hβ⟩
  have heq : ∀ (z : ℍ) (hz : 0 < ((β : ℂ) * (z : ℂ) + (α : ℂ)).im),
      (⟨(β : ℂ) * (z : ℂ) + (α : ℂ), hz⟩ : ℍ) = α +ᵥ (a • z) := fun z _ ↦
    UpperHalfPlane.ext <| by
      simp [a, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_pos_real_smul, add_comm]
  rw [heq u hu, heq v hv, (UpperHalfPlane.isometry_real_vadd α).dist_eq,
    (UpperHalfPlane.isometry_pos_mul a).dist_eq]

private lemma uhpBall_preimage_cayley (c : ℍ) {R t : ℝ} (ht_pos : 0 < t)
    (ht_eq : t = Real.tanh (R / 2))
    {γ : ℂ → ℂ} (hγ_eq : ∀ u : ℂ,
      γ u = (c.re : ℂ) + (c.im : ℂ) * (I * (1 + (t : ℂ) * u) / (1 - (t : ℂ) * u)))
    {w : ℂ} (hw : w ∈ uhpBall c R) :
    ∃ z ∈ ball (0 : ℂ) 1, γ z = w ∧
      ‖z‖ = Real.tanh (dist (⟨w, (mem_uhpBall_iff.mp hw).1⟩ : ℍ) c / 2) / Real.tanh (R / 2) := by
  obtain ⟨hw_im, hw_dist⟩ := mem_uhpBall_iff.mp hw
  let wH : ℍ := ⟨w, hw_im⟩
  let ζ : ℂ := (w - (c.re : ℂ)) / (c.im : ℂ)
  have hζ_im : 0 < ζ.im := by
    simp only [ζ, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_pos hw_im c.im_pos
  let ζH : ℍ := ⟨ζ, hζ_im⟩
  have hζ_dist : dist ζH UpperHalfPlane.I = dist wH c := by
    have hu1 : 0 < ((c.im : ℂ) * (ζH : ℂ) + (c.re : ℂ)).im := by
      simpa [Complex.im_ofReal_mul] using mul_pos c.im_pos ζH.im_pos
    have hu2 : 0 < ((c.im : ℂ) * (UpperHalfPlane.I : ℂ) + (c.re : ℂ)).im := by
      simpa [Complex.im_ofReal_mul] using mul_pos c.im_pos zero_lt_one
    have h1 : (⟨(c.im : ℂ) * (ζH : ℂ) + (c.re : ℂ), hu1⟩ : ℍ) = wH :=
      UpperHalfPlane.ext (by
        dsimp only [ζH, ζ, UpperHalfPlane.coe_mk]
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr c.im_pos.ne'), sub_add_cancel])
    have h2 : (⟨(c.im : ℂ) * (UpperHalfPlane.I : ℂ) + (c.re : ℂ), hu2⟩ : ℍ) = c :=
      UpperHalfPlane.ext (by
        change (c.im : ℂ) * I + (c.re : ℂ) = (c : ℂ)
        rw [add_comm]
        exact Complex.re_add_im (c : ℂ))
    have h3 := (dist_uhp_mul_add c.re c.im_pos ζH UpperHalfPlane.I hu1 hu2).symm
    rwa [h1, h2] at h3
  let v : ℂ := (ζ - I) / (ζ + I)
  have hv_norm : ‖v‖ = Real.tanh (dist wH c / 2) := by
    have hd := Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley ζH UpperHalfPlane.I
    have hcI : (((UpperHalfPlane.I : ℂ) - I) / ((UpperHalfPlane.I : ℂ) + I)) = 0 := by simp
    rw [hζ_dist, hcI, TauCeti.hyperbolicDist_zero_right] at hd
    have hv_ball : v ∈ ball (0 : ℂ) 1 :=
      TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hζ_im
    have hd2 : dist wH c / 2 = Real.artanh ‖v‖ := by
      change dist wH c = 2 * Real.artanh ‖v‖ at hd
      linarith
    rw [hd2, Real.tanh_artanh ⟨by linarith [norm_nonneg v], mem_ball_zero_iff.mp hv_ball⟩]
  let z : ℂ := v / (t : ℂ)
  have hz_norm : ‖z‖ = Real.tanh (dist wH c / 2) / Real.tanh (R / 2) := by
    dsimp only [z]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hv_norm, ht_eq]
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm, div_lt_one (ht_eq ▸ ht_pos)]
    refine (Real.artanh_lt_artanh_iff
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).mp ?_
    rw [Real.artanh_tanh, Real.artanh_tanh]
    linarith
  refine ⟨z, hz_ball, ?_, hz_norm⟩
  have htz : (t : ℂ) * z = v := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht_pos.ne')
  rw [hγ_eq z, htz, TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
    (TauCeti.add_I_ne_zero_of_im_nonneg hζ_im.le)]
  dsimp only [ζ]
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr c.im_pos.ne'), add_sub_cancel]

/-- Explicit conformal bijection from `ball (0 : ℂ) 1` onto `uhpBall c R` sending `0 ↦ c` and
mapping the point corresponding to `w` to modulus `Real.tanh (dist w c / 2) / Real.tanh (R / 2)`. -/
theorem exists_bijOn_uhpBall_ball_zero_one (c : ℍ) {R : ℝ} (hR : 0 < R) :
    ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ (ball (0 : ℂ) 1) ∧
      BijOn γ (ball (0 : ℂ) 1) (uhpBall c R) ∧ γ 0 = (c : ℂ) ∧
      ∀ w (hw : w ∈ uhpBall c R), ∃ z ∈ ball (0 : ℂ) 1,
        γ z = w ∧ ‖z‖ = Real.tanh (dist (⟨w, (mem_uhpBall_iff.mp hw).1⟩ : ℍ) c / 2) /
          Real.tanh (R / 2) := by
  let t : ℝ := Real.tanh (R / 2)
  have ht_pos : 0 < t := by
    dsimp only [t]
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (half_pos hR)) (Real.cosh_pos _)
  have ht_lt1 : t < 1 := Real.tanh_lt_one (R / 2)
  let γ : ℂ → ℂ := fun u ↦
    (c.re : ℂ) + (c.im : ℂ) * (I * (1 + (t : ℂ) * u) / (1 - (t : ℂ) * u))
  have hcay_mem : ∀ u ∈ ball (0 : ℂ) 1,
      I * (1 + (t : ℂ) * u) / (1 - (t : ℂ) * u) ∈ upperHalfPlaneSet := fun u hu ↦ by
    refine (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo ?_)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) ht_pos).trans_eq (mul_one t) |>.trans
      ht_lt1
  have hγ_im : ∀ u ∈ ball (0 : ℂ) 1, 0 < (γ u).im := fun u hu ↦ by
    have him := (hcay_mem u hu)
    simp only [γ, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    exact mul_pos c.im_pos him
  have hγ_diff : DifferentiableOn ℂ γ (ball 0 1) := fun u hu ↦ by
    have htu : (t : ℂ) * u ≠ 1 := fun h0 ↦ by
      have hn := congrArg norm h0
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, norm_one] at hn
      nlinarith [mem_ball_zero_iff.mp hu]
    have hd1 : DifferentiableAt ℂ (fun ξ : ℂ ↦ I * (1 + ξ) / (1 - ξ)) ((t : ℂ) * u) :=
      (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub htu).differentiableAt
    have hd2 := hd1.comp u (differentiableAt_id.const_mul (t : ℂ))
    exact ((differentiableAt_const _).add
      ((differentiableAt_const _).mul hd2)).differentiableWithinAt
  have hγ_maps : MapsTo γ (ball 0 1) (uhpBall c R) := fun u hu ↦ by
    rw [mem_uhpBall_iff]
    refine ⟨hγ_im u hu, ?_⟩
    let ζH : ℍ := ⟨I * (1 + (t : ℂ) * u) / (1 - (t : ℂ) * u), (hcay_mem u hu)⟩
    have hu1 : 0 < ((c.im : ℂ) * (ζH : ℂ) + (c.re : ℂ)).im := by
      simpa [Complex.im_ofReal_mul] using mul_pos c.im_pos ζH.im_pos
    have hu2 : 0 < ((c.im : ℂ) * (UpperHalfPlane.I : ℂ) + (c.re : ℂ)).im := by
      simpa [Complex.im_ofReal_mul] using mul_pos c.im_pos zero_lt_one
    have hMc_eq : (⟨(c.im : ℂ) * (UpperHalfPlane.I : ℂ) + (c.re : ℂ), hu2⟩ : ℍ) = c :=
      UpperHalfPlane.ext (by
        change (c.im : ℂ) * I + (c.re : ℂ) = (c : ℂ)
        rw [add_comm]
        exact Complex.re_add_im (c : ℂ))
    have hγu_eq : (⟨γ u, hγ_im u hu⟩ : ℍ) =
        ⟨(c.im : ℂ) * (ζH : ℂ) + (c.re : ℂ), hu1⟩ :=
      UpperHalfPlane.ext (add_comm _ _)
    have hdist_eq : dist (⟨γ u, hγ_im u hu⟩ : ℍ) c = dist ζH UpperHalfPlane.I := by
      have h3 := dist_uhp_mul_add c.re c.im_pos ζH UpperHalfPlane.I hu1 hu2
      rwa [← hγu_eq, hMc_eq] at h3
    rw [hdist_eq, Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley]
    have htu_ball : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      nlinarith [mem_ball_zero_iff.mp hu]
    have hc1 : (((ζH : ℂ) - I) / ((ζH : ℂ) + I)) = (t : ℂ) * u := by
      dsimp only [ζH, UpperHalfPlane.coe_mk]
      have h1tu : 1 - (t : ℂ) * u ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
        have := congrArg norm h0; rw [norm_one] at this
        exact (mem_ball_zero_iff.mp htu_ball).ne this.symm
      have hden : I * (1 + (t : ℂ) * u) / (1 - (t : ℂ) * u) + I ≠ 0 :=
        TauCeti.add_I_ne_zero_of_im_nonneg ((hcay_mem u hu)).le
      field_simp [h1tu, hden]; ring
    have hc2 : (((UpperHalfPlane.I : ℂ) - I) / ((UpperHalfPlane.I : ℂ) + I)) = 0 := by simp
    rw [hc1, hc2, TauCeti.hyperbolicDist_zero_right]
    have hnorm_lt : ‖(t : ℂ) * u‖ < t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact mul_lt_of_lt_one_right ht_pos (mem_ball_zero_iff.mp hu)
    have hlt_tan : Real.artanh ‖(t : ℂ) * u‖ < Real.artanh t :=
      (Real.artanh_lt_artanh_iff ⟨by linarith [norm_nonneg ((t : ℂ) * u)],
        hnorm_lt.trans ht_lt1⟩ ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).mpr hnorm_lt
    have hart : Real.artanh t = R / 2 := Real.artanh_tanh (R / 2)
    linarith
  have hγ_inj : InjOn γ (ball 0 1) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have cim : (c.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.im_pos.ne'
    have heq1 : I * (1 + (t : ℂ) * u₁) / (1 - (t : ℂ) * u₁) =
        I * (1 + (t : ℂ) * u₂) / (1 - (t : ℂ) * u₂) :=
      mul_left_cancel₀ cim (add_left_cancel heq)
    have htu1 : (t : ℂ) * u₁ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      nlinarith [mem_ball_zero_iff.mp hu₁]
    have htu2 : (t : ℂ) * u₂ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      nlinarith [mem_ball_zero_iff.mp hu₂]
    have hinj_cay := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.injOn htu1 htu2 heq1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne') hinj_cay
  have hpre : ∀ w (hw : w ∈ uhpBall c R), ∃ z ∈ ball (0 : ℂ) 1,
      γ z = w ∧ ‖z‖ = Real.tanh (dist (⟨w, (mem_uhpBall_iff.mp hw).1⟩ : ℍ) c / 2) /
        Real.tanh (R / 2) :=
    fun w hw ↦ uhpBall_preimage_cayley c ht_pos rfl (fun _ ↦ rfl) hw
  have hγ_surj : SurjOn γ (ball 0 1) (uhpBall c R) := fun w hw ↦ by
    obtain ⟨z, hz, hzw, _⟩ := hpre w hw
    exact ⟨z, hz, hzw⟩
  have hγ_zero : γ 0 = (c : ℂ) := by
    dsimp only [γ]
    simp only [mul_zero, add_zero, sub_zero, div_one, mul_one]
    exact Complex.re_add_im (c : ℂ)
  exact ⟨γ, hγ_diff, ⟨hγ_maps, hγ_inj, hγ_surj⟩, hγ_zero, hpre⟩

/-- Uniform Koebe distortion and `1/4`-covering bounds for any injective holomorphic map
`f : ball 0 1 → ℂ` normalized at two points `f 0 = 0`, `f z₁ = 1`. -/
theorem koebe_bounds_of_injOn_ball_zero_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hinj : InjOn f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) {z₁ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₁0 : z₁ ≠ 0) (hfz₁ : f z₁ = 1) :
    (1 - ‖z₁‖) ^ 2 / ‖z₁‖ ≤ ‖deriv f 0‖ ∧
      ‖deriv f 0‖ ≤ (1 + ‖z₁‖) ^ 2 / ‖z₁‖ ∧
      (∀ u ∈ ball (0 : ℂ) 1,
        ‖f u‖ ≤ ((1 + ‖z₁‖) ^ 2 / ‖z₁‖) * (‖u‖ / (1 - ‖u‖) ^ 2)) ∧
      ball (0 : ℂ) ((1 / 4 : ℝ) * ((1 - ‖z₁‖) ^ 2 / ‖z₁‖)) ⊆ f '' ball (0 : ℂ) 1 := by
  have hd0 : deriv f 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj (mem_ball_self one_pos)
  have hd0_pos : 0 < ‖deriv f 0‖ := norm_pos_iff.mpr hd0
  let g : ℂ → ℂ := fun u ↦ f u / deriv f 0
  have hg_sch : IsSchlicht g := by
    rw [isSchlicht_iff]
    refine ⟨hf.div_const _, fun u₁ hu₁ u₂ hu₂ heq ↦ hinj hu₁ hu₂ ?_, by simp [g, hf0], ?_⟩
    · exact (div_eq_div_iff hd0 hd0).mp heq |> fun h ↦
        mul_right_cancel₀ hd0 h
    · have hd : HasDerivAt g (deriv f 0 / deriv f 0) 0 :=
        ((hf.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt).div_const _
      rw [div_self hd0] at hd
      exact hd.deriv
  obtain ⟨hg1_lo, hg1_hi⟩ := norm_bounds_of_isSchlicht hg_sch hz₁
  have hg1_norm : ‖g z₁‖ = (‖deriv f 0‖)⁻¹ := by
    simp [g, hfz₁]
  have hz₁_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁0
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have h1mz_pos : 0 < 1 - ‖z₁‖ := sub_pos.mpr hz₁_lt
  have h1pz_pos : 0 < 1 + ‖z₁‖ := by positivity
  rw [hg1_norm] at hg1_lo hg1_hi
  have hlo : (1 - ‖z₁‖) ^ 2 / ‖z₁‖ ≤ ‖deriv f 0‖ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hd0_pos (pow_pos h1mz_pos 2)] at hg1_hi
    rw [div_le_iff₀ hz₁_pos]
    linarith
  have hhi : ‖deriv f 0‖ ≤ (1 + ‖z₁‖) ^ 2 / ‖z₁‖ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hd0_pos] at hg1_lo
    rw [le_div_iff₀ hz₁_pos]
    linarith
  have hgrowth : ∀ u ∈ ball (0 : ℂ) 1,
      ‖f u‖ ≤ ((1 + ‖z₁‖) ^ 2 / ‖z₁‖) * (‖u‖ / (1 - ‖u‖) ^ 2) := fun u hu ↦ by
    have hgu := (norm_bounds_of_isSchlicht hg_sch hu).2
    have hfu : ‖f u‖ = ‖deriv f 0‖ * ‖g u‖ := by
      dsimp only [g]
      rw [norm_div, mul_div_cancel₀ _ hd0_pos.ne']
    rw [hfu]
    exact mul_le_mul hhi hgu (norm_nonneg _) (by positivity)
  have hkoebe : ball (0 : ℂ) ((1 / 4 : ℝ) * ((1 - ‖z₁‖) ^ 2 / ‖z₁‖)) ⊆ f '' ball (0 : ℂ) 1 := by
    intro w hw
    have hsub_ball : w / deriv f 0 ∈ ball (0 : ℂ) (1 / 4) := by
      rw [mem_ball_zero_iff, norm_div]
      rw [mem_ball_zero_iff] at hw
      have h1 : ‖w‖ < (1 / 4 : ℝ) * ‖deriv f 0‖ :=
        hw.trans_le (mul_le_mul_of_nonneg_left hlo (by norm_num))
      exact (div_lt_iff₀ hd0_pos).mpr h1
    obtain ⟨u, hu, hgu⟩ := ball_one_fourth_subset_image_of_isSchlicht hg_sch hsub_ball
    refine ⟨u, hu, ?_⟩
    dsimp only [g] at hgu
    exact div_left_inj₀ hd0 |>.mp hgu
  exact ⟨hlo, hhi, hgrowth, hkoebe⟩

/-! ### Section 4: Shared Normal-Family, Positivity, and Rouché Covering Helpers -/

/-- Any holomorphic map on `UpperHalfPlane.upperHalfPlaneSet` with `0 ≤ (F w).im` everywhere and `0
< (F z₀).im` at one
point `z₀ ∈ UpperHalfPlane.upperHalfPlaneSet` satisfies `MapsTo F UpperHalfPlane.upperHalfPlaneSet
UpperHalfPlane.upperHalfPlaneSet`. -/
theorem mapsTo_upperHalfPlaneSet_of_im_nonneg_of_exists_im_pos {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hnn : ∀ w ∈ upperHalfPlaneSet, 0 ≤ (F w).im)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (hpos : 0 < (F z₀).im) :
    MapsTo F upperHalfPlaneSet upperHalfPlaneSet := fun w hw ↦ by
  refine ((hnn w hw).lt_of_ne' fun him0 ↦ ?_)
  let E : ℂ → ℂ := fun u ↦ Complex.exp (I * F u)
  have hE_diff : DifferentiableOn ℂ E upperHalfPlaneSet := (hF.const_mul I).cexp
  have hEw : ‖E w‖ = 1 := by
    rw [show E w = Complex.exp (I * F w) from rfl, Complex.norm_exp]
    have hre : (I * F w).re = -(F w).im := by simp [Complex.mul_re]
    rw [hre, him0, neg_zero, Real.exp_zero]
  have hE_max : IsMaxOn (norm ∘ E) upperHalfPlaneSet w := fun u hu ↦ by
    change ‖E u‖ ≤ ‖E w‖
    rw [hEw, show E u = Complex.exp (I * F u) from rfl, Complex.norm_exp]
    have hre : (I * F u).re = -(F u).im := by simp [Complex.mul_re]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by linarith [hnn u hu])
  have hE_const := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected
    UpperHalfPlane.isOpen_upperHalfPlaneSet hE_diff hw hE_max
  have hEz₀ : ‖E z₀‖ = 1 := by simpa [hE_const hz₀] using hEw
  rw [show E z₀ = Complex.exp (I * F z₀) from rfl, Complex.norm_exp] at hEz₀
  have hre0 : (I * F z₀).re = -(F z₀).im := by simp [Complex.mul_re]
  rw [hre0, Real.exp_eq_one_iff] at hEz₀
  linarith

/-- Montel subsequence uniqueness principle: if `F` is locally bounded and holomorphic on open `Ω`
and every locally uniformly convergent subsequence converges to `F_lim` on `Ω`, then the full
sequence `F` converges locally uniformly to `F_lim` on `Ω`. -/
theorem tendstoLocallyUniformlyOn_of_subseq_unique_limit {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℕ → ℂ → ℂ} {F_lim : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) Ω)
    (hb : TauCeti.IsLocallyBoundedOn F Ω)
    (huniq : ∀ (ψ : ℕ → ℕ) (G : ℂ → ℂ), StrictMono ψ →
      TendstoLocallyUniformlyOn (fun k ↦ F (ψ k)) G atTop Ω → EqOn G F_lim Ω) :
    TendstoLocallyUniformlyOn F F_lim atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
  intro K hKΩ hKc
  by_contra hnot
  rw [Metric.tendstoUniformlyOn_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ_wit⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ρ, G, hρ_mono, -, hG_conv⟩ := TauCeti.montel hΩ (fun k ↦ hF (ψ k)) (hb.comp ψ)
  have hG_eq : EqOn G F_lim Ω :=
    huniq (ψ ∘ ρ) G (hψ_mono.comp hρ_mono) hG_conv
  have hG_unif : TendstoUniformlyOn (fun k ↦ F (ψ (ρ k))) G atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc).mp (hG_conv.mono hKΩ)
  have hF_unif : TendstoUniformlyOn (fun k ↦ F (ψ (ρ k))) F_lim atTop K :=
    hG_unif.congr_right fun w hw ↦ hG_eq (hKΩ hw)
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hF_unif ε hε).exists
  obtain ⟨w, hw, hdist⟩ := hψ_wit (ρ k)
  exact absurd (hk w hw) (not_lt.mpr hdist)

/-- Iterated composition convergence for locally uniformly convergent holomorphic self-maps of open
`Ω`. -/
theorem iterate_tendsto_of_tendstoLocallyUniformlyOn {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℕ → ℂ → ℂ} {F_lim : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) Ω)
    (hconv : TendstoLocallyUniformlyOn F F_lim atTop Ω) (hmaps : MapsTo F_lim Ω Ω)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {x : ℕ → ℂ} {x₀ : ℂ} (hx₀ : x₀ ∈ Ω)
    (hx : Tendsto x atTop (𝓝 x₀)) (m : ℕ) :
    Tendsto (fun k ↦ (F (ψ k))^[m] (x k)) atTop (𝓝 (F_lim^[m] x₀)) := by
  induction m generalizing x x₀ with
  | zero => simpa using hx
  | succ m ih =>
    have hit_eq : ∀ k, (F (ψ k))^[m + 1] (x k) = F (ψ k) ((F (ψ k))^[m] (x k)) := fun k ↦
      Function.iterate_succ_apply' _ _ _
    simp_rw [hit_eq]
    rw [Function.iterate_succ_apply']
    exact tendsto_comp_of_tendstoLocallyUniformlyOn hΩ hF hconv hψ (hmaps.iterate m hx₀)
      (ih hx₀ hx)

/-- **Rouché covering under locally uniform convergence to `id`**: if holomorphic maps `F n` on
open `U` converge locally uniformly to `id` on `U`, and `K ⊆ U` is compact, then `K ⊆ F n '' U`
eventually. -/
theorem subset_image_of_tendstoLocallyUniformlyOn_id {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hconv : TendstoLocallyUniformlyOn F id atTop U)
    {K : Set ℂ} (hKc : IsCompact K) (hKU : K ⊆ U) :
    ∀ᶠ n in atTop, K ⊆ F n '' U := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hKc.exists_cthickening_subset_open hU hKU
  let K' : Set ℂ := Metric.cthickening δ K
  have hK'c : IsCompact K' := hKc.cthickening
  have hunif : TendstoUniformlyOn F id atTop K' :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK'c).mp (hconv.mono hδ_sub)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif δ hδ_pos] with n hn
  intro z hz
  have hcl_sub : closedBall z δ ⊆ U :=
    (Metric.closedBall_subset_cthickening hz δ).trans hδ_sub
  have hf_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ w - z) (closedBall z δ) :=
    analyticOnNhd_id.sub analyticOnNhd_const
  have hg_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ F n w - z) (closedBall z δ) :=
    ((hF n).analyticOnNhd hU |>.mono hcl_sub).sub analyticOnNhd_const
  have hsph : ∀ w ∈ sphere z δ, ‖(w - z) - (F n w - z)‖ < ‖w - z‖ := fun w hw ↦ by
    have hwK' : w ∈ K' :=
      Metric.closedBall_subset_cthickening hz δ (sphere_subset_closedBall hw)
    have hd := hn w hwK'
    rw [id_eq, Complex.dist_eq] at hd
    simpa [mem_sphere_iff_norm.mp hw, sub_sub_sub_cancel_right] using hd
  have hzero : ∃ w ∈ ball z δ, w - z = 0 := ⟨z, mem_ball_self hδ_pos, sub_self z⟩
  obtain ⟨w, hw, hw_eq⟩ :=
    (TauCeti.rouche_exists_eq_zero_iff hf_an hg_an hsph).mp hzero
  exact ⟨w, hcl_sub (ball_subset_closedBall hw), sub_eq_zero.mp hw_eq⟩

/-- **Gluing local right-inverses into a fundamental set**: given a holomorphic semiconjugacy
`σ : UpperHalfPlane.upperHalfPlaneSet → ℂ` intertwining `h` with `T`, a simply connected
`T`-invariant model domain `W`, and
compatible local chart pairs `(B m k, U m k)` on which `σ` is injective and covers `B m k`, the
glued holomorphic right-inverse `φ : W → UpperHalfPlane.upperHalfPlaneSet` has image `φ '' W`
forming a fundamental set for
`h` in `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem exists_isFundamentalSet_of_chartFamily {h σ T : ℂ → ℂ} {W : Set ℂ}
    (hσ_diff : DifferentiableOn ℂ σ upperHalfPlaneSet)
    (hsemi : ∀ w ∈ upperHalfPlaneSet, σ (h w) = T (σ w))
    (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_sc : IsSimplyConnected W)
    (hT_maps : MapsTo T W W) (hT_inj : InjOn T W)
    (B U : ℕ → ℕ → Set ℂ) (N_big : ℕ → ℕ)
    (hB_open : ∀ m k, IsOpen (B m k))
    (hU_open : ∀ m k, IsOpen (U m k))
    (hU_sub : ∀ m k, U m k ⊆ upperHalfPlaneSet)
    (hU_maps : ∀ m k, MapsTo h (U m k) (U (m + 1) k))
    (hB_maps : ∀ m k, MapsTo T (B m k) (B (m + 1) k))
    (hσ_inj : ∀ m k, N_big k ≤ m → InjOn σ (U m k))
    (hB_cov : ∀ m k, N_big k ≤ m → B m k ⊆ σ '' U m k)
    (hcompat : ∀ m₁ k₁ m₂ k₂, N_big k₁ ≤ m₁ → N_big k₂ ≤ m₂ →
      ∀ u₁ ∈ U m₁ k₁, ∀ u₂ ∈ U m₂ k₂,
        σ u₁ ∈ B m₁ k₁ → σ u₂ ∈ B m₂ k₂ → σ u₁ = σ u₂ → u₁ = u₂)
    (hW_cov : ∀ ζ ∈ W, ∃ m k : ℕ, N_big k ≤ m ∧ ζ ∈ B m k)
    (habs : ∀ K : Set ℂ, IsCompact K → K ⊆ upperHalfPlaneSet →
      ∃ n k : ℕ, N_big k ≤ n ∧ MapsTo (σ ∘ h^[n]) K (W ∩ B n k) ∧ MapsTo (h^[n]) K (U n k)) :
    ∃ V : Set ℂ, IsFundamentalSet h upperHalfPlaneSet V := by
  classical
  let φ : ℂ → ℂ := fun ζ ↦
    if hζ : ∃ m k : ℕ, N_big k ≤ m ∧ ζ ∈ B m k then
      let m := Classical.choose hζ
      let k := Classical.choose (Classical.choose_spec hζ)
      Function.invFunOn σ (U m k) ζ
    else 0
  have hφ_eq : ∀ {m k : ℕ} {ζ : ℂ}, N_big k ≤ m → ζ ∈ B m k →
      φ ζ = Function.invFunOn σ (U m k) ζ := by
    intro m k ζ hm hζB
    have hex : ∃ m' k' : ℕ, N_big k' ≤ m' ∧ ζ ∈ B m' k' := ⟨m, k, hm, hζB⟩
    dsimp only [φ]
    simp only [hex, ↓reduceDIte]
    set m' := Classical.choose hex
    set k' := Classical.choose (Classical.choose_spec hex)
    obtain ⟨hm', hζB'⟩ := Classical.choose_spec (Classical.choose_spec hex)
    have hmem₁ : Function.invFunOn σ (U m' k') ζ ∈ U m' k' :=
      Function.invFunOn_mem (hB_cov m' k' hm' hζB')
    have hmem₂ : Function.invFunOn σ (U m k) ζ ∈ U m k :=
      Function.invFunOn_mem (hB_cov m k hm hζB)
    have heq₁ : σ (Function.invFunOn σ (U m' k') ζ) = ζ :=
      Function.invFunOn_eq (hB_cov m' k' hm' hζB')
    have heq₂ : σ (Function.invFunOn σ (U m k) ζ) = ζ :=
      Function.invFunOn_eq (hB_cov m k hm hζB)
    exact hcompat m' k' m k hm' hm _ hmem₁ _ hmem₂ (heq₁.symm ▸ hζB') (heq₂.symm ▸ hζB)
      (heq₁.trans heq₂.symm)
  have hφ_maps : MapsTo φ W upperHalfPlaneSet := fun ζ hζ ↦ by
    obtain ⟨m, k, hm, hζB⟩ := hW_cov ζ hζ
    rw [hφ_eq hm hζB]
    exact hU_sub m k (Function.invFunOn_mem (hB_cov m k hm hζB))
  have hφ_right : ∀ ζ ∈ W, σ (φ ζ) = ζ := fun ζ hζ ↦ by
    obtain ⟨m, k, hm, hζB⟩ := hW_cov ζ hζ
    rw [hφ_eq hm hζB]
    exact Function.invFunOn_eq (hB_cov m k hm hζB)
  have hφ_inj : InjOn φ W := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ by
    rw [← hφ_right ζ₁ hζ₁, ← hφ_right ζ₂ hζ₂, heq]
  have hφ_diff : DifferentiableOn ℂ φ W := fun ζ₀ hζ₀ ↦ by
    obtain ⟨m, k, hm, hζB⟩ := hW_cov ζ₀ hζ₀
    have hinv_diff : DifferentiableOn ℂ (Function.invFunOn σ (U m k)) (σ '' U m k) :=
      DifferentiableOn.invFunOn (hσ_diff.mono (hU_sub m k)) (hU_open m k) (hσ_inj m k hm)
    have hda : DifferentiableAt ℂ (Function.invFunOn σ (U m k)) ζ₀ :=
      (hinv_diff.mono (hB_cov m k hm)).differentiableAt ((hB_open m k).mem_nhds hζB)
    exact (hda.congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hB_open m k).mem_nhds hζB) fun ζ hζ ↦
        hφ_eq hm hζ)).differentiableWithinAt
  have hφ_semi : ∀ ζ ∈ W, h (φ ζ) = φ (T ζ) := fun ζ hζ ↦ by
    obtain ⟨m, k, hm, hζB⟩ := hW_cov ζ hζ
    have hm1 : N_big k ≤ m + 1 := hm.trans (Nat.le_succ m)
    have hφ_mem : φ ζ ∈ U m k := by
      rw [hφ_eq hm hζB]
      exact Function.invFunOn_mem (hB_cov m k hm hζB)
    have hh_mem : h (φ ζ) ∈ U (m + 1) k := hU_maps m k hφ_mem
    have hT_mem : T ζ ∈ B (m + 1) k := hB_maps m k hζB
    have hφT_mem : φ (T ζ) ∈ U (m + 1) k := by
      rw [hφ_eq hm1 hT_mem]
      exact Function.invFunOn_mem (hB_cov (m + 1) k hm1 hT_mem)
    have hσ_eq : σ (h (φ ζ)) = σ (φ (T ζ)) := by
      rw [hsemi _ (hU_sub m k hφ_mem), hφ_right ζ hζ, hφ_right (T ζ) (hT_maps hζ)]
    exact hσ_inj (m + 1) k hm1 hh_mem hφT_mem hσ_eq
  refine ⟨φ '' W, ?_⟩
  rw [isFundamentalSet_iff, isAbsorbingDomain_iff]
  refine ⟨⟨TauCeti.isOpen_image_of_differentiableOn_of_injOn hW_open hφ_diff hφ_inj,
      hW_conn.image φ hφ_diff.continuousOn, hφ_maps.image_subset, ?_, ?_⟩,
      TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hW_open hW_sc hφ_diff hφ_inj,
      ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    rw [hφ_semi ζ hζ]
    exact mem_image_of_mem φ (hT_maps hζ)
  · intro K hKc hKsub
    obtain ⟨n, k, hn, hσK, hUK⟩ := habs K hKc hKsub
    refine ⟨n, fun w hw ↦ ?_⟩
    have hζW : σ (h^[n] w) ∈ W := (hσK hw).1
    have hζB : σ (h^[n] w) ∈ B n k := (hσK hw).2
    have hφ_mem : φ (σ (h^[n] w)) ∈ U n k := by
      rw [hφ_eq hn hζB]
      exact Function.invFunOn_mem (hB_cov n k hn hζB)
    have hσ_eq : σ (φ (σ (h^[n] w))) = σ (h^[n] w) := hφ_right _ hζW
    have hpt_eq : φ (σ (h^[n] w)) = h^[n] w := hσ_inj n k hn hφ_mem (hUK hw) hσ_eq
    exact ⟨σ (h^[n] w), hζW, hpt_eq⟩
  · rintro _ ⟨ζ₁, hζ₁, rfl⟩ _ ⟨ζ₂, hζ₂, rfl⟩ heq
    rw [hφ_semi ζ₁ hζ₁, hφ_semi ζ₂ hζ₂] at heq
    have hT_eq : T ζ₁ = T ζ₂ := hφ_inj (hT_maps hζ₁) (hT_maps hζ₂) heq
    rw [hT_inj hζ₁ hζ₂ hT_eq]

end Complex
