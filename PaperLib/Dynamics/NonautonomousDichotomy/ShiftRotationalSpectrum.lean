module

public import PaperLib.Dynamics.NonautonomousDichotomy.WeightedShiftSpace

/-!
# Rotational Gauge Symmetry of Complexified Shift Spectra

Real-complex resolvent bridge on `TauCeti.Complexification` and unit-circle coordinate gauge
symmetry `(U_w z)_n = w^{-n} z_n` establishing rotational invariance of the complexified spectrum of
the weighted shift operator `seqShiftCLE S B hB` on `BoundedSeqSpace S`.

## Main declarations

* `Dynamics.isUnit_complexify_iff`, `Dynamics.ofReal_mem_spectrum_complexify_iff`: real-complex
  resolvent bridge equating invertibility of `r - T` on a real normed space `Y` with invertibility
  of `(r : ℂ) - T_ℂ` on `TauCeti.Complexification Y`.
* `Dynamics.zero_notMem_spectrum_complexify_seqShiftCLE`: `0` does not belong to the complexified
  spectrum of `seqShiftCLE S B hB`.
* `Dynamics.phaseGaugeCLE`, `Dynamics.complexify_seqShiftCLE_comp_phaseGaugeCLE`,
  `Dynamics.mem_spectrum_complexify_seqShiftCLE_iff_norm`: unit-circle coordinate gauge equivalence
  `(U_w z)_n = w^{-n} z_n` intertwining `B^*_ℂ` with `w • B^*_ℂ`, and rotational invariance of
  `spectrum ℂ (seqShiftCLE S B hB : ...).complexify`.

## References

* Lucas Backes, Davor Dragicevic, Wenmeng Zhang, *Smooth linearization of nonautonomous dynamics
  under polynomial behaviour*, arXiv:2210.04804 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Set TauCeti TauCeti.Complexification
open scoped Topology NNReal

/-! ### Real-complex resolvent bridge and rotational gauge symmetry -/

section ResolventBridge

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma isUnit_coe_cle {𝕜 Z : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (e : Z ≃L[𝕜] Z) : IsUnit (e : Z →L[𝕜] Z) :=
  ⟨⟨(e : Z →L[𝕜] Z), (e.symm : Z →L[𝕜] Z), by ext x; simp, by ext x; simp⟩, rfl⟩

/-- A bounded real endomorphism `S_op : Y →L[ℝ] Y` is a unit if and only if its complexification
`S_op.complexify` is a unit in `Complexification Y →L[ℂ] Complexification Y`. -/
theorem isUnit_complexify_iff (S_op : Y →L[ℝ] Y) :
    IsUnit S_op.complexify ↔ IsUnit S_op := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h
    let Q : Complexification Y →L[ℂ] Complexification Y := ↑u⁻¹
    have hSQ : S_op.complexify.comp Q = 1 := by change S_op.complexify * Q = 1; rw [← hu, u.mul_inv]
    have hQS : Q.comp S_op.complexify = 1 := by change Q * S_op.complexify = 1; rw [← hu, u.inv_mul]
    let R : Y →L[ℝ] Y :=
      (reCLM Y).comp ((Q.restrictScalars ℝ).comp (ofRealLI Y).toContinuousLinearMap)
    refine ⟨⟨S_op, R, ?_, ?_⟩, rfl⟩
    · ext y
      have hy := congrArg re (DFunLike.congr_fun hSQ (ofReal y))
      simpa [R] using hy
    · ext y
      have hy := congrArg re (DFunLike.congr_fun hQS (ofReal y))
      simpa [R, ← ContinuousLinearMap.complexify_ofReal] using hy
  · simpa using h.map (ContinuousLinearMap.complexifyAlgHom Y)

/-- Real-complex resolvent bridge: for `T : Y →L[ℝ] Y` and `r : ℝ`, `(r : ℂ)` lies in the complex
spectrum of `T.complexify` iff `algebraMap ℝ (Y →L[ℝ] Y) r - T` is not invertible on `Y`. -/
theorem ofReal_mem_spectrum_complexify_iff (T : Y →L[ℝ] Y) (r : ℝ) :
    (r : ℂ) ∈ spectrum ℂ T.complexify ↔ ¬ IsUnit (algebraMap ℝ (Y →L[ℝ] Y) r - T) := by
  rw [spectrum.mem_iff]
  have halg : algebraMap ℂ (Complexification Y →L[ℂ] Complexification Y) (r : ℂ) - T.complexify =
      (algebraMap ℝ (Y →L[ℝ] Y) r - T).complexify := by
    have hmap := map_sub (ContinuousLinearMap.complexifyAlgHom Y) (algebraMap ℝ _ r) T
    rw [AlgHom.commutes] at hmap
    simpa [Algebra.algebraMap_eq_smul_one, Complex.coe_smul] using hmap.symm
  rw [halg, isUnit_complexify_iff]

end ResolventBridge

section RotationalSymmetry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `0` is not in the complex spectrum of `(seqShiftCLE S B hB : ...).complexify` since
`seqShiftCLE` is a continuous linear equivalence. -/
theorem zero_notMem_spectrum_complexify_seqShiftCLE (S : ℤ → ModuleNorm ℝ X)
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) :
    (0 : ℂ) ∉ spectrum ℂ
      (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S).complexify := by
  rw [spectrum.zero_mem_iff, not_not, ← ContinuousLinearEquiv.toContinuousLinearMap_complexify]
  exact isUnit_coe_cle (seqShiftCLE S B hB).complexify

private def fiberAt {S : ℤ → ModuleNorm ℝ X} (z : Complexification (BoundedSeqSpace S))
    (n : ℤ) : Complexification X := ⟨z.re n, z.im n⟩

private lemma ext_fiberAt {S : ℤ → ModuleNorm ℝ X} {z₁ z₂ : Complexification (BoundedSeqSpace S)}
    (h : ∀ n : ℤ, fiberAt z₁ n = fiberAt z₂ n) : z₁ = z₂ :=
  Complexification.ext (BoundedSeqSpace.ext_apply fun n ↦ congrArg re (h n))
    (BoundedSeqSpace.ext_apply fun n ↦ congrArg im (h n))

private lemma fiberAt_add {S : ℤ → ModuleNorm ℝ X} (z₁ z₂ : Complexification (BoundedSeqSpace S))
    (n : ℤ) : fiberAt (z₁ + z₂) n = fiberAt z₁ n + fiberAt z₂ n := by ext <;> rfl

private lemma fiberAt_smul {S : ℤ → ModuleNorm ℝ X} (c : ℂ)
    (z : Complexification (BoundedSeqSpace S)) (n : ℤ) :
    fiberAt (c • z) n = c • fiberAt z n := by ext <;> rfl

private lemma phaseGauge_re_le (S : ℤ → ModuleNorm ℝ X) {w : ℂ} (hw : ‖w‖ = 1)
    (z : Complexification (BoundedSeqSpace S)) (n : ℤ) :
    S n ((w ^ (-n)).re • z.re n - (w ^ (-n)).im • z.im n) ≤ ‖z.re‖ + ‖z.im‖ := by
  have hwn : ‖w ^ (-n)‖ = 1 := by rw [norm_zpow, hw, one_zpow]
  have hre : |(w ^ (-n)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hwn
  have him : |(w ^ (-n)).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq hwn
  calc S n ((w ^ (-n)).re • z.re n - (w ^ (-n)).im • z.im n)
      ≤ S n ((w ^ (-n)).re • z.re n) + S n ((w ^ (-n)).im • z.im n) := (S n).apply_sub_le _ _
    _ = |(w ^ (-n)).re| * S n (z.re n) + |(w ^ (-n)).im| * S n (z.im n) := by
        rw [(S n).apply_smul, (S n).apply_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖z.re‖ + 1 * ‖z.im‖ := add_le_add
        (mul_le_mul hre (BoundedSeqSpace.apply_norm_le z.re n) ((S n).apply_nonneg _) zero_le_one)
        (mul_le_mul him (BoundedSeqSpace.apply_norm_le z.im n) ((S n).apply_nonneg _) zero_le_one)
    _ = ‖z.re‖ + ‖z.im‖ := by ring

private lemma phaseGauge_im_le (S : ℤ → ModuleNorm ℝ X) {w : ℂ} (hw : ‖w‖ = 1)
    (z : Complexification (BoundedSeqSpace S)) (n : ℤ) :
    S n ((w ^ (-n)).im • z.re n + (w ^ (-n)).re • z.im n) ≤ ‖z.re‖ + ‖z.im‖ := by
  have hwn : ‖w ^ (-n)‖ = 1 := by rw [norm_zpow, hw, one_zpow]
  have hre : |(w ^ (-n)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hwn
  have him : |(w ^ (-n)).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq hwn
  calc S n ((w ^ (-n)).im • z.re n + (w ^ (-n)).re • z.im n)
      ≤ S n ((w ^ (-n)).im • z.re n) + S n ((w ^ (-n)).re • z.im n) := (S n).apply_add_le _ _
    _ = |(w ^ (-n)).im| * S n (z.re n) + |(w ^ (-n)).re| * S n (z.im n) := by
        rw [(S n).apply_smul, (S n).apply_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖z.re‖ + 1 * ‖z.im‖ := add_le_add
        (mul_le_mul him (BoundedSeqSpace.apply_norm_le z.re n) ((S n).apply_nonneg _) zero_le_one)
        (mul_le_mul hre (BoundedSeqSpace.apply_norm_le z.im n) ((S n).apply_nonneg _) zero_le_one)
    _ = ‖z.re‖ + ‖z.im‖ := by ring

private noncomputable def phaseGaugeCLM (S : ℤ → ModuleNorm ℝ X) (w : ℂ) (hw : ‖w‖ = 1) :
    Complexification (BoundedSeqSpace S) →L[ℂ] Complexification (BoundedSeqSpace S) :=
  let raw (z : Complexification (BoundedSeqSpace S)) : Complexification (BoundedSeqSpace S) :=
    ⟨⟨fun n ↦ (w ^ (-n)).re • z.re n - (w ^ (-n)).im • z.im n,
        ‖z.re‖ + ‖z.im‖, phaseGauge_re_le S hw z⟩,
     ⟨fun n ↦ (w ^ (-n)).im • z.re n + (w ^ (-n)).re • z.im n,
        ‖z.re‖ + ‖z.im‖, phaseGauge_im_le S hw z⟩⟩
  have hfib : ∀ z n, fiberAt (raw z) n = (w ^ (-n)) • fiberAt z n := fun _ _ ↦ by ext <;> rfl
  LinearMap.mkContinuous
    { toFun := raw
      map_add' := fun z₁ z₂ ↦ ext_fiberAt fun n ↦ by
        rw [hfib, fiberAt_add, smul_add, fiberAt_add, hfib, hfib]
      map_smul' := fun c z ↦ ext_fiberAt fun n ↦ by
        rw [hfib, fiberAt_smul, RingHom.id_apply, fiberAt_smul, hfib, smul_comm] }
    4 fun z ↦ by
      have h2z : ‖z.re‖ + ‖z.im‖ ≤ 2 * ‖z‖ := by
        linarith [norm_re_le z, norm_im_le z]
      have hre_norm : ‖(raw z).re‖ ≤ 2 * ‖z‖ :=
        (BoundedSeqSpace.norm_le_iff (by positivity)).mpr fun n ↦
          (phaseGauge_re_le S hw z n).trans h2z
      have him_norm : ‖(raw z).im‖ ≤ 2 * ‖z‖ :=
        (BoundedSeqSpace.norm_le_iff (by positivity)).mpr fun n ↦
          (phaseGauge_im_le S hw z n).trans h2z
      calc ‖raw z‖ ≤ ‖(raw z).re‖ + ‖(raw z).im‖ := norm_le_norm_re_add_norm_im _
        _ ≤ 2 * ‖z‖ + 2 * ‖z‖ := add_le_add hre_norm him_norm
        _ = 4 * ‖z‖ := by ring

/-- Unit-circle coordinate gauge equivalence on `Complexification (BoundedSeqSpace S)` multiplying
coordinate `n : ℤ` by `w ^ (-n)` for `w : ℂ` with `‖w‖ = 1`. -/
noncomputable def phaseGaugeCLE (S : ℤ → ModuleNorm ℝ X) (w : ℂ) (hw : ‖w‖ = 1) :
    Complexification (BoundedSeqSpace S) ≃L[ℂ] Complexification (BoundedSeqSpace S) :=
  have hw_inv : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw, inv_one]
  have hw_ne : w ≠ 0 := by intro h0; simp [h0] at hw
  ContinuousLinearEquiv.ofContinuousLinearMap (phaseGaugeCLM S w hw) (phaseGaugeCLM S w⁻¹ hw_inv)
    (ContinuousLinearMap.ext fun z ↦ ext_fiberAt fun n ↦ by
      change (w ^ (-n)) • ((w⁻¹ ^ (-n)) • fiberAt z n) = fiberAt z n
      rw [smul_smul, ← mul_zpow, mul_inv_cancel₀ hw_ne, one_zpow, one_smul])
    (ContinuousLinearMap.ext fun z ↦ ext_fiberAt fun n ↦ by
      change (w⁻¹ ^ (-n)) • ((w ^ (-n)) • fiberAt z n) = fiberAt z n
      rw [smul_smul, ← mul_zpow, inv_mul_cancel₀ hw_ne, one_zpow, one_smul])

/-- Real part of `phaseGaugeCLE S w hw z` at coordinate `n : ℤ`. -/
@[simp, grind =] lemma phaseGaugeCLE_apply_re (S : ℤ → ModuleNorm ℝ X) (w : ℂ) (hw : ‖w‖ = 1)
    (z : Complexification (BoundedSeqSpace S)) (n : ℤ) :
    (phaseGaugeCLE S w hw z).re n = (w ^ (-n)).re • z.re n - (w ^ (-n)).im • z.im n := by rfl

/-- Imaginary part of `phaseGaugeCLE S w hw z` at coordinate `n : ℤ`. -/
@[simp, grind =] lemma phaseGaugeCLE_apply_im (S : ℤ → ModuleNorm ℝ X) (w : ℂ) (hw : ‖w‖ = 1)
    (z : Complexification (BoundedSeqSpace S)) (n : ℤ) :
    (phaseGaugeCLE S w hw z).im n = (w ^ (-n)).im • z.re n + (w ^ (-n)).re • z.im n := by rfl

/-- Inverse of `phaseGaugeCLE S w hw` is `phaseGaugeCLE S w⁻¹ _`. -/
@[simp] lemma phaseGaugeCLE_symm (S : ℤ → ModuleNorm ℝ X) (w : ℂ) (hw : ‖w‖ = 1) :
    (phaseGaugeCLE S w hw).symm = phaseGaugeCLE S w⁻¹ (by rw [norm_inv, hw, inv_one]) := by
  have hw_ne : w ≠ 0 := by intro h0; simp [h0] at hw
  refine ContinuousLinearEquiv.ext (funext fun z ↦ ?_)
  refine (phaseGaugeCLE S w hw).injective ?_
  rw [(phaseGaugeCLE S w hw).apply_symm_apply]
  refine ext_fiberAt fun n ↦ ?_
  have hg : ∀ (u : ℂ) (hu : ‖u‖ = 1) (y : Complexification (BoundedSeqSpace S)),
      fiberAt (phaseGaugeCLE S u hu y) n = (u ^ (-n)) • fiberAt y n := fun _ _ _ ↦ by
    ext <;> simp [fiberAt]
  rw [hg, hg, smul_smul, ← mul_zpow, mul_inv_cancel₀ hw_ne, one_zpow, one_smul]

/-- Gauge intertwining identity `B^*_ℂ ∘ U_w = U_w ∘ (w • B^*_ℂ)` for `‖w‖ = 1`. -/
theorem complexify_seqShiftCLE_comp_phaseGaugeCLE (S : ℤ → ModuleNorm ℝ X)
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) (w : ℂ) (hw : ‖w‖ = 1) :
    (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S).complexify ∘L
        (phaseGaugeCLE S w hw :
          Complexification (BoundedSeqSpace S) →L[ℂ] Complexification (BoundedSeqSpace S)) =
      (phaseGaugeCLE S w hw :
          Complexification (BoundedSeqSpace S) →L[ℂ] Complexification (BoundedSeqSpace S)) ∘L
        (w • (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S).complexify) := by
  have hw_ne : w ≠ 0 := by intro h0; simp [h0] at hw
  ext z : 1
  refine ext_fiberAt fun n ↦ ?_
  have hshift : ∀ u : Complexification (BoundedSeqSpace S),
      fiberAt ((seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S).complexify u) n =
        (B (n - 1) : X →L[ℝ] X).complexify (fiberAt u (n - 1)) := fun _ ↦ by
    ext <;> simp [fiberAt]
  have hgauge : ∀ (u : Complexification (BoundedSeqSpace S)) (k : ℤ),
      fiberAt (phaseGaugeCLE S w hw u) k = (w ^ (-k)) • fiberAt u k := fun _ _ ↦ by
    ext <;> simp [fiberAt]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hshift, hgauge, map_smul, show -(n - 1) = -n + 1 by omega, zpow_add_one₀ hw_ne, mul_smul,
    hgauge, smul_apply, fiberAt_smul, hshift]

/-- Rotational invariance of the complexified shift spectrum: `z` belongs to
`spectrum ℂ (seqShiftCLE S B hB : ...).complexify` if and only if `(‖z‖ : ℂ)` does. -/
theorem mem_spectrum_complexify_seqShiftCLE_iff_norm (S : ℤ → ModuleNorm ℝ X)
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) (z : ℂ) :
    z ∈ spectrum ℂ
        (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S).complexify ↔
      (‖z‖ : ℂ) ∈ spectrum ℂ
        (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S).complexify := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · let T := (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S).complexify
    have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    let w : ℂ := z / (‖z‖ : ℂ)
    have hw : ‖w‖ = 1 := by simp [w, div_self (norm_ne_zero_iff.mpr hz)]
    have hw_ne : w ≠ 0 := by intro h0; simp [h0] at hw
    have hwz : w * (‖z‖ : ℂ) = z := div_mul_cancel₀ z hnorm_ne
    let U : Complexification (BoundedSeqSpace S) →L[ℂ] Complexification (BoundedSeqSpace S) :=
      phaseGaugeCLE S w hw
    have hU : IsUnit U := isUnit_coe_cle (phaseGaugeCLE S w hw)
    have hinter : T * U = U * (w • T) := complexify_seqShiftCLE_comp_phaseGaugeCLE S B hB w hw
    have hkey : (algebraMap ℂ _ z - T) * U =
        algebraMap ℂ _ w * (U * (algebraMap ℂ _ (‖z‖ : ℂ) - T)) := by
      ext x : 1
      nth_rw 1 [← hwz]
      have hi := DFunLike.congr_fun hinter x
      simp only [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self] at hi ⊢
      rw [hi, map_smul, map_sub, map_smul, smul_sub, smul_smul]
    rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not]
    have hU_right : U * ((phaseGaugeCLE S w hw).symm : _ →L[ℂ] _) = 1 := by
      ext x : 1; exact (phaseGaugeCLE S w hw).apply_symm_apply x
    have hU_left : ((phaseGaugeCLE S w hw).symm : _ →L[ℂ] _) * U = 1 := by
      ext x : 1; exact (phaseGaugeCLE S w hw).symm_apply_apply x
    have h1 : IsUnit (algebraMap ℂ _ z - T) ↔ IsUnit ((algebraMap ℂ _ z - T) * U) :=
      ⟨fun h ↦ h.mul hU, fun h ↦ by
        have h' := h.mul (isUnit_coe_cle (phaseGaugeCLE S w hw).symm)
        rwa [mul_assoc, hU_right, mul_one] at h'⟩
    have hw_unit : IsUnit (algebraMap ℂ
        (Complexification (BoundedSeqSpace S) →L[ℂ] Complexification (BoundedSeqSpace S)) w) :=
      (Ne.isUnit hw_ne).map _
    have h2 : IsUnit (algebraMap ℂ _ w * (U * (algebraMap ℂ _ (‖z‖ : ℂ) - T))) ↔
        IsUnit (U * (algebraMap ℂ _ (‖z‖ : ℂ) - T)) :=
      ⟨fun h ↦ by
        obtain ⟨v, hv⟩ := hw_unit
        have hmul := (v⁻¹.isUnit).mul h
        rwa [← hv, ← mul_assoc, v.inv_mul, one_mul] at hmul,
       fun h ↦ hw_unit.mul h⟩
    have h3 : IsUnit (U * (algebraMap ℂ _ (‖z‖ : ℂ) - T)) ↔
        IsUnit (algebraMap ℂ _ (‖z‖ : ℂ) - T) :=
      ⟨fun h ↦ by
        have h' := (isUnit_coe_cle (phaseGaugeCLE S w hw).symm).mul h
        rwa [← mul_assoc, hU_left, one_mul] at h',
       fun h ↦ hU.mul h⟩
    exact h1.trans ((hkey ▸ h2).trans h3)

end RotationalSymmetry

end Dynamics
