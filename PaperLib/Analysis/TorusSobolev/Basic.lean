module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic

import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Complex Periodic Sobolev Spaces on Scaled Tori: Basic Theory

This module develops complex $L^2$ scaling, complex Parseval/Plancherel identities, the torus
rescaling equivalence `UnitAddTorus (Fin d) ≃+ (Fin d → AddCircle L)`, complex Fourier synthesis,
and the complex periodic Sobolev Hilbert spaces `TorusSobolev d L m`
($H^m(\mathbb{T}^d_L; \mathbb{C})$) on `UnitAddTorus (Fin d)` with `periodicBoxMeasure d L`,
together with inclusions `toL2`/`toLower`, coefficient functionals `coeffCLM`, embedded characters
`monomial`, and finite-frequency truncations `freqTrunc`.

## Main declarations

* `UnitAddTorus.mFourierCoeff_congr_ae`: a.e. congruence of multivariate Fourier coefficients.
* `UnitAddTorus.torusComplexL2ToVolCLE`, `UnitAddTorus.inner_complex_periodicBoxMeasure_eq`,
  `UnitAddTorus.norm_sq_complex_periodicBoxMeasure_eq`,
  `UnitAddTorus.hasSum_inner_complex_periodicBoxMeasure`,
  `UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure`,
  `UnitAddTorus.eq_of_mFourierCoeff_eq_periodic`, `UnitAddTorus.ofFourierCoeffsL2`: complex $L^2$
  scaling, Parseval/Plancherel, uniqueness, and synthesis on `Lp ℂ 2 (periodicBoxMeasure d L)`.
* `UnitAddTorus.torusScaledEquiv`: `UnitAddTorus (Fin d) ≃+ (Fin d → AddCircle L)`.
* `UnitAddTorus.MemTorusSobolev`, `UnitAddTorus.TorusSobolev`, `UnitAddTorus.TorusSobolev.toSeq`,
  `UnitAddTorus.TorusSobolev.hasSum_inner`, `UnitAddTorus.TorusSobolev.hasSum_norm_sq`,
  `UnitAddTorus.TorusSobolev.norm_sq_eq_tsum`, `UnitAddTorus.TorusSobolev.toL2`,
  `UnitAddTorus.TorusSobolev.toLower`, `UnitAddTorus.TorusSobolev.coeffCLM`,
  `UnitAddTorus.TorusSobolev.ofFourierCoeffs`, `UnitAddTorus.TorusSobolev.monomial`,
  `UnitAddTorus.TorusSobolev.freqTrunc`, `UnitAddTorus.TorusSobolev.tendsto_freqTrunc`,
  `UnitAddTorus.TorusSobolev.dense_range_toLower`, `UnitAddTorus.TorusSobolev.dense_range_toL2`:
  complex periodic Sobolev Hilbert spaces, embeddings, synthesis, and density.

## References

* Loris Arnold, *Behavior of Kreiss bounded $C_0$-semigroups on a Hilbert space*,
  arXiv:2206.10426 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. Complex $L^2$ Scaling, Parseval/Plancherel, and Torus Rescaling -/

section ComplexL2

/-- Multivariate Fourier coefficients respect a.e. equality with respect to `volume`. -/
theorem mFourierCoeff_congr_ae {d : Type*} [Fintype d] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g : UnitAddTorus d → E} (h : f =ᵐ[volume] g) (k : d → ℤ) :
    mFourierCoeff f k = mFourierCoeff g k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private def lpCastMeasure {d : ℕ} {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {d : ℕ}
    {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (k : Fin d → ℤ) :
    mFourierCoeff (lpCastMeasure h f) k = mFourierCoeff f k := by subst h; rfl

private def mFourierReprVol (d : ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))).trans
    mFourierBasis.repr

private theorem mFourierReprVol_apply {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    mFourierReprVol d f k = mFourierCoeff f k :=
  (mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastMeasure _ f k)

private theorem hasSum_inner_vol {d : ℕ}
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun k : Fin d → ℤ ↦ ⟪mFourierCoeff f k, mFourierCoeff g k⟫_ℂ) ⟪f, g⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (mFourierReprVol d f) (mFourierReprVol d g)
  rw [(mFourierReprVol d).inner_map_map f g] at h
  exact h.congr_fun fun k ↦ by simp only [mFourierReprVol_apply]

private def complexLpToLpOfMeasureLeSMul {d : ℕ}
    {μ ν : Measure (UnitAddTorus (Fin d))} {c : ℝ≥0∞} (hc : c ≠ ∞) (h : μ ≤ c • ν) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  let Lℝ := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) hc h
  LinearMap.mkContinuous
    { toFun := Lℝ, map_add' := Lℝ.map_add
      map_smul' := fun r f ↦ by
        ext1; refine ((Lp.coeFn_LpToLpOfMeasureLeSMul hc h _).trans ?_).trans
          ((Lp.coeFn_smul r _).trans ((Lp.coeFn_LpToLpOfMeasureLeSMul hc h _).const_smul r)).symm
        exact (Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_smul r f) }
    ‖Lℝ‖ Lℝ.le_opNorm

private theorem volume_le_periodicBoxMeasure {d : ℕ} {L : ℝ} (hL : 0 < L) :
    (volume : Measure (UnitAddTorus (Fin d))) ≤
      ENNReal.ofReal (L ^ d)⁻¹ • periodicBoxMeasure d L := by
  have hpos : 0 < L ^ d := pow_pos hL d
  rw [periodicBoxMeasure_def, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hpos).le,
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul]

private theorem periodicBoxMeasure_le_volume (d : ℕ) (L : ℝ) :
    periodicBoxMeasure d L ≤
      ENNReal.ofReal (L ^ d) • (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [periodicBoxMeasure_def]

/-- The canonical complex continuous linear equivalence between `Lp ℂ 2 (periodicBoxMeasure d L)`
and `Lp ℂ 2 volume` for `0 < L`, preserving underlying functions almost everywhere. -/
def torusComplexL2ToVolCLE (d : ℕ) {L : ℝ} (hL : 0 < L) :
    Lp ℂ 2 (periodicBoxMeasure d L) ≃L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (complexLpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_le_periodicBoxMeasure hL))
    (complexLpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (periodicBoxMeasure_le_volume d L))
    (ContinuousLinearMap.ext fun g ↦ Lp.ext <|
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
        (volume_le_periodicBoxMeasure hL) _).trans <| (ae_periodicBoxMeasure_iff hL).1 <|
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (periodicBoxMeasure_le_volume d L) g)
    (ContinuousLinearMap.ext fun f ↦ Lp.ext <|
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
        (periodicBoxMeasure_le_volume d L) _).trans <| (ae_periodicBoxMeasure_iff hL).2 <|
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_le_periodicBoxMeasure hL) f)

/-- `torusComplexL2ToVolCLE` preserves underlying functions almost everywhere. -/
theorem coeFn_torusComplexL2ToVolCLE {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) :
    (torusComplexL2ToVolCLE d hL u : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_le_periodicBoxMeasure hL) u

/-- `(torusComplexL2ToVolCLE d hL).symm` preserves underlying functions almost everywhere. -/
theorem coeFn_torusComplexL2ToVolCLE_symm {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ((torusComplexL2ToVolCLE d hL).symm u : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L]
      u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (periodicBoxMeasure_le_volume d L) u

/-- Multivariate Fourier coefficients are unchanged by `torusComplexL2ToVolCLE`. -/
@[simp] theorem mFourierCoeff_torusComplexL2ToVolCLE {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    mFourierCoeff (torusComplexL2ToVolCLE d hL u) k = mFourierCoeff u k :=
  mFourierCoeff_congr_ae (coeFn_torusComplexL2ToVolCLE hL u) k

/-- Multivariate Fourier coefficients are unchanged by `(torusComplexL2ToVolCLE d hL).symm`. -/
@[simp] theorem mFourierCoeff_torusComplexL2ToVolCLE_symm {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    mFourierCoeff ((torusComplexL2ToVolCLE d hL).symm u) k = mFourierCoeff u k :=
  mFourierCoeff_congr_ae
    ((ae_periodicBoxMeasure_iff hL).1 (coeFn_torusComplexL2ToVolCLE_symm hL u)) k

/-- Complex inner-product scaling between `Lp ℂ 2 (periodicBoxMeasure d L)` and `Lp ℂ 2 volume`. -/
theorem inner_complex_periodicBoxMeasure_eq {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u v : Lp ℂ 2 (periodicBoxMeasure d L)) :
    ⟪u, v⟫_ℂ = (L ^ d : ℂ) * ⟪torusComplexL2ToVolCLE d hL u, torusComplexL2ToVolCLE d hL v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, integral_periodicBoxMeasure hL.le, Complex.real_smul]
  push_cast; congr 1; refine integral_congr_ae ?_
  filter_upwards [coeFn_torusComplexL2ToVolCLE hL u, coeFn_torusComplexL2ToVolCLE hL v] with _ hu hv
  rw [hu, hv]

/-- Squared-norm scaling between `Lp ℂ 2 (periodicBoxMeasure d L)` and `Lp ℂ 2 volume`. -/
theorem norm_sq_complex_periodicBoxMeasure_eq {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) :
    ‖u‖ ^ 2 = L ^ d * ‖torusComplexL2ToVolCLE d hL u‖ ^ 2 := by
  have h := congrArg Complex.re (inner_complex_periodicBoxMeasure_eq hL u u)
  rwa [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, RCLike.re_eq_complex_re,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq] at h

/-- Complex Parseval identity on `Lp ℂ 2 (periodicBoxMeasure d L)`. -/
theorem hasSum_inner_complex_periodicBoxMeasure {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u v : Lp ℂ 2 (periodicBoxMeasure d L)) :
    HasSum (fun k : Fin d → ℤ ↦ (L ^ d : ℂ) * ⟪mFourierCoeff u k, mFourierCoeff v k⟫_ℂ)
      ⟪u, v⟫_ℂ := by
  rw [inner_complex_periodicBoxMeasure_eq hL u v]
  simpa only [mFourierCoeff_torusComplexL2ToVolCLE] using
    (hasSum_inner_vol (torusComplexL2ToVolCLE d hL u) (torusComplexL2ToVolCLE d hL v)).mul_left
      (L ^ d : ℂ)

/-- Complex Plancherel identity on `Lp ℂ 2 (periodicBoxMeasure d L)`. -/
theorem hasSum_norm_sq_complex_periodicBoxMeasure {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) :
    HasSum (fun k : Fin d → ℤ ↦ L ^ d * ‖mFourierCoeff u k‖ ^ 2) (‖u‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_inner_complex_periodicBoxMeasure hL u u)
  have hL_eq : (fun k : Fin d → ℤ ↦
        Complex.reCLM ((L ^ d : ℂ) * ⟪mFourierCoeff u k, mFourierCoeff u k⟫_ℂ)) =
      fun k ↦ L ^ d * ‖mFourierCoeff u k‖ ^ 2 := funext fun k ↦ by
    rw [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  have hR_eq : Complex.reCLM ⟪u, u⟫_ℂ = ‖u‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rwa [hL_eq, hR_eq] at h

/-- Elements of `Lp ℂ 2 (periodicBoxMeasure d L)` (`0 < L`) with equal coefficients match. -/
theorem eq_of_mFourierCoeff_eq_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    {u v : Lp ℂ 2 (periodicBoxMeasure d L)}
    (h : ∀ k : Fin d → ℤ, mFourierCoeff u k = mFourierCoeff v k) : u = v :=
  (torusComplexL2ToVolCLE d hL).injective <| eq_of_mFourierCoeff_eq fun k ↦ by
    simpa only [mFourierCoeff_torusComplexL2ToVolCLE] using h k

/-- Complex Fourier coefficients of `u + v` in `Lp ℂ 2 (periodicBoxMeasure d L)`. -/
theorem mFourierCoeff_add_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u v : Lp ℂ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    mFourierCoeff (u + v) k = mFourierCoeff u k + mFourierCoeff v k := by
  have hint (w : Lp ℂ 2 (periodicBoxMeasure d L)) :
      Integrable (fun z ↦ mFourier (-k) z • w z) volume :=
    (((Lp.memLp (torusComplexL2ToVolCLE d hL w)).integrable one_le_two).congr
      (coeFn_torusComplexL2ToVolCLE hL w)).bdd_smul 1
        (mFourier (-k)).continuous.aestronglyMeasurable (Eventually.of_forall fun z ↦
          ((mFourier (-k)).norm_coe_le_norm z).trans_eq (mFourier_norm (n := -k)))
  rw [mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (Lp.coeFn_add u v))]
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Pi.add_apply, smul_add]
  exact integral_add (hint u) (hint v)

/-- Complex Fourier coefficients of `c • u` in `Lp ℂ 2 (periodicBoxMeasure d L)`. -/
theorem mFourierCoeff_smul_periodic {d : ℕ} {L : ℝ} (hL : 0 < L) (c : ℂ)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    mFourierCoeff (c • u) k = c * mFourierCoeff u k := by
  rw [mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (Lp.coeFn_smul c u))]
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ c]; exact integral_const_mul c _

/-- Complex Fourier coefficients of `0` in `Lp ℂ 2 (periodicBoxMeasure d L)`. -/
theorem mFourierCoeff_zero_periodic {d : ℕ} {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) :
    mFourierCoeff (0 : Lp ℂ 2 (periodicBoxMeasure d L)) k = 0 := by
  rw [mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (Lp.coeFn_zero ℂ 2 _))]
  simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

/-- Complex Fourier coefficients of `-u` in `Lp ℂ 2 (periodicBoxMeasure d L)`. -/
theorem mFourierCoeff_neg_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    mFourierCoeff (-u) k = -mFourierCoeff u k := by
  simpa only [neg_one_smul, neg_one_mul] using mFourierCoeff_smul_periodic hL (-1) u k

/-- Complex Fourier coefficients of `u - v` in `Lp ℂ 2 (periodicBoxMeasure d L)`. -/
theorem mFourierCoeff_sub_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u v : Lp ℂ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    mFourierCoeff (u - v) k = mFourierCoeff u k - mFourierCoeff v k := by
  rw [sub_eq_add_neg, mFourierCoeff_add_periodic hL, mFourierCoeff_neg_periodic hL, sub_eq_add_neg]

/-- Synthesize an element of `Lp ℂ 2 (periodicBoxMeasure d L)` from square-summable coefficients. -/
def ofFourierCoeffsL2 {d : ℕ} {L : ℝ} (hL : 0 < L) (c : (Fin d → ℤ) → ℂ)
    (hsum : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2) : Lp ℂ 2 (periodicBoxMeasure d L) :=
  have hmem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum
  (torusComplexL2ToVolCLE d hL).symm ((mFourierReprVol d).symm ⟨c, hmem⟩)

/-- Complex Fourier coefficients of `ofFourierCoeffsL2`. -/
@[simp] theorem mFourierCoeff_ofFourierCoeffsL2 {d : ℕ} {L : ℝ} (hL : 0 < L)
    (c : (Fin d → ℤ) → ℂ) (hsum : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2) (k : Fin d → ℤ) :
    mFourierCoeff (ofFourierCoeffsL2 hL c hsum) k = c k := by
  rw [ofFourierCoeffsL2, mFourierCoeff_torusComplexL2ToVolCLE_symm, ← mFourierReprVol_apply,
    LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]

/-- Canonical additive equivalence identifying `UnitAddTorus (Fin d)` with `(ℝ / Lℤ)^d` via
coordinatewise multiplication by `L ≠ 0`. -/
def torusScaledEquiv (d : ℕ) {L : ℝ} (hL : L ≠ 0) :
    UnitAddTorus (Fin d) ≃+ (Fin d → AddCircle L) :=
  AddEquiv.piCongrRight fun _ ↦ AddCircle.equivAddCircle (1 : ℝ) L one_ne_zero hL

/-- Coordinatewise evaluation of `torusScaledEquiv`. -/
@[simp] theorem torusScaledEquiv_apply (d : ℕ) {L : ℝ} (hL : L ≠ 0)
    (z : UnitAddTorus (Fin d)) (i : Fin d) :
    torusScaledEquiv d hL z i = AddCircle.equivAddCircle (1 : ℝ) L one_ne_zero hL (z i) := by rfl

/-- Coordinatewise evaluation of `(torusScaledEquiv d hL).symm`. -/
@[simp] theorem torusScaledEquiv_symm_apply (d : ℕ) {L : ℝ} (hL : L ≠ 0)
    (w : Fin d → AddCircle L) (i : Fin d) :
    (torusScaledEquiv d hL).symm w i =
      (AddCircle.equivAddCircle (1 : ℝ) L one_ne_zero hL).symm (w i) := by rfl

/-- Evaluation of `torusScaledEquiv` on real lift representatives `x : Fin d → ℝ`. -/
theorem torusScaledEquiv_coe (d : ℕ) {L : ℝ} (hL : L ≠ 0) (x : Fin d → ℝ) :
    torusScaledEquiv d hL (fun i ↦ (x i : UnitAddCircle)) =
      fun i ↦ ((L * x i : ℝ) : AddCircle L) := by
  ext i; rw [torusScaledEquiv_apply, AddCircle.equivAddCircle_apply_mk, inv_one, one_mul, mul_comm]

/-- Evaluation of `(torusScaledEquiv d hL).symm` on real lift representatives `x : Fin d → ℝ`. -/
theorem torusScaledEquiv_symm_coe (d : ℕ) {L : ℝ} (hL : L ≠ 0) (x : Fin d → ℝ) :
    (torusScaledEquiv d hL).symm (fun i ↦ (x i : AddCircle L)) =
      fun i ↦ ((L⁻¹ * x i : ℝ) : UnitAddCircle) := by
  ext i; rw [torusScaledEquiv_symm_apply, AddCircle.equivAddCircle_symm_apply_mk, mul_one, mul_comm]

/-- Continuity of `torusScaledEquiv`. -/
theorem continuous_torusScaledEquiv (d : ℕ) {L : ℝ} (hL : L ≠ 0) :
    Continuous (torusScaledEquiv d hL) :=
  continuous_pi fun i ↦
    (AddCircle.continuous_equivAddCircle (1 : ℝ) L one_ne_zero hL).comp (continuous_apply i)

/-- Continuity of `(torusScaledEquiv d hL).symm`. -/
theorem continuous_torusScaledEquiv_symm (d : ℕ) {L : ℝ} (hL : L ≠ 0) :
    Continuous (torusScaledEquiv d hL).symm :=
  continuous_pi fun i ↦
    (AddCircle.continuous_equivAddCircle L (1 : ℝ) hL one_ne_zero).comp (continuous_apply i)

end ComplexL2

/-! ### 2. Complex Periodic Sobolev Space `TorusSobolev d L m` -/

section TorusSobolevSpace

/-- Membership predicate for $H^m(\mathbb{T}^d_L; \mathbb{C})$. -/
def MemTorusSobolev {d : ℕ} (L : ℝ) (m : ℕ) (u : Lp ℂ 2 (periodicBoxMeasure d L)) : Prop :=
  Summable fun k : Fin d → ℤ ↦
    (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2

/-- Definitional unfolding of `MemTorusSobolev`. -/
theorem memTorusSobolev_def {d : ℕ} (L : ℝ) (m : ℕ) (u : Lp ℂ 2 (periodicBoxMeasure d L)) :
    MemTorusSobolev L m u ↔ Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 := by rfl

/-- Characterization of `MemTorusSobolev`. -/
@[simp, grind =] theorem memTorusSobolev_iff {d : ℕ} (L : ℝ) (m : ℕ)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) : MemTorusSobolev L m u ↔ Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 := by rfl

/-- Every `L²` function belongs to `H^0(T^d_L; ℂ)` for `0 < L`. -/
theorem memTorusSobolev_zero_order {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) : MemTorusSobolev L 0 u := by
  rw [memTorusSobolev_iff]
  refine ((hasSum_norm_sq_complex_periodicBoxMeasure hL u).summable.mul_left
    (L ^ d)⁻¹).congr fun k ↦ ?_
  simp only [pow_zero, one_mul]; field_simp [(pow_pos hL d).ne']

/-- `0` belongs to `H^m(T^d_L; ℂ)` for `0 < L`. -/
theorem memTorusSobolev_zero {d : ℕ} {L : ℝ} (hL : 0 < L) (m : ℕ) :
    MemTorusSobolev L m (0 : Lp ℂ 2 (periodicBoxMeasure d L)) := by
  rw [memTorusSobolev_iff]
  have hfun : (fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ m *
      ‖mFourierCoeff ((0 : Lp ℂ 2 (periodicBoxMeasure d L)) : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2) =
      fun _ ↦ 0 := funext fun k ↦ by rw [mFourierCoeff_zero_periodic hL]; simp
  rw [hfun]; exact summable_zero

/-- `MemTorusSobolev` is closed under addition for `0 < L`. -/
theorem MemTorusSobolev.add {d : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ}
    {u v : Lp ℂ 2 (periodicBoxMeasure d L)}
    (hu : MemTorusSobolev L m u) (hv : MemTorusSobolev L m v) : MemTorusSobolev L m (u + v) := by
  rw [memTorusSobolev_iff] at hu hv ⊢
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity [one_add_periodicFreqSq_pow_pos L m k])
    (fun k ↦ ?_) ((hu.add hv).mul_left 2)
  rw [mFourierCoeff_add_periodic hL]
  have hw : 0 ≤ (1 + periodicFreqSq L k) ^ m := (one_add_periodicFreqSq_pow_pos L m k).le
  have htri : ‖mFourierCoeff u k + mFourierCoeff v k‖ ^ 2 ≤
      2 * (‖mFourierCoeff u k‖ ^ 2 + ‖mFourierCoeff v k‖ ^ 2) := by
    have hle := norm_add_le (mFourierCoeff u k) (mFourierCoeff v k)
    nlinarith [norm_nonneg (mFourierCoeff u k + mFourierCoeff v k),
      sq_nonneg (‖mFourierCoeff u k‖ - ‖mFourierCoeff v k‖)]
  nlinarith

/-- `MemTorusSobolev` is closed under complex scalar multiplication for `0 < L`. -/
theorem MemTorusSobolev.smul {d : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ} (c : ℂ)
    {u : Lp ℂ 2 (periodicBoxMeasure d L)} (hu : MemTorusSobolev L m u) :
    MemTorusSobolev L m (c • u) := by
  rw [memTorusSobolev_iff] at hu ⊢
  refine (hu.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_
  rw [mFourierCoeff_smul_periodic hL, norm_mul, mul_pow]; ring

/-- `MemTorusSobolev` is closed under negation for `0 < L`. -/
theorem MemTorusSobolev.neg {d : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ}
    {u : Lp ℂ 2 (periodicBoxMeasure d L)} (hu : MemTorusSobolev L m u) :
    MemTorusSobolev L m (-u) := by simpa only [neg_one_smul] using hu.smul hL (-1)

/-- `MemTorusSobolev` is closed under subtraction for `0 < L`. -/
theorem MemTorusSobolev.sub {d : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ}
    {u v : Lp ℂ 2 (periodicBoxMeasure d L)}
    (hu : MemTorusSobolev L m u) (hv : MemTorusSobolev L m v) : MemTorusSobolev L m (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hL (hv.neg hL)

/-- Regularity monotonicity: `m₁ ≤ m₂` implies `MemTorusSobolev L m₂ u → MemTorusSobolev L m₁ u`. -/
theorem MemTorusSobolev.of_le {d : ℕ} {L : ℝ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    {u : Lp ℂ 2 (periodicBoxMeasure d L)} (hu : MemTorusSobolev L m₂ u) :
    MemTorusSobolev L m₁ u := by
  rw [memTorusSobolev_iff] at hu ⊢
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity [one_add_periodicFreqSq_pow_pos L m₁ k])
    (fun k ↦ ?_) hu
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_one_add_periodicFreqSq L k) h) (by positivity)

/-- **Complex periodic Sobolev Hilbert space** $H^m(\mathbb{T}^d_L; \mathbb{C})$ of regularity
order `m : ℕ` on `UnitAddTorus (Fin d)` with period `L : ℝ`. -/
@[ext] structure TorusSobolev (d : ℕ) (L : ℝ) (m : ℕ) where
  /-- The underlying `Lp ℂ 2 (periodicBoxMeasure d L)` function. -/
  val : Lp ℂ 2 (periodicBoxMeasure d L)
  /-- Weighted Fourier summability of order `m`. -/
  mem : MemTorusSobolev L m val

namespace TorusSobolev

/-- Injectivity of `TorusSobolev.val`. -/
theorem val_injective {d : ℕ} {L : ℝ} {m : ℕ} : Function.Injective
    (TorusSobolev.val : TorusSobolev d L m → Lp ℂ 2 (periodicBoxMeasure d L)) :=
  fun _ _ h ↦ TorusSobolev.ext h

section Instances

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}

instance instZero : Zero (TorusSobolev d L m) := ⟨⟨0, memTorusSobolev_zero hL.out m⟩⟩

instance instAdd : Add (TorusSobolev d L m) := ⟨fun u v ↦ ⟨u.val + v.val, u.mem.add hL.out v.mem⟩⟩

instance instNeg : Neg (TorusSobolev d L m) := ⟨fun u ↦ ⟨-u.val, u.mem.neg hL.out⟩⟩

instance instSub : Sub (TorusSobolev d L m) := ⟨fun u v ↦ ⟨u.val - v.val, u.mem.sub hL.out v.mem⟩⟩

instance instSMulComplex : SMul ℂ (TorusSobolev d L m) :=
  ⟨fun c u ↦ ⟨c • u.val, u.mem.smul hL.out c⟩⟩

instance instSMulNat : SMul ℕ (TorusSobolev d L m) := ⟨fun n u ↦ (n : ℂ) • u⟩

instance instSMulInt : SMul ℤ (TorusSobolev d L m) := ⟨fun n u ↦ (n : ℂ) • u⟩

/-- Underlying `L²` value of `0`. -/
@[simp] theorem val_zero : (0 : TorusSobolev d L m).val = 0 := by rfl

/-- Underlying `L²` value of `u + v`. -/
@[simp] theorem val_add (u v : TorusSobolev d L m) : (u + v).val = u.val + v.val := by rfl

/-- Underlying `L²` value of `-u`. -/
@[simp] theorem val_neg (u : TorusSobolev d L m) : (-u).val = -u.val := by rfl

/-- Underlying `L²` value of `u - v`. -/
@[simp] theorem val_sub (u v : TorusSobolev d L m) : (u - v).val = u.val - v.val := by rfl

/-- Underlying `L²` value of `c • u`. -/
@[simp] theorem val_smul (c : ℂ) (u : TorusSobolev d L m) : (c • u).val = c • u.val := by rfl

instance instAddCommGroup : AddCommGroup (TorusSobolev d L m) :=
  val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by change (n : ℂ) • u.val = n • u.val; exact Nat.cast_smul_eq_nsmul ℂ n u.val)
    (fun u n ↦ by change (n : ℂ) • u.val = n • u.val; exact Int.cast_smul_eq_zsmul ℂ n u.val)

instance instModuleComplex : Module ℂ (TorusSobolev d L m) :=
  val_injective.module ℂ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

private theorem memℓp_weightedCoeffs (u : TorusSobolev d L m) :
    Memℓp (fun k : Fin d → ℤ ↦
      (PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff u.val k) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (u.mem.mul_left (L ^ d)).congr fun k ↦ ?_
  have hsq : ‖(PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff u.val k‖ ^ 2 =
      L ^ d * ((1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff u.val k‖ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (PeriodicSobolev.modeScale_nonneg d L m k),
      mul_pow, PeriodicSobolev.modeScale_sq hL.out.le]; ring
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq.symm

/-- Linear isometric embedding of `TorusSobolev d L m` into `lp (fun _ : Fin d → ℤ ↦ ℂ) 2`. -/
def toSeq : TorusSobolev d L m →ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun k ↦ (PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff u.val k,
    memℓp_weightedCoeffs u⟩
  map_add' u v := by
    ext k; simp only [FunLike.coe_add, Pi.add_apply]
    change (PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff (u + v).val k =
      (PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff u.val k +
        (PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff v.val k
    rw [val_add, mFourierCoeff_add_periodic hL.out, mul_add]
  map_smul' c u := by
    ext k; simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change (PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff (c • u).val k =
      c * ((PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff u.val k)
    rw [val_smul, mFourierCoeff_smul_periodic hL.out]; ring

/-- Coordinate evaluation of `toSeq`. -/
@[simp]
theorem toSeq_apply (u : TorusSobolev d L m) (k : Fin d → ℤ) :
    toSeq u k = (PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff u.val k := by rfl

/-- Injectivity of `toSeq`. -/
theorem toSeq_injective : Function.Injective (toSeq (d := d) (L := L) (m := m)) := by
  intro u v huv; apply TorusSobolev.ext
  refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  have hk := congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ↦ x k) huv
  rw [toSeq_apply, toSeq_apply] at hk
  exact mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (PeriodicSobolev.modeScale_pos hL.out m k).ne') hk

instance instNormedAddCommGroup : NormedAddCommGroup (TorusSobolev d L m) :=
  fast_instance% NormedAddCommGroup.induced _ _ toSeq toSeq_injective

instance instNormedSpace : NormedSpace ℂ (TorusSobolev d L m) :=
  fast_instance% NormedSpace.induced ℂ _ _ toSeq

instance instInnerProductSpace : InnerProductSpace ℂ (TorusSobolev d L m) :=
  fast_instance% InnerProductSpace.induced (toSeq (d := d) (L := L) (m := m))

/-- Complex Fourier Parseval formula for the inner product on `TorusSobolev d L m`. -/
theorem hasSum_inner (u v : TorusSobolev d L m) :
    HasSum (fun k : Fin d → ℤ ↦ (L ^ d : ℂ) * (1 + (periodicFreqSq L k : ℂ)) ^ m *
      ⟪mFourierCoeff u.val k, mFourierCoeff v.val k⟫_ℂ) ⟪u, v⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (toSeq u) (toSeq v)).congr_fun fun k ↦ ?_
  symm; rw [toSeq_apply, toSeq_apply, RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, conj_ofReal]
  have hsq : (PeriodicSobolev.modeScale d L m k : ℂ) * (PeriodicSobolev.modeScale d L m k : ℂ) =
      (L ^ d : ℂ) * (1 + (periodicFreqSq L k : ℂ)) ^ m := by
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) (PeriodicSobolev.modeScale_sq hL.out.le m k)
    push_cast at hc; simpa only [sq] using hc
  calc (PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff v.val k *
        ((PeriodicSobolev.modeScale d L m k : ℂ) * conj (mFourierCoeff u.val k))
      = (PeriodicSobolev.modeScale d L m k : ℂ) * (PeriodicSobolev.modeScale d L m k : ℂ) *
          (mFourierCoeff v.val k * conj (mFourierCoeff u.val k)) := by ring
    _ = _ := by rw [hsq]

/-- Inner product on `TorusSobolev d L m` as an infinite series over wavevectors. -/
theorem inner_eq_tsum (u v : TorusSobolev d L m) : ⟪u, v⟫_ℂ = ∑' k : Fin d → ℤ,
    (L ^ d : ℂ) * (1 + (periodicFreqSq L k : ℂ)) ^ m *
      ⟪mFourierCoeff u.val k, mFourierCoeff v.val k⟫_ℂ := (hasSum_inner u v).tsum_eq.symm

/-- Complex Fourier Plancherel formula for `‖u‖²` on `TorusSobolev d L m`. -/
theorem hasSum_norm_sq (u : TorusSobolev d L m) : HasSum (fun k : Fin d → ℤ ↦
    L ^ d * (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff u.val k‖ ^ 2) (‖u‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_inner u u)
  have hL_eq : (fun k : Fin d → ℤ ↦ Complex.reCLM ((L ^ d : ℂ) *
        (1 + (periodicFreqSq L k : ℂ)) ^ m * ⟪mFourierCoeff u.val k, mFourierCoeff u.val k⟫_ℂ)) =
      fun k ↦ L ^ d * (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff u.val k‖ ^ 2 := by
    funext k
    have hi : ⟪mFourierCoeff u.val k, mFourierCoeff u.val k⟫_ℂ =
        ((‖mFourierCoeff u.val k‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.inner_apply, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    have hre : ((L ^ d : ℂ) * (1 + (periodicFreqSq L k : ℂ)) ^ m *
          ⟪mFourierCoeff u.val k, mFourierCoeff u.val k⟫_ℂ) =
        ((L ^ d * (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff u.val k‖ ^ 2 : ℝ) : ℂ) := by
      rw [hi]; push_cast; rfl
    rw [Complex.reCLM_apply, hre, Complex.ofReal_re]
  have hR_eq : Complex.reCLM ⟪u, u⟫_ℂ = ‖u‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rwa [hL_eq, hR_eq] at h

/-- Squared-norm series formula on `TorusSobolev d L m`. -/
theorem norm_sq_eq_tsum (u : TorusSobolev d L m) : ‖u‖ ^ 2 = L ^ d * ∑' k : Fin d → ℤ,
    (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff u.val k‖ ^ 2 := by
  rw [← tsum_mul_left, ← (hasSum_norm_sq u).tsum_eq]; exact tsum_congr fun k ↦ by ring

/-- The `L²` norm is bounded by the `H^m` norm: `‖u.val‖ ≤ ‖u‖`. -/
theorem norm_val_le (u : TorusSobolev d L m) : ‖u.val‖ ≤ ‖u‖ := by
  have hsq : ‖u.val‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq_complex_periodicBoxMeasure hL.out u.val)
      (hasSum_norm_sq u)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pow_nonneg hL.out.le d)
      (one_le_one_add_periodicFreqSq_pow L m k)) (sq_nonneg _)
  nlinarith [norm_nonneg u.val, norm_nonneg u]

/-- Continuous complex-linear inclusion `H^m(T^d_L; ℂ) →L[ℂ] L²(T^d_L; ℂ)`. -/
def toL2 : TorusSobolev d L m →L[ℂ] Lp ℂ 2 (periodicBoxMeasure d L) :=
  LinearMap.mkContinuous
    { toFun := TorusSobolev.val, map_add' := fun _ _ ↦ val_add _ _
      map_smul' := fun _ _ ↦ val_smul _ _ }
    1 (fun u ↦ by rw [one_mul]; exact norm_val_le u)

/-- Evaluation of `toL2` returns `u.val`. -/
@[simp] theorem toL2_apply (u : TorusSobolev d L m) : toL2 u = u.val := by rfl

/-- `toL2` is injective. -/
theorem toL2_injective : Function.Injective (toL2 (d := d) (L := L) (m := m)) := val_injective

/-- Norm bound `‖toL2 u‖ ≤ ‖u‖`. -/
theorem norm_toL2_le (u : TorusSobolev d L m) : ‖toL2 u‖ ≤ ‖u‖ := norm_val_le u

/-- At order `0`, `‖u‖ = ‖toL2 u‖`. -/
@[simp] theorem norm_zero_order (u : TorusSobolev d L 0) : ‖u‖ = ‖toL2 u‖ := by
  have heq : ‖u‖ ^ 2 = ‖u.val‖ ^ 2 := (hasSum_norm_sq u).unique
    (by simpa only [pow_zero, mul_one] using hasSum_norm_sq_complex_periodicBoxMeasure hL.out u.val)
  rw [toL2_apply]; nlinarith [norm_nonneg u, norm_nonneg u.val]

private theorem tendsto_mFourierCoeff_of_tendsto_L2
    {u : ℕ → Lp ℂ 2 (periodicBoxMeasure d L)}
    {v : Lp ℂ 2 (periodicBoxMeasure d L)} (hv : Tendsto u atTop (𝓝 v)) (k : Fin d → ℤ) :
    Tendsto (fun n ↦ mFourierCoeff (u n) k) atTop (𝓝 (mFourierCoeff v k)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hLd : 0 < Real.sqrt (L ^ d) := Real.sqrt_pos.2 (pow_pos hL.out d)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv (ε * Real.sqrt (L ^ d)) (mul_pos hε hLd)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm, ← mFourierCoeff_sub_periodic hL.out]
  have hts := hasSum_norm_sq_complex_periodicBoxMeasure hL.out (u n - v)
  have hle : L ^ d * ‖mFourierCoeff (u n - v) k‖ ^ 2 ≤ ‖u n - v‖ ^ 2 := by
    rw [← hts.tsum_eq]
    exact hts.summable.le_tsum k fun _ _ ↦ mul_nonneg (pow_nonneg hL.out.le d) (sq_nonneg _)
  have hdist : ‖u n - v‖ < ε * Real.sqrt (L ^ d) := by simpa [dist_eq_norm] using hN n hn
  have h2 : ‖u n - v‖ ^ 2 < L ^ d * ε ^ 2 := by
    have hlt : ‖u n - v‖ ^ 2 < (ε * Real.sqrt (L ^ d)) ^ 2 := by
      nlinarith [norm_nonneg (u n - v), mul_pos hε hLd]
    rwa [mul_pow, Real.sq_sqrt (pow_nonneg hL.out.le d), mul_comm] at hlt
  have hsq' := lt_of_mul_lt_mul_left (hle.trans_lt h2) (pow_nonneg hL.out.le d)
  nlinarith [norm_nonneg (mFourierCoeff (u n - v) k)]

private theorem isClosed_range_toSeq : IsClosed (Set.range (toSeq (d := d) (L := L) (m := m))) := by
  refine IsSeqClosed.isClosed fun f y hf hfy ↦ ?_
  choose u hu using hf
  have hucauchy : CauchySeq u := by
    have hiso : Isometry (toSeq (d := d) (L := L) (m := m)) :=
      AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hfy.cauchySeq ε hε
    exact ⟨N, fun a ha b hb ↦ by rw [← hiso.dist_eq, hu a, hu b]; exact hN a ha b hb⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    ((toL2 (d := d) (L := L) (m := m)).uniformContinuous.comp_cauchySeq hucauchy)
  have hcoeff (k : Fin d → ℤ) : Tendsto (fun n ↦ toSeq (u n) k) atTop
      (𝓝 ((PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff v k)) := by
    simpa only [toSeq_apply, Function.comp_apply, toL2_apply] using
      (tendsto_mFourierCoeff_of_tendsto_L2 hv k).const_mul (PeriodicSobolev.modeScale d L m k : ℂ)
  have hy_eq (k : Fin d → ℤ) :
      y k = (PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff v k := by
    have heval : Continuous (fun z : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ↦ z k) := by
      rw [Metric.continuous_iff]; intro z ε hε
      exact ⟨ε, hε, fun w hw ↦ by
        rw [dist_eq_norm] at hw ⊢
        exact (lp.norm_apply_le_norm (by norm_num) (w - z) k).trans_lt hw⟩
    have h1 : Tendsto (fun n ↦ toSeq (u n) k) atTop (𝓝 (y k)) := by
      simpa only [Function.comp_def, hu] using (heval.tendsto y).comp hfy
    exact tendsto_nhds_unique h1 (hcoeff k)
  have hv_mem : MemTorusSobolev L m v := by
    rw [memTorusSobolev_iff]
    refine (((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.memℓp).mul_left
      (L ^ d)⁻¹).congr fun k ↦ ?_
    rw [hy_eq k, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (PeriodicSobolev.modeScale_nonneg d L m k), mul_pow,
      PeriodicSobolev.modeScale_sq hL.out.le]
    field_simp [(pow_pos hL.out d).ne']
  exact ⟨⟨v, hv_mem⟩, by ext k; exact (hy_eq k).symm⟩

/-- `TorusSobolev d L m` is a complete complex Hilbert space. -/
instance instCompleteSpace : CompleteSpace (TorusSobolev d L m) := by
  have hiso : Isometry (toSeq (d := d) (L := L) (m := m)) :=
    AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
  exact (completeSpace_iff_isComplete_range hiso.isUniformInducing).2
    isClosed_range_toSeq.isComplete

private theorem norm_le_of_le_order {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : TorusSobolev d L m₂) :
    ‖(⟨u.val, u.mem.of_le h⟩ : TorusSobolev d L m₁)‖ ≤ ‖u‖ := by
  let u' : TorusSobolev d L m₁ := ⟨u.val, u.mem.of_le h⟩
  have hsq : ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq u') (hasSum_norm_sq u)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_one_add_periodicFreqSq L k) h) (pow_nonneg hL.out.le d))
      (sq_nonneg _)
  change ‖u'‖ ≤ ‖u‖; nlinarith [norm_nonneg u', norm_nonneg u]

/-- Continuous complex-linear inclusion `TorusSobolev d L m₂ →L[ℂ] TorusSobolev d L m₁`. -/
def toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : TorusSobolev d L m₂ →L[ℂ] TorusSobolev d L m₁ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.val, u.mem.of_le h⟩
      map_add' := fun _ _ ↦ TorusSobolev.ext (val_add _ _)
      map_smul' := fun _ _ ↦ TorusSobolev.ext (val_smul _ _) }
    1 (fun u ↦ by rw [one_mul]; exact norm_le_of_le_order h u)

/-- `toLower` preserves the underlying `L²` function on `.val`. -/
@[simp] theorem val_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : TorusSobolev d L m₂) :
    (toLower h u).val = u.val := by rfl

/-- `toLower` preserves the underlying `L²` function under `toL2`. -/
theorem toL2_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : TorusSobolev d L m₂) :
    toL2 (toLower h u) = toL2 u := by rfl

/-- `toLower` is injective. -/
theorem toLower_injective {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Function.Injective (toLower (d := d) (L := L) h) := fun u v huv ↦
  toL2_injective (by rw [← toL2_toLower h u, ← toL2_toLower h v, huv])

/-- `toLower` is contractive: `‖toLower h u‖ ≤ ‖u‖`. -/
theorem norm_toLower_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : TorusSobolev d L m₂) :
    ‖toLower h u‖ ≤ ‖u‖ := norm_le_of_le_order h u

/-- `toLower` at `le_rfl` is the identity. -/
@[simp] theorem toLower_refl (u : TorusSobolev d L m) : toLower le_rfl u = u := by rfl

/-- Composition of `toLower` inclusions is transitive. -/
@[simp] theorem toLower_toLower {m₁ m₂ m₃ : ℕ} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₃)
    (u : TorusSobolev d L m₃) : toLower h₁ (toLower h₂ u) = toLower (h₁.trans h₂) u := by rfl

/-- The `k`-th Fourier coefficient as a continuous linear functional on `TorusSobolev d L m`. -/
def coeffCLM (k : Fin d → ℤ) : TorusSobolev d L m →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ mFourierCoeff u.val k
      map_add' := fun u v ↦ by rw [val_add, mFourierCoeff_add_periodic hL.out]
      map_smul' := fun c u ↦ by
        rw [val_smul, RingHom.id_apply, smul_eq_mul, mFourierCoeff_smul_periodic hL.out] }
    (PeriodicSobolev.modeScale d L m k)⁻¹ fun u ↦ by
      have hpos : 0 < PeriodicSobolev.modeScale d L m k := PeriodicSobolev.modeScale_pos hL.out m k
      have hts := hasSum_norm_sq u
      have hle : PeriodicSobolev.modeScale d L m k ^ 2 * ‖mFourierCoeff u.val k‖ ^ 2 ≤
          ‖u‖ ^ 2 := by
        rw [PeriodicSobolev.modeScale_sq hL.out.le, ← hts.tsum_eq]
        exact hts.summable.le_tsum k fun j _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d)
          (one_add_periodicFreqSq_pow_pos L m j).le) (sq_nonneg _)
      have hmul : PeriodicSobolev.modeScale d L m k * ‖mFourierCoeff u.val k‖ ≤ ‖u‖ := by
        nlinarith [mul_pow (PeriodicSobolev.modeScale d L m k) ‖mFourierCoeff u.val k‖,
          norm_nonneg u, mul_nonneg hpos.le (norm_nonneg (mFourierCoeff u.val k))]
      exact (le_inv_mul_iff₀ hpos).2 hmul

/-- Evaluation of `coeffCLM`. -/
@[simp] theorem coeffCLM_apply (k : Fin d → ℤ) (u : TorusSobolev d L m) :
    coeffCLM k u = mFourierCoeff u.val k := by rfl

/-- Norm bound for `coeffCLM`. -/
theorem norm_coeffCLM_le (k : Fin d → ℤ) :
    ‖coeffCLM (d := d) (L := L) (m := m) k‖ ≤ (PeriodicSobolev.modeScale d L m k)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 (PeriodicSobolev.modeScale_nonneg d L m k)) _

omit hL in
private theorem summable_norm_sq_of_sobolev {c : (Fin d → ℤ) → ℂ}
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ m * ‖c k‖ ^ 2) :
    Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ le_mul_of_one_le_left (sq_nonneg _) (one_le_one_add_periodicFreqSq_pow L m k)) hsum

/-- Synthesize an element of `TorusSobolev d L m` from Fourier coefficients with finite $H^m$
energy. -/
def ofFourierCoeffs (c : (Fin d → ℤ) → ℂ)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ m * ‖c k‖ ^ 2) :
    TorusSobolev d L m :=
  ⟨UnitAddTorus.ofFourierCoeffsL2 hL.out c (summable_norm_sq_of_sobolev hsum), by
    rw [memTorusSobolev_iff]
    exact hsum.congr fun k ↦ by
      rw [UnitAddTorus.mFourierCoeff_ofFourierCoeffsL2 hL.out c
        (summable_norm_sq_of_sobolev hsum) k]⟩

/-- Complex Fourier coefficients of `TorusSobolev.ofFourierCoeffs`. -/
@[simp] theorem mFourierCoeff_ofFourierCoeffs (c : (Fin d → ℤ) → ℂ)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ m * ‖c k‖ ^ 2)
    (k : Fin d → ℤ) :
    mFourierCoeff (ofFourierCoeffs (d := d) (L := L) (m := m) c hsum).val k = c k :=
  UnitAddTorus.mFourierCoeff_ofFourierCoeffsL2 hL.out c (summable_norm_sq_of_sobolev hsum) k

end Instances

/-- The `k`-th Fourier monomial `mFourier k` embedded into `TorusSobolev d L m`. -/
def monomial (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) (k : Fin d → ℤ) :
    TorusSobolev d L m :=
  let φ := ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ (mFourier k)
  have hae : (φ : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] mFourier k :=
    (ae_periodicBoxMeasure_iff hL.out).1 (ContinuousMap.coeFn_toLp (periodicBoxMeasure d L) _)
  ⟨φ, by
    rw [memTorusSobolev_iff]
    refine summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_
    rw [mFourierCoeff_congr_ae hae n, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
      Pi.single_eq_of_ne (Finset.notMem_singleton.1 hn)]; simp⟩

/-- Underlying `L²` value of `monomial d L m k`. -/
theorem val_monomial (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) (k : Fin d → ℤ) :
    (monomial d L m k).val =
      ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ (mFourier k) := by rfl

/-- `monomial d L m k` agrees almost everywhere with `mFourier k`. -/
theorem coeFn_monomial (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) (k : Fin d → ℤ) :
    ((monomial d L m k).val : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L] mFourier k :=
  ContinuousMap.coeFn_toLp (periodicBoxMeasure d L) (mFourier k)

/-- Fourier coefficients of `monomial d L m k` equal `Pi.single k 1`. -/
@[simp] theorem mFourierCoeff_monomial (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ)
    (k n : Fin d → ℤ) :
    mFourierCoeff (monomial d L m k).val n = (Pi.single k 1 : (Fin d → ℤ) → ℂ) n := by
  rw [mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 (coeFn_monomial d L m k)) n,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier]

/-- Squared Sobolev norm of `monomial d L m k`. -/
theorem norm_sq_monomial (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) (k : Fin d → ℤ) :
    ‖monomial d L m k‖ ^ 2 = L ^ d * (1 + periodicFreqSq L k) ^ m := by
  rw [← (hasSum_norm_sq (monomial d L m k)).tsum_eq, tsum_eq_single k]
  · simp [Pi.single_eq_same]
  · intro n hn; simp [Pi.single_eq_of_ne hn]

/-- `toLower` maps `monomial d L m₂ k` to `monomial d L m₁ k`. -/
@[simp] theorem toLower_monomial (d : ℕ) (L : ℝ) [Fact (0 < L)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (k : Fin d → ℤ) : toLower h (monomial d L m₂ k) = monomial d L m₁ k := TorusSobolev.ext rfl

section Approximation
variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}

/-- Finite-frequency truncation of `u : TorusSobolev d L m` to `S : Finset (Fin d → ℤ)`. -/
def freqTrunc (S : Finset (Fin d → ℤ)) (u : TorusSobolev d L m) : TorusSobolev d L m :=
  ofFourierCoeffs (fun k ↦ if k ∈ S then mFourierCoeff u.val k else 0)
    (summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk])

/-- Fourier coefficients of `freqTrunc S u`. -/
@[simp] theorem mFourierCoeff_freqTrunc (S : Finset (Fin d → ℤ)) (u : TorusSobolev d L m)
    (k : Fin d → ℤ) : mFourierCoeff (freqTrunc S u).val k =
      if k ∈ S then mFourierCoeff u.val k else 0 := mFourierCoeff_ofFourierCoeffs _ _ k

/-- `freqTrunc S u` equals `∑ k ∈ S, mFourierCoeff u.val k • monomial d L m k`. -/
theorem freqTrunc_eq_sum_monomial (S : Finset (Fin d → ℤ)) (u : TorusSobolev d L m) :
    freqTrunc S u = ∑ k ∈ S, mFourierCoeff u.val k • monomial d L m k := by
  classical
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun n ↦ ?_
  rw [mFourierCoeff_freqTrunc]
  have hsum : ∀ T : Finset (Fin d → ℤ),
      mFourierCoeff (∑ k ∈ T, mFourierCoeff u.val k • monomial d L m k).val n =
        if n ∈ T then mFourierCoeff u.val n else 0 := by
    intro T; induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, val_zero, mFourierCoeff_zero_periodic hL.out,
        Finset.notMem_empty, ↓reduceIte]
    | insert a T ha ih =>
        rw [Finset.sum_insert ha, val_add, mFourierCoeff_add_periodic hL.out, val_smul,
          mFourierCoeff_smul_periodic hL.out, mFourierCoeff_monomial, ih]
        by_cases hna : n = a
        · subst hna; simp [ha]
        · simp [hna]
  exact (hsum S).symm

/-- Finite-frequency truncations `freqTrunc S u` converge to `u` in `TorusSobolev d L m`. -/
theorem tendsto_freqTrunc (u : TorusSobolev d L m) :
    Tendsto (fun S : Finset (Fin d → ℤ) ↦ freqTrunc S u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hts := hasSum_norm_sq u
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.1 hts (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨S₀, fun S hS ↦ ?_⟩; rw [dist_eq_norm]
  have hdiff_sq : ‖freqTrunc S u - u‖ ^ 2 < ε ^ 2 := by
    let a : (Fin d → ℤ) → ℝ := fun k ↦
      L ^ d * (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff u.val k‖ ^ 2
    have hsum_diff : HasSum (fun k : Fin d → ℤ ↦ if k ∈ S then (0 : ℝ) else a k)
        (‖freqTrunc S u - u‖ ^ 2) :=
      (hasSum_norm_sq (freqTrunc S u - u)).congr_fun fun k ↦ by
        rw [val_sub, mFourierCoeff_sub_periodic hL.out, mFourierCoeff_freqTrunc]
        by_cases hk : k ∈ S <;> simp [a, hk]
    have hfin : HasSum (fun k : Fin d → ℤ ↦ if k ∈ S then a k else 0) (∑ k ∈ S, a k) := by
      simpa only [Finset.sum_ite_mem, Finset.inter_self] using
        hasSum_sum_of_ne_finset_zero (s := S) (fun k hk ↦ by simp [hk] :
          ∀ k ∉ S, (if k ∈ S then a k else 0) = 0)
    have hsplit : ∑ k ∈ S, a k + ‖freqTrunc S u - u‖ ^ 2 = ‖u‖ ^ 2 :=
      ((hfin.add hsum_diff).congr_fun fun k ↦ by
        dsimp only [a]; by_cases hk : k ∈ S <;> simp [hk]).unique hts
    have hclose := hS₀ S hS; rw [Real.dist_eq, abs_lt] at hclose; linarith
  nlinarith [norm_nonneg (freqTrunc S u - u)]

/-- The inclusion `toLower h : TorusSobolev d L m₂ →L[ℂ] TorusSobolev d L m₁` has dense range. -/
theorem dense_range_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    DenseRange (toLower (d := d) (L := L) h) := by
  refine dense_iff_closure_eq.2 (Set.eq_univ_iff_forall.2 fun u ↦ ?_)
  rw [mem_closure_iff_nhds]; intro U hU
  obtain ⟨S, hS⟩ := ((tendsto_freqTrunc u).eventually hU).exists
  refine ⟨freqTrunc S u, hS, ∑ k ∈ S, mFourierCoeff u.val k • monomial d L m₂ k, ?_⟩
  rw [map_sum]; simp only [map_smul, toLower_monomial]; exact (freqTrunc_eq_sum_monomial S u).symm

/-- The inclusion `toL2 : TorusSobolev d L m →L[ℂ] Lp ℂ 2 (periodicBoxMeasure d L)` has dense
range. -/
theorem dense_range_toL2 : DenseRange (toL2 (d := d) (L := L) (m := m)) := by
  refine dense_iff_closure_eq.2 (Set.eq_univ_iff_forall.2 fun v ↦ ?_)
  rw [mem_closure_iff_nhds]; intro U hU
  let v₀ : TorusSobolev d L 0 := ⟨v, memTorusSobolev_zero_order hL.out v⟩
  have ht : Tendsto (fun S : Finset (Fin d → ℤ) ↦ toL2 (freqTrunc S v₀)) atTop (𝓝 v) :=
    ((toL2 (d := d) (L := L) (m := 0)).continuous.tendsto v₀).comp (tendsto_freqTrunc v₀)
  obtain ⟨S, hS⟩ := (ht.eventually hU).exists
  refine ⟨toL2 (freqTrunc S v₀), hS, ∑ k ∈ S, mFourierCoeff v k • monomial d L m k, ?_⟩
  rw [freqTrunc_eq_sum_monomial, map_sum, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ rfl

end Approximation
end TorusSobolev
end TorusSobolevSpace
end UnitAddTorus
