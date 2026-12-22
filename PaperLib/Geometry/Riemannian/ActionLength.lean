module

public import TauCeti.Geometry.Manifold.PiecewisePath
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Action-Minimizing Curves and Arc-Length Minimization

In a Riemannian manifold, the Riemannian energy (or action) functional
`E(γ) = ½ ∫_a^b ‖γ'(t)‖² dt` dominates the squared arc length via Cauchy–Schwarz:
`L(γ)² ≤ 2 (b - a) E(γ)`. Using an `ε`-regularized arc-length reparametrization constructed by
induction over the smooth pieces of a piecewise `C¹` curve, every action-minimizing piecewise `C¹`
curve on `[a, b]` minimizes `Manifold.pathELength` among all piecewise `C¹` curves with the same
endpoints, satisfies the sharp energy-length identity `2 (b - a) E(γ) = L(γ)²`, and has constant
speed on every `C¹` piece.

## Main declarations

* `TauCeti.Manifold.IsEnergyMinimizer`, `TauCeti.Manifold.IsLengthMinimizer`: predicates for
  piecewise `C¹` curves minimizing Riemannian energy or `Manifold.pathELength` among fixed-endpoint
  piecewise `C¹` competitors.
* `TauCeti.Manifold.IsPiecewiseContMDiffOn.pathELength_eq_ofReal_integral`:
  speed integrability and integral formula for piecewise `C¹` curves.
* `TauCeti.Manifold.IsPiecewiseContMDiffOn.exists_reparametrization_energy_le`: `ε`-regularized
  reparametrization of a piecewise `C¹` curve onto any nondegenerate interval `[c, d]` with energy
  bounded by `L_ε(σ)² / (2 (d - c))`.
* `TauCeti.Manifold.action_minimizing_implies_arcLength_minimizing`: every energy-minimizing
  piecewise `C¹` curve minimizes `Manifold.pathELength` and achieves `2 (b - a) E(γ) = L(γ)²`.
* `TauCeti.Manifold.action_minimizing_const_speed_of_contMDiffOn`: a `C¹` energy minimizer has
  constant speed `L(γ) / (b - a)` throughout `[a, b]`.
* `TauCeti.Manifold.isEnergyMinimizer_id_real`,
  `TauCeti.Manifold.isLengthMinimizer_sq_real_not_isEnergyMinimizer`: positive and negative
  witnesses on `ℝ` showing that the straight line minimizes both functionals, while `t ↦ t²` on
  `[0, 1]` minimizes arc length but not energy.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §12, Lemma 12.1.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 9, Proposition 2.5.
-/

@[expose] public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### Energy and length minimizer predicates -/

variable (I) in
/-- A curve `γ : ℝ → M` is an **energy minimizer** on `[a, b]` if it is piecewise `C¹` on `[a, b]`
and its Riemannian energy `energy I γ a b` is minimal among all piecewise `C¹` curves on `[a, b]`
with the same endpoints. -/
def IsEnergyMinimizer (γ : ℝ → M) (a b : ℝ) : Prop :=
  IsPiecewiseContMDiffOn I 1 γ a b ∧
    ∀ σ : ℝ → M, IsPiecewiseContMDiffOn I 1 σ a b → σ a = γ a → σ b = γ b →
      energy I γ a b ≤ energy I σ a b

/-- Defining characterization of `IsEnergyMinimizer`. -/
theorem isEnergyMinimizer_def (γ : ℝ → M) (a b : ℝ) :
    IsEnergyMinimizer I γ a b ↔
      IsPiecewiseContMDiffOn I 1 γ a b ∧
        ∀ σ : ℝ → M, IsPiecewiseContMDiffOn I 1 σ a b → σ a = γ a → σ b = γ b →
          energy I γ a b ≤ energy I σ a b :=
  Iff.rfl

/-- Constant curves minimize energy on any nondegenerate interval `[a, b]`. -/
@[simp]
theorem isEnergyMinimizer_const (x : M) {a b : ℝ} (hab : a < b) :
    IsEnergyMinimizer I (fun _ : ℝ ↦ x) a b :=
  ⟨.of_contMDiffOn hab contMDiffOn_const, fun σ _ _ _ ↦ by
    rw [energy_const]
    exact energy_nonneg σ hab.le⟩

variable (I) in
/-- A curve `γ : ℝ → M` is a **length minimizer** on `[a, b]` if it is piecewise `C¹` on `[a, b]`
and its Riemannian length `Manifold.pathELength I γ a b` is minimal among all piecewise `C¹` curves
on `[a, b]` with the same endpoints. -/
def IsLengthMinimizer (γ : ℝ → M) (a b : ℝ) : Prop :=
  IsPiecewiseContMDiffOn I 1 γ a b ∧
    ∀ σ : ℝ → M, IsPiecewiseContMDiffOn I 1 σ a b → σ a = γ a → σ b = γ b →
      Manifold.pathELength I γ a b ≤ Manifold.pathELength I σ a b

/-- Defining characterization of `IsLengthMinimizer`. -/
theorem isLengthMinimizer_def (γ : ℝ → M) (a b : ℝ) :
    IsLengthMinimizer I γ a b ↔
      IsPiecewiseContMDiffOn I 1 γ a b ∧
        ∀ σ : ℝ → M, IsPiecewiseContMDiffOn I 1 σ a b → σ a = γ a → σ b = γ b →
          Manifold.pathELength I γ a b ≤ Manifold.pathELength I σ a b :=
  Iff.rfl

/-- Constant curves minimize length on any nondegenerate interval `[a, b]`. -/
@[simp]
theorem isLengthMinimizer_const (x : M) {a b : ℝ} (hab : a < b) :
    IsLengthMinimizer I (fun _ : ℝ ↦ x) a b :=
  ⟨.of_contMDiffOn hab contMDiffOn_const, fun σ _ _ _ ↦ by
    have hzero : Manifold.pathELength I (fun _ : ℝ ↦ x) a b = 0 := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
      have hconst : ∀ t ∈ Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) I (fun _ : ℝ ↦ x) t 1‖ₑ = 0 := fun t _ ↦ by
        simp [mfderiv_const]
      rw [setLIntegral_congr_fun measurableSet_Ioo hconst, lintegral_zero]
    rw [hzero]
    exact bot_le⟩

/-! ### Integrability, length, and Cauchy–Schwarz for piecewise `C¹` curves -/

section PiecewiseIntegrability

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian speed of a piecewise `C¹` curve is interval integrable. -/
theorem IsPiecewiseContMDiffOn.intervalIntegrable_norm_curveVelocity {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I 1 γ a b) :
    IntervalIntegrable (fun t ↦ ‖curveVelocity I γ t‖) volume a b :=
  hγ.induction_on
    (fun u v huv hpiece ↦ by
      have hU : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc u v) :=
        uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc huv)
      refine ((hpiece.continuousOn_norm_curveVelocityWithin hU).mono
        (by rw [uIcc_of_le huv.le])).intervalIntegrable.congr_uIoo fun t ht ↦ ?_
      have hmem : Icc u v ∈ 𝓝 t := by
        rw [uIoo_of_le huv.le] at ht
        exact Icc_mem_nhds ht.1 ht.2
      simp only [curveVelocityWithin_of_mem_nhds hmem])
    (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)

/-- For any `ε : ℝ`, the regularized speed `t ↦ √(‖γ'(t)‖² + ε²)` of a piecewise `C¹` curve is
interval integrable. -/
theorem IsPiecewiseContMDiffOn.intervalIntegrable_regSpeed {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I 1 γ a b) (ε : ℝ) :
    IntervalIntegrable (fun t ↦ √(‖curveVelocity I γ t‖ ^ 2 + ε ^ 2)) volume a b :=
  hγ.induction_on
    (fun u v huv hpiece ↦ by
      have hU : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc u v) :=
        uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc huv)
      have hcont : ContinuousOn (fun t ↦ √(‖curveVelocityWithin I γ (Icc u v) t‖ ^ 2 + ε ^ 2))
          (uIcc u v) := by
        rw [uIcc_of_le huv.le]
        exact Real.continuous_sqrt.comp_continuousOn
          (((hpiece.continuousOn_norm_curveVelocityWithin hU).pow 2).add continuousOn_const)
      refine hcont.intervalIntegrable.congr_uIoo fun t ht ↦ ?_
      have hmem : Icc u v ∈ 𝓝 t := by
        rw [uIoo_of_le huv.le] at ht
        exact Icc_mem_nhds ht.1 ht.2
      simp only [curveVelocityWithin_of_mem_nhds hmem])
    (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)

/-- The Riemannian length of a piecewise `C¹` curve equals `ENNReal.ofReal` of the integral of its
speed. -/
theorem IsPiecewiseContMDiffOn.pathELength_eq_ofReal_integral {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I 1 γ a b) :
    Manifold.pathELength I γ a b = ENNReal.ofReal (∫ t in a..b, ‖curveVelocity I γ t‖) := by
  have hint := hγ.intervalIntegrable_norm_curveVelocity
  have hab := hγ.lt.le
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hint.1.mono_set Ioo_subset_Ioc_self)
      (Eventually.of_forall fun _ ↦ norm_nonneg _),
    Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [ofReal_norm, curveVelocity_apply]
  rfl

/-- The `toReal` length of a piecewise `C¹` curve equals the integral of its speed. -/
theorem IsPiecewiseContMDiffOn.toReal_pathELength_eq_integral {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I 1 γ a b) :
    (Manifold.pathELength I γ a b).toReal = ∫ t in a..b, ‖curveVelocity I γ t‖ := by
  rw [hγ.pathELength_eq_ofReal_integral,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hγ.lt.le fun _ _ ↦ norm_nonneg _)]

/-- Every piecewise `C¹` curve has finite Riemannian length. -/
theorem IsPiecewiseContMDiffOn.pathELength_ne_top {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I 1 γ a b) :
    Manifold.pathELength I γ a b ≠ ⊤ := by
  rw [hγ.pathELength_eq_ofReal_integral]
  exact ENNReal.ofReal_ne_top

/-- Real-valued Cauchy–Schwarz inequality for piecewise `C¹` curves:
`L(γ)² ≤ 2 (b - a) E(γ)`. -/
theorem IsPiecewiseContMDiffOn.toReal_pathELength_sq_le_energy {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I 1 γ a b) :
    (Manifold.pathELength I γ a b).toReal ^ 2 ≤ 2 * (b - a) * energy I γ a b := by
  have hE : 0 ≤ 2 * (b - a) * energy I γ a b :=
    mul_nonneg (mul_nonneg two_pos.le (sub_nonneg.2 hγ.lt.le)) (energy_nonneg γ hγ.lt.le)
  have hle : (Manifold.pathELength I γ a b).toReal ≤ √(2 * (b - a) * energy I γ a b) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hγ.pathELength_le_ofReal_sqrt_energy
    rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
  calc (Manifold.pathELength I γ a b).toReal ^ 2
      ≤ √(2 * (b - a) * energy I γ a b) ^ 2 :=
        sq_le_sq' (by linarith [ENNReal.toReal_nonneg (a := Manifold.pathELength I γ a b)]) hle
    _ = 2 * (b - a) * energy I γ a b := Real.sq_sqrt hE

/-! ### Regularized constant-speed reparametrization -/

/-- Base case of regularized reparametrization: a single `C¹` piece on `[u, v]` can be
reparametrized onto any nondegenerate interval `[c, d]` so that its energy is bounded by
`(∫_u^v √(‖σ'(t)‖² + ε²) dt)² / (2 (d - c))`. -/
private theorem exists_reparametrization_energy_le_single {σ : ℝ → M} {u v : ℝ} (huv : u < v)
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc u v)) {ε : ℝ} (hε : 0 < ε)
    {c d : ℝ} (hcd : c < d) :
    ∃ τ : ℝ → M, IsPiecewiseContMDiffOn I 1 τ c d ∧ τ c = σ u ∧ τ d = σ v ∧
      energy I τ c d ≤
        (∫ t in u..v, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2)) ^ 2 / (2 * (d - c)) := by
  have hU : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc u v) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc huv)
  let w : ℝ → ℝ := fun t ↦ √(‖curveVelocityWithin I σ (Icc u v) t‖ ^ 2 + ε ^ 2)
  have hw_cont : ContinuousOn w (Icc u v) :=
    Real.continuous_sqrt.comp_continuousOn
      (((hσ.continuousOn_norm_curveVelocityWithin hU).pow 2).add continuousOn_const)
  have hw_pos : ∀ t ∈ Icc u v, 0 < w t := fun t _ ↦
    Real.sqrt_pos.2 (by positivity)
  set L := ∫ t in u..v, w t
  have hL_eq : L = ∫ t in u..v, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2) := by
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le huv.le] at ht
    simp only [w, curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  obtain ⟨ψ, hψmono, hψC1, hψleft, hψright⟩ :=
    exists_contDiff_inverse_intervalIntegral huv.le hw_cont hw_pos
  have hψ0 : ψ 0 = u := by simpa using hψleft u (left_mem_Icc.2 huv.le)
  have hψL : ψ L = v := hψleft v (right_mem_Icc.2 huv.le)
  have hL_pos : 0 < L := hψmono.lt_iff_lt.1 (by rw [hψ0, hψL]; exact huv)
  let α : ℝ → ℝ := fun s ↦ L / (d - c) * (s - c)
  have hαC1 : ContDiff ℝ 1 α :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hα_deriv : ∀ s, HasDerivAt α (L / (d - c)) s := fun s ↦ by
    simpa [α] using ((hasDerivAt_id s).sub_const c).const_mul (L / (d - c))
  have hα_maps : MapsTo α (Icc c d) (Icc 0 L) := fun s hs ↦ by
    have hdc : 0 < d - c := sub_pos.2 hcd
    refine ⟨mul_nonneg (div_nonneg hL_pos.le hdc.le) (sub_nonneg.2 hs.1), ?_⟩
    calc L / (d - c) * (s - c)
        ≤ L / (d - c) * (d - c) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 c) (div_nonneg hL_pos.le hdc.le)
      _ = L := div_mul_cancel₀ L hdc.ne'
  let φ : ℝ → ℝ := ψ ∘ α
  have hφC1 : ContDiff ℝ 1 φ := hψC1.comp hαC1
  have hφ_maps : MapsTo φ (Icc c d) (Icc u v) := fun s hs ↦ (hψright _ (hα_maps hs)).1
  have hφc : φ c = u := by simp [φ, α, hψ0]
  have hφd : φ d = v := by
    have hdc : d - c ≠ 0 := sub_ne_zero.2 hcd.ne'
    simp [φ, α, div_mul_cancel₀ L hdc, hψL]
  have hτ_piece : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (σ ∘ φ) (Icc c d) :=
    hσ.comp (contMDiffOn_iff_contDiffOn.2 hφC1.contDiffOn) hφ_maps
  refine ⟨σ ∘ φ, .of_contMDiffOn hcd hτ_piece, by simp [hφc], by simp [hφd], ?_⟩
  have hspeed : ∀ s ∈ Ioo c d, ‖curveVelocity I (σ ∘ φ) s‖ ≤ L / (d - c) := by
    intro s hs
    have hsIcc : s ∈ Icc c d := Ioo_subset_Icc_self hs
    have hαs : α s ∈ Icc 0 L := hα_maps hsIcc
    have hαs_Ioo : α s ∈ Ioo 0 L := by
      have hdc : 0 < d - c := sub_pos.2 hcd
      refine ⟨mul_pos (div_pos hL_pos hdc) (sub_pos.2 hs.1), ?_⟩
      calc L / (d - c) * (s - c)
          < L / (d - c) * (d - c) :=
            mul_lt_mul_of_pos_left (sub_lt_sub_right hs.2 c) (div_pos hL_pos hdc)
        _ = L := div_mul_cancel₀ L hdc.ne'
    have hφs_Ioo : φ s ∈ Ioo u v :=
      ⟨by rw [← hψ0]; exact hψmono hαs_Ioo.1, by rw [← hψL]; exact hψmono hαs_Ioo.2⟩
    have hφ_deriv : HasDerivAt φ ((w (φ s))⁻¹ * (L / (d - c))) s :=
      (hψright (α s) hαs).2.2.comp s (hα_deriv s)
    have hσ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I σ (φ s) :=
      (hσ.contMDiffAt (Icc_mem_nhds hφs_Ioo.1 hφs_Ioo.2)).mdifferentiableAt one_ne_zero
    have hvel := curveVelocity_comp (I := I) hφ_deriv hσ_diff
    rw [hvel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (inv_pos.2 (hw_pos _ (hφ_maps hsIcc))) (div_pos hL_pos (sub_pos.2 hcd)))]
    have hcv : curveVelocityWithin I σ (Icc u v) (φ s) = curveVelocity I σ (φ s) :=
      curveVelocityWithin_of_mem_nhds (Icc_mem_nhds hφs_Ioo.1 hφs_Ioo.2)
    have hle_w : ‖curveVelocity I σ (φ s)‖ ≤ w (φ s) := by
      rw [← hcv]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε]))
    have hw_s_pos : 0 < w (φ s) := hw_pos _ (hφ_maps hsIcc)
    calc (w (φ s))⁻¹ * (L / (d - c)) * ‖curveVelocity I σ (φ s)‖
        = (L / (d - c)) * (‖curveVelocity I σ (φ s)‖ / w (φ s)) := by ring
      _ ≤ (L / (d - c)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hL_pos.le (sub_nonneg.2 hcd.le))
          exact (div_le_one hw_s_pos).2 hle_w
      _ = L / (d - c) := mul_one _
  have hint_τ : IntervalIntegrable (fun s ↦ ‖curveVelocity I (σ ∘ φ) s‖ ^ 2) volume c d :=
    (IsPiecewiseContMDiffOn.of_contMDiffOn hcd hτ_piece).intervalIntegrable_norm_curveVelocity_sq
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (L / (d - c)) ^ 2) volume c d :=
    intervalIntegrable_const
  have hint_le : (∫ s in c..d, ‖curveVelocity I (σ ∘ φ) s‖ ^ 2) ≤
      ∫ _ in c..d, (L / (d - c)) ^ 2 := by
    refine intervalIntegral.integral_mono_ae_restrict hcd.le hint_τ hint_const ?_
    have hIoo : ∀ᵐ s ∂(volume.restrict (Icc c d)), s ∈ Ioo c d := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne_c : ∀ᵐ s ∂volume, s ≠ c := by rw [ae_iff]; simp
      have hne_d : ∀ᵐ s ∂volume, s ≠ d := by rw [ae_iff]; simp
      filter_upwards [hne_c, hne_d] with s hsc hsd hIcc
      exact ⟨lt_of_le_of_ne hIcc.1 hsc.symm, lt_of_le_of_ne hIcc.2 hsd⟩
    filter_upwards [hIoo] with s hs
    have hnn1 : 0 ≤ ‖curveVelocity I (σ ∘ φ) s‖ := norm_nonneg _
    have hnn2 : 0 ≤ L / (d - c) := div_nonneg hL_pos.le (sub_nonneg.2 hcd.le)
    exact sq_le_sq' (by linarith) (hspeed s hs)
  rw [energy_def, ← hL_eq]
  calc (∫ s in c..d, ‖curveVelocity I (σ ∘ φ) s‖ ^ 2) / 2
      ≤ (∫ _ in c..d, (L / (d - c)) ^ 2) / 2 := div_le_div_of_nonneg_right hint_le two_pos.le
    _ = L ^ 2 / (2 * (d - c)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hdc : d - c ≠ 0 := sub_ne_zero.2 hcd.ne'
        field_simp

/-- The regularized length `∫_a^b √(‖σ'(t)‖² + ε²) dt` of a piecewise `C¹` curve is strictly
positive for `ε > 0`. -/
private theorem regLength_pos {σ : ℝ → M} {a b : ℝ} (hσ : IsPiecewiseContMDiffOn I 1 σ a b)
    {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ t in a..b, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2) := by
  have hab : a < b := hσ.lt
  have hpos : 0 < ∫ _ in a..b, ε := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_pos (sub_pos.2 hab) hε
  exact hpos.trans_le (intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
    (hσ.intervalIntegrable_regSpeed ε) fun t _ ↦
      (Real.sqrt_sq hε.le).symm.le.trans
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖curveVelocity I σ t‖])))

/-- **Regularized reparametrization of a piecewise `C¹` curve:** for any piecewise `C¹` curve
`σ` on `[a, b]`, any `ε > 0`, and any nondegenerate interval `[c, d]`, there exists a piecewise
`C¹` curve `τ` on `[c, d]` with `τ c = σ a`, `τ d = σ b`, and
`energy I τ c d ≤ (∫_a^b √(‖σ'(t)‖² + ε²) dt)² / (2 (d - c))`. -/
theorem IsPiecewiseContMDiffOn.exists_reparametrization_energy_le {σ : ℝ → M} {a b : ℝ}
    (hσ : IsPiecewiseContMDiffOn I 1 σ a b) {ε : ℝ} (hε : 0 < ε) {c d : ℝ} (hcd : c < d) :
    ∃ τ : ℝ → M, IsPiecewiseContMDiffOn I 1 τ c d ∧ τ c = σ a ∧ τ d = σ b ∧
      energy I τ c d ≤
        (∫ t in a..b, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2)) ^ 2 / (2 * (d - c)) := by
  classical
  refine hσ.induction_on
    (P := fun u v ↦ IsPiecewiseContMDiffOn I 1 σ u v → ∀ c d, c < d →
      ∃ τ : ℝ → M, IsPiecewiseContMDiffOn I 1 τ c d ∧ τ c = σ u ∧ τ d = σ v ∧
        energy I τ c d ≤
          (∫ t in u..v, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2)) ^ 2 / (2 * (d - c)))
    (fun u v huv hpiece _ c d hcd ↦
      exists_reparametrization_energy_le_single huv hpiece hε hcd)
    (fun u v w huv hvw ih₁ ih₂ hσ_uw c d hcd ↦ ?_) hσ c d hcd
  have hσ_uv : IsPiecewiseContMDiffOn I 1 σ u v := hσ_uw.mono le_rfl huv hvw.le
  have hσ_vw : IsPiecewiseContMDiffOn I 1 σ v w := hσ_uw.mono huv.le hvw le_rfl
  set L₁ := ∫ t in u..v, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2)
  set L₂ := ∫ t in v..w, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2)
  have hL₁ : 0 < L₁ := regLength_pos hσ_uv hε
  have hL₂ : 0 < L₂ := regLength_pos hσ_vw hε
  have hL_add : ∫ t in u..w, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2) = L₁ + L₂ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hσ_uv.intervalIntegrable_regSpeed ε) (hσ_vw.intervalIntegrable_regSpeed ε)).symm
  set m := c + L₁ / (L₁ + L₂) * (d - c)
  have hcm : c < m := by
    have : 0 < L₁ / (L₁ + L₂) * (d - c) := mul_pos (div_pos hL₁ (add_pos hL₁ hL₂)) (sub_pos.2 hcd)
    linarith
  have hmd : m < d := by
    have hlt : L₁ / (L₁ + L₂) < 1 := (div_lt_one (add_pos hL₁ hL₂)).2 (by linarith)
    have : L₁ / (L₁ + L₂) * (d - c) < 1 * (d - c) := mul_lt_mul_of_pos_right hlt (sub_pos.2 hcd)
    linarith
  obtain ⟨τ₁, hτ₁_pw, hτ₁_c, hτ₁_m, hτ₁_E⟩ := ih₁ hσ_uv c m hcm
  obtain ⟨τ₂, hτ₂_pw, hτ₂_m, hτ₂_d, hτ₂_E⟩ := ih₂ hσ_vw m d hmd
  let τ : ℝ → M := fun s ↦ if s ≤ m then τ₁ s else τ₂ s
  have hEq₁ : EqOn τ τ₁ (Icc c m) := fun s hs ↦ by simp [τ, hs.2]
  have hEq₂ : EqOn τ τ₂ (Icc m d) := fun s hs ↦ by
    by_cases hsm : s ≤ m
    · have hsm' : s = m := le_antisymm hsm hs.1
      simp [τ, hsm', hτ₁_m, hτ₂_m]
    · simp [τ, hsm]
  have hτ_cm : IsPiecewiseContMDiffOn I 1 τ c m := hτ₁_pw.congr hEq₁
  have hτ_md : IsPiecewiseContMDiffOn I 1 τ m d := hτ₂_pw.congr hEq₂
  have hτ_cd : IsPiecewiseContMDiffOn I 1 τ c d := hτ_cm.trans hτ_md
  have hE₁ : energy I τ c m = energy I τ₁ c m :=
    energy_congr (hEq₁.mono (by rw [uIoo_of_le hcm.le]; exact Ioo_subset_Icc_self))
  have hE₂ : energy I τ m d = energy I τ₂ m d :=
    energy_congr (hEq₂.mono (by rw [uIoo_of_le hmd.le]; exact Ioo_subset_Icc_self))
  have hE_add : energy I τ c d = energy I τ c m + energy I τ m d :=
    (energy_add_adjacent τ hτ_cm.intervalIntegrable_norm_curveVelocity_sq
      hτ_md.intervalIntegrable_norm_curveVelocity_sq).symm
  refine ⟨τ, hτ_cd, by rw [hEq₁ (left_mem_Icc.2 hcm.le), hτ₁_c],
    by rw [hEq₂ (right_mem_Icc.2 hmd.le), hτ₂_d], ?_⟩
  rw [hE_add, hE₁, hE₂, hL_add]
  have hm_sub : m - c = L₁ / (L₁ + L₂) * (d - c) := by simp [m]
  have hd_sub : d - m = L₂ / (L₁ + L₂) * (d - c) := by
    have hne : L₁ + L₂ ≠ 0 := (add_pos hL₁ hL₂).ne'
    simp only [m]
    field_simp
    ring
  have hbound : L₁ ^ 2 / (2 * (m - c)) + L₂ ^ 2 / (2 * (d - m)) =
      (L₁ + L₂) ^ 2 / (2 * (d - c)) := by
    rw [hm_sub, hd_sub]
    have hL₁ne : L₁ ≠ 0 := hL₁.ne'
    have hL₂ne : L₂ ≠ 0 := hL₂.ne'
    have hLne : L₁ + L₂ ≠ 0 := (add_pos hL₁ hL₂).ne'
    have hdc : d - c ≠ 0 := (sub_pos.2 hcd).ne'
    field_simp
  linarith

/-! ### Action minimization implies arc-length minimization and constant speed -/

/-- **Action minimization implies arc-length minimization.**
If `γ` is piecewise `C¹` on `[a, b]` and minimizes the Riemannian energy `energy I · a b` among all
piecewise `C¹` curves on `[a, b]` with the same endpoints, then:
1. `γ` minimizes `Manifold.pathELength I · a b` among all piecewise `C¹` curves with the same
   endpoints;
2. `γ` achieves the sharp Cauchy–Schwarz identity
   `2 * (b - a) * energy I γ a b = (Manifold.pathELength I γ a b).toReal ^ 2`;
3. `Manifold.pathELength I γ a b = ENNReal.ofReal √(2 * (b - a) * energy I γ a b)`. -/
theorem action_minimizing_implies_arcLength_minimizing {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I 1 γ a b)
    (hmin : ∀ σ : ℝ → M, IsPiecewiseContMDiffOn I 1 σ a b → σ a = γ a → σ b = γ b →
      energy I γ a b ≤ energy I σ a b) :
    (∀ σ : ℝ → M, IsPiecewiseContMDiffOn I 1 σ a b → σ a = γ a → σ b = γ b →
      Manifold.pathELength I γ a b ≤ Manifold.pathELength I σ a b) ∧
    2 * (b - a) * energy I γ a b = (Manifold.pathELength I γ a b).toReal ^ 2 ∧
    Manifold.pathELength I γ a b = ENNReal.ofReal √(2 * (b - a) * energy I γ a b) := by
  have hab : 0 < b - a := sub_pos.2 hγ.lt
  have hkey : ∀ σ : ℝ → M, IsPiecewiseContMDiffOn I 1 σ a b → σ a = γ a → σ b = γ b →
      2 * (b - a) * energy I γ a b ≤ (Manifold.pathELength I σ a b).toReal ^ 2 := by
    intro σ hσ hσa hσb
    have hε_bound : ∀ ε : ℝ, 0 < ε →
        2 * (b - a) * energy I γ a b ≤
          ((Manifold.pathELength I σ a b).toReal + ε * (b - a)) ^ 2 := by
      intro ε hε
      obtain ⟨τ, hτ_pw, hτa, hτb, hτ_E⟩ := hσ.exists_reparametrization_energy_le hε hγ.lt
      have hE_le : energy I γ a b ≤
          (∫ t in a..b, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2)) ^ 2 / (2 * (b - a)) :=
        (hmin τ hτ_pw (hτa.trans hσa) (hτb.trans hσb)).trans hτ_E
      have hmul : 2 * (b - a) * energy I γ a b ≤
          (∫ t in a..b, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2)) ^ 2 := by
        have hpos : 0 < 2 * (b - a) := by positivity
        exact (le_div_iff₀' hpos).1 hE_le
      have hreg_le : (∫ t in a..b, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2)) ≤
          (Manifold.pathELength I σ a b).toReal + ε * (b - a) := by
        rw [hσ.toReal_pathELength_eq_integral]
        have hpt : ∀ t ∈ Icc a b, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2) ≤
            ‖curveVelocity I σ t‖ + ε := fun t _ ↦ by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          nlinarith [norm_nonneg (curveVelocity I σ t)]
        calc ∫ t in a..b, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2)
            ≤ ∫ t in a..b, (‖curveVelocity I σ t‖ + ε) :=
              intervalIntegral.integral_mono_on hγ.lt.le (hσ.intervalIntegrable_regSpeed ε)
                (hσ.intervalIntegrable_norm_curveVelocity.add intervalIntegrable_const) hpt
          _ = (∫ t in a..b, ‖curveVelocity I σ t‖) + ∫ _ in a..b, ε :=
              intervalIntegral.integral_add hσ.intervalIntegrable_norm_curveVelocity
                intervalIntegrable_const
          _ = (∫ t in a..b, ‖curveVelocity I σ t‖) + ε * (b - a) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have hreg_nonneg : 0 ≤ ∫ t in a..b, √(‖curveVelocity I σ t‖ ^ 2 + ε ^ 2) :=
        intervalIntegral.integral_nonneg hγ.lt.le fun _ _ ↦ Real.sqrt_nonneg _
      exact hmul.trans (sq_le_sq' (by linarith) hreg_le)
    by_contra hlt
    push Not at hlt
    set L := (Manifold.pathELength I σ a b).toReal
    set A := 2 * (b - a) * energy I γ a b
    have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
    have hdiff : 0 < A - L ^ 2 := sub_pos.2 hlt
    let δ : ℝ := min 1 ((A - L ^ 2) / (2 * (b - a) * (2 * L + (b - a))))
    have hdenom : 0 < 2 * (b - a) * (2 * L + (b - a)) := by positivity
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hdiff hdenom)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ (A - L ^ 2) / (2 * (b - a) * (2 * L + (b - a))) := min_le_right _ _
    have hbound := hε_bound δ hδ_pos
    have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
    have hexpand : (L + δ * (b - a)) ^ 2 - L ^ 2 ≤ δ * ((b - a) * (2 * L + (b - a))) := by
      have : (L + δ * (b - a)) ^ 2 - L ^ 2 =
          2 * L * (b - a) * δ + (b - a) ^ 2 * δ ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (b - a)]
    have hhalf : δ * ((b - a) * (2 * L + (b - a))) ≤ (A - L ^ 2) / 2 := by
      have h1 : δ * (2 * (b - a) * (2 * L + (b - a))) ≤ A - L ^ 2 := (le_div_iff₀ hdenom).1 hδ_le2
      linarith
    linarith
  have hlen_min : ∀ σ : ℝ → M, IsPiecewiseContMDiffOn I 1 σ a b → σ a = γ a → σ b = γ b →
      Manifold.pathELength I γ a b ≤ Manifold.pathELength I σ a b := by
    intro σ hσ hσa hσb
    have hsq : (Manifold.pathELength I γ a b).toReal ^ 2 ≤
        (Manifold.pathELength I σ a b).toReal ^ 2 :=
      hγ.toReal_pathELength_sq_le_energy.trans (hkey σ hσ hσa hσb)
    have hle_real : (Manifold.pathELength I γ a b).toReal ≤
        (Manifold.pathELength I σ a b).toReal := by
      nlinarith [ENNReal.toReal_nonneg (a := Manifold.pathELength I γ a b),
        ENNReal.toReal_nonneg (a := Manifold.pathELength I σ a b)]
    exact (ENNReal.toReal_le_toReal hγ.pathELength_ne_top hσ.pathELength_ne_top).1 hle_real
  have hsharp : 2 * (b - a) * energy I γ a b = (Manifold.pathELength I γ a b).toReal ^ 2 :=
    le_antisymm (hkey γ hγ rfl rfl) hγ.toReal_pathELength_sq_le_energy
  have hsqrt : Manifold.pathELength I γ a b =
      ENNReal.ofReal √(2 * (b - a) * energy I γ a b) := by
    rw [hsharp, Real.sqrt_sq ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hγ.pathELength_ne_top]
  exact ⟨hlen_min, hsharp, hsqrt⟩

/-- Every energy minimizer is a length minimizer. -/
theorem IsEnergyMinimizer.isLengthMinimizer {γ : ℝ → M} {a b : ℝ}
    (hγ : IsEnergyMinimizer I γ a b) : IsLengthMinimizer I γ a b :=
  ⟨hγ.1, (action_minimizing_implies_arcLength_minimizing hγ.1 hγ.2).1⟩

/-- Every `C¹` energy minimizer on `[a, b]` has constant Riemannian speed `L(γ) / (b - a)`
throughout `[a, b]`. -/
theorem action_minimizing_const_speed_of_contMDiffOn {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hmin : ∀ σ : ℝ → M, IsPiecewiseContMDiffOn I 1 σ a b → σ a = γ a → σ b = γ b →
      energy I γ a b ≤ energy I σ a b) :
    ∀ t ∈ Icc a b,
      ‖curveVelocityWithin I γ (Icc a b) t‖ = (Manifold.pathELength I γ a b).toReal / (b - a) := by
  have hpw : IsPiecewiseContMDiffOn I 1 γ a b := .of_contMDiffOn hab hγ
  have hsharp := (action_minimizing_implies_arcLength_minimizing hpw hmin).2.1
  have hU : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc a b) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc hab)
  set v : ℝ → ℝ := fun t ↦ ‖curveVelocityWithin I γ (Icc a b) t‖
  set c : ℝ := (Manifold.pathELength I γ a b).toReal / (b - a)
  have hv_cont : ContinuousOn v (Icc a b) := hγ.continuousOn_norm_curveVelocityWithin hU
  have hv_int : IntervalIntegrable v volume a b :=
    (hv_cont.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have hv2_int : IntervalIntegrable (fun t ↦ v t ^ 2) volume a b :=
    ((hv_cont.pow 2).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have hv_sum : ∫ t in a..b, v t = (Manifold.pathELength I γ a b).toReal := by
    rw [hpw.toReal_pathELength_eq_integral]
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le hab.le] at ht
    simp only [v, curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hv2_sum : ∫ t in a..b, v t ^ 2 = 2 * energy I γ a b := by
    rw [energy_eq_integral_curveVelocityWithin (I := I) γ (s := Icc a b)
      (by rw [uIcc_of_le hab.le])]
    ring
  have hzero : ∫ t in a..b, (v t - c) ^ 2 = 0 := by
    have hexp : (fun t ↦ (v t - c) ^ 2) = fun t ↦ v t ^ 2 + (-2 * c) * v t + c ^ 2 := by
      ext t; ring
    rw [hexp, intervalIntegral.integral_add
      (hv2_int.add (hv_int.const_mul (-2 * c))) intervalIntegrable_const,
      intervalIntegral.integral_add hv2_int (hv_int.const_mul (-2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      hv2_sum, hv_sum]
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    have hE : 2 * energy I γ a b = (Manifold.pathELength I γ a b).toReal ^ 2 / (b - a) := by
      rw [eq_div_iff hba]
      linarith
    rw [hE]
    simp only [c]
    field_simp
    ring
  have hcont_sq : ContinuousOn (fun t ↦ (v t - c) ^ 2) (Icc a b) :=
    (hv_cont.sub continuousOn_const).pow 2
  have hzero_on : ∀ t ∈ Icc a b, (v t - c) ^ 2 = 0 := by
    intro t ht
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc] at hzero
    exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hcont_sq.integrableOn_compact isCompact_Icc)).1 hzero |> fun hae ↦ by
        by_contra hne
        have hpos : 0 < (v t - c) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        have hev : ∀ᶠ x in 𝓝[Icc a b] t, 0 < (v x - c) ^ 2 :=
          (hcont_sq t ht).eventually (Ioi_mem_nhds hpos)
        rw [eventually_nhdsWithin_iff] at hev
        obtain ⟨U, hU_sub, hU_open, htU⟩ := mem_nhds_iff.1 hev
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 hU_open t htU
        have hpos_meas : 0 < volume (Icc a b ∩ Metric.ball t δ) := by
          rcases lt_or_ge t b with htb | htb
          · let r := min (t + δ / 2) b
            have htr : t < r := lt_min (by linarith) htb
            have hsub : Ioo t r ⊆ Icc a b ∩ Metric.ball t δ := fun x hx ↦ by
              refine ⟨⟨ht.1.trans hx.1.le, hx.2.le.trans (min_le_right _ _)⟩, ?_⟩
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
              linarith [hx.2, min_le_left (t + δ / 2) b]
            exact (by simp [Real.volume_Ioo, htr] : 0 < volume (Ioo t r)).trans_le
              (measure_mono hsub)
          · let l := max (t - δ / 2) a
            have hlt : l < t := max_lt (by linarith) (hab.trans_le htb)
            have hsub : Ioo l t ⊆ Icc a b ∩ Metric.ball t δ := fun x hx ↦ by
              refine ⟨⟨(le_max_right _ _).trans hx.1.le, hx.2.le.trans ht.2⟩, ?_⟩
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hx.2)]
              linarith [hx.1, le_max_left (t - δ / 2) a]
            exact (by simp [Real.volume_Ioo, hlt] : 0 < volume (Ioo l t)).trans_le
              (measure_mono hsub)
        have hmeas_zero : volume (Icc a b ∩ Metric.ball t δ) = 0 := by
          have h1 : ∀ᵐ x ∂volume, x ∈ Icc a b → (v x - c) ^ 2 = 0 :=
            (ae_restrict_iff' measurableSet_Icc).1 hae
          rw [ae_iff] at h1
          have hsub : Icc a b ∩ Metric.ball t δ ⊆ {x | ¬(x ∈ Icc a b → (v x - c) ^ 2 = 0)} :=
            fun x hx h_imp ↦ (hU_sub (hball hx.2) hx.1).ne' (h_imp hx.1)
          exact measure_mono_null hsub h1
        exact hpos_meas.ne' hmeas_zero
  intro t ht
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (hzero_on t ht))

end PiecewiseIntegrability

/-! ### Positive and negative witnesses on `ℝ` -/

section Witnesses

private local instance : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ)) (n := ω)

private def tangentToReal {x : ℝ} (v : TangentSpace 𝓘(ℝ, ℝ) x) : ℝ := v

private lemma norm_tangentSpace_real (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    ‖v‖ = |tangentToReal v| := by
  have hsq : ‖v‖ ^ 2 = |tangentToReal v| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sq_abs]
    change tangentToReal v * tangentToReal v = _
    ring
  nlinarith [norm_nonneg v, abs_nonneg (tangentToReal v)]

/-- In `ℝ`, the arc length of any piecewise `C¹` curve from `0` to `1` is at least `1`. -/
private theorem one_le_toReal_pathELength_real {σ : ℝ → ℝ}
    (hσ : IsPiecewiseContMDiffOn 𝓘(ℝ, ℝ) 1 σ 0 1) (h0 : σ 0 = 0) (h1 : σ 1 = 1) :
    1 ≤ (Manifold.pathELength 𝓘(ℝ, ℝ) σ 0 1).toReal := by
  have hint : ∀ u v, u < v → ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 σ (Icc u v) →
      σ v - σ u ≤ ∫ t in u..v, ‖curveVelocity 𝓘(ℝ, ℝ) σ t‖ := by
    intro u v huv hpiece
    have hcd : ContDiffOn ℝ 1 σ (Icc u v) := contMDiffOn_iff_contDiffOn.1 hpiece
    have hdiff : ∀ t ∈ Icc u v, HasDerivWithinAt σ (derivWithin σ (Icc u v) t) (Icc u v) t :=
      fun t ht ↦ (hcd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hcont : ContinuousOn (derivWithin σ (Icc u v)) (Icc u v) :=
      hcd.continuousOn_derivWithin (uniqueDiffOn_Icc huv) le_rfl
    have hftc : ∫ t in u..v, derivWithin σ (Icc u v) t = σ v - σ u := by
      have hderiv_Ioo : ∀ t ∈ Ioo u v, HasDerivAt σ (derivWithin σ (Icc u v) t) t := fun t ht ↦
        (hdiff t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv.le hcd.continuousOn
        hderiv_Ioo (hcont.mono (by rw [uIcc_of_le huv.le])).intervalIntegrable
    rw [← hftc]
    have hcongr : ∫ t in u..v, ‖curveVelocity 𝓘(ℝ, ℝ) σ t‖ =
        ∫ t in u..v, |derivWithin σ (Icc u v) t| := by
      refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le huv.le] at ht
      have hmem : Icc u v ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      rw [norm_tangentSpace_real]
      have hvel_eq : tangentToReal (curveVelocity 𝓘(ℝ, ℝ) σ t) = derivWithin σ (Icc u v) t := by
        rw [← curveVelocityWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ)) hmem]
        exact curveVelocityWithin_eq_derivWithin (γ := σ) (s := Icc u v) (t := t)
      rw [hvel_eq]
    rw [hcongr]
    exact intervalIntegral.integral_mono_on huv.le
      (hcont.mono (by rw [uIcc_of_le huv.le])).intervalIntegrable
      (hcont.abs.mono (by rw [uIcc_of_le huv.le])).intervalIntegrable
      fun t _ ↦ le_abs_self _
  have htotal : σ 1 - σ 0 ≤ ∫ t in (0 : ℝ)..1, ‖curveVelocity 𝓘(ℝ, ℝ) σ t‖ :=
    hσ.induction_on
      (P := fun u v ↦ IsPiecewiseContMDiffOn 𝓘(ℝ, ℝ) 1 σ u v →
        σ v - σ u ≤ ∫ t in u..v, ‖curveVelocity 𝓘(ℝ, ℝ) σ t‖)
      (fun u v huv hpiece _ ↦ hint u v huv hpiece)
      (fun u v w huv hvw ih₁ ih₂ hσ_uw ↦ by
        have h₁ := ih₁ (hσ_uw.mono le_rfl huv hvw.le)
        have h₂ := ih₂ (hσ_uw.mono huv.le hvw le_rfl)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hσ_uw.mono le_rfl huv hvw.le).intervalIntegrable_norm_curveVelocity
          (hσ_uw.mono huv.le hvw le_rfl).intervalIntegrable_norm_curveVelocity]
        linarith)
      hσ
  rw [hσ.toReal_pathELength_eq_integral]
  linarith

/-- Positive witness: the identity curve `t ↦ t` on `[0, 1]` in `ℝ` minimizes both energy and
arc length. -/
theorem isEnergyMinimizer_id_real :
    IsEnergyMinimizer 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 1 ∧
      IsLengthMinimizer 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 1 := by
  have hE_id : energy 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 1 = 1 / 2 := by
    rw [energy_def]
    have hvel : (fun t : ℝ ↦ ‖curveVelocity 𝓘(ℝ, ℝ) (id : ℝ → ℝ) t‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext t
      rw [norm_tangentSpace_real]
      have h1 : tangentToReal (curveVelocity 𝓘(ℝ, ℝ) (id : ℝ → ℝ) t) = 1 :=
        (curveVelocity_eq_deriv (γ := (id : ℝ → ℝ)) (t := t)).trans (deriv_id t)
      rw [h1]
      norm_num
    rw [hvel, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hid_min : IsEnergyMinimizer 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 1 := by
    refine ⟨.of_contMDiffOn zero_lt_one contMDiffOn_id, fun σ hσ h0 h1 ↦ ?_⟩
    have hlen := one_le_toReal_pathELength_real hσ h0 h1
    have hcs := hσ.toReal_pathELength_sq_le_energy
    rw [hE_id]
    nlinarith
  exact ⟨hid_min, hid_min.isLengthMinimizer⟩

/-- Negative witness: `t ↦ t²` on `[0, 1]` in `ℝ` minimizes arc length (length `1`) among all
piecewise `C¹` curves from `0` to `1`, yet is NOT an energy minimizer (energy `2/3 > 1/2`),
showing that the converse of `action_minimizing_implies_arcLength_minimizing` fails without
constant speed. -/
theorem isLengthMinimizer_sq_real_not_isEnergyMinimizer :
    IsLengthMinimizer 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t ^ 2) 0 1 ∧
      ¬ IsEnergyMinimizer 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t ^ 2) 0 1 := by
  let γ : ℝ → ℝ := fun t ↦ t ^ 2
  have hγ_cd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 γ (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.2 ((contDiff_id.pow 2).contDiffOn)
  have hγ_pw : IsPiecewiseContMDiffOn 𝓘(ℝ, ℝ) 1 γ 0 1 := .of_contMDiffOn zero_lt_one hγ_cd
  have hvel : ∀ t : ℝ, tangentToReal (curveVelocity 𝓘(ℝ, ℝ) γ t) = 2 * t := fun t ↦ by
    change curveVelocity 𝓘(ℝ, ℝ) γ t = 2 * t
    rw [curveVelocity_eq_deriv]
    change deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t
    rw [(hasDerivAt_pow 2 t).deriv]
    simp
  have hL_sq : (Manifold.pathELength 𝓘(ℝ, ℝ) γ 0 1).toReal = 1 := by
    rw [hγ_pw.toReal_pathELength_eq_integral]
    have hcongr : ∫ t in (0 : ℝ)..1, ‖curveVelocity 𝓘(ℝ, ℝ) γ t‖ = ∫ t in (0 : ℝ)..1, (2 * t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [norm_tangentSpace_real, hvel t, abs_of_nonneg (by linarith [ht.1])]
    rw [hcongr]
    have hftc : ∫ t in (0 : ℝ)..1, (2 * t) = (1 : ℝ) ^ 2 - (0 : ℝ) ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2)
        (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    rw [hftc]
    norm_num
  have hlen_min : IsLengthMinimizer 𝓘(ℝ, ℝ) γ 0 1 := by
    refine ⟨hγ_pw, fun σ hσ h0 h1 ↦ ?_⟩
    have h1le := one_le_toReal_pathELength_real hσ (by simpa [γ] using h0) (by simpa [γ] using h1)
    exact (ENNReal.toReal_le_toReal hγ_pw.pathELength_ne_top hσ.pathELength_ne_top).1 (by linarith)
  have hnot_E : ¬ IsEnergyMinimizer 𝓘(ℝ, ℝ) γ 0 1 := by
    intro hE_min
    have hE_le := hE_min.2 (id : ℝ → ℝ) (.of_contMDiffOn zero_lt_one contMDiffOn_id)
      (by simp [γ]) (by simp [γ])
    have hE_id : energy 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 1 = 1 / 2 := by
      rw [energy_def]
      have h1 : (fun t : ℝ ↦ ‖curveVelocity 𝓘(ℝ, ℝ) (id : ℝ → ℝ) t‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext t
        rw [norm_tangentSpace_real]
        have h1' : tangentToReal (curveVelocity 𝓘(ℝ, ℝ) (id : ℝ → ℝ) t) = 1 :=
          (curveVelocity_eq_deriv (γ := (id : ℝ → ℝ)) (t := t)).trans (deriv_id t)
        rw [h1']
        norm_num
      rw [h1, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    have hE_sq : energy 𝓘(ℝ, ℝ) γ 0 1 = 2 / 3 := by
      rw [energy_def]
      have h2 : (fun t : ℝ ↦ ‖curveVelocity 𝓘(ℝ, ℝ) γ t‖ ^ 2) = fun t ↦ 4 * t ^ 2 := by
        ext t
        rw [norm_tangentSpace_real, hvel t, sq_abs]
        ring
      have hftc : ∫ t in (0 : ℝ)..1, (4 * t ^ 2) = 4 / 3 * (1 : ℝ) ^ 3 - 4 / 3 * (0 : ℝ) ^ 3 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ 4 / 3 * t ^ 3)
          (fun t _ ↦ by
            convert (hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ) using 1
            ring)
          ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1)
      rw [h2, hftc]
      norm_num
    linarith
  exact ⟨hlen_min, hnot_E⟩

end Witnesses

end TauCeti.Manifold
