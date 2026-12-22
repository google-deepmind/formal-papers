module

public import PaperLib.Analysis.KasparovAssembly.IndexPairing.ShiftWitness
public import PaperLib.Analysis.NormaloidOperator.Hyponormal
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import PaperLib.Analysis.OperatorTheory.VoiculescuPackingBound
import PaperLib.Analysis.OperatorDilation.MonotoneLimit
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Putnam's Inequality for Hyponormal Operators

Putnam's area-measure inequality for hyponormal operators on complex Hilbert spaces, proved
unconditionally under standard Lean axioms via Vitali disk packing and Voiculescu's disk-packing
self-commutator bound (`PaperLib.Analysis.OperatorTheory.VoiculescuPackingBound`), together
with its null-area normality corollary, normal and finite-dimensional base cases, a non-hyponormal
sharpness counterexample (`shift2Op`), and equality for the unilateral shift `lp.unilateralShift`.

## Main results

* `ContinuousLinearMap.IsHyponormal.putnam_inequality`:
  `ENNReal.ofReal (Real.pi * ‖T.adjoint * T - T * T.adjoint‖) ≤`
  `MeasureTheory.volume (spectrum ℂ T)`.
* `ContinuousLinearMap.IsHyponormal.norm_selfCommutator_le_div_pi`:
  `‖T.adjoint * T - T * T.adjoint‖ ≤ (MeasureTheory.volume (spectrum ℂ T)).toReal / Real.pi`.
* `ContinuousLinearMap.IsHyponormal.isStarNormal_of_volume_spectrum_eq_zero`: any hyponormal
  operator whose spectrum has planar Lebesgue measure zero is normal.
* `ContinuousLinearMap.putnam_inequality_of_isStarNormal`,
  `ContinuousLinearMap.IsHyponormal.putnam_inequality_of_finiteDimensional`: direct normal and
  finite-dimensional proofs.
* `ContinuousLinearMap.not_isHyponormal_shift2Op`,
  `ContinuousLinearMap.shift2Op_violates_putnam_inequality`: sharpness witness refuting the
  inequality when hyponormality is omitted.
* `lp.isHyponormal_unilateralShift`, `lp.spectrum_unilateralShift`,
  `lp.putnam_eq_unilateralShift`: exact equality for the unilateral shift on `ℓ²(ℕ)`.

## References

* C. R. Putnam, *An inequality for the area of hyponormal spectra*, Math. Z. **116** (1970),
  323–330.
* D. Voiculescu, *A Hilbert space proof of Putnam's inequality*, in *Operator Algebras and
  Operator Theory*, Pitman Res. Notes Math. Ser. **271** (1992), 205–207.
* Sameer Chavan, Md. Ramiz Reza, Shanola S. Sequeira, *Sum of self-commutators of commuting
  operators*, arXiv:2609.19287 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ContinuousLinearMap

section VitaliPacking

private lemma complex_volume_closedBall_toReal (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (MeasureTheory.volume (Metric.closedBall c r)).toReal = Real.pi * r ^ 2 := by
  rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]

private lemma complex_volume_ball_toReal (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (MeasureTheory.volume (Metric.ball c r)).toReal = Real.pi * r ^ 2 := by
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]

private lemma exists_finite_disjoint_closedBall_packing
    {K : Set ℂ} (hK : IsCompact K) {R : ℝ} (hR : 0 < R)
    (hKR : K ⊆ Metric.ball (0 : ℂ) R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (z : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∀ j, Metric.closedBall (z j) (r j) ⊆ Metric.ball (0 : ℂ) R \ K) ∧
      Pairwise (Disjoint on fun j ↦ Metric.closedBall (z j) (r j)) ∧
      Real.pi * R ^ 2 - (MeasureTheory.volume K).toReal - ε ≤
        ∑ j : Fin m, Real.pi * r j ^ 2 := by
  let s : Set ℂ := Metric.ball (0 : ℂ) R \ K
  have hs_open : IsOpen s := Metric.isOpen_ball.sdiff hK.isClosed
  let t : Set (ℂ × ℝ) := {p | 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ s}
  have hB : ∀ p ∈ t, Metric.closedBall p.1 p.2 ⊆ Metric.closedBall p.1 p.2 := fun _ _ ↦ Subset.rfl
  have hμB : ∀ p ∈ t,
      MeasureTheory.volume (Metric.closedBall p.1 (3 * p.2)) ≤
        ((9 : ℝ≥0) : ℝ≥0∞) * MeasureTheory.volume (Metric.closedBall p.1 p.2) := by
    intro p _
    rw [Complex.volume_closedBall, Complex.volume_closedBall,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), mul_pow]
    have h9 : ENNReal.ofReal 3 ^ 2 = ((9 : ℝ≥0) : ℝ≥0∞) := by
      rw [show (3 : ℝ) = ((3 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
      norm_cast
    rw [h9, mul_assoc]
  have h_int : ∀ p ∈ t, (interior (Metric.closedBall p.1 p.2)).Nonempty := fun p hp ↦
    ⟨p.1, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self hp.1)⟩
  have h_cl : ∀ p ∈ t, IsClosed (Metric.closedBall p.1 p.2) := fun _ _ ↦ Metric.isClosed_closedBall
  have h_fine : ∀ x ∈ s, ∀ δ > (0 : ℝ), ∃ p ∈ t, p.2 ≤ δ ∧ p.1 = x := by
    intro x hx δ hδ
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hs_open x hx
    let r₀ : ℝ := min δ (ρ / 2)
    have hr₀_pos : 0 < r₀ := lt_min hδ (half_pos hρ_pos)
    have hr₀_lt : r₀ < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ_pos)
    exact ⟨(x, r₀), ⟨hr₀_pos, (Metric.closedBall_subset_ball hr₀_lt).trans hρ_sub⟩,
      min_le_left _ _, rfl⟩
  obtain ⟨u, hu_sub, hu_cnt, hu_disj, h_ae⟩ :=
    Vitali.exists_disjoint_covering_ae MeasureTheory.volume s t 9 Prod.snd Prod.fst
      (fun p ↦ Metric.closedBall p.1 p.2) hB hμB h_int h_cl h_fine
  let U : Set ℂ := ⋃ p ∈ u, Metric.closedBall p.1 p.2
  have hU_sub : U ⊆ s := iUnion₂_subset fun p hp ↦ (hu_sub hp).2
  have hvol_U_eq : MeasureTheory.volume U = MeasureTheory.volume s := by
    refine le_antisymm (measure_mono hU_sub) ?_
    calc MeasureTheory.volume s
        ≤ MeasureTheory.volume (U ∪ (s \ U)) := measure_mono fun x hx ↦ by
          by_cases hxU : x ∈ U
          · exact Or.inl hxU
          · exact Or.inr ⟨hx, hxU⟩
      _ ≤ MeasureTheory.volume U + MeasureTheory.volume (s \ U) := measure_union_le _ _
      _ = MeasureTheory.volume U := by rw [h_ae, add_zero]
  have hvol_ball_ne_top : MeasureTheory.volume (Metric.ball (0 : ℂ) R) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hvol_s : MeasureTheory.volume s =
      MeasureTheory.volume (Metric.ball (0 : ℂ) R) - MeasureTheory.volume K :=
    measure_sdiff hKR hK.measurableSet.nullMeasurableSet hK.measure_lt_top.ne
  have hvol_s_ne_top : MeasureTheory.volume s ≠ ⊤ :=
    ne_top_of_le_ne_top hvol_ball_ne_top (measure_mono sdiff_subset)
  have hvol_s_toReal : (MeasureTheory.volume s).toReal =
      Real.pi * R ^ 2 - (MeasureTheory.volume K).toReal := by
    rw [hvol_s, ENNReal.toReal_sub_of_le (measure_mono hKR) hvol_ball_ne_top,
      complex_volume_ball_toReal 0 hR.le]
  have : Countable u := hu_cnt.to_subtype
  have hU_tsum : MeasureTheory.volume U =
      ∑' p : u, MeasureTheory.volume (Metric.closedBall p.val.1 p.val.2) := by
    have hU_eq : U = ⋃ p : u, Metric.closedBall p.val.1 p.val.2 := by ext x; simp [U]
    rw [hU_eq, measure_iUnion]
    · intro a b hab; exact hu_disj a.property b.property (Subtype.coe_ne_coe.mpr hab)
    · intro _; exact Metric.isClosed_closedBall.measurableSet
  have htsum_ne_top : (∑' p : u, MeasureTheory.volume (Metric.closedBall p.val.1 p.val.2)) ≠ ⊤ := by
    rw [← hU_tsum, hvol_U_eq]; exact hvol_s_ne_top
  have hsumm : Summable fun p : u ↦
      (MeasureTheory.volume (Metric.closedBall p.val.1 p.val.2)).toReal :=
    ENNReal.summable_toReal htsum_ne_top
  have hhasSum : HasSum
      (fun p : u ↦ (MeasureTheory.volume (Metric.closedBall p.val.1 p.val.2)).toReal)
      (MeasureTheory.volume s).toReal := by
    rw [← hvol_U_eq, hU_tsum, ENNReal.tsum_toReal_eq fun p ↦
      ne_top_of_le_ne_top htsum_ne_top (le_tsum _ p)]
    exact hsumm.hasSum
  have hev : ∀ᶠ F : Finset u in atTop,
      (MeasureTheory.volume s).toReal - ε <
        ∑ p ∈ F, (MeasureTheory.volume (Metric.closedBall p.val.1 p.val.2)).toReal :=
    hhasSum.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨F, hF⟩ := hev.exists
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun j ↦ (e j).val.val.1, fun j ↦ (e j).val.val.2,
    fun j ↦ (hu_sub (e j).val.property).1, fun j ↦ (hu_sub (e j).val.property).2, ?_, ?_⟩
  · intro j l hjl
    exact hu_disj (e j).val.property (e l).val.property fun heq ↦
      hjl (e.injective (Subtype.ext (Subtype.ext heq)))
  · rw [← hvol_s_toReal]
    have hsum_eq : ∑ j : Fin F.card, Real.pi * ((e j).val.val.2) ^ 2 =
        ∑ p ∈ F, (MeasureTheory.volume (Metric.closedBall p.val.1 p.val.2)).toReal := by
      rw [Fintype.sum_equiv e _ (fun p : F ↦ Real.pi * p.val.val.2 ^ 2) (fun _ ↦ rfl),
        Finset.sum_coe_sort F (fun p : u ↦ Real.pi * p.val.2 ^ 2)]
      refine Finset.sum_congr rfl fun p _ ↦
        (complex_volume_closedBall_toReal p.val.1 (hu_sub p.property).1.le).symm
    rw [hsum_eq]; exact hF.le

end VitaliPacking

section Putnam

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Putnam's Inequality** (C. R. Putnam, *An inequality for the area of hyponormal spectra*,
*Math. Z.* **116** (1970), 323–330, Theorem 1). For every hyponormal operator `T` on a complex
Hilbert space, `π * ‖T^* T - T T^*‖` is bounded above by the planar Lebesgue measure of
`spectrum ℂ T`. -/
theorem IsHyponormal.putnam_inequality {T : H →L[ℂ] H} (hT : T.IsHyponormal) :
    ENNReal.ofReal (Real.pi * ‖T.adjoint * T - T * T.adjoint‖) ≤
      MeasureTheory.volume (spectrum ℂ T) := by
  let D : H →L[ℂ] H := T.adjoint * T - T * T.adjoint
  have hD_pos : D.IsPositive := ContinuousLinearMap.le_def.mp ((isHyponormal_iff T).mp hT)
  have hunit : ∀ e : H, ‖e‖ = 1 →
      Real.pi * RCLike.re ⟪D e, e⟫_ℂ ≤ (MeasureTheory.volume (spectrum ℂ T)).toReal := by
    intro e he
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let R : ℝ := ‖T‖ + 1
    have hR : 0 < R := by positivity
    have hTR : ‖T‖ ≤ R := by linarith
    have hKR : spectrum ℂ T ⊆ Metric.ball (0 : ℂ) R := by
      intro μ hμ
      rw [Metric.mem_ball, dist_zero_right]
      have : Nontrivial H := ⟨⟨e, 0, fun h0 ↦ by simp [h0] at he⟩⟩
      exact (spectrum.norm_le_norm_of_mem hμ).trans_lt (by linarith)
    obtain ⟨m, z, r, hr_pos, hball, hdisj, hpack⟩ :=
      exists_finite_disjoint_closedBall_packing (spectrum.isCompact ℂ T) hR hKR hε
    have hvoic :=
      PaperLib.ContinuousLinearMap.IsHyponormal.re_inner_selfCommutator_add_sum_sq_le
        hT he hR hTR z r hr_pos hball hdisj
    have hmul : Real.pi * RCLike.re ⟪D e, e⟫_ℂ + ∑ j : Fin m, Real.pi * r j ^ 2 ≤
        Real.pi * R ^ 2 := by
      rw [← Finset.mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left hvoic Real.pi_pos.le
    linarith
  have hC0 : 0 ≤ (MeasureTheory.volume (spectrum ℂ T)).toReal / Real.pi :=
    div_nonneg ENNReal.toReal_nonneg Real.pi_pos.le
  have hquad : ∀ y : H,
      RCLike.re ⟪D y, y⟫_ℂ ≤
        ((MeasureTheory.volume (spectrum ℂ T)).toReal / Real.pi) * ‖y‖ ^ 2 := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let a : ℂ := ((‖y‖⁻¹ : ℝ) : ℂ)
      let e : H := a • y
      have he : ‖e‖ = 1 := by
        dsimp [e, a]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
          inv_mul_cancel₀ hy_pos.ne']
      have hre : RCLike.re ⟪D e, e⟫_ℂ = ‖y‖⁻¹ ^ 2 * RCLike.re ⟪D y, y⟫_ℂ := by
        dsimp [e]
        rw [map_smul, inner_smul_left, inner_smul_right]
        have ha : starRingEnd ℂ a * a = ((‖y‖⁻¹ ^ 2 : ℝ) : ℂ) := by
          dsimp [a]; rw [Complex.conj_ofReal]; push_cast; ring
        rw [← mul_assoc, ha, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
      have h1 : RCLike.re ⟪D e, e⟫_ℂ ≤ (MeasureTheory.volume (spectrum ℂ T)).toReal / Real.pi :=
        (le_div_iff₀' Real.pi_pos).mpr (hunit e he)
      rw [hre] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖y‖)
      have hcancel : ‖y‖⁻¹ ^ 2 * RCLike.re ⟪D y, y⟫_ℂ * ‖y‖ ^ 2 = RCLike.re ⟪D y, y⟫_ℂ := by
        field_simp [hy_pos.ne']
      linarith
  have hnorm_le : ‖D‖ ≤ (MeasureTheory.volume (spectrum ℂ T)).toReal / Real.pi :=
    hD_pos.opNorm_le_of_re_inner_le hC0 hquad
  have hfin : MeasureTheory.volume (spectrum ℂ T) ≠ ⊤ :=
    (spectrum.isCompact ℂ T).measure_lt_top.ne
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mpr ((le_div_iff₀' Real.pi_pos).mp hnorm_le)

/-- Real-valued form of Putnam's inequality: `‖T^* T - T T^*‖ ≤ m₂(σ(T)) / π`. Since
`spectrum ℂ T` is compact, its planar Lebesgue measure is finite. -/
theorem IsHyponormal.norm_selfCommutator_le_div_pi {T : H →L[ℂ] H} (hT : T.IsHyponormal) :
    ‖T.adjoint * T - T * T.adjoint‖ ≤
      (MeasureTheory.volume (spectrum ℂ T)).toReal / Real.pi := by
  have hfin : MeasureTheory.volume (spectrum ℂ T) ≠ ⊤ :=
    (spectrum.isCompact ℂ T).measure_lt_top.ne
  have hle' : Real.pi * ‖T.adjoint * T - T * T.adjoint‖ ≤
      (MeasureTheory.volume (spectrum ℂ T)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hT.putnam_inequality
  exact (le_div_iff₀' Real.pi_pos).mpr hle'

/-- **Putnam's Null-Area Normality Theorem**: every hyponormal operator on a complex Hilbert space
whose spectrum has planar Lebesgue measure zero is normal. -/
theorem IsHyponormal.isStarNormal_of_volume_spectrum_eq_zero {T : H →L[ℂ] H}
    (hT : T.IsHyponormal) (hvol : MeasureTheory.volume (spectrum ℂ T) = 0) :
    IsStarNormal T := by
  have hle := hT.putnam_inequality
  rw [hvol, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  have hnorm : ‖T.adjoint * T - T * T.adjoint‖ = 0 :=
    le_antisymm (le_of_not_gt fun hgt ↦ (mul_pos Real.pi_pos hgt).not_ge hle) (norm_nonneg _)
  have hsub : T.adjoint * T - T * T.adjoint = 0 := norm_eq_zero.mp hnorm
  have hcomm : Commute (star T) T := by
    rw [star_eq_adjoint]; exact sub_eq_zero.mp hsub
  exact ⟨hcomm⟩

/-- Normal operators satisfy Putnam's inequality unconditionally under standard Lean axioms. -/
theorem putnam_inequality_of_isStarNormal {T : H →L[ℂ] H} (hN : IsStarNormal T) :
    ENNReal.ofReal (Real.pi * ‖T.adjoint * T - T * T.adjoint‖) ≤
      MeasureTheory.volume (spectrum ℂ T) := by
  have hsub : T.adjoint * T - T * T.adjoint = 0 := by
    rw [← star_eq_adjoint]; exact sub_eq_zero.mpr hN.star_comm_self.eq
  rw [hsub, norm_zero, mul_zero, ENNReal.ofReal_zero]
  exact bot_le

/-- Finite-dimensional hyponormal operators satisfy Putnam's inequality unconditionally under
standard Lean axioms. -/
theorem IsHyponormal.putnam_inequality_of_finiteDimensional [FiniteDimensional ℂ H]
    {T : H →L[ℂ] H} (hT : T.IsHyponormal) :
    ENNReal.ofReal (Real.pi * ‖T.adjoint * T - T * T.adjoint‖) ≤
      MeasureTheory.volume (spectrum ℂ T) :=
  putnam_inequality_of_isStarNormal hT.isStarNormal_of_finiteDimensional

end Putnam

section Sharpness

private noncomputable def e1Putnam : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)

private noncomputable def e2Putnam : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)

private lemma shift2Op_adjoint_apply (x : WithLp 2 (ℂ × ℂ)) :
    shift2Op.adjoint x = WithLp.toLp 2 (0, (WithLp.ofLp x).1) := by
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [adjoint_inner_right, WithLp.prod_inner_apply, WithLp.prod_inner_apply, shift2Op_apply]
  simp

/-- The 2-dimensional nilpotent shift `shift2Op` is not hyponormal. -/
theorem not_isHyponormal_shift2Op : ¬ shift2Op.IsHyponormal := by
  intro h
  have hle := (isHyponormal_iff_norm_adjoint_le shift2Op).mp h e1Putnam
  have h1 : shift2Op e1Putnam = 0 := WithLp.ofLp_injective 2 (by simp [e1Putnam])
  have h2 : shift2Op.adjoint e1Putnam = e2Putnam :=
    WithLp.ofLp_injective 2 (by simp [shift2Op_adjoint_apply, e1Putnam, e2Putnam])
  rw [h1, h2, norm_zero] at hle
  have he2 : ‖e2Putnam‖ = 1 := by
    rw [WithLp.prod_norm_eq_of_L2]; simp [e2Putnam]
  linarith

/-- `shift2Op` violates Putnam's inequality, showing the hyponormality hypothesis in
`IsHyponormal.putnam_inequality` is sharp. -/
theorem shift2Op_violates_putnam_inequality :
    MeasureTheory.volume (spectrum ℂ shift2Op) <
      ENNReal.ofReal (Real.pi * ‖shift2Op.adjoint * shift2Op - shift2Op * shift2Op.adjoint‖) := by
  have hspec : spectrum ℂ shift2Op ⊆ ({0} : Set ℂ) := by
    intro μ hμ
    rw [Set.mem_singleton_iff]
    by_contra hne
    rw [spectrum.mem_iff] at hμ
    apply hμ
    have hpow : (-(μ⁻¹ • shift2Op)) ^ 2 = 0 := by
      rw [neg_sq, smul_pow, shift2Op_sq, smul_zero]
    have hu : IsUnit (1 + -(μ⁻¹ • shift2Op)) :=
      IsNilpotent.isUnit_one_add ⟨2, hpow⟩
    have heq : algebraMap ℂ (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) μ - shift2Op =
        algebraMap ℂ (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) μ * (1 - μ⁻¹ • shift2Op) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul,
        mul_inv_cancel₀ hne, one_smul]
    rw [heq]
    exact (IsUnit.map (algebraMap ℂ _) (Ne.isUnit hne)).mul
      (by simpa [sub_eq_add_neg] using hu)
  have hvol : MeasureTheory.volume (spectrum ℂ shift2Op) = 0 :=
    measure_mono_null hspec (by simp)
  have hpos : 0 < ‖shift2Op.adjoint * shift2Op - shift2Op * shift2Op.adjoint‖ := by
    by_contra hle
    push Not at hle
    have h0 : shift2Op.adjoint * shift2Op - shift2Op * shift2Op.adjoint = 0 :=
      norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hnorm := DFunLike.congr_fun h0 e2Putnam
    have lhs_eval : (shift2Op.adjoint * shift2Op - shift2Op * shift2Op.adjoint) e2Putnam =
        e2Putnam := WithLp.ofLp_injective 2 (by
      change (WithLp.ofLp (shift2Op.adjoint (shift2Op e2Putnam) -
        shift2Op (shift2Op.adjoint e2Putnam))) = _
      simp [shift2Op_adjoint_apply, e2Putnam])
    rw [lhs_eval] at hnorm
    have hne : e2Putnam ≠ 0 := fun h0' ↦ by
      have := congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).2) h0'
      simp [e2Putnam] at this
    exact hne hnorm
  rw [hvol, ENNReal.ofReal_pos]
  exact mul_pos Real.pi_pos hpos

end Sharpness

end ContinuousLinearMap

namespace lp

open ContinuousLinearMap

/-- The unilateral right shift `lp.unilateralShift` on `ℓ²(ℕ)` is hyponormal. -/
theorem isHyponormal_unilateralShift : unilateralShift.IsHyponormal := by
  rw [isHyponormal_iff, ContinuousLinearMap.le_def, isPositive_iff']
  have hcomm : unilateralShift.adjoint * unilateralShift -
      unilateralShift * unilateralShift.adjoint = zeroCoordProj := by
    rw [adjoint_unilateralShift, unilateralLeftShift_mul_unilateralShift,
      one_sub_unilateralShift_mul_unilateralLeftShift]
  rw [hcomm]
  refine ⟨isStarProjection_zeroCoordProj.isSelfAdjoint, fun x ↦ ?_⟩
  have hinner : ⟪zeroCoordProj x, x⟫_ℂ = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
    have hid : zeroCoordProj * zeroCoordProj = zeroCoordProj :=
      isStarProjection_zeroCoordProj.isIdempotentElem
    have hadj : zeroCoordProj.adjoint = zeroCoordProj :=
      isStarProjection_zeroCoordProj.isSelfAdjoint.adjoint_eq
    calc ⟪zeroCoordProj x, x⟫_ℂ = ⟪zeroCoordProj (zeroCoordProj x), x⟫_ℂ := by
          rw [show zeroCoordProj (zeroCoordProj x) = (zeroCoordProj * zeroCoordProj) x from rfl,
            hid]
      _ = ⟪zeroCoordProj x, zeroCoordProj x⟫_ℂ := by
          nth_rw 1 [← hadj]
          rw [adjoint_inner_left]
      _ = ((‖zeroCoordProj x‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; exact inner_self_eq_norm_sq_to_K _
      _ = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
          congr 1
          have hz : zeroCoordProj x = lp.single 2 0 (x 0) := by
            ext n; simp [zeroCoordProj_apply, Pi.single_apply]
          rw [hz, lp.norm_single (by norm_num)]
  rw [hinner]
  exact_mod_cast sq_nonneg ‖x 0‖

/-- The spectrum of `lp.unilateralShift` on `ℓ²(ℕ)` is the closed unit disk `closedBall 0 1`. -/
theorem spectrum_unilateralShift :
    spectrum ℂ unilateralShift = Metric.closedBall (0 : ℂ) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖unilateralShift‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
      have hsq : ‖unilateralShift x‖ ^ 2 = ‖x‖ ^ 2 := by
        apply RCLike.ofReal_injective (K := ℂ)
        push_cast
        rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K, ← adjoint_inner_left]
        rw [show unilateralShift.adjoint (unilateralShift x) =
          (unilateralShift.adjoint * unilateralShift) x from rfl,
          adjoint_unilateralShift, unilateralLeftShift_mul_unilateralShift]
        simp
      have hle : ‖unilateralShift x‖ = ‖x‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      linarith
    have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
      ⟨⟨lp.single 2 0 1, 0, fun h0 ↦ by
        have := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h0; simp at this⟩⟩
    exact (spectrum.norm_le_norm_of_mem hz).trans hnorm
  · rw [← closure_ball (0 : ℂ) one_ne_zero]
    refine (spectrum.isClosed ℂ unilateralShift).closure_subset_iff.mpr fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    set z : ℂ := star w
    have hz_lt : ‖z‖ < 1 := by simpa [z] using hw
    have hmem : Memℓp (fun n : ℕ ↦ z ^ n) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      have hsumm : Summable fun n : ℕ ↦ (‖z‖ ^ 2) ^ n :=
        summable_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg z])
      have heq : (fun n : ℕ ↦ ‖z ^ n‖ ^ (2 : ENNReal).toReal) = fun n : ℕ ↦ (‖z‖ ^ 2) ^ n := by
        ext n; simp [norm_pow, ← pow_mul, mul_comm]
      rw [heq]
      exact hsumm
    let v : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ z ^ n, hmem⟩
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h0
      simp [v] at this
    have heig : unilateralLeftShift v = z • v := by
      ext n; simp [v, unilateralLeftShift_apply, pow_succ']
    have hz_spec : z ∈ spectrum ℂ unilateralLeftShift := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      intro hu
      have hinj := (isUnit_iff_bijective.mp hu).1
      have h0 : (z • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) - unilateralLeftShift) v =
          0 := by simp [heig]
      exact hv_ne (hinj (by simpa using h0))
    rw [← star_unilateralShift] at hz_spec
    have hw_spec : star z ∈ spectrum ℂ unilateralShift :=
      mt (spectrum.star_mem_resolventSet_iff (r := z) (a := unilateralShift)).mp hz_spec
    simpa [z] using hw_spec

/-- Equality holds in Putnam's inequality for `lp.unilateralShift` on `ℓ²(ℕ)` (verified under
standard Lean axioms). -/
theorem putnam_eq_unilateralShift :
    ENNReal.ofReal
        (Real.pi * ‖unilateralShift.adjoint * unilateralShift -
          unilateralShift * unilateralShift.adjoint‖) =
      MeasureTheory.volume (spectrum ℂ unilateralShift) := by
  have hcomm : unilateralShift.adjoint * unilateralShift -
      unilateralShift * unilateralShift.adjoint = zeroCoordProj := by
    rw [adjoint_unilateralShift, unilateralLeftShift_mul_unilateralShift,
      one_sub_unilateralShift_mul_unilateralLeftShift]
  have hnorm : ‖zeroCoordProj‖ = 1 := by
    refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · have hz : zeroCoordProj x = lp.single 2 0 (x 0) := by
        ext n; simp [zeroCoordProj_apply, Pi.single_apply]
      rw [hz, lp.norm_single (by norm_num), one_mul]
      exact lp.norm_apply_le_norm (p := 2) (by simp) x 0
    · let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
      have he0_norm : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
      have hz0 : zeroCoordProj e0 = e0 := by
        ext n; simp [e0, zeroCoordProj_apply, Pi.single_apply]
      simpa [he0_norm, hz0] using zeroCoordProj.le_opNorm e0
  rw [hcomm, hnorm, mul_one, spectrum_unilateralShift, Complex.volume_closedBall,
    ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le

end lp
