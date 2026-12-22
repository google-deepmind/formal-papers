module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
public import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundMollifier

/-!
# Pointwise Hermitian Algebra and Weighted `L²` Subspace Projection on Open Sets

Under standard Lean axioms, algebraic inequalities, Levi-form composition identities,
distributional formal-adjoint
weight-twist identities, and orthogonal projection onto weakly `∂̄`-closed forms in weighted `L²`
spaces over open subsets of `Fin n → ℂ`.

## Main declarations

* `Complex.norm_dotProduct_sq_le_quad_inv_mul_quad`: pointwise Cauchy–Schwarz inequality for
  Hermitian positive definite matrices and their inverses.
* `Complex.re_leviForm_comp_real_ge`, `Complex.wderivC_ofReal_comp_real`,
  `Complex.conj_dbarC_ofReal`, `Complex.dbarC_exp_neg_mul`: chain-rule and Levi-form composition
  identities for smooth convex ramps of exhaustion functions.
* `Complex.HasWeakDelBarAdjOn.mono`, `Complex.hasWeakDelBarAdjOn_add_weight`: restriction and
  weight-twist identities for the distributional formal adjoint `ϑ_φ`.
* `Complex.exists_projected_closed_form`: orthogonal projection of a `C²` compactly supported
  `(0, q + 1)`-form onto weakly `∂̄`-closed forms in `L²(U, φ₂)`.
* `Complex.integrableOn_re_leviForm_signedFormSlice`: compact-set integrability of weighted
  Levi-form quadratic densities on `L²` form slices.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Matrix NNReal Topology

namespace Complex
/-! ### Pointwise Hermitian Positive-Definite Algebra and Levi Composition -/

section PointwiseAlgebra

/-- Pointwise Hermitian positive-definite Cauchy–Schwarz inequality: for any `A.PosDef` and
vectors `v, g : α → ℂ`, `‖star v ⬝ᵥ g‖² ≤ Re(v* A⁻¹ v) * Re(g* A g)`. -/
theorem norm_dotProduct_sq_le_quad_inv_mul_quad {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosDef) (v g : α → ℂ) :
    ‖star v ⬝ᵥ g‖ ^ 2 ≤
      (star v ⬝ᵥ (A⁻¹ *ᵥ v)).re * (star g ⬝ᵥ (A *ᵥ g)).re := by
  set b : ℂ := star v ⬝ᵥ g
  set a : ℝ := (star g ⬝ᵥ (A *ᵥ g)).re
  set c : ℝ := (star v ⬝ᵥ (A⁻¹ *ᵥ v)).re
  have ha_nn : 0 ≤ a := hA.posSemidef.re_dotProduct_nonneg g
  have hc_nn : 0 ≤ c := hA.inv.posSemidef.re_dotProduct_nonneg v
  by_cases hb : b = 0
  · rw [hb, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg hc_nn ha_nn
  · have hb_pos : 0 < ‖b‖ := norm_pos_iff.2 hb
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
    have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
    have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
    have hsym (B : Matrix α α ℂ) (hB : B.IsHermitian) (x y : α → ℂ) :
        star (B *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (B *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hji : conj (B j i) = B i j := by
        have := congr_fun (congr_fun hB.eq i) j
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using this
      rw [hji]; ring
    have hquad (t : ℝ) : 0 ≤ a - 2 * t * ‖b‖ + t ^ 2 * c := by
      let ζ : ℂ := (t : ℂ) * (b / (‖b‖ : ℂ))
      let w : α → ℂ := A⁻¹ *ᵥ v
      let u : α → ℂ := g - ζ • w
      have hu_nn : 0 ≤ (star u ⬝ᵥ (A *ᵥ u)).re := hA.posSemidef.re_dotProduct_nonneg u
      have hAw : A *ᵥ w = v := by rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      have hAinvAg : A⁻¹ *ᵥ (A *ᵥ g) = g := by
        rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
      have hwu1 : star w ⬝ᵥ v = star v ⬝ᵥ w := hsym A⁻¹ hA.inv.isHermitian v v
      have hwu2 : star w ⬝ᵥ (A *ᵥ g) = b := by
        rw [hsym A⁻¹ hA.inv.isHermitian v (A *ᵥ g), hAinvAg]
      have hgv : star g ⬝ᵥ v = conj b := by
        simp only [b, dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul, conj_conj]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hexp : star u ⬝ᵥ (A *ᵥ u) =
          star g ⬝ᵥ (A *ᵥ g) - ζ * conj b - conj ζ * b + (conj ζ * ζ) * (star v ⬝ᵥ w) := by
        have hAu : A *ᵥ u = A *ᵥ g - ζ • v := by
          simp only [u, Matrix.mulVec_sub, Matrix.mulVec_smul, hAw]
        have hsu : star u = star g - conj ζ • star w := by
          ext i; simp [u, Pi.star_apply, RCLike.star_def]
        rw [hsu, hAu, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, hwu1, hwu2, hgv, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      have hζ_sq : conj ζ * ζ = ((t ^ 2 : ℝ) : ℂ) := by
        have hbb : conj b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hne : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb_pos.ne'
        simp only [ζ, map_mul, map_div₀, conj_ofReal]
        field_simp [hne]
        push_cast at hbb ⊢
        linear_combination (t : ℂ) ^ 2 * hbb
      have hζb : conj ζ * b = ((t * ‖b‖ : ℝ) : ℂ) := by
        have hbb : conj b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hne : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb_pos.ne'
        simp only [ζ, map_mul, map_div₀, conj_ofReal]
        field_simp [hne]
        push_cast at hbb ⊢
        linear_combination (t : ℂ) * hbb
      have hζcb : ζ * conj b = ((t * ‖b‖ : ℝ) : ℂ) := by
        have h := congrArg conj hζb
        simpa [conj_ofReal, mul_comm] using h
      rw [hexp, hζ_sq, hζb, hζcb] at hu_nn
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hu_nn
      linarith
    rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
    · exfalso
      have h0 := hquad ((a + 1) / (2 * ‖b‖))
      rw [← hc0] at h0
      have hsimp : 2 * ((a + 1) / (2 * ‖b‖)) * ‖b‖ = a + 1 := by
        field_simp [hb_pos.ne']
      linarith
    · have h0 := hquad (‖b‖ / c)
      have hsimp : a - 2 * (‖b‖ / c) * ‖b‖ + (‖b‖ / c) ^ 2 * c = a - ‖b‖ ^ 2 / c := by
        field_simp [hc_pos.ne']; ring
      rw [hsimp] at h0
      have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.1 h0) hc_pos.le
      rw [mul_div_cancel₀ _ hc_pos.ne'] at hmul
      linarith

/-- Lower bound for the Levi form of a scalar composition `r ∘ Ψ` when `r'' ≥ 0`. -/
theorem re_leviForm_comp_real_ge {ι : Type*} [Fintype ι] {r : ℝ → ℝ}
    {Ψ : (ι → ℂ) → ℝ} {z : ι → ℂ} (hr : ContDiffAt ℝ 2 r (Ψ z))
    (hΨ : ContDiffAt ℝ 2 Ψ z) (hd2 : 0 ≤ iteratedDeriv 2 r (Ψ z)) (w : ι → ℂ) :
    deriv r (Ψ z) * (leviForm Ψ z w w).re ≤ (leviForm (r ∘ Ψ) z w w).re := by
  rw [TauCeti.re_leviForm_apply, TauCeti.re_leviForm_apply,
    TauCeti.fderiv_fderiv_scalar_comp_apply hr hΨ,
    TauCeti.fderiv_fderiv_scalar_comp_apply hr hΨ]
  simp only [smul_eq_mul]
  have hsq : 0 ≤ iteratedDeriv 2 r (Ψ z) *
      ((fderiv ℝ Ψ z w ^ 2 + fderiv ℝ Ψ z (Complex.I • w) ^ 2) / 4) :=
    mul_nonneg hd2 (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
  linarith

/-- Chain rule for `wderivC` applied to a real composition `y ↦ (r (Ψ y) : ℂ)`. -/
theorem wderivC_ofReal_comp_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ → ℝ} {Ψ : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hr : DifferentiableAt ℝ r (Ψ z)) (hΨ : DifferentiableAt ℝ Ψ z) (j : ι) :
    wderivC (fun y ↦ ((r (Ψ y) : ℝ) : ℂ)) j z =
      ((deriv r (Ψ z) : ℝ) : ℂ) * wderivC (fun y ↦ (Ψ y : ℂ)) j z := by
  have h1 : HasFDerivAt (fun y ↦ (Ψ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ Ψ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hΨ.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ r (Ψ y)) (deriv r (Ψ z) • fderiv ℝ Ψ z) z :=
    hr.hasDerivAt.comp_hasFDerivAt z hΨ.hasFDerivAt
  have h3 : HasFDerivAt (fun y ↦ ((r (Ψ y) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (deriv r (Ψ z) • fderiv ℝ Ψ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z h2
  rw [wderivC_def, wderivC_def, wirtingerDeriv_apply, wirtingerDeriv_apply, h1.fderiv, h3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, Complex.ofReal_mul]
  ring

/-- For a real-valued differentiable function `f`, `conj (∂̄_j f) = ∂_j f`. -/
theorem conj_dbarC_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℝ} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z) (j : ι) :
    conj (dbarC (fun y ↦ (f y : ℂ)) j z) = wderivC (fun y ↦ (f y : ℂ)) j z := by
  have h1 : HasFDerivAt (fun y ↦ (f y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ f z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [dbarC_def, wderivC_def, conjWirtingerDeriv_apply, wirtingerDeriv_apply, h1.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  apply Complex.ext <;> simp

/-- Product-chain rule for `dbarC` applied to `y ↦ (Real.exp (-ψ y) : ℂ) * w y`. -/
theorem dbarC_exp_neg_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : (ι → ℂ) → ℝ} {w : (ι → ℂ) → ℂ} {z : ι → ℂ}
    (hψ : DifferentiableAt ℝ ψ z) (hw : DifferentiableAt ℝ w z) (j : ι) :
    dbarC (fun y ↦ (Real.exp (-ψ y) : ℂ) * w y) j z =
      (Real.exp (-ψ z) : ℂ) * dbarC w j z -
        (Real.exp (-ψ z) : ℂ) * dbarC (fun y ↦ (ψ y : ℂ)) j z * w z := by
  have hψC : HasFDerivAt (fun y ↦ (ψ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ ψ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hψ.hasFDerivAt
  have hexpR : HasFDerivAt (fun y ↦ Real.exp (-ψ y))
      (Real.exp (-ψ z) • -(fderiv ℝ ψ z)) z := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (-ψ z)).comp_hasFDerivAt z hψ.hasFDerivAt.neg
  have hexpC : HasFDerivAt (fun y ↦ (Real.exp (-ψ y) : ℂ))
      (Complex.ofRealCLM.comp (Real.exp (-ψ z) • -(fderiv ℝ ψ z))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hexpR
  have hmul : HasFDerivAt (fun y ↦ (Real.exp (-ψ y) : ℂ) * w y) _ z :=
    hexpC.mul hw.hasFDerivAt
  rw [dbarC_def, dbarC_def, dbarC_def, conjWirtingerDeriv_apply, conjWirtingerDeriv_apply,
    conjWirtingerDeriv_apply, hmul.fderiv, hψC.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, neg_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

/-- Restriction of `HasWeakDelBarAdjOn` to a subset `V ⊆ U`. -/
theorem HasWeakDelBarAdjOn.mono {ι : Type*} [LinearOrder ι] [Fintype ι] [MeasurableSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} {U V : Set (ι → ℂ)} {φ : (ι → ℂ) → ℝ} {q : ℕ}
    {g θ : Finset ι → (ι → ℂ) → ℂ} (h : HasWeakDelBarAdjOn μ U φ q g θ) (hVU : V ⊆ U) :
    HasWeakDelBarAdjOn μ V φ q g θ :=
  ⟨fun I hI ↦ (h.1 I hI).mono_set hVU, fun K hK ↦ (h.2.1 K hK).mono_set hVU,
    fun K hK w hw hwc hws ↦ h.2.2 K hK w hw hwc (hws.trans hVU)⟩

/-- Weight-twist identity for `HasWeakDelBarAdjOn`: adding a `C²` real weight `ψ` to `φ` shifts
the weak formal adjoint `ϑ_{φ + ψ} g` by interior multiplication `∂ψ ⌟ g`. -/
theorem hasWeakDelBarAdjOn_add_weight {ι : Type*} [LinearOrder ι] [Fintype ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)}
    {U : Set (ι → ℂ)} (hU : IsOpen U) {φ ψ : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ U)
    (hψ : ContDiffOn ℝ 2 ψ U) {q : ℕ} {g θ : Finset ι → (ι → ℂ) → ℂ}
    (hadj : HasWeakDelBarAdjOn μ U φ q g θ) :
    HasWeakDelBarAdjOn μ U (fun z ↦ φ z + ψ z) q g
      (fun K z ↦ θ K z + ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
        wderivC (fun y ↦ (ψ y : ℂ)) j z * g (insert j K) z) := by
  have hψ_wcont (j : ι) : ContinuousOn (fun z ↦ wderivC (fun y ↦ (ψ y : ℂ)) j z) U := by
    have hdf : ContinuousOn (fun z ↦ fderiv ℝ (fun y ↦ (ψ y : ℂ)) z) U :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hψ).fderiv_of_isOpen hU
        (m := 0) (by norm_num)).continuousOn
    simp only [wderivC_def, wirtingerDeriv_apply]
    exact (((hdf.clm_apply continuousOn_const).sub
      ((hdf.clm_apply continuousOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
  refine ⟨hadj.1, fun K hK ↦ ?_, fun K hK w hw hwc hws ↦ ?_⟩
  · refine (hadj.2.1 K hK).add ?_
    have hsum : ∀ s : Finset ι, (∀ j ∈ s, j ∉ K) →
        LocallyIntegrableOn (fun z ↦ ∑ j ∈ s, (-1 : ℂ) ^ #{i ∈ K | i < j} *
          wderivC (fun y ↦ (ψ y : ℂ)) j z * g (insert j K) z) U μ := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simpa using locallyIntegrableOn_zero
      | @insert j s hj_s ih =>
        intro hs
        have hjK : j ∉ K := hs j (Finset.mem_insert_self j s)
        have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset ι) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem hjK, (Finset.mem_powersetCard.1 hK).2]⟩
        have hc : ContinuousOn (fun z ↦ (-1 : ℂ) ^ #{i ∈ K | i < j} *
            wderivC (fun y ↦ (ψ y : ℂ)) j z) U :=
          continuousOn_const.mul (hψ_wcont j)
        have hj_loc : LocallyIntegrableOn (fun z ↦ (-1 : ℂ) ^ #{i ∈ K | i < j} *
            wderivC (fun y ↦ (ψ y : ℂ)) j z * g (insert j K) z) U μ :=
          (hadj.1 _ hI).continuousOn_mul hc hU.isLocallyClosed
        have htail := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
        have hadd : LocallyIntegrableOn (fun z ↦ (-1 : ℂ) ^ #{i ∈ K | i < j} *
            wderivC (fun y ↦ (ψ y : ℂ)) j z * g (insert j K) z +
            ∑ j ∈ s, (-1 : ℂ) ^ #{i ∈ K | i < j} *
              wderivC (fun y ↦ (ψ y : ℂ)) j z * g (insert j K) z) U μ := hj_loc.add htail
        simpa only [Finset.sum_insert hj_s] using hadd
    exact hsum (Finset.univ \ K) fun j hj ↦ (Finset.mem_sdiff.1 hj).2
  · let wtilde : (ι → ℂ) → ℂ := fun z ↦ (Real.exp (-ψ z) : ℂ) * w z
    have hwt_c2 : ContDiff ℝ 2 wtilde := by
      have he : ContDiffOn ℝ 2 (fun z ↦ (Real.exp (-ψ z) : ℂ)) U :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn hψ.neg)
      refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
      by_cases hz : z ∈ tsupport w
      · exact (he.contDiffAt (hU.mem_nhds (hws hz))).mul hw.contDiffAt
      · have h0 : wtilde =ᶠ[𝓝 z] 0 :=
          (notMem_tsupport_iff_eventuallyEq.1 hz).mono fun y hy ↦ by simp [wtilde, hy]
        exact contDiffAt_const.congr_of_eventuallyEq h0
    have hwt_ts : tsupport wtilde ⊆ tsupport w :=
      closure_minimal (fun z hz ↦ by
        by_contra hnot
        have h0 : w z = 0 := image_eq_zero_of_notMem_tsupport hnot
        exact hz (by simp [wtilde, h0])) (isClosed_tsupport w)
    have hwt_cpt : HasCompactSupport wtilde :=
      hwc.of_isClosed_subset (isClosed_tsupport wtilde) hwt_ts
    have hbase := hadj.2.2 K hK wtilde hwt_c2 hwt_cpt (hwt_ts.trans hws)
    have hR_eq : ∫ z, conj (wtilde z) * θ K z * Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * θ K z * Real.exp (-(φ z + ψ z)) ∂μ := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [wtilde, map_mul, conj_ofReal, neg_add, Real.exp_add, Complex.ofReal_mul]
      ring
    have hL_split (j : ι) (hj : j ∈ Finset.univ \ K) :
        ∫ z, conj (conjWirtingerDeriv wtilde z (Pi.single j 1)) *
            g (insert j K) z * Real.exp (-φ z) ∂μ =
          ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) *
              g (insert j K) z * Real.exp (-(φ z + ψ z)) ∂μ -
            ∫ z, conj (w z) * wderivC (fun y ↦ (ψ y : ℂ)) j z *
              g (insert j K) z * Real.exp (-(φ z + ψ z)) ∂μ := by
      have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset ι) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK).2]⟩
      have hpt (z : ι → ℂ) :
          conj (conjWirtingerDeriv wtilde z (Pi.single j 1)) *
              g (insert j K) z * Real.exp (-φ z) =
            conj (conjWirtingerDeriv w z (Pi.single j 1)) *
                g (insert j K) z * Real.exp (-(φ z + ψ z)) -
              conj (w z) * wderivC (fun y ↦ (ψ y : ℂ)) j z *
                g (insert j K) z * Real.exp (-(φ z + ψ z)) := by
        by_cases hz : z ∈ tsupport w
        · have hzU : z ∈ U := hws hz
          have hψ_at : DifferentiableAt ℝ ψ z :=
            (hψ.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num)
          have hw_at : DifferentiableAt ℝ w z := (hw.differentiable (by norm_num)) z
          have hd := dbarC_exp_neg_mul hψ_at hw_at j
          change conj (dbarC wtilde j z) * g (insert j K) z * Real.exp (-φ z) = _
          rw [hd, map_sub, map_mul, map_mul, map_mul, conj_ofReal, conj_dbarC_ofReal hψ_at j]
          simp only [dbarC_def, neg_add, Real.exp_add, Complex.ofReal_mul]
          ring
        · have hw0 : w =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
          have hwt0 : wtilde =ᶠ[𝓝 z] 0 := hw0.mono fun y hy ↦ by simp [wtilde, hy]
          have hdw0 : conjWirtingerDeriv w z (Pi.single j 1) = 0 := by
            rw [hw0.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp
          have hdwt0 : conjWirtingerDeriv wtilde z (Pi.single j 1) = 0 := by
            rw [hwt0.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp
          simp [hw0.self_of_nhds, hdw0, hdwt0]
      have hint1 : Integrable (fun z ↦ conj (conjWirtingerDeriv w z (Pi.single j 1)) *
          g (insert j K) z * Real.exp (-(φ z + ψ z))) μ := by
        let a (z : ι → ℂ) : ℂ :=
          conj (conjWirtingerDeriv w z (Pi.single j 1)) * (Real.exp (-(φ z + ψ z)) : ℂ)
        have ha_cont : ContinuousOn a U := by
          have hdw : Continuous fun z ↦ conjWirtingerDeriv w z (Pi.single j 1) := by
            have d := (hw.of_le (by norm_num)).continuous_fderiv one_ne_zero
            simp only [conjWirtingerDeriv_apply]
            exact (((d.clm_apply continuous_const).add
              ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
          exact (continuous_conj.comp hdw).continuousOn.mul
            (Complex.continuous_ofReal.comp_continuousOn
              (Real.continuous_exp.comp_continuousOn (hφ.add hψ.continuousOn).neg))
        have ha_ts : tsupport a ⊆ tsupport w :=
          closure_minimal (fun z hz ↦ by
            by_contra hnot
            have hw0 : w =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
            have hdw0 : conjWirtingerDeriv w z (Pi.single j 1) = 0 := by
              rw [hw0.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp
            exact hz (by simp [a, hdw0])) (isClosed_tsupport w)
        have ha_cpt : HasCompactSupport a := hwc.of_isClosed_subset (isClosed_tsupport a) ha_ts
        have ha_glob : Continuous a := by
          rw [continuous_iff_continuousAt]
          intro z
          by_cases hz : z ∈ tsupport w
          · exact ha_cont.continuousAt (hU.mem_nhds (hws hz))
          · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
            filter_upwards [notMem_tsupport_iff_eventuallyEq.1
              (fun hm ↦ hz (ha_ts hm))] with y hy
            exact hy.symm
        refine (locallyIntegrableOn_integrable_mul_left (hadj.1 _ hI) ha_glob ha_cpt
          (ha_ts.trans hws)).congr (.of_forall fun z ↦ ?_)
        dsimp only [a]; ring
      have hint2 : Integrable (fun z ↦ conj (w z) * wderivC (fun y ↦ (ψ y : ℂ)) j z *
          g (insert j K) z * Real.exp (-(φ z + ψ z))) μ := by
        let a (z : ι → ℂ) : ℂ :=
          conj (w z) * wderivC (fun y ↦ (ψ y : ℂ)) j z * (Real.exp (-(φ z + ψ z)) : ℂ)
        have ha_cont : ContinuousOn a U :=
          ((continuous_conj.comp hw.continuous).continuousOn.mul (hψ_wcont j)).mul
            (Complex.continuous_ofReal.comp_continuousOn
              (Real.continuous_exp.comp_continuousOn (hφ.add hψ.continuousOn).neg))
        have ha_ts : tsupport a ⊆ tsupport w :=
          closure_minimal (fun z hz ↦ by
            by_contra hnot
            exact hz (by simp [a, image_eq_zero_of_notMem_tsupport hnot])) (isClosed_tsupport w)
        have ha_cpt : HasCompactSupport a := hwc.of_isClosed_subset (isClosed_tsupport a) ha_ts
        have ha_glob : Continuous a := by
          rw [continuous_iff_continuousAt]
          intro z
          by_cases hz : z ∈ tsupport w
          · exact ha_cont.continuousAt (hU.mem_nhds (hws hz))
          · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
            filter_upwards [notMem_tsupport_iff_eventuallyEq.1
              (fun hm ↦ hz (ha_ts hm))] with y hy
            exact hy.symm
        refine (locallyIntegrableOn_integrable_mul_left (hadj.1 _ hI) ha_glob ha_cpt
          (ha_ts.trans hws)).congr (.of_forall fun z ↦ ?_)
        dsimp only [a]; ring
      simp_rw [hpt]
      exact integral_sub hint1 hint2
    have hR_split :
        ∫ z, conj (w z) * (θ K z + ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
            wderivC (fun y ↦ (ψ y : ℂ)) j z * g (insert j K) z) *
            Real.exp (-(φ z + ψ z)) ∂μ =
          ∫ z, conj (w z) * θ K z * Real.exp (-(φ z + ψ z)) ∂μ +
            ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
              ∫ z, conj (w z) * wderivC (fun y ↦ (ψ y : ℂ)) j z *
                g (insert j K) z * Real.exp (-(φ z + ψ z)) ∂μ := by
      have hint_θ : Integrable (fun z ↦ conj (w z) * θ K z * Real.exp (-(φ z + ψ z))) μ := by
        let a (z : ι → ℂ) : ℂ := conj (w z) * (Real.exp (-(φ z + ψ z)) : ℂ)
        have ha_cont : ContinuousOn a U :=
          (continuous_conj.comp hw.continuous).continuousOn.mul
            (Complex.continuous_ofReal.comp_continuousOn
              (Real.continuous_exp.comp_continuousOn (hφ.add hψ.continuousOn).neg))
        have ha_ts : tsupport a ⊆ tsupport w :=
          closure_minimal (fun z hz ↦ by
            by_contra hnot
            exact hz (by simp [a, image_eq_zero_of_notMem_tsupport hnot])) (isClosed_tsupport w)
        have ha_cpt : HasCompactSupport a := hwc.of_isClosed_subset (isClosed_tsupport a) ha_ts
        have ha_glob : Continuous a := by
          rw [continuous_iff_continuousAt]
          intro z
          by_cases hz : z ∈ tsupport w
          · exact ha_cont.continuousAt (hU.mem_nhds (hws hz))
          · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
            filter_upwards [notMem_tsupport_iff_eventuallyEq.1
              (fun hm ↦ hz (ha_ts hm))] with y hy
            exact hy.symm
        refine (locallyIntegrableOn_integrable_mul_left (hadj.2.1 K hK) ha_glob ha_cpt
          (ha_ts.trans hws)).congr (.of_forall fun z ↦ ?_)
        dsimp only [a]; ring
      have hint_j (j : ι) (hj : j ∈ Finset.univ \ K) :
          Integrable (fun z ↦ (-1 : ℂ) ^ #{i ∈ K | i < j} * (conj (w z) *
            wderivC (fun y ↦ (ψ y : ℂ)) j z * g (insert j K) z *
            Real.exp (-(φ z + ψ z)))) μ := by
        have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset ι) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
              (Finset.mem_powersetCard.1 hK).2]⟩
        let a (z : ι → ℂ) : ℂ :=
          conj (w z) * wderivC (fun y ↦ (ψ y : ℂ)) j z * (Real.exp (-(φ z + ψ z)) : ℂ)
        have ha_cont : ContinuousOn a U :=
          ((continuous_conj.comp hw.continuous).continuousOn.mul (hψ_wcont j)).mul
            (Complex.continuous_ofReal.comp_continuousOn
              (Real.continuous_exp.comp_continuousOn (hφ.add hψ.continuousOn).neg))
        have ha_ts : tsupport a ⊆ tsupport w :=
          closure_minimal (fun z hz ↦ by
            by_contra hnot
            exact hz (by simp [a, image_eq_zero_of_notMem_tsupport hnot])) (isClosed_tsupport w)
        have ha_cpt : HasCompactSupport a := hwc.of_isClosed_subset (isClosed_tsupport a) ha_ts
        have ha_glob : Continuous a := by
          rw [continuous_iff_continuousAt]
          intro z
          by_cases hz : z ∈ tsupport w
          · exact ha_cont.continuousAt (hU.mem_nhds (hws hz))
          · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
            filter_upwards [notMem_tsupport_iff_eventuallyEq.1
              (fun hm ↦ hz (ha_ts hm))] with y hy
            exact hy.symm
        refine ((locallyIntegrableOn_integrable_mul_left (hadj.1 _ hI) ha_glob ha_cpt
          (ha_ts.trans hws)).const_mul ((-1 : ℂ) ^ #{i ∈ K | i < j})).congr
          (.of_forall fun z ↦ ?_)
        dsimp only [a]; ring
      have hpt (z : ι → ℂ) :
          conj (w z) * (θ K z + ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
              wderivC (fun y ↦ (ψ y : ℂ)) j z * g (insert j K) z) *
              Real.exp (-(φ z + ψ z)) =
            conj (w z) * θ K z * Real.exp (-(φ z + ψ z)) +
              ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} * (conj (w z) *
                wderivC (fun y ↦ (ψ y : ℂ)) j z * g (insert j K) z *
                Real.exp (-(φ z + ψ z))) := by
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hpt]
      rw [integral_add hint_θ (integrable_finsetSum _ hint_j),
        integral_finsetSum _ hint_j]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hL_split j hj, mul_sub],
      Finset.sum_sub_distrib, hR_eq] at hbase
    rw [hR_split]
    linear_combination hbase

end PointwiseAlgebra

/-! ### Weighted `L²` Subspaces and Orthogonal Projection on Open Sets -/

section OpenWeightedSubspace

theorem measurable_indicator_of_continuousOn_open {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {U : Set E} (hU : IsOpen U)
    {φ : E → ℝ} (hφ : ContinuousOn φ U) : Measurable (U.indicator φ) := by
  classical
  refine measurable_of_isOpen fun V hV ↦ ?_
  have heq : U.indicator φ ⁻¹' V = (U ∩ φ ⁻¹' V) ∪ (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
    ext z; by_cases hz : z ∈ U <;> simp [hz]
  rw [heq]
  refine (hφ.isOpen_inter_preimage hU hV).measurableSet.union ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

theorem integrableOn_exp_neg_iff_indicator_open {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E]
    {μ : Measure E} {U : Set E} (hU : IsOpen U) [OpensMeasurableSpace E]
    {φ : E → ℝ} {g : E → ℂ} :
    IntegrableOn (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) U μ ↔
      Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-U.indicator φ z)) (μ.restrict U) :=
  integrable_congr ((ae_restrict_iff' hU.measurableSet).2
    (.of_forall fun z hz ↦ by simp [Set.indicator_of_mem hz]))

theorem locallyIntegrableOn_of_weighted_l2_open {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ} (hφ : ContinuousOn φ U)
    {g : E → ℂ} (hg_meas : AEStronglyMeasurable g (μ.restrict U))
    (hg_int : IntegrableOn (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) U μ) :
    LocallyIntegrableOn g U μ := fun x hx ↦ by
  obtain ⟨V, ⟨hxV, hVo⟩, hV_lt⟩ := (μ.finiteAt_nhds x).exists_mem_basis (nhds_basis_opens x)
  obtain ⟨W, hWo, hxW, hWb⟩ := mem_nhdsWithin.1 <|
    (hφ x hx).eventually (gt_mem_nhds (lt_add_one (φ x)))
  let O := V ∩ W ∩ U
  have hOo : IsOpen O := (hVo.inter hWo).inter hU
  have hO_lt : μ O < ⊤ := (measure_mono (inter_subset_left.trans inter_subset_left)).trans_lt hV_lt
  refine ⟨O, mem_nhdsWithin.2 ⟨O, hOo, ⟨⟨hxV, hxW⟩, hx⟩, inter_subset_left⟩, ?_⟩
  refine ((integrableOn_const (C := (1 : ℝ)) hO_lt.ne (by simp)).add
    ((hg_int.mono_set inter_subset_right).const_mul (Real.exp (φ x + 1)))).mono'
    (hg_meas.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) ?_
  filter_upwards [ae_restrict_mem hOo.measurableSet] with z hz
  have hzφ : φ z < φ x + 1 := hWb ⟨hz.1.2, hz.2⟩
  have hexp : 1 ≤ Real.exp (φ x + 1) * Real.exp (-φ z) :=
    Real.exp_add (φ x + 1) (-φ z) ▸ Real.one_le_exp (by linarith)
  dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g z‖ - 1), sq_nonneg ‖g z‖]

private abbrev FormIdx (n k : ℕ) :=
  {I : Finset (Fin n) // I ∈ powersetCard k (Finset.univ : Finset (Fin n))}

/-- The `ℂ`-submodule of `C²` compactly supported `(0, k)`-forms on an open set `U`. -/
def c2CompactFormsOn {n : ℕ} (U : Set (Fin n → ℂ)) (k : ℕ) :
    Submodule ℂ (Finset (Fin n) → (Fin n → ℂ) → ℂ) where
  carrier := {ψ | ∀ I ∈ powersetCard k (Finset.univ : Finset (Fin n)),
    ContDiff ℝ 2 (ψ I) ∧ HasCompactSupport (ψ I) ∧ tsupport (ψ I) ⊆ U}
  zero_mem' := fun _ _ ↦ ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun h₁ h₂ I hI ↦
    ⟨(h₁ I hI).1.add (h₂ I hI).1, (h₁ I hI).2.1.add (h₂ I hI).2.1,
      (tsupport_add _ _).trans (union_subset (h₁ I hI).2.2 (h₂ I hI).2.2)⟩
  smul_mem' := fun c ψ h I hI ↦ by
    have hsm : ContDiff ℝ 2 (fun z ↦ c * ψ I z) := contDiff_const.mul (h I hI).1
    refine ⟨hsm, ?_, ?_⟩
    · exact (h I hI).2.1.mul_left
    · exact (tsupport_mul_subset_right (f := fun _ ↦ c) (g := ψ I)).trans (h I hI).2.2

theorem memLp_two_open_of_continuous_compact {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContinuousOn φ U) {f : (Fin n → ℂ) → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ U) :
    MemLp f 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ)) := by
  have hφ_meas : Measurable (U.indicator φ) := measurable_indicator_of_continuousOn_open hU hφ
  rw [memLp_two_expWeightMeasure_iff hφ_meas, ← integrableOn_exp_neg_iff_indicator_open hU]
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hcont : ContinuousOn (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-φ z)) (tsupport f) :=
    (hf.norm.pow 2).continuousOn.mul (Real.continuous_exp.comp_continuousOn (hφ.mono hfs).neg)
  have hint_ts := hcont.integrableOn_compact hfc (μ := piMeasure n)
  have heq : (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-φ z)) =
      (tsupport f).indicator (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-φ z)) := by
    ext z; by_cases hz : z ∈ tsupport f
    · simp [hz]
    · simp [hz, image_eq_zero_of_notMem_tsupport hz]
  rw [IntegrableOn, heq, integrable_indicator_iff (isClosed_tsupport f).measurableSet,
    IntegrableOn, Measure.restrict_restrict (isClosed_tsupport f).measurableSet,
    inter_eq_self_of_subset_left hfs]
  exact hint_ts

private lemma memLp_weighted_dbar_test_open {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContinuousOn φ U) {η : (Fin n → ℂ) → ℂ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ U) (j : Fin n) :
    MemLp (fun z ↦ (Real.exp (U.indicator φ z) : ℂ) * conj (dbarC η j z)) 2
      (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ)) := by
  have hφ_meas : Measurable (U.indicator φ) := measurable_indicator_of_continuousOn_open hU hφ
  have hd_cont : Continuous fun z ↦ dbarC η j z := by
    have d := (hη.of_le (by simp)).continuous_fderiv one_ne_zero
    simp only [dbarC_def, conjWirtingerDeriv_apply]
    exact (((d.clm_apply continuous_const).add
      ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
  have hd_ts : tsupport (fun z ↦ dbarC η j z) ⊆ tsupport η :=
    closure_minimal (fun z hz ↦ by
      by_contra hnot
      have h0 : η =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      exact hz (by simp [dbarC_def, h0.conjWirtingerDeriv_eq]))
      (isClosed_tsupport η)
  have hd_cpt : HasCompactSupport fun z ↦ dbarC η j z :=
    hηc.of_isClosed_subset (isClosed_tsupport _) hd_ts
  rw [memLp_two_expWeightMeasure_iff hφ_meas]
  refine ⟨(Complex.ofRealCLM.continuous.measurable.comp
      (Real.continuous_exp.measurable.comp hφ_meas)).aestronglyMeasurable.mul
      (conjCLE.continuous.comp hd_cont).aestronglyMeasurable, ?_⟩
  have hK_sub : tsupport (fun z ↦ dbarC η j z) ⊆ U := hd_ts.trans hηs
  have hint_all : Integrable (fun z ↦ ‖dbarC η j z‖ ^ 2 * Real.exp (U.indicator φ z))
      ((piMeasure n).restrict U) := by
    have heq : (fun z ↦ ‖dbarC η j z‖ ^ 2 * Real.exp (U.indicator φ z)) =
        (tsupport (fun z ↦ dbarC η j z)).indicator
          (fun z ↦ ‖dbarC η j z‖ ^ 2 * Real.exp (φ z)) := by
      ext z; by_cases hz : z ∈ tsupport (fun w ↦ dbarC η j w)
      · simp [Set.indicator_of_mem hz, Set.indicator_of_mem (hK_sub hz)]
      · simp [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz]
    rw [heq, integrable_indicator_iff (isClosed_tsupport _).measurableSet, IntegrableOn,
      Measure.restrict_restrict (isClosed_tsupport _).measurableSet,
      inter_eq_self_of_subset_left hK_sub]
    exact ((hd_cont.norm.pow 2).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (hφ.mono hK_sub))).integrableOn_compact
      hd_cpt.isCompact
  refine hint_all.congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), norm_conj, mul_pow]
  have hexp : Real.exp (U.indicator φ z) * Real.exp (-U.indicator φ z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -‖dbarC η j z‖ ^ 2 * Real.exp (U.indicator φ z) * hexp

private lemma inner_weighted_dbar_test_open {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContinuousOn φ U) {η : (Fin n → ℂ) → ℂ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ U) (j : Fin n)
    (x : Lp ℂ 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ))) :
    ⟪(memLp_weighted_dbar_test_open hU hφ hη hηc hηs j).toLp _, x⟫_ℂ =
      ∫ z, (x : (Fin n → ℂ) → ℂ) z * dbarC η j z ∂(piMeasure n) := by
  have hφ_meas : Measurable (U.indicator φ) := measurable_indicator_of_continuousOn_open hU hφ
  have hx_eq : x = (Lp.memLp x).toLp (x : (Fin n → ℂ) → ℂ) := Lp.ext (Lp.memLp x).coeFn_toLp.symm
  conv_lhs => rw [hx_eq]
  rw [inner_toLp_expWeightMeasure hφ_meas]
  have hpt (z : Fin n → ℂ) :
      conj ((Real.exp (U.indicator φ z) : ℂ) * conj (dbarC η j z)) *
          (x : (Fin n → ℂ) → ℂ) z * Real.exp (-U.indicator φ z) =
        (x : (Fin n → ℂ) → ℂ) z * dbarC η j z := by
    simp only [map_mul, conj_ofReal, conj_conj]
    have hexp : (Real.exp (U.indicator φ z) : ℂ) * (Real.exp (-U.indicator φ z) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    linear_combination (x : (Fin n → ℂ) → ℂ) z * dbarC η j z * hexp
  simp_rw [hpt]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
  have h0 : η =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hηs hm)
  simp [dbarC_def, h0.conjWirtingerDeriv_eq]

/-- Orthogonal projection of a `C²_c(U)` `(0, q + 1)`-form `ψ` onto the closed subspace of
weakly `∂̄`-closed `L²(U, φ₂)` forms. -/
theorem exists_projected_closed_form {n q : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {v : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hv_mem : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      MemLp (v I) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ)))
    (hv_cl : HasWeakDelBarFormOn (piMeasure n) U (q + 1) v 0)
    (ψ : c2CompactFormsOn U (q + 1)) :
    ∃ g : Finset (Fin n) → (Fin n → ℂ) → ℂ,
      (∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
        MemLp (g I) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ))) ∧
      (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (v I z) * ψ.val I z * Real.exp (-φ z) ∂(piMeasure n) =
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (v I z) * g I z * Real.exp (-φ z) ∂(piMeasure n)) ∧
      HasWeakDelBarFormOn (piMeasure n) U (q + 1) g 0 ∧
      HasWeakDelBarAdjOn (piMeasure n) U φ q g (weightedDelBarAdj φ ψ.val) := by
  classical
  let μ := piMeasure n
  let φ_ind := U.indicator φ
  have hφ_cont : ContinuousOn φ U := hφ.continuousOn
  have hφ_meas : Measurable φ_ind := measurable_indicator_of_continuousOn_open hU hφ_cont
  let ν : Measure (Fin n → ℂ) := expWeightMeasure (μ.restrict U) φ_ind
  let H := PiLp 2 (fun _ : FormIdx n (q + 1) ↦ Lp ℂ 2 ν)
  let evalForm (G : H) : Finset (Fin n) → (Fin n → ℂ) → ℂ :=
    fun I ↦ if h : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) then
      (G ⟨I, h⟩ : (Fin n → ℂ) → ℂ) else 0
  have hloc (G : H) (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
      LocallyIntegrableOn (evalForm G I) U μ := by
    simp only [evalForm, hI, ↓reduceDIte]
    obtain ⟨hm, hint⟩ := (memLp_two_expWeightMeasure_iff hφ_meas).1 (Lp.memLp (G ⟨I, hI⟩))
    exact locallyIntegrableOn_of_weighted_l2_open hU hφ_cont hm
      ((integrableOn_exp_neg_iff_indicator_open hU).2 hint)
  have hZ_def : ∃ Z : Submodule ℂ H,
      (∀ G : H, G ∈ Z ↔ HasWeakDelBarFormOn μ U (q + 1) (evalForm G) 0) ∧
      IsClosed (Z : Set H) := by
    let Z : Submodule ℂ H :=
      { carrier := {G | HasWeakDelBarFormOn μ U (q + 1) (evalForm G) 0}
        zero_mem' := by
          refine ⟨fun I hI ↦ hloc 0 I hI, fun _ _ ↦ locallyIntegrableOn_zero,
            fun η hη hηc hηs M hM ↦ ?_⟩
          simp only [Pi.zero_apply, zero_mul, integral_zero]
          rw [eq_comm, neg_eq_zero]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hI : M.erase j ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
            Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
              rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
          have h0 : evalForm 0 (M.erase j) =ᵐ[μ.restrict U] 0 := by
            simp only [evalForm, hI, ↓reduceDIte]
            exact (ae_expWeightMeasure_iff hφ_meas).1 (Lp.coeFn_zero ℂ 2 ν)
          have hint0 : ∫ z, evalForm 0 (M.erase j) z *
              conjWirtingerDeriv η z (Pi.single j 1) ∂μ = 0 := by
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ by
              have he := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hηs hm)
              simp [he.conjWirtingerDeriv_eq]]
            calc ∫ z in U, evalForm 0 (M.erase j) z *
                    conjWirtingerDeriv η z (Pi.single j 1) ∂μ
                = ∫ _ in U, (0 : ℂ) ∂μ :=
                  integral_congr_ae (h0.mono fun z hz ↦ by dsimp only; simp [hz])
              _ = 0 := integral_zero _ _
          simp [hint0]
        add_mem' := fun {G₁ G₂} h₁ h₂ ↦ by
          refine ⟨fun I hI ↦ hloc (G₁ + G₂) I hI, fun _ _ ↦ locallyIntegrableOn_zero,
            fun η hη hηc hηs M hM ↦ ?_⟩
          have hsum_ae (I : Finset (Fin n))
              (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
              evalForm (G₁ + G₂) I =ᵐ[μ.restrict U]
                fun z ↦ evalForm G₁ I z + evalForm G₂ I z := by
            simp only [evalForm, hI, ↓reduceDIte]
            exact (ae_expWeightMeasure_iff hφ_meas).1 (Lp.coeFn_add (G₁ ⟨I, hI⟩) (G₂ ⟨I, hI⟩))
          have h12 : HasWeakDelBarFormOn μ U (q + 1)
              (fun I z ↦ evalForm G₁ I z + evalForm G₂ I z) 0 := by
            refine ⟨fun I hI ↦ (h₁.1 I hI).add (h₂.1 I hI),
              fun _ _ ↦ locallyIntegrableOn_zero, fun η' hη' hηc' hηs' M' hM' ↦ ?_⟩
            have he1 := h₁.2.2 η' hη' hηc' hηs' M' hM'
            have he2 := h₂.2.2 η' hη' hηc' hηs' M' hM'
            simp only [Pi.zero_apply, zero_mul, integral_zero] at he1 he2 ⊢
            have hadd_j (j : Fin n) (hj : j ∈ M') :
                ∫ z, (evalForm G₁ (M'.erase j) z + evalForm G₂ (M'.erase j) z) *
                    conjWirtingerDeriv η' z (Pi.single j 1) ∂μ =
                  ∫ z, evalForm G₁ (M'.erase j) z *
                      conjWirtingerDeriv η' z (Pi.single j 1) ∂μ +
                    ∫ z, evalForm G₂ (M'.erase j) z *
                      conjWirtingerDeriv η' z (Pi.single j 1) ∂μ := by
              have hI : M'.erase j ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
                Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                  rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hM').2]; rfl⟩
              have hd_cont : Continuous fun z ↦ conjWirtingerDeriv η' z (Pi.single j 1) := by
                have d := (hη'.of_le (by simp)).continuous_fderiv one_ne_zero
                simp only [conjWirtingerDeriv_apply]
                exact (((d.clm_apply continuous_const).add
                  ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
              have hd_ts : tsupport (fun z ↦ conjWirtingerDeriv η' z (Pi.single j 1)) ⊆
                  tsupport η' :=
                closure_minimal (fun z hz ↦ by
                  by_contra hnot
                  have h0 := notMem_tsupport_iff_eventuallyEq.1 hnot
                  exact hz (by simp [h0.conjWirtingerDeriv_eq]))
                  (isClosed_tsupport η')
              have hd_cpt := hηc'.of_isClosed_subset (isClosed_tsupport _) hd_ts
              have hi1 := locallyIntegrableOn_integrable_mul_right (h₁.1 _ hI) hd_cont hd_cpt
                (hd_ts.trans hηs')
              have hi2 := locallyIntegrableOn_integrable_mul_right (h₂.1 _ hI) hd_cont hd_cpt
                (hd_ts.trans hηs')
              simp_rw [add_mul]
              exact integral_add hi1 hi2
            rw [Finset.sum_congr rfl fun j hj ↦ by rw [hadd_j j hj, mul_add],
              Finset.sum_add_distrib, neg_add, ← he1, ← he2, add_zero]
          exact (h12.congr_ae hU (fun I hI ↦ (hsum_ae I hI).symm)
            (fun _ _ ↦ EventuallyEq.rfl)).2.2 η hη hηc hηs M hM
        smul_mem' := fun c {G} hG ↦ by
          have hsm_ae (I : Finset (Fin n))
              (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
              evalForm (c • G) I =ᵐ[μ.restrict U] fun z ↦ c * evalForm G I z := by
            simp only [evalForm, hI, ↓reduceDIte]
            exact (ae_expWeightMeasure_iff hφ_meas).1 (Lp.coeFn_smul c (G ⟨I, hI⟩))
          have hsm : HasWeakDelBarFormOn μ U (q + 1) (fun I z ↦ c * evalForm G I z) 0 := by
            refine ⟨fun I hI ↦ (hG.1 I hI).smul c, fun _ _ ↦ locallyIntegrableOn_zero,
              fun η hη hηc hηs M hM ↦ ?_⟩
            have he := hG.2.2 η hη hηc hηs M hM
            simp only [Pi.zero_apply, zero_mul, integral_zero] at he ⊢
            have hpull (j : Fin n) :
                ∫ z, c * evalForm G (M.erase j) z *
                    conjWirtingerDeriv η z (Pi.single j 1) ∂μ =
                  c * ∫ z, evalForm G (M.erase j) z *
                    conjWirtingerDeriv η z (Pi.single j 1) ∂μ := by
              simp_rw [mul_assoc]; exact integral_const_mul _ _
            simp_rw [hpull]
            have hfac : -∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                (c * ∫ z, evalForm G (M.erase j) z *
                  conjWirtingerDeriv η z (Pi.single j 1) ∂μ) =
                c * (-∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                  ∫ z, evalForm G (M.erase j) z *
                    conjWirtingerDeriv η z (Pi.single j 1) ∂μ) := by
              rw [mul_neg, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hfac, ← he, mul_zero]
          exact hsm.congr_ae hU (fun I hI ↦ (hsm_ae I hI).symm)
            (fun _ _ ↦ EventuallyEq.rfl) }
    refine ⟨Z, fun _ ↦ Iff.rfl, ?_⟩
    let L (η : (Fin n → ℂ) → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
        (hηs : tsupport η ⊆ U) (M : Finset (Fin n))
        (hM : M ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n))) : H →L[ℂ] ℂ :=
      ∑ j ∈ M.attach,
        ((-1 : ℂ) ^ #{i ∈ M | i < j.val}) •
          ((innerSL ℂ ((memLp_weighted_dbar_test_open hU hφ_cont hη hηc hηs j.val).toLp _)).comp
            (PiLp.proj 2 (fun _ : FormIdx n (q + 1) ↦ Lp ℂ 2 ν)
              ⟨M.erase j.val, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                rw [Finset.card_erase_of_mem j.property, (Finset.mem_powersetCard.1 hM).2]; rfl⟩⟩))
    have hZ_eq : (Z : Set H) =
        ⋂ (η : (Fin n → ℂ) → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
          (hηs : tsupport η ⊆ U) (M : Finset (Fin n))
          (hM : M ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n))),
          (L η hη hηc hηs M hM).ker := by
      ext G
      simp only [SetLike.mem_coe, mem_iInter, LinearMap.mem_ker, coe_coe]
      constructor
      · intro hG η hη hηc hηs M hM
        have he := hG.2.2 η hη hηc hηs M hM
        simp only [Pi.zero_apply, zero_mul, integral_zero] at he
        have hL_eval : L η hη hηc hηs M hM G =
            ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
              ∫ z, evalForm G (M.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ := by
          simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply,
            ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
          rw [← Finset.sum_attach M]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hI : M.erase j.val ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
            Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
              rw [Finset.card_erase_of_mem j.property, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
          rw [inner_weighted_dbar_test_open hU hφ_cont hη hηc hηs j.val]
          congr 1
          simp only [evalForm, hI, ↓reduceDIte, dbarC_def]
          rfl
        rw [hL_eval]
        exact neg_eq_zero.1 he.symm
      · intro hker
        refine ⟨fun I hI ↦ hloc G I hI, fun _ _ ↦ locallyIntegrableOn_zero,
          fun η hη hηc hηs M hM ↦ ?_⟩
        simp only [Pi.zero_apply, zero_mul, integral_zero]
        have hk := hker η hη hηc hηs M hM
        have hL_eval : L η hη hηc hηs M hM G =
            ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
              ∫ z, evalForm G (M.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ := by
          simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply,
            ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
          rw [← Finset.sum_attach M]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hI : M.erase j.val ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
            Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
              rw [Finset.card_erase_of_mem j.property, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
          rw [inner_weighted_dbar_test_open hU hφ_cont hη hηc hηs j.val]
          congr 1
          simp only [evalForm, hI, ↓reduceDIte, dbarC_def]
          rfl
        rw [hL_eval] at hk
        rw [hk, neg_zero]
    rw [hZ_eq]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        ContinuousLinearMap.isClosed_ker _
  obtain ⟨Z, hZ_mem, hZ_closed⟩ := hZ_def
  have : CompleteSpace Z := hZ_closed.completeSpace_coe
  have hψ_mem (I : FormIdx n (q + 1)) : MemLp (ψ.val I.val) 2 ν :=
    memLp_two_open_of_continuous_compact hU hφ_cont (ψ.property I.val I.property).1.continuous
      (ψ.property I.val I.property).2.1 (ψ.property I.val I.property).2.2
  let Ψ_H : H := WithLp.toLp 2 fun I ↦ (hψ_mem I).toLp (ψ.val I.val)
  obtain ⟨G_H, hG_Z, R_H, hR_orth, hΨ_split⟩ := Z.exists_add_mem_mem_orthogonal Ψ_H
  let g : Finset (Fin n) → (Fin n → ℂ) → ℂ := evalForm G_H
  have hg_mem (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) : MemLp (g I) 2 ν := by
    simp only [g, evalForm, hI, ↓reduceDIte]; exact Lp.memLp (G_H ⟨I, hI⟩)
  have hinner_eval (p r : Finset (Fin n) → (Fin n → ℂ) → ℂ)
      (hp : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), MemLp (p I) 2 ν)
      (hr : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), MemLp (r I) 2 ν) :
      ⟪(WithLp.toLp 2 fun I : FormIdx n (q + 1) ↦ (hp I.val I.property).toLp (p I.val) : H),
        (WithLp.toLp 2 fun I : FormIdx n (q + 1) ↦ (hr I.val I.property).toLp (r I.val) : H)⟫_ℂ =
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (p I z) * r I z * Real.exp (-φ z) ∂μ := by
    rw [PiLp.inner_apply, ← Finset.sum_attach (powersetCard (q + 1) Finset.univ)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [inner_toLp_expWeightMeasure hφ_meas]
    exact setIntegral_congr_fun hU.measurableSet fun z hz ↦ by
      simp [φ_ind, Set.indicator_of_mem hz]
  have hpair_Z {p : Finset (Fin n) → (Fin n → ℂ) → ℂ}
      (hp : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), MemLp (p I) 2 ν)
      (hp_cl : HasWeakDelBarFormOn μ U (q + 1) p 0) :
      ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (p I z) * ψ.val I z * Real.exp (-φ z) ∂μ =
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (p I z) * g I z * Real.exp (-φ z) ∂μ := by
    let P_H : H := WithLp.toLp 2 fun I : FormIdx n (q + 1) ↦ (hp I.val I.property).toLp (p I.val)
    have hP_Z : P_H ∈ Z := by
      rw [hZ_mem]
      refine hp_cl.congr_ae hU (fun I hI ↦ ?_) (fun _ _ ↦ EventuallyEq.rfl)
      simp only [evalForm, P_H, hI, ↓reduceDIte]
      exact (ae_expWeightMeasure_iff hφ_meas).1 (hp I hI).coeFn_toLp.symm
    have hG_eq : G_H =
        WithLp.toLp 2 fun I : FormIdx n (q + 1) ↦ (hg_mem I.val I.property).toLp (g I.val) := by
      ext1 I
      refine Lp.ext ?_
      filter_upwards [(hg_mem I.val I.property).coeFn_toLp] with z hz
      have h1 : g I.val z = (G_H I : (Fin n → ℂ) → ℂ) z := by
        simp only [g, evalForm, I.property, ↓reduceDIte]
      exact h1.symm.trans hz.symm
    rw [← hinner_eval p ψ.val hp (fun I hI ↦ hψ_mem ⟨I, hI⟩),
      ← hinner_eval p g hp hg_mem]
    change ⟪P_H, Ψ_H⟫_ℂ = ⟪P_H, WithLp.toLp 2 fun I ↦ (hg_mem I.val I.property).toLp (g I.val)⟫_ℂ
    rw [hΨ_split, inner_add_right, (Submodule.mem_orthogonal Z R_H).1 hR_orth P_H hP_Z,
      add_zero, hG_eq]
  have hθ_loc (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      LocallyIntegrableOn (weightedDelBarAdj φ ψ.val K) U μ := by
    have hc : ContinuousOn (weightedDelBarAdj φ ψ.val K) U := by
      rw [funext (weightedDelBarAdj_def φ ψ.val K)]
      refine (continuousOn_finsetSum _ fun j hj ↦ ?_).neg
      have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK).2]⟩
      exact continuousOn_const.mul
        ((contDiffOn_twistedWirtingerDeriv_of_isOpen hU (m := 0) hφ
          (ψ.property _ hI).1.contDiffOn (by norm_num) j).continuousOn)
    exact hc.locallyIntegrableOn hU.measurableSet
  refine ⟨g, hg_mem, hpair_Z hv_mem hv_cl, (hZ_mem G_H).1 hG_Z,
    ⟨fun I hI ↦ ((hZ_mem G_H).1 hG_Z).1 I hI, hθ_loc, fun K hK w hw hwc hws ↦ ?_⟩⟩
  let W : Finset (Fin n) → (Fin n → ℂ) → ℂ := fun K' z ↦ if K' = K then w z else 0
  have hW_c2 (K' : Finset (Fin n)) : ContDiff ℝ 2 (W K') := by
    by_cases h : K' = K
    · subst h; simpa [W] using hw
    · simpa [W, h] using contDiff_const
  have hW_ts (K' : Finset (Fin n)) : tsupport (W K') ⊆ tsupport w := by
    by_cases h : K' = K
    · subst h; simp [W]
    · simp [W, h]
  have hdW_mem (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
      MemLp (delBarCoeff W I) 2 ν := by
    have hd_cont : Continuous (delBarCoeff W I) := by
      rw [funext (delBarCoeff_def W I)]
      refine continuous_finsetSum I fun j _ ↦ ?_
      have d := ((hW_c2 (I.erase j)).of_le (by norm_num)).continuous_fderiv one_ne_zero
      simp only [conjWirtingerDeriv_apply]
      exact ((((d.clm_apply continuous_const).add
        ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹).const_smul
        ((-1 : ℂ) ^ #{i ∈ I | i < j}))
    have hd_ts : tsupport (delBarCoeff W I) ⊆ tsupport w :=
      closure_minimal (fun z hz ↦ by
        by_contra hnot
        have hw0 : w =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
        have hW0 (K' : Finset (Fin n)) : W K' =ᶠ[𝓝 z] 0 :=
          hw0.mono fun y hy ↦ by simp [W, hy]
        apply hz
        rw [delBarCoeff_def]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [(hW0 _).conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp) (isClosed_tsupport w)
    exact memLp_two_open_of_continuous_compact hU hφ_cont hd_cont
      (hwc.of_isClosed_subset (isClosed_tsupport _) hd_ts) (hd_ts.trans hws)
  have hdW_cl : HasWeakDelBarFormOn μ U (q + 1) (delBarCoeff W) 0 := by
    have hd_c1 (I : Finset (Fin n))
        (_ : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
        ContDiffOn ℝ 1 (delBarCoeff W I) U := by
      rw [funext (delBarCoeff_def W I)]
      refine ContDiffOn.sum fun j _ ↦ ?_
      have hfd := ((hW_c2 (I.erase j)).contDiffOn.fderiv_of_isOpen hU (m := 1) (by norm_num))
      have hc : ContDiffOn ℝ 1
          (fun z ↦ conjWirtingerDeriv (W (I.erase j)) z (Pi.single j 1)) U := by
        simp only [conjWirtingerDeriv_apply]
        exact (((hfd.clm_apply contDiffOn_const).add
          ((hfd.clm_apply contDiffOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
      exact hc.const_smul _
    have h0 := HasWeakDelBarFormOn.of_contDiffOn (μ := μ) hU hd_c1
    refine h0.congr_ae hU (fun _ _ ↦ EventuallyEq.rfl) fun M _ ↦ ?_
    exact .of_forall fun z ↦
      TauCeti.delBarCoeff_delBarCoeff fun j _ i _ ↦ (hW_c2 _).contDiffAt
  have hp := hpair_Z hdW_mem hdW_cl
  have hRHS_ibp :
      ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (delBarCoeff W I z) * ψ.val I z * Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * weightedDelBarAdj φ ψ.val K z * Real.exp (-φ z) ∂μ := by
    have hts_W (K' : Finset (Fin n)) :
        HasCompactSupport (W K') ∧ tsupport (W K') ⊆ U :=
      ⟨hwc.of_isClosed_subset (isClosed_tsupport _) (hW_ts K'), (hW_ts K').trans hws⟩
    have hdrop (I : Finset (Fin n))
        (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
        ∫ z in U, conj (delBarCoeff W I z) * ψ.val I z * Real.exp (-φ z) ∂μ =
          ∫ z, conj (delBarCoeff W I z) * ψ.val I z * Real.exp (-φ z) ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz ((ψ.property I hI).2.2 hm)]
    rw [Finset.sum_congr rfl hdrop,
      sum_integral_conj_delBarCoeff_eq_weightedDelBarAdj (μ := μ) hU q
        (hφ.of_le (by norm_num)) (fun K' _ ↦ (hW_c2 K').contDiffOn.of_le (by norm_num))
        (fun I hI ↦ (ψ.property I hI).1.contDiffOn.of_le (by norm_num))
        (Or.inl fun K' _ ↦ hts_W K'),
      Finset.sum_eq_single K (fun K' _ hne ↦ by simp [W, hne])
        (fun h ↦ absurd hK h)]
    simp [W]
  have hLHS_red :
      ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (delBarCoeff W I z) * g I z * Real.exp (-φ z) ∂μ =
        ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
          ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) *
            g (insert j K) z * Real.exp (-φ z) ∂μ := by
    have hcoeff (I : Finset (Fin n))
        (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) (z : Fin n → ℂ) :
        delBarCoeff W I z =
          if hsub : K ⊆ I then
            ∑ j ∈ I, if I.erase j = K then
              (-1 : ℂ) ^ #{i ∈ I | i < j} * conjWirtingerDeriv w z (Pi.single j 1)
            else 0
          else 0 := by
      rw [delBarCoeff_def]
      by_cases hsub : K ⊆ I
      · simp only [hsub, ↓reduceDIte]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases he : I.erase j = K
        · simp [W, he, smul_eq_mul]
        · have hW0 : W (I.erase j) = 0 := by ext y; simp [W, he]
          simp [he, hW0]
      · simp only [hsub, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : I.erase j ≠ K := fun h ↦ hsub (h ▸ Finset.erase_subset j I)
        have hW0 : W (I.erase j) = 0 := by ext y; simp [W, hne]
        simp [hW0]
    have hbij :
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            ∫ z in U, conj (delBarCoeff W I z) * g I z * Real.exp (-φ z) ∂μ =
          ∑ I ∈ (Finset.univ \ K).image (fun j ↦ insert j K),
            ∫ z in U, conj (delBarCoeff W I z) * g I z * Real.exp (-φ z) ∂μ := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro I hI
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hI
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK).2]⟩
      · intro I hI hnot
        have hnsub : ¬ K ⊆ I := by
          intro hsub
          have hcard : (I \ K).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, (Finset.mem_powersetCard.1 hI).2,
              (Finset.mem_powersetCard.1 hK).2]; omega
          obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hcard
          have hj_mem : j ∈ I \ K := hj ▸ Finset.mem_singleton_self j
          have hjI := (Finset.mem_sdiff.1 hj_mem).1
          have hjK := (Finset.mem_sdiff.1 hj_mem).2
          have hins : insert j K = I := by
            ext x
            by_cases hx : x = j
            · subst hx; simp [hjI]
            · constructor
              · intro h; exact hsub (Finset.mem_of_mem_insert_of_ne h hx)
              · intro hxI
                by_cases hxK : x ∈ K
                · exact Finset.mem_insert_of_mem hxK
                · exfalso
                  have : x ∈ ({j} : Finset (Fin n)) := hj ▸ Finset.mem_sdiff.2 ⟨hxI, hxK⟩
                  exact hx (Finset.mem_singleton.1 this)
          exact hnot (Finset.mem_image.2 ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hjK⟩, hins⟩)
        have h0 (z : Fin n → ℂ) : delBarCoeff W I z = 0 := by
          rw [hcoeff I hI z]; simp [hnsub]
        simp [h0]
    rw [hbij, Finset.sum_image fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have hj₁K := (Finset.mem_sdiff.1 hj₁).2
      have hj₂K := (Finset.mem_sdiff.1 hj₂).2
      have h1 : j₁ ∈ insert j₂ K := heq ▸ Finset.mem_insert_self j₁ K
      exact (Finset.mem_insert.1 h1).resolve_right hj₁K]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjK : j ∉ K := (Finset.mem_sdiff.1 hj).2
    have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem hjK, (Finset.mem_powersetCard.1 hK).2]⟩
    have hd_eq (z : Fin n → ℂ) :
        delBarCoeff W (insert j K) z =
          (-1 : ℂ) ^ #{i ∈ K | i < j} * conjWirtingerDeriv w z (Pi.single j 1) := by
      rw [hcoeff _ hI z]
      simp only [Finset.subset_insert j K, ↓reduceDIte]
      rw [Finset.sum_eq_single j (fun i hi hne ↦ by
          have hneK : (insert j K).erase i ≠ K := fun h ↦ by
            have : j ∈ (insert j K).erase i :=
              Finset.mem_erase.2 ⟨hne.symm, Finset.mem_insert_self j K⟩
            rw [h] at this; exact hjK this
          simp [hneK]) (fun h ↦ absurd (Finset.mem_insert_self j K) h)]
      simp [Finset.erase_insert hjK, Finset.filter_insert]
    simp_rw [hd_eq, map_mul, map_pow, map_neg, map_one, mul_assoc]
    rw [integral_const_mul]
    congr 1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      have hw0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hws hm)
      simp [hw0.conjWirtingerDeriv_eq]
  exact hLHS_red.symm.trans (hp.symm.trans hRHS_ibp)

end OpenWeightedSubspace

/-! ### Elementary Inequalities and Levi-Form Integrability -/

section ElementaryInequalities

theorem norm_sub_sq_le_eps {a b : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ‖a - b‖ ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖b‖ ^ 2 := by
  have htri : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have h1 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq : 0 ≤ (√ε * ‖a‖ - (√ε)⁻¹ * ‖b‖) ^ 2 := sq_nonneg _
  have hε_ne : √ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
  have hcross : 2 * ‖a‖ * ‖b‖ ≤ ε * ‖a‖ ^ 2 + ε⁻¹ * ‖b‖ ^ 2 := by
    have hmul : (√ε * ‖a‖) * ((√ε)⁻¹ * ‖b‖) = ‖a‖ * ‖b‖ := by
      field_simp [hε_ne]
    have hsq1 : (√ε * ‖a‖) ^ 2 = ε * ‖a‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε.le]
    have hsq2 : ((√ε)⁻¹ * ‖b‖) ^ 2 = ε⁻¹ * ‖b‖ ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hε.le]
    nlinarith [sq_nonneg (√ε * ‖a‖ - (√ε)⁻¹ * ‖b‖)]
  nlinarith

theorem norm_add_sq_le_two {a b : ℂ} :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem integral_sqrt_mul_sqrt_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f g : E → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ) :
    Integrable (fun x ↦ √(f x) * √(g x)) μ ∧
      ∫ x, √(f x) * √(g x) ∂μ ≤ √(∫ x, f x ∂μ) * √(∫ x, g x ∂μ) := by
  have hfg_int : Integrable (fun x ↦ √(f x) * √(g x)) μ := by
    refine ((hf_int.add hg_int).const_mul (2 : ℝ)⁻¹).mono'
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hg_int.aestronglyMeasurable))
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (√(f x) - √(g x)), Real.sq_sqrt (hf_nn x), Real.sq_sqrt (hg_nn x)]
  refine ⟨hfg_int, ?_⟩
  have hIf : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf_nn
  have hIg : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg_nn
  have hquad (t : ℝ) (ht : 0 < t) :
      ∫ x, √(f x) * √(g x) ∂μ ≤ (t / 2) * (∫ x, f x ∂μ) + (t⁻¹ / 2) * (∫ x, g x ∂μ) := by
    calc ∫ x, √(f x) * √(g x) ∂μ
        ≤ ∫ x, (t / 2) * f x + (t⁻¹ / 2) * g x ∂μ := by
          refine integral_mono hfg_int ((hf_int.const_mul _).add (hg_int.const_mul _)) fun x ↦ ?_
          have htne : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
          have hsq : 0 ≤ (√t * √(f x) - (√t)⁻¹ * √(g x)) ^ 2 := sq_nonneg _
          have hm : (√t * √(f x)) * ((√t)⁻¹ * √(g x)) = √(f x) * √(g x) := by
            field_simp [htne]
          have hs1 : (√t * √(f x)) ^ 2 = t * f x := by
            rw [mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (hf_nn x)]
          have hs2 : ((√t)⁻¹ * √(g x)) ^ 2 = t⁻¹ * g x := by
            rw [mul_pow, inv_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (hg_nn x)]
          nlinarith
      _ = (t / 2) * (∫ x, f x ∂μ) + (t⁻¹ / 2) * (∫ x, g x ∂μ) := by
          rw [integral_add (hf_int.const_mul _) (hg_int.const_mul _),
            integral_const_mul, integral_const_mul]
  rcases eq_or_lt_of_le hIf with hIf0 | hIf_pos
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hquad (max 1 ((∫ x, g x ∂μ) / (2 * ε) + 1)) (by positivity)
    rw [← hIf0, mul_zero, zero_add] at h1; rw [← hIf0, Real.sqrt_zero, zero_mul, zero_add]
    have hgt : (∫ x, g x ∂μ) / (2 * ε) < max 1 ((∫ x, g x ∂μ) / (2 * ε) + 1) :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hpos : 0 < max 1 ((∫ x, g x ∂μ) / (2 * ε) + 1) := by positivity
    have hinv : (max 1 ((∫ x, g x ∂μ) / (2 * ε) + 1))⁻¹ / 2 * (∫ x, g x ∂μ) ≤ ε := by
      have : ∫ x, g x ∂μ ≤ 2 * ε * max 1 ((∫ x, g x ∂μ) / (2 * ε) + 1) := by
        have h2 := mul_le_mul_of_nonneg_left hgt.le (by positivity : 0 ≤ 2 * ε)
        rwa [mul_div_cancel₀ _ (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_left this (by positivity :
        0 ≤ (max 1 ((∫ x, g x ∂μ) / (2 * ε) + 1))⁻¹ / 2)
      calc (max 1 ((∫ x, g x ∂μ) / (2 * ε) + 1))⁻¹ / 2 * (∫ x, g x ∂μ)
          ≤ (max 1 ((∫ x, g x ∂μ) / (2 * ε) + 1))⁻¹ / 2 *
              (2 * ε * max 1 ((∫ x, g x ∂μ) / (2 * ε) + 1)) := h3
        _ = ε := by field_simp [hpos.ne']
    linarith
  · rcases eq_or_lt_of_le hIg with hIg0 | hIg_pos
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have ht_pos : 0 < ε / (∫ x, f x ∂μ) := div_pos hε hIf_pos
      have h1 := hquad (ε / (∫ x, f x ∂μ)) ht_pos
      rw [← hIg0, mul_zero, add_zero] at h1; rw [← hIg0, Real.sqrt_zero, mul_zero, zero_add]
      have heq : (ε / (∫ x, f x ∂μ) / 2) * (∫ x, f x ∂μ) = ε / 2 := by
        field_simp [hIf_pos.ne']
      linarith
    · let t := √(∫ x, g x ∂μ) / √(∫ x, f x ∂μ)
      have ht_pos : 0 < t := div_pos (Real.sqrt_pos.2 hIg_pos) (Real.sqrt_pos.2 hIf_pos)
      have h1 := hquad t ht_pos
      have hs1 : t / 2 * (∫ x, f x ∂μ) = √(∫ x, f x ∂μ) * √(∫ x, g x ∂μ) / 2 := by
        dsimp only [t]
        have hfne : √(∫ x, f x ∂μ) ≠ 0 := (Real.sqrt_pos.2 hIf_pos).ne'
        have hsq := Real.sq_sqrt hIf; field_simp [hfne]; nlinarith
      have hs2 : t⁻¹ / 2 * (∫ x, g x ∂μ) = √(∫ x, f x ∂μ) * √(∫ x, g x ∂μ) / 2 := by
        dsimp only [t]
        have hgne : √(∫ x, g x ∂μ) ≠ 0 := (Real.sqrt_pos.2 hIg_pos).ne'
        have hsq := Real.sq_sqrt hIg; field_simp [hgne]; nlinarith
      linarith


/-- On a compact subset `K₀ ⊆ U` of an open set `U`, if `φ` is `C²` on `U`, `weight` is continuous
on `K₀`, and the `(q + 1)`-form components `g I` lie in `L²(K₀, μ)`, then the weighted Levi-form
quadratic density `(leviForm φ z (signedFormSlice g K z) (signedFormSlice g K z)).re * weight z`
is integrable on `K₀`. -/
theorem integrableOn_re_leviForm_signedFormSlice {n q : ℕ} {μ : Measure (Fin n → ℂ)}
    {U K₀ : Set (Fin n → ℂ)} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    {φ weight : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U) (hw_cont : ContinuousOn weight K₀)
    {g : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hg_mem : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      MemLp (g I) 2 (μ.restrict K₀))
    {K : Finset (Fin n)} (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
    IntegrableOn (fun z ↦ (leviForm φ z (signedFormSlice g K z)
      (signedFormSlice g K z)).re * weight z) K₀ μ := by
  have hhess_c : ContinuousOn (fun z ↦ fderiv ℝ (fderiv ℝ φ) z) U :=
    ((hφ.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_of_isOpen hU
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hbound_c : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ φ) z‖ * |weight z|) K₀ :=
    (hhess_c.mono hK₀U).norm.mul hw_cont.abs
  obtain ⟨B, hB⟩ := hK₀.exists_bound_of_continuousOn hbound_c
  have hsum_int : IntegrableOn (fun z ↦ ∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2) K₀ μ := by
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hj : j ∈ K
    · simp [hj]
    · have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem hj, (Finset.mem_powersetCard.1 hK).2]⟩
      have hsq := (memLp_two_iff_integrable_sq_norm
        (hg_mem _ hI).aestronglyMeasurable).1 (hg_mem _ hI)
      refine hsq.congr (.of_forall fun z ↦ ?_)
      simp [hj]
  have hmeas_sl : AEStronglyMeasurable (fun z ↦ signedFormSlice g K z) (μ.restrict K₀) := by
    refine (aemeasurable_pi_iff.2 fun j ↦ ?_).aestronglyMeasurable
    by_cases hj : j ∈ K
    · simp [hj]
    · have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem hj, (Finset.mem_powersetCard.1 hK).2]⟩
      refine (((hg_mem _ hI).aestronglyMeasurable.const_mul
        ((-1 : ℂ) ^ #{i ∈ K | i < j})).congr
        (.of_forall fun z ↦ ?_)).aemeasurable
      simp [hj]
  have hbil_cont : Continuous fun p : ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) × (Fin n → ℂ) ↦
      (p.1 p.2 p.2 + p.1 (Complex.I • p.2) (Complex.I • p.2)) / 4 := by
    have hI_cont : Continuous fun p : ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) × (Fin n → ℂ) ↦
        Complex.I • p.2 :=
      (continuous_const : Continuous fun _ : ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) ×
        (Fin n → ℂ) ↦ Complex.I).smul continuous_snd
    have h1 : Continuous fun p : ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) × (Fin n → ℂ) ↦
        p.1 p.2 :=
      isBoundedBilinearMap_apply.continuous.comp (continuous_fst.prodMk continuous_snd)
    have h2 : Continuous fun p : ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) × (Fin n → ℂ) ↦
        (p.1 p.2) p.2 :=
      isBoundedBilinearMap_apply.continuous.comp (h1.prodMk continuous_snd)
    have h3 : Continuous fun p : ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) × (Fin n → ℂ) ↦
        p.1 (Complex.I • p.2) :=
      isBoundedBilinearMap_apply.continuous.comp (continuous_fst.prodMk hI_cont)
    have h4 : Continuous fun p : ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) × (Fin n → ℂ) ↦
        (p.1 (Complex.I • p.2)) (Complex.I • p.2) :=
      isBoundedBilinearMap_apply.continuous.comp (h3.prodMk hI_cont)
    exact (h2.add h4).div_const 4
  have hmeas : AEStronglyMeasurable (fun z ↦ (leviForm φ z (signedFormSlice g K z)
      (signedFormSlice g K z)).re * weight z) (μ.restrict K₀) := by
    have hlm : AEStronglyMeasurable (fun z ↦
        (leviForm φ z (signedFormSlice g K z) (signedFormSlice g K z)).re) (μ.restrict K₀) := by
      simp_rw [TauCeti.re_leviForm_apply]
      exact hbil_cont.comp_aestronglyMeasurable
        (((hhess_c.mono hK₀U).aestronglyMeasurable hK₀.isClosed.measurableSet).prodMk hmeas_sl)
    exact hlm.mul (hw_cont.aestronglyMeasurable hK₀.isClosed.measurableSet)
  refine (hsum_int.const_mul (max B 0)).mono' hmeas ?_
  refine (ae_restrict_iff' hK₀.isClosed.measurableSet).2 (.of_forall fun z hz ↦ ?_)
  let w := signedFormSlice g K z
  have hw_le : ‖w‖ ^ 2 ≤ ∑ j : Fin n, ‖w j‖ ^ 2 := by
    rw [Pi.norm_def]
    have h1 : (((Finset.univ : Finset (Fin n)).sup fun j ↦ ‖w j‖₊ : ℝ≥0) : ℝ) ^ 2 ≤
        ∑ j : Fin n, ‖w j‖ ^ 2 := by
      by_cases hn0 : Nonempty (Fin n)
      · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ
          Finset.univ_nonempty (fun j ↦ ‖w j‖₊)
        rw [hj₀]
        exact Finset.single_le_sum (f := fun j ↦ ‖w j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j₀)
      · have hemp : (Finset.univ : Finset (Fin n)) = ∅ := by
          ext j; exact absurd ⟨j⟩ hn0
        simp [hemp]
    exact h1
  have hbil : |(leviForm φ z w w).re| ≤ ‖fderiv ℝ (fderiv ℝ φ) z‖ * ‖w‖ ^ 2 := by
    rw [TauCeti.re_leviForm_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ φ) z) w w
    have h2 := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ φ) z)
      (Complex.I • w) (Complex.I • w)
    rw [norm_smul, Complex.norm_I, one_mul] at h2
    have h1' : |fderiv ℝ (fderiv ℝ φ) z w w| ≤ ‖fderiv ℝ (fderiv ℝ φ) z‖ * ‖w‖ ^ 2 := by
      simpa [sq, mul_assoc] using h1
    have h2' : |fderiv ℝ (fderiv ℝ φ) z (Complex.I • w) (Complex.I • w)| ≤
        ‖fderiv ℝ (fderiv ℝ φ) z‖ * ‖w‖ ^ 2 := by
      simpa [sq, mul_assoc] using h2
    have htri := abs_add_le (fderiv ℝ (fderiv ℝ φ) z w w)
      (fderiv ℝ (fderiv ℝ φ) z (Complex.I • w) (Complex.I • w))
    have hnn' : 0 ≤ ‖fderiv ℝ (fderiv ℝ φ) z‖ * ‖w‖ ^ 2 := by positivity
    linarith
  have hB_le : ‖fderiv ℝ (fderiv ℝ φ) z‖ * |weight z| ≤ max B 0 := by
    have hnn : 0 ≤ ‖fderiv ℝ (fderiv ℝ φ) z‖ * |weight z| :=
      mul_nonneg (norm_nonneg _) (abs_nonneg _)
    exact (Real.norm_of_nonneg hnn ▸ hB z hz).trans
      (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_mul]
  calc |(leviForm φ z w w).re| * |weight z|
      ≤ (‖fderiv ℝ (fderiv ℝ φ) z‖ * ∑ j : Fin n, ‖w j‖ ^ 2) * |weight z| :=
        mul_le_mul_of_nonneg_right
          (hbil.trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg _))) (abs_nonneg _)
    _ = (‖fderiv ℝ (fderiv ℝ φ) z‖ * |weight z|) * ∑ j : Fin n, ‖w j‖ ^ 2 := by ring
    _ ≤ max B 0 * ∑ j : Fin n, ‖w j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hB_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end ElementaryInequalities

end Complex
