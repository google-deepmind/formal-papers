module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatMaximalMixedLp.LowerRange

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Full-Range Mixed-Norm Heat Resolvent Hessian Bound via Time-Reversal Duality

Extends the uniform-in-`λ` mixed-norm `L^m_t(ℝ; L^r_x(ℝ^N))` bound for the causal heat resolvent
spatial Hessian operator from the lower exponent range `1 < m ≤ r < ∞` (`LowerRange`) to the full
reflexive range `1 < r < ∞`, `1 < m < ∞` by conjugating with time reversal `(x, t) ↦ (x, -t)` and
testing against explicit bounded compactly supported dual profiles.

## Main declarations

* `PDE.exists_mixedLp_hessOp_le`: uniform-in-`λ` mixed-norm `L^m_t L^r_x` bound for the heat
  resolvent spatial Hessian across the full range `1 < r < ∞`, `1 < m < ∞`.

## References

* Mohamed Ali Hamza, Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat
  Equation*, arXiv:2102.00768 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE Real TopologicalSpace
open scoped ContDiff ENNReal FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

namespace PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev ST (N : ℕ) := WithLp 2 (Euc N × ℝ)

section FullRange

/-- Hölder conjugate exponents in the upper range `1 < r < m < ∞` reverse order into the lower
range `1 < m' < r' < ∞`. -/
private lemma exists_holderConjugate_upper_range {r m : ℝ≥0∞}
    (hr1 : 1 < r) (hrm : r < m) (hmt : m < ⊤) :
    ∃ r' m' : ℝ≥0∞, 1 < m' ∧ m' < r' ∧ r' < ⊤ ∧ r.HolderConjugate r' ∧ m.HolderConjugate m' := by
  have hrt : r < ⊤ := hrm.trans hmt
  have hrr1 : 1 < r.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrt.ne).2 hr1
  have hrm_real : r.toReal < m.toReal :=
    (ENNReal.toReal_lt_toReal hrt.ne hmt.ne).2 hrm
  have hmm1 : 1 < m.toReal := hrr1.trans hrm_real
  let rr' : ℝ := r.toReal / (r.toReal - 1)
  let mm' : ℝ := m.toReal / (m.toReal - 1)
  have hmm'1 : 1 < mm' := by
    dsimp only [mm']
    rw [one_lt_div (sub_pos.2 hmm1)]
    linarith
  have hmm'_lt_rr' : mm' < rr' := by
    dsimp only [mm', rr']
    rw [div_lt_div_iff₀ (sub_pos.2 hmm1) (sub_pos.2 hrr1)]
    nlinarith
  have hconj_r_real : Real.HolderConjugate r.toReal rr' :=
    (Real.holderConjugate_iff_eq_conjExponent hrr1).2 rfl
  have hconj_m_real : Real.HolderConjugate m.toReal mm' :=
    (Real.holderConjugate_iff_eq_conjExponent hmm1).2 rfl
  let nr : ℝ≥0 := ⟨r.toReal, by positivity⟩
  let nr' : ℝ≥0 := ⟨rr', by linarith⟩
  let nm : ℝ≥0 := ⟨m.toReal, by positivity⟩
  let nm' : ℝ≥0 := ⟨mm', by linarith⟩
  have hconj_nr : nr.HolderConjugate nr' := NNReal.holderConjugate_coe_iff.1 hconj_r_real
  have hconj_nm : nm.HolderConjugate nm' := NNReal.holderConjugate_coe_iff.1 hconj_m_real
  have hnr_eq : (nr : ℝ≥0∞) = r := by
    rw [show nr = r.toNNReal from NNReal.eq rfl, ENNReal.coe_toNNReal hrt.ne]
  have hnm_eq : (nm : ℝ≥0∞) = m := by
    rw [show nm = m.toNNReal from NNReal.eq rfl, ENNReal.coe_toNNReal hmt.ne]
  refine ⟨(nr' : ℝ≥0∞), (nm' : ℝ≥0∞), ?_, ?_, ENNReal.coe_lt_top, ?_, ?_⟩
  · exact_mod_cast hmm'1
  · exact_mod_cast hmm'_lt_rr'
  · rw [← hnr_eq]; exact ENNReal.holderConjugate_coe_iff.2 hconj_nr
  · rw [← hnm_eq]; exact ENNReal.holderConjugate_coe_iff.2 hconj_nm

/-- Time reversal `(x, t) ↦ (x, -t)` on `ℝ^N × ℝ`. -/
private def timeRev (N : ℕ) (z : Euc N × ℝ) : Euc N × ℝ := (z.1, -z.2)

private lemma timeRev_invol (N : ℕ) (z : Euc N × ℝ) : timeRev N (timeRev N z) = z := by
  ext <;> simp [timeRev]

private lemma measurePreserving_timeRev (N : ℕ) :
    MeasurePreserving (timeRev N)
      (volume : Measure (Euc N × ℝ)) (volume : Measure (Euc N × ℝ)) := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

private lemma eMixedLpNorm_comp_timeRev {N : ℕ} {h : Euc N × ℝ → ℝ}
    (hh : AEStronglyMeasurable h ((volume : Measure (Euc N)).prod (volume : Measure ℝ)))
    (q p : ℝ≥0∞) :
    eMixedLpNorm (h ∘ timeRev N) q p volume volume = eMixedLpNorm h q p volume volume := by
  rw [eMixedLpNorm_def, eMixedLpNorm_def]
  let φ : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun x : Euc N => h (x, t)) q volume
  change eLpNorm (φ ∘ Neg.neg) p volume = eLpNorm φ p volume
  exact eLpNorm_comp_measurePreserving hh.eLpNorm_prod_left (Measure.measurePreserving_neg volume)

/-- Time reflection on `ST N = WithLp 2 (Euc N × ℝ)`. -/
private def timeReflectST (N : ℕ) (z : ST N) : ST N :=
  WithLp.toLp 2 ((WithLp.ofLp z).1, -(WithLp.ofLp z).2)

private lemma timeReflectST_invol (N : ℕ) (z : ST N) :
    timeReflectST N (timeReflectST N z) = z := by
  apply (WithLp.equiv 2 (Euc N × ℝ)).injective
  ext <;> simp [timeReflectST]

private lemma measurePreserving_timeReflectST (N : ℕ) :
    MeasurePreserving (timeReflectST N) (volume : Measure (ST N)) (volume : Measure (ST N)) :=
  (WithLp.volume_preserving_toLp (U := Euc N) (V := ℝ)).comp
    ((measurePreserving_timeRev N).comp (WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)))

/-- Time reflection unitary operator on `Lp ℂ 2 (ST N)`. -/
private def timeReflectLpST (N : ℕ) :
    Lp ℂ 2 (volume : Measure (ST N)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ST N)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_timeReflectST N)
    (measurePreserving_timeReflectST N)
    (Eventually.of_forall fun z => timeReflectST_invol N z)

private lemma coeFn_timeReflectLpST (N : ℕ) (f : Lp ℂ 2 (volume : Measure (ST N))) :
    (timeReflectLpST N f : ST N → ℂ) =ᵐ[volume] fun z => f (timeReflectST N z) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_timeReflectST N)
    (measurePreserving_timeReflectST N) (Eventually.of_forall fun z => timeReflectST_invol N z) f

/-- Time reflection commutes with the `L²` Fourier transform on `ST N`. -/
private lemma fourier_timeReflectLpST (N : ℕ) (f : Lp ℂ 2 (volume : Measure (ST N))) :
    𝓕 (timeReflectLpST N f) = timeReflectLpST N (𝓕 f) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ST N) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) f ?_ fun φ => ?_
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ (ST N) ℂ).continuous.comp (timeReflectLpST N).continuous)
      ((timeReflectLpST N).continuous.comp (Lp.fourierTransformₗᵢ (ST N) ℂ).continuous)
  · have hJ_mp := measurePreserving_timeReflectST N
    have hJ_inv : ∀ z : ST N, timeReflectST N (timeReflectST N z) = z := timeReflectST_invol N
    have hinner : ∀ x ξ : ST N, inner ℝ (timeReflectST N x) ξ = inner ℝ x (timeReflectST N ξ) :=
      fun x ξ => by simp [timeReflectST, WithLp.prod_inner_apply]
    have hL1 : Integrable (fun z : ST N => φ (timeReflectST N z)) (volume : Measure (ST N)) :=
      hJ_mp.integrable_comp_of_integrable φ.integrable
    have hL2 : MemLp (fun z : ST N => φ (timeReflectST N z)) 2 (volume : Measure (ST N)) :=
      (φ.memLp 2 (by norm_num)).comp_measurePreserving hJ_mp
    have hclass : timeReflectLpST N (φ.toLp 2) = hL2.toLp (fun z => φ (timeReflectST N z)) := by
      apply Lp.ext
      filter_upwards [coeFn_timeReflectLpST N (φ.toLp 2),
        hJ_mp.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp (p := 2) (by norm_num) volume),
        hL2.coeFn_toLp] with z h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    change 𝓕 (timeReflectLpST N (φ.toLp 2)) = timeReflectLpST N (𝓕 (φ.toLp 2))
    rw [hclass, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [hL1.coeFn_fourier_toLp hL2,
      coeFn_timeReflectLpST N ((𝓕 φ).toLp 2 volume),
      hJ_mp.quasiMeasurePreserving.ae_eq_comp ((𝓕 φ).coeFn_toLp (p := 2) (by norm_num) volume)]
      with ξ h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, h2, h3, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    have hme : MeasurableEmbedding (timeReflectST N) :=
      MeasurableEquiv.measurableEmbedding
        { toFun := timeReflectST N
          invFun := timeReflectST N
          left_inv := hJ_inv
          right_inv := hJ_inv
          measurable_toFun := hJ_mp.measurable
          measurable_invFun := hJ_mp.measurable }
    rw [← hJ_mp.integral_comp hme (fun z => 𝐞 (-inner ℝ z (timeReflectST N ξ)) • φ z)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hinner, hJ_inv]

/-- Conjugating `heatResolventHessSymbolLp • ·` by time reflection yields `star m • ·`. -/
private lemma timeReflectLpST_lpSMul_eq_star {N : ℕ} {lam : ℝ} (hlam : 0 < lam) (v w : Euc N)
    (g : Lp ℂ 2 (volume : Measure (ST N))) :
    timeReflectLpST N (heatResolventHessSymbolLp hlam v w • timeReflectLpST N g) =
      star (heatResolventHessSymbolLp hlam v w) • g := by
  apply Lp.ext
  have hJ_mp := measurePreserving_timeReflectST N
  have hJ_inv : ∀ z : ST N, timeReflectST N (timeReflectST N z) = z := timeReflectST_invol N
  let m := heatResolventHessSymbolLp hlam v w
  filter_upwards [
    coeFn_timeReflectLpST N (m • timeReflectLpST N g),
    hJ_mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) m (timeReflectLpST N g)),
    hJ_mp.quasiMeasurePreserving.ae_eq_comp (coeFn_heatResolventHessSymbolLp hlam v w),
    Lp.coeFn_lpSMul (r := 2) (star m) g,
    Lp.coeFn_star m,
    coeFn_heatResolventHessSymbolLp hlam v w,
    hJ_mp.quasiMeasurePreserving.ae_eq_comp (coeFn_timeReflectLpST N g)]
    with ξ h1 h2 h3 h4 h5 h6 h7
  simp only [Function.comp_apply, Pi.smul_apply', Pi.mul_apply, Pi.star_apply,
    smul_eq_mul] at h2 h3 h4 h5 h7
  have h7' : (timeReflectLpST N g) (timeReflectST N ξ) = g ξ :=
    h7.trans (congrArg (g : ST N → ℂ) (hJ_inv ξ))
  have hsym : heatResolventHessSymbol lam v w (timeReflectST N ξ) =
      star (heatResolventHessSymbol lam v w ξ) := by
    rw [heatResolventHessSymbol_apply, heatResolventHessSymbol_apply]
    have hJ1 : (WithLp.ofLp (timeReflectST N ξ)).1 = (WithLp.ofLp ξ).1 := rfl
    have hJ2 : (WithLp.ofLp (timeReflectST N ξ)).2 = -(WithLp.ofLp ξ).2 := rfl
    rw [hJ1, hJ2]
    simp only [star_div₀, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  calc (timeReflectLpST N (m • timeReflectLpST N g)) ξ
      = (m • timeReflectLpST N g) (timeReflectST N ξ) := h1
    _ = m (timeReflectST N ξ) * (timeReflectLpST N g) (timeReflectST N ξ) := h2
    _ = heatResolventHessSymbol lam v w (timeReflectST N ξ) * g ξ := by rw [h3, h7']
    _ = star (heatResolventHessSymbol lam v w ξ) * g ξ := by rw [hsym]
    _ = (star m) ξ * g ξ := by rw [h5, h6]
    _ = (star m • g) ξ := h4.symm

/-- The `ℂ`-adjoint of `heatResolventHessOpL2` is its conjugate by time reflection. -/
private lemma adjoint_heatResolventHessOpL2 {N : ℕ} {lam : ℝ} (hlam : 0 < lam) (v w : Euc N) :
    ContinuousLinearMap.adjoint (heatResolventHessOpL2 hlam v w) =
      (timeReflectLpST N).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        heatResolventHessOpL2 hlam v w ∘L
        (timeReflectLpST N).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [heatResolventHessOpL2_eq, Lp.adjoint_fourierMultiplierCLM]
  refine (Lp.eq_fourierMultiplierCLM_iff.mpr fun f => ?_).symm
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe]
  rw [fourier_timeReflectLpST, Lp.fourier_fourierMultiplierCLM]
  refine Eq.trans (congrArg (timeReflectLpST N)
    (congrArg (heatResolventHessSymbolLp hlam v w • ·) (fourier_timeReflectLpST N f))) ?_
  exact timeReflectLpST_lpSMul_eq_star hlam v w (𝓕 f)

/-- Real pairing identity `<S f, g> = <f, S' (g ∘ timeRev) ∘ timeRev>` on `L² ∩ L^r` and
`L² ∩ L^{r'}`. -/
private lemma integral_hessOp_mul_eq {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {r r' : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ r')] (v w : Euc N)
    {S : Lp ℝ r (volume : Measure (Euc N × ℝ)) →L[ℝ] Lp ℝ r (volume : Measure (Euc N × ℝ))}
    {S' : Lp ℝ r' (volume : Measure (Euc N × ℝ)) →L[ℝ] Lp ℝ r' (volume : Measure (Euc N × ℝ))}
    (hS_eq : ∀ {f : Euc N × ℝ → ℝ}
      (hf2 : MemLp (fun z : ST N => (f (WithLp.ofLp z) : ℂ)) 2 volume)
      (hfr : MemLp f r volume),
      (fun z : ST N => ((S (hfr.toLp f) (WithLp.ofLp z) : ℝ) : ℂ)) =ᵐ[volume]
        heatResolventHessOpL2 hlam v w (hf2.toLp _))
    (hS'_eq : ∀ {g : Euc N × ℝ → ℝ}
      (hg2 : MemLp (fun z : ST N => (g (WithLp.ofLp z) : ℂ)) 2 volume)
      (hgr' : MemLp g r' volume),
      (fun z : ST N => ((S' (hgr'.toLp g) (WithLp.ofLp z) : ℝ) : ℂ)) =ᵐ[volume]
        heatResolventHessOpL2 hlam v w (hg2.toLp _))
    {f g : Euc N × ℝ → ℝ}
    (hf2 : MemLp (fun z : ST N => (f (WithLp.ofLp z) : ℂ)) 2 volume)
    (hfr : MemLp f r volume)
    (hg2 : MemLp (fun z : ST N => (g (WithLp.ofLp z) : ℂ)) 2 volume)
    (hgr' : MemLp (g ∘ timeRev N) r' volume) :
    ∫ z : Euc N × ℝ, S (hfr.toLp f) z * g z =
      ∫ z : Euc N × ℝ, f z * S' (hgr'.toLp (g ∘ timeRev N)) (timeRev N z) := by
  have hmp_of := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
  have hme_of := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc N) ℝ).toHomeomorph.measurableEmbedding
  have hJ_mp := measurePreserving_timeReflectST N
  let f2 : Lp ℂ 2 (volume : Measure (ST N)) := hf2.toLp _
  let g2 : Lp ℂ 2 (volume : Measure (ST N)) := hg2.toLp _
  have hg2_rev : MemLp (fun z : ST N => (g (timeRev N (WithLp.ofLp z)) : ℂ)) 2 volume :=
    hg2.comp_measurePreserving hJ_mp
  have hJg2_eq : timeReflectLpST N g2 = hg2_rev.toLp _ := by
    apply Lp.ext
    filter_upwards [coeFn_timeReflectLpST N g2,
      hJ_mp.quasiMeasurePreserving.ae_eq_comp hg2.coeFn_toLp,
      hg2_rev.coeFn_toLp] with z h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  have hadj := (ContinuousLinearMap.adjoint_inner_right (heatResolventHessOpL2 hlam v w) f2 g2).symm
  rw [adjoint_heatResolventHessOpL2 hlam v w] at hadj
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe] at hadj
  rw [hJg2_eq] at hadj
  have hLHS_ae : ∀ᵐ z : ST N,
      inner ℂ (heatResolventHessOpL2 hlam v w f2 z) (g2 z) =
        ((S (hfr.toLp f) (WithLp.ofLp z) * g (WithLp.ofLp z) : ℝ) : ℂ) := by
    filter_upwards [(hS_eq hf2 hfr).symm, hg2.coeFn_toLp] with z h1 h2
    rw [h1, h2]
    simp [RCLike.inner_apply, mul_comm]
  have hRHS_ae : ∀ᵐ z : ST N,
      inner ℂ (f2 z)
        (timeReflectLpST N (heatResolventHessOpL2 hlam v w (hg2_rev.toLp _)) z) =
        ((f (WithLp.ofLp z) *
          S' (hgr'.toLp (g ∘ timeRev N)) (timeRev N (WithLp.ofLp z)) : ℝ) : ℂ) := by
    filter_upwards [hf2.coeFn_toLp,
      coeFn_timeReflectLpST N (heatResolventHessOpL2 hlam v w (hg2_rev.toLp _)),
      hJ_mp.quasiMeasurePreserving.ae_eq_comp (hS'_eq (g := g ∘ timeRev N) hg2_rev hgr').symm]
      with z h1 h2 h3
    simp only [Function.comp_apply] at h2 h3 ⊢
    rw [h1, h2, h3]
    have htr_eq : WithLp.ofLp (timeReflectST N z) = timeRev N (WithLp.ofLp z) := rfl
    rw [htr_eq]
    simp [RCLike.inner_apply, mul_comm]
  rw [L2.inner_def, L2.inner_def, integral_congr_ae hLHS_ae, integral_congr_ae hRHS_ae,
    integral_complex_ofReal, integral_complex_ofReal] at hadj
  have hadj_real := Complex.ofReal_injective hadj
  rwa [hmp_of.integral_comp hme_of (fun z : Euc N × ℝ => S (hfr.toLp f) z * g z),
    hmp_of.integral_comp hme_of
      (fun z : Euc N × ℝ => f z * S' (hgr'.toLp (g ∘ timeRev N)) (timeRev N z))] at hadj_real

/-- Fatou's lemma for `eMixedLpNorm` (`0 < r < ⊤`, `0 < m < ⊤`) along an a.e.-convergent sequence
on `ℝ^N × ℝ`. -/
private lemma eMixedLpNorm_le_of_ae_tendsto {N : ℕ} {r m : ℝ≥0∞}
    (hr0 : r ≠ 0) (hrt : r ≠ ⊤) (hm0 : m ≠ 0) (hmt : m ≠ ⊤)
    {fn : ℕ → Euc N × ℝ → ℝ} {f : Euc N × ℝ → ℝ} {K : ℝ≥0∞}
    (hfn_meas : ∀ n, AEStronglyMeasurable (fn n)
      ((volume : Measure (Euc N)).prod (volume : Measure ℝ)))
    (hf_meas : AEStronglyMeasurable f
      ((volume : Measure (Euc N)).prod (volume : Measure ℝ)))
    (hbound : ∀ n, eMixedLpNorm (fn n) r m volume volume ≤ K)
    (htend : ∀ᵐ z ∂(volume : Measure (Euc N × ℝ)), Tendsto (fun n => fn n z) atTop (𝓝 (f z))) :
    eMixedLpNorm f r m volume volume ≤ K := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
  have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hmt
  rw [Measure.volume_eq_prod] at htend
  have hswap : ∀ᵐ z : ℝ × Euc N ∂(volume : Measure ℝ).prod (volume : Measure (Euc N)),
      Tendsto (fun n => fn n z.swap) atTop (𝓝 (f z.swap)) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae htend
  have hslice_le : ∀ᵐ t : ℝ,
      eLpNorm (fun x : Euc N => f (x, t)) r volume ≤
        liminf (fun n => eLpNorm (fun x : Euc N => fn n (x, t)) r volume) atTop := by
    filter_upwards [hf_meas.prodMk_right, ae_all_iff.2 fun n => (hfn_meas n).prodMk_right,
      Measure.ae_ae_of_ae_prod hswap] with t hft hfnt hlim_t
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hft]
    have hfn_eq : ∀ n, eLpNorm (fun x : Euc N => fn n (x, t)) r volume =
        (∫⁻ x : Euc N, ‖fn n (x, t)‖ₑ ^ r.toReal) ^ (1 / r.toReal) := fun n =>
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt (hfnt n)
    simp_rw [hfn_eq]
    have hpt : ∀ᵐ x : Euc N,
        ‖f (x, t)‖ₑ ^ r.toReal ≤ liminf (fun n => ‖fn n (x, t)‖ₑ ^ r.toReal) atTop := by
      filter_upwards [hlim_t] with x hx
      have h1 : Tendsto (fun n => ‖fn n (x, t)‖ₑ ^ r.toReal) atTop (𝓝 (‖f (x, t)‖ₑ ^ r.toReal)) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp (continuous_eNorm.tendsto _ |>.comp hx)
      exact h1.liminf_eq.ge
    have hfatou : ∫⁻ x : Euc N, ‖f (x, t)‖ₑ ^ r.toReal ≤
        liminf (fun n => ∫⁻ x : Euc N, ‖fn n (x, t)‖ₑ ^ r.toReal) atTop :=
      (lintegral_mono_ae hpt).trans
        (lintegral_liminf_le' fun n => (hfnt n).aemeasurable.eNorm.pow_const _)
    exact (ENNReal.rpow_le_rpow hfatou (one_div_nonneg.2 hr_pos.le)).trans
      (ENNReal.liminf_rpow _ (one_div_nonneg.2 hr_pos.le)).le
  rw [eMixedLpNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmt hf_meas.eLpNorm_prod_left]
  have houter_le : ∀ᵐ t : ℝ,
      ‖eLpNorm (fun x : Euc N => f (x, t)) r volume‖ₑ ^ m.toReal ≤
        liminf (fun n => (eLpNorm (fun x : Euc N => fn n (x, t)) r volume) ^ m.toReal) atTop := by
    filter_upwards [hslice_le] with t ht
    rw [eNorm_eq_self]
    exact (ENNReal.rpow_le_rpow ht hm_pos.le).trans (ENNReal.liminf_rpow _ hm_pos.le).le
  have hfatou_t : ∫⁻ t : ℝ, ‖eLpNorm (fun x : Euc N => f (x, t)) r volume‖ₑ ^ m.toReal ≤
      liminf (fun n => ∫⁻ t : ℝ, (eLpNorm (fun x : Euc N => fn n (x, t)) r volume) ^ m.toReal)
        atTop :=
    (lintegral_mono_ae houter_le).trans
      (lintegral_liminf_le' fun n => (hfn_meas n).eLpNorm_prod_left.aemeasurable.pow_const _)
  have hn_lint : ∀ n, ∫⁻ t : ℝ, (eLpNorm (fun x : Euc N => fn n (x, t)) r volume) ^ m.toReal ≤
      K ^ m.toReal := fun n => by
    have h1 := ENNReal.rpow_le_rpow (hbound n) hm_pos.le
    rw [eMixedLpNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmt (hfn_meas n).eLpNorm_prod_left,
      ← ENNReal.rpow_mul, one_div_mul_cancel hm_pos.ne', ENNReal.rpow_one] at h1
    simpa only [eNorm_eq_self] using h1
  have hlim_le : liminf
      (fun n => ∫⁻ t : ℝ, (eLpNorm (fun x : Euc N => fn n (x, t)) r volume) ^ m.toReal) atTop ≤
      K ^ m.toReal :=
    liminf_le_of_frequently_le' (Frequently.of_forall hn_lint)
  calc (∫⁻ t : ℝ, ‖eLpNorm (fun x : Euc N => f (x, t)) r volume‖ₑ ^ m.toReal) ^ (1 / m.toReal)
      ≤ (K ^ m.toReal) ^ (1 / m.toReal) :=
        ENNReal.rpow_le_rpow (hfatou_t.trans hlim_le) (one_div_nonneg.2 hm_pos.le)
    _ = K := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hm_pos.ne', ENNReal.rpow_one]

/-- Monotone convergence for `eMixedLpNorm` under cubic space-time-amplitude truncations. -/
private lemma iSup_eMixedLpNorm_trunc_eq {N : ℕ} {r m : ℝ≥0∞}
    (hr0 : r ≠ 0) (hrt : r ≠ ⊤) (hm0 : m ≠ 0) (hmt : m ≠ ⊤)
    {h : Euc N × ℝ → ℝ} (hh : StronglyMeasurable h) :
    (⨆ k : ℕ, eMixedLpNorm
      (fun z : Euc N × ℝ => if ‖z.1‖ ≤ (k : ℝ) ∧ |z.2| ≤ (k : ℝ) ∧ |h z| ≤ (k : ℝ) then h z else 0)
      r m volume volume) = eMixedLpNorm h r m volume volume := by
  let u : ℕ → Euc N × ℝ → ℝ := fun k z =>
    if ‖z.1‖ ≤ (k : ℝ) ∧ |z.2| ≤ (k : ℝ) ∧ |h z| ≤ (k : ℝ) then h z else 0
  have hu_meas : ∀ k, StronglyMeasurable (u k) := fun k => by
    have hs1 : MeasurableSet {z : Euc N × ℝ | ‖z.1‖ ≤ (k : ℝ)} :=
      (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).measurableSet
    have hs2 : MeasurableSet {z : Euc N × ℝ | |z.2| ≤ (k : ℝ)} :=
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet
    have hs3 : MeasurableSet {z : Euc N × ℝ | |h z| ≤ (k : ℝ)} :=
      measurableSet_le hh.norm.measurable measurable_const
    exact hh.ite (hs1.inter (hs2.inter hs3)) stronglyMeasurable_const
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
  have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hmt
  have hu_mono : ∀ z : Euc N × ℝ, Monotone (fun k : ℕ => ‖u k z‖ₑ) := fun z i j hij => by
    dsimp only [u]
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; exact h2 ⟨h1.1.trans hij', h1.2.1.trans hij', h1.2.2.trans hij'⟩
    · simp
    · exact le_rfl
  have hu_iSup : ∀ z : Euc N × ℝ, (⨆ k : ℕ, ‖u k z‖ₑ) = ‖h z‖ₑ := fun z => by
    refine le_antisymm (iSup_le fun k => by
      dsimp only [u]
      split_ifs
      · exact le_rfl
      · simp) ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (max (max ‖z.1‖ |z.2|) |h z|)
    refine le_iSup_of_le k ?_
    have h1 : ‖z.1‖ ≤ (k : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
    have h2 : |z.2| ≤ (k : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
    have h3 : |h z| ≤ (k : ℝ) := (le_max_right _ _).trans hk
    simp only [u, h1, h2, h3, and_self, ↓reduceIte, le_refl]
  have hslice_iSup : ∀ t : ℝ,
      (⨆ k : ℕ, eLpNorm (fun x : Euc N => u k (x, t)) r volume) =
        eLpNorm (fun x : Euc N => h (x, t)) r volume := fun t => by
    have hht : StronglyMeasurable (fun x : Euc N => h (x, t)) :=
      hh.comp_measurable (measurable_id.prodMk measurable_const)
    have hukt : ∀ k, StronglyMeasurable (fun x : Euc N => u k (x, t)) := fun k =>
      (hu_meas k).comp_measurable (measurable_id.prodMk measurable_const)
    have hh_eq : eLpNorm (fun x : Euc N => h (x, t)) r volume =
        (∫⁻ x : Euc N, ‖h (x, t)‖ₑ ^ r.toReal) ^ (1 / r.toReal) :=
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hht.aestronglyMeasurable
    have hukt_eq : ∀ k, eLpNorm (fun x : Euc N => u k (x, t)) r volume =
        (∫⁻ x : Euc N, ‖u k (x, t)‖ₑ ^ r.toReal) ^ (1 / r.toReal) := fun k =>
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt (hukt k).aestronglyMeasurable
    rw [hh_eq]
    simp_rw [hukt_eq]
    rw [← ENNReal.iSup_rpow_of_pos (one_div_pos.2 hr_pos),
      ← lintegral_iSup (fun k => (hukt k).measurable.eNorm.pow_const _)
        (fun i j hij x => ENNReal.rpow_le_rpow (hu_mono (x, t) hij) hr_pos.le)]
    congr 1; refine lintegral_congr fun x => ?_
    rw [← ENNReal.iSup_rpow_of_pos hr_pos, hu_iSup (x, t)]
  have hslice_mono : ∀ t : ℝ, Monotone (fun k : ℕ =>
      eLpNorm (fun x : Euc N => u k (x, t)) r volume) :=
    fun t i j hij => eLpNorm_mono_eNorm (hu_meas i |>.comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable fun x => hu_mono (x, t) hij
  have hm_eq : ∀ k, eMixedLpNorm (u k) r m volume volume =
      (∫⁻ t : ℝ, ‖eLpNorm (fun x : Euc N => u k (x, t)) r volume‖ₑ ^ m.toReal) ^
        (1 / m.toReal) := fun k =>
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmt
      ((hu_meas k).aestronglyMeasurable.eLpNorm_prod_left)
  change (⨆ k : ℕ, eMixedLpNorm (u k) r m volume volume) = eMixedLpNorm h r m volume volume
  rw [eMixedLpNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmt
    (hh.aestronglyMeasurable.eLpNorm_prod_left)]
  simp_rw [hm_eq]
  rw [← ENNReal.iSup_rpow_of_pos (one_div_pos.2 hm_pos),
    ← lintegral_iSup' (fun k =>
      ((hu_meas k).aestronglyMeasurable.eLpNorm_prod_left).aemeasurable.eNorm.pow_const _)
      (ae_of_all _ fun t i j hij => by
        simp only [eNorm_eq_self]
        exact ENNReal.rpow_le_rpow (hslice_mono t hij) hm_pos.le)]
  congr 1; refine lintegral_congr fun t => ?_
  simp only [eNorm_eq_self]
  rw [← ENNReal.iSup_rpow_of_pos hm_pos, hslice_iSup t]

/-- Every measurable function bounded by `M` and vanishing outside `closedBall 0 k ×ˢ Icc (-k) k`
belongs to `MemMixedLp · q p volume volume` for all exponents `q, p : ℝ≥0∞`. -/
private lemma memMixedLp_of_bounded_cpt {N : ℕ} {g : Euc N × ℝ → ℝ} (k : ℕ) (M : ℝ)
    (hg_meas : AEStronglyMeasurable g ((volume : Measure (Euc N)).prod (volume : Measure ℝ)))
    (hg_bound : ∀ z, |g z| ≤ M)
    (hg_supp : ∀ z, ‖z.1‖ > (k : ℝ) ∨ |z.2| > (k : ℝ) → g z = 0) (q p : ℝ≥0∞) :
    MemMixedLp g q p volume volume := by
  refine ⟨hg_meas, ?_⟩
  let Bx := closedBall (0 : Euc N) k
  let Bt := Icc (-(k : ℝ)) k
  let M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  have hle : ∀ z : Euc N × ℝ, ‖g z‖ ≤ M' * (Bx ×ˢ Bt).indicator (fun _ => (1 : ℝ)) z := fun z => by
    by_cases hz : z ∈ Bx ×ˢ Bt
    · simp only [Set.indicator_of_mem hz, mul_one, Real.norm_eq_abs]
      exact (hg_bound z).trans (le_max_left M 0)
    · have hout : ‖z.1‖ > (k : ℝ) ∨ |z.2| > (k : ℝ) := by
        by_contra hnot
        push Not at hnot
        exact hz ⟨by simpa [Bx, mem_closedBall_zero_iff] using hnot.1, abs_le.1 hnot.2⟩
      rw [hg_supp z hout, norm_zero]
      exact mul_nonneg hM'0 (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
  calc eMixedLpNorm g q p volume volume
      ≤ eMixedLpNorm (fun z => M' • (Bx ×ˢ Bt).indicator (fun _ => (1 : ℝ)) z)
          q p volume volume :=
        eMixedLpNorm_mono_ae_real hg_meas (ae_of_all _ hle) q p
    _ = ‖M'‖ₑ * eMixedLpNorm ((Bx ×ˢ Bt).indicator fun _ => (1 : ℝ)) q p volume volume :=
        eMixedLpNorm_const_smul M'
          ((measurable_const.indicator
            (measurableSet_closedBall.prod measurableSet_Icc)).aestronglyMeasurable) q p
    _ ≤ ‖M'‖ₑ * ((volume Bx) ^ (q⁻¹).toReal * (volume Bt) ^ (p⁻¹).toReal) :=
        mul_le_mul_right (eMixedLpNorm_indicator_prod_le measurableSet_closedBall
          measurableSet_Icc q p) _
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ?_ ?_)
        · exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg measure_closedBall_lt_top.ne
        · refine ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ?_
          simp [Bt, Real.volume_Icc]

private lemma memLp_of_bounded_cpt {N : ℕ} {g : Euc N × ℝ → ℝ} (k : ℕ) (M : ℝ)
    (hg_meas : AEStronglyMeasurable g ((volume : Measure (Euc N)).prod (volume : Measure ℝ)))
    (hg_bound : ∀ z, |g z| ≤ M)
    (hg_supp : ∀ z, ‖z.1‖ > (k : ℝ) ∨ |z.2| > (k : ℝ) → g z = 0) (q : ℝ≥0∞) :
    MemLp g q (volume : Measure (Euc N × ℝ)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [Measure.volume_eq_prod, memLp_zero_iff]
    refine ⟨hg_meas, ?_⟩
    have hsub : Function.support (fun z : Euc N × ℝ => ‖g z‖ₑ) ⊆
        closedBall (0 : Euc N) k ×ˢ Icc (-(k : ℝ)) k := fun z hz => by
      by_contra hnot
      have hout : ‖z.1‖ > (k : ℝ) ∨ |z.2| > (k : ℝ) := by
        by_contra h
        push Not at h
        exact hnot ⟨by simpa [mem_closedBall_zero_iff] using h.1, abs_le.1 h.2⟩
      exact hz (by simp [hg_supp z hout])
    refine (measure_mono hsub).trans_lt ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top (by simp [Real.volume_Icc])
  · rw [Measure.volume_eq_prod, ← memMixedLp_same_iff hq]
    exact memMixedLp_of_bounded_cpt k M hg_meas hg_bound hg_supp q q

private lemma memLp_two_st_of_bounded_cpt {N : ℕ} {g : Euc N × ℝ → ℝ} (k : ℕ) (M : ℝ)
    (hg_meas : AEStronglyMeasurable g ((volume : Measure (Euc N)).prod (volume : Measure ℝ)))
    (hg_bound : ∀ z, |g z| ≤ M)
    (hg_supp : ∀ z, ‖z.1‖ > (k : ℝ) ∨ |z.2| > (k : ℝ) → g z = 0) :
    MemLp (fun z : ST N => (g (WithLp.ofLp z) : ℂ)) 2 (volume : Measure (ST N)) := by
  have hg2_real : MemLp (fun z : ST N => g (WithLp.ofLp z)) 2 (volume : Measure (ST N)) :=
    (memLp_of_bounded_cpt k M hg_meas hg_bound hg_supp 2).comp_measurePreserving
      (WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ))
  have hmeas_c : AEStronglyMeasurable (fun z : ST N => (g (WithLp.ofLp z) : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hg2_real.aestronglyMeasurable
  have heq : eLpNorm (fun z : ST N => (g (WithLp.ofLp z) : ℂ)) 2 volume =
      eLpNorm (fun z : ST N => g (WithLp.ofLp z)) 2 volume :=
    eLpNorm_congr_norm_ae hmeas_c hg2_real.aestronglyMeasurable
      (ae_of_all _ fun z => Complex.norm_real _)
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (heq.trans_lt hg2_real.eLpNorm_lt_top)

/-- Mixed-norm upper-range (`1 < r < m < ∞`) norming lemma by bounded compactly supported
functions. -/
private lemma eMixedLpNorm_le_of_forall_bounded_cpt_pairing {N : ℕ} {r m r' m' : ℝ≥0∞}
    (hr1 : 1 < r) (hrm : r < m) (hmt : m < ⊤) (hr't : r' < ⊤) (hm't : m' < ⊤)
    [hrr' : r.HolderConjugate r'] [hmm' : m.HolderConjugate m']
    {h : Euc N × ℝ → ℝ}
    (hh : AEStronglyMeasurable h ((volume : Measure (Euc N)).prod (volume : Measure ℝ)))
    {K : ℝ≥0∞}
    (hK : ∀ {g : Euc N × ℝ → ℝ} (k : ℕ) (M : ℝ),
      AEStronglyMeasurable g ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) →
      (∀ z, |g z| ≤ M) →
      (∀ z, ‖z.1‖ > (k : ℝ) ∨ |z.2| > (k : ℝ) → g z = 0) →
      ‖∫ z : Euc N × ℝ, h z * g z‖ₑ ≤ K * eMixedLpNorm g r' m' volume volume) :
    eMixedLpNorm h r m volume volume ≤ K := by
  have hrt : r < ⊤ := hrm.trans hmt
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hm0 : m ≠ 0 := (zero_lt_one.trans (hr1.trans hrm)).ne'
  have hr'0 : r' ≠ 0 := hrr'.symm.ne_zero
  have hm'0 : m' ≠ 0 := hmm'.symm.ne_zero
  set h' := hh.mk h
  have hh'_meas : StronglyMeasurable h' := hh.stronglyMeasurable_mk
  have hae_prod : h =ᵐ[(volume : Measure (Euc N)).prod (volume : Measure ℝ)] h' := hh.ae_eq_mk
  have hae_vol : h =ᵐ[volume] h' := by rwa [Measure.volume_eq_prod]
  rw [eMixedLpNorm_congr_ae hae_prod, ← iSup_eMixedLpNorm_trunc_eq hr0 hrt.ne hm0 hmt.ne hh'_meas]
  refine iSup_le fun k => ?_
  let u : Euc N × ℝ → ℝ := fun z =>
    if ‖z.1‖ ≤ (k : ℝ) ∧ |z.2| ≤ (k : ℝ) ∧ |h' z| ≤ (k : ℝ) then h' z else 0
  have hu_sm : StronglyMeasurable u := by
    have hs1 : MeasurableSet {z : Euc N × ℝ | ‖z.1‖ ≤ (k : ℝ)} :=
      (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).measurableSet
    have hs2 : MeasurableSet {z : Euc N × ℝ | |z.2| ≤ (k : ℝ)} :=
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet
    have hs3 : MeasurableSet {z : Euc N × ℝ | |h' z| ≤ (k : ℝ)} :=
      measurableSet_le hh'_meas.norm.measurable measurable_const
    exact hh'_meas.ite (hs1.inter (hs2.inter hs3)) stronglyMeasurable_const
  have hu_meas : AEStronglyMeasurable u ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) :=
    hu_sm.aestronglyMeasurable
  have hu_bound : ∀ z : Euc N × ℝ, |u z| ≤ k := fun z => by
    dsimp only [u]
    split_ifs with hz
    · exact hz.2.2
    · rw [abs_zero]; positivity
  have hu_supp : ∀ z : Euc N × ℝ, ‖z.1‖ > (k : ℝ) ∨ |z.2| > (k : ℝ) → u z = 0 := fun z hz => by
    dsimp only [u]
    split_ifs with hc
    · rcases hz with h1 | h2 <;> linarith [hc.1, hc.2.1]
    · rfl
  set X := eMixedLpNorm u r m volume volume
  have hX_lt : X < ⊤ := (memMixedLp_of_bounded_cpt k k hu_meas hu_bound hu_supp r m).2
  set rr := r.toReal
  set mm := m.toReal
  set rr' := r'.toReal
  set mm' := m'.toReal
  have hrr1 : 1 < rr := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrt.ne).2 hr1
  have hrm_real : rr < mm := (ENNReal.toReal_lt_toReal hrt.ne hmt.ne).2 hrm
  have hmm1 : 1 < mm := hrr1.trans hrm_real
  have hconj_r : Real.HolderConjugate rr rr' := by
    have h1 : (ENNReal.ofReal rr).HolderConjugate (ENNReal.ofReal rr') := by
      rwa [ENNReal.ofReal_toReal hrt.ne, ENNReal.ofReal_toReal hr't.ne]
    rw [ENNReal.ofReal, ENNReal.ofReal, ENNReal.holderConjugate_coe_iff,
      ← NNReal.holderConjugate_coe_iff, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (ENNReal.toReal_nonneg)] at h1
    exact h1
  have hconj_m : Real.HolderConjugate mm mm' := by
    have h1 : (ENNReal.ofReal mm).HolderConjugate (ENNReal.ofReal mm') := by
      rwa [ENNReal.ofReal_toReal hmt.ne, ENNReal.ofReal_toReal hm't.ne]
    rw [ENNReal.ofReal, ENNReal.ofReal, ENNReal.holderConjugate_coe_iff,
      ← NNReal.holderConjugate_coe_iff, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (ENNReal.toReal_nonneg)] at h1
    exact h1
  have hrr'_eq : rr' = rr / (rr - 1) := (Real.holderConjugate_iff_eq_conjExponent hrr1).1 hconj_r
  have hmm'_eq : mm' = mm / (mm - 1) := (Real.holderConjugate_iff_eq_conjExponent hmm1).1 hconj_m
  have hrr'_pos : 0 < rr' := by rw [hrr'_eq]; exact div_pos (by positivity) (sub_pos.2 hrr1)
  have hmm'_pos : 0 < mm' := by rw [hmm'_eq]; exact div_pos (by positivity) (sub_pos.2 hmm1)
  have hrr_conj_mul : (rr - 1) * rr' = rr := by
    rw [hrr'_eq]; exact mul_div_cancel₀ rr (sub_pos.2 hrr1).ne'
  have hmm_conj_mul : (mm - 1) * mm' = mm := by
    rw [hmm'_eq]; exact mul_div_cancel₀ mm (sub_pos.2 hmm1).ne'
  let A_enn : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun x : Euc N => u (x, t)) r volume
  let A : ℝ → ℝ := fun t => (A_enn t).toReal
  have hA_bound_enn : ∀ t : ℝ, A_enn t ≤
      ‖(k : ℝ)‖ₑ * (volume (closedBall (0 : Euc N) k)) ^ (1 / rr) := fun t => by
    calc A_enn t
        ≤ eLpNorm ((closedBall (0 : Euc N) k).indicator fun _ => (k : ℝ)) r volume := by
          refine eLpNorm_mono_real
            (hu_sm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
            fun x => ?_
          dsimp only [u]
          split_ifs with hz
          · have hx : x ∈ closedBall (0 : Euc N) k := by
              simpa [mem_closedBall_zero_iff] using hz.1
            rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
            exact hz.2.2
          · rw [norm_zero]
            exact Set.indicator_nonneg (fun _ _ => by positivity) x
      _ ≤ ‖(k : ℝ)‖ₑ * (volume (closedBall (0 : Euc N) k)) ^ (1 / rr) :=
          eLpNorm_indicator_const_le (k : ℝ) r measurableSet_closedBall.nullMeasurableSet
  have hA_ne_top : ∀ t : ℝ, A_enn t ≠ ⊤ := fun t =>
    ((hA_bound_enn t).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne))).ne
  set MA : ℝ := (‖(k : ℝ)‖ₑ * (volume (closedBall (0 : Euc N) k)) ^ (1 / rr)).toReal
  have hA_le_MA : ∀ t : ℝ, A t ≤ MA := fun t =>
    ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne)).ne
      (hA_bound_enn t)
  have hA_meas : AEStronglyMeasurable A (volume : Measure ℝ) :=
    (hu_meas.eLpNorm_prod_left).aemeasurable.ennreal_toReal.aestronglyMeasurable
  let sgn : ℝ → ℝ := fun x => if 0 < x then 1 else if x < 0 then -1 else 0
  have hsgn_meas : Measurable sgn :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const)
  have hsgn_abs : ∀ x : ℝ, |sgn x| ≤ 1 := fun x => by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_mul : ∀ x : ℝ, x * sgn x = |x| := fun x => by
    dsimp only [sgn]
    split_ifs with h1 h2
    · rw [abs_of_pos h1]; ring
    · rw [abs_of_neg h2]; ring
    · have hx0 : x = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      simp [hx0]
  let g : Euc N × ℝ → ℝ := fun z =>
    A z.2 ^ (mm - rr) * sgn (u z) * |u z| ^ (rr - 1)
  have hg_meas : AEStronglyMeasurable g ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
    have h1 : AEStronglyMeasurable (fun z : Euc N × ℝ => A z.2 ^ (mm - rr))
        ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) :=
      ((hA_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).aemeasurable
        |>.pow_const (mm - rr)).aestronglyMeasurable
    have h2 : StronglyMeasurable (fun z : Euc N × ℝ => sgn (u z) * |u z| ^ (rr - 1)) :=
      ((hsgn_meas.comp hu_sm.measurable).mul
        (hu_sm.norm.measurable.pow_const (rr - 1))).stronglyMeasurable
    exact (h1.mul (hsgn_meas.comp hu_sm.measurable).aestronglyMeasurable).mul
      (hu_sm.norm.measurable.pow_const (rr - 1)).aestronglyMeasurable
  have hg_norm : ∀ z : Euc N × ℝ, |g z| ≤ A z.2 ^ (mm - rr) * |u z| ^ (rr - 1) := fun z => by
    dsimp only [g]
    rw [abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg ENNReal.toReal_nonneg _),
      abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    calc A z.2 ^ (mm - rr) * |sgn (u z)| * |u z| ^ (rr - 1)
        ≤ A z.2 ^ (mm - rr) * 1 * |u z| ^ (rr - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hsgn_abs (u z)) (rpow_nonneg ENNReal.toReal_nonneg _))
            (rpow_nonneg (abs_nonneg _) _)
      _ = A z.2 ^ (mm - rr) * |u z| ^ (rr - 1) := by ring
  have hg_bound : ∀ z : Euc N × ℝ, |g z| ≤ MA ^ (mm - rr) * (k : ℝ) ^ (rr - 1) := fun z => by
    refine (hg_norm z).trans (mul_le_mul ?_ ?_ (rpow_nonneg (abs_nonneg _) _)
      (rpow_nonneg (ENNReal.toReal_nonneg.trans (hA_le_MA 0)) _))
    · exact rpow_le_rpow ENNReal.toReal_nonneg (hA_le_MA z.2) (sub_pos.2 hrm_real).le
    · exact rpow_le_rpow (abs_nonneg _) (hu_bound z) (sub_pos.2 hrr1).le
  have hg_supp : ∀ z : Euc N × ℝ, ‖z.1‖ > (k : ℝ) ∨ |z.2| > (k : ℝ) → g z = 0 := fun z hz => by
    simp [g, hu_supp z hz, zero_rpow (sub_pos.2 hrr1).ne']
  have hprod_eq : ∀ z : Euc N × ℝ, h' z * g z = A z.2 ^ (mm - rr) * |u z| ^ rr := fun z => by
    dsimp only [u, g]
    split_ifs with hc
    · have hrpow_add : |h' z| * |h' z| ^ (rr - 1) = |h' z| ^ rr := by
        rcases eq_or_ne |h' z| 0 with h0 | hne
        · rw [h0, zero_mul, zero_rpow (by positivity)]
        · calc |h' z| * |h' z| ^ (rr - 1)
              = |h' z| ^ (1 : ℝ) * |h' z| ^ (rr - 1) := by rw [rpow_one]
            _ = |h' z| ^ (1 + (rr - 1)) :=
                (rpow_add (lt_of_le_of_ne (abs_nonneg _) hne.symm) 1 (rr - 1)).symm
            _ = |h' z| ^ rr := by congr 1; ring
      calc h' z * (A z.2 ^ (mm - rr) * sgn (h' z) * |h' z| ^ (rr - 1))
          = A z.2 ^ (mm - rr) * ((h' z * sgn (h' z)) * |h' z| ^ (rr - 1)) := by ring
        _ = A z.2 ^ (mm - rr) * |h' z| ^ rr := by rw [hsgn_mul, hrpow_add]
    · simp [zero_rpow (sub_pos.2 hrr1).ne', zero_rpow (by positivity : rr ≠ 0)]
  have hA_lint : ∀ t : ℝ, ∫⁻ x : Euc N, ‖u (x, t)‖ₑ ^ rr = A_enn t ^ rr := fun t => by
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume) (p := r) hr0 hrt.ne
      (hu_sm.comp_measurable
        (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable
    change A_enn t = _ at h1
    rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : rr ≠ 0), ENNReal.rpow_one]
    rfl
  have hX_mm : X ^ mm = ∫⁻ t : ℝ, A_enn t ^ mm := by
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmt.ne
      (hu_meas.eLpNorm_prod_left (p := r))
    change X = _ at h1
    rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : mm ≠ 0), ENNReal.rpow_one]
    exact lintegral_congr fun t => by simp only [eNorm_eq_self]; rfl
  have hhg_ae : (fun z : Euc N × ℝ => ENNReal.ofReal (h' z * g z)) =
      fun z => A_enn z.2 ^ (mm - rr) * ‖u z‖ₑ ^ rr := by
    ext ⟨x, t⟩
    rw [hprod_eq (x, t), ENNReal.ofReal_mul (rpow_nonneg ENNReal.toReal_nonneg _)]
    congr 1
    · rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_pos.2 hrm_real).le,
        ENNReal.ofReal_toReal (hA_ne_top t)]
    · rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        ← Real.norm_eq_abs, ofReal_norm]
  have hhg_lint : ∫⁻ z : Euc N × ℝ, ENNReal.ofReal (h' z * g z) = X ^ mm := by
    have hmeas_prod : AEMeasurable
        (fun z : Euc N × ℝ => A_enn z.2 ^ (mm - rr) * ‖u z‖ₑ ^ rr)
        ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) :=
      (((hu_meas.eLpNorm_prod_left.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).aemeasurable.pow_const (mm - rr)).mul
        (hu_sm.measurable.eNorm.pow_const rr).aemeasurable)
    rw [hhg_ae, Measure.volume_eq_prod, lintegral_prod_symm _ hmeas_prod, hX_mm]
    refine lintegral_congr fun t => ?_
    dsimp only
    rw [lintegral_const_mul' _ _
      (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hrm_real).le (hA_ne_top t)).ne,
      hA_lint t, ← ENNReal.rpow_add_of_nonneg (mm - rr) rr (sub_pos.2 hrm_real).le (by positivity),
      sub_add_cancel]
  have hhg_nn : ∀ z : Euc N × ℝ, 0 ≤ h' z * g z := fun z => by
    rw [hprod_eq z]
    exact mul_nonneg (rpow_nonneg ENNReal.toReal_nonneg _) (rpow_nonneg (abs_nonneg _) _)
  have hhg_int : Integrable (fun z : Euc N × ℝ => h' z * g z) volume := by
    have hm_hg : AEStronglyMeasurable (fun z : Euc N × ℝ => h' z * g z) volume := by
      rw [Measure.volume_eq_prod]
      exact hh'_meas.aestronglyMeasurable.mul hg_meas
    refine ⟨hm_hg, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hhg_nn), hhg_lint]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hX_lt.ne
  have hXr_eq : X ^ mm = ‖∫ z : Euc N × ℝ, h z * g z‖ₑ := by
    have hint_eq : ∫ z : Euc N × ℝ, h z * g z = ∫ z : Euc N × ℝ, h' z * g z :=
      integral_congr_ae (hae_vol.mono fun z hz => by dsimp only; rw [hz])
    rw [hint_eq, ← ofReal_norm, Real.norm_of_nonneg (integral_nonneg hhg_nn),
      ofReal_integral_eq_lintegral_ofReal hhg_int (ae_of_all _ hhg_nn), hhg_lint]
  have hg_slice_le : ∀ᵐ t : ℝ,
      eLpNorm (fun x : Euc N => g (x, t)) r' volume ≤ A_enn t ^ (mm - 1) := by
    filter_upwards [hg_meas.prodMk_right] with t hgt
    have hg_pt : ∀ x : Euc N,
        ‖g (x, t)‖ ≤ A t ^ (mm - rr) * |u (x, t)| ^ (rr - 1) := fun x => by
      simpa [Real.norm_eq_abs] using hg_norm (x, t)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr'0 hr't.ne hgt]
    have hle_x : ∀ x : Euc N,
        ‖g (x, t)‖ₑ ^ rr' ≤ A_enn t ^ ((mm - rr) * rr') * ‖u (x, t)‖ₑ ^ rr := fun x => by
      have h1 : ‖g (x, t)‖ₑ ≤ A_enn t ^ (mm - rr) * ‖u (x, t)‖ₑ ^ (rr - 1) := by
        rw [← ofReal_norm (g (x, t)), ← ofReal_norm (u (x, t)), Real.norm_eq_abs (u (x, t)),
          ← ENNReal.ofReal_toReal (hA_ne_top t),
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_pos.2 hrm_real).le,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (sub_pos.2 hrr1).le,
          ← ENNReal.ofReal_mul (rpow_nonneg ENNReal.toReal_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hg_pt x)
      calc ‖g (x, t)‖ₑ ^ rr'
          ≤ (A_enn t ^ (mm - rr) * ‖u (x, t)‖ₑ ^ (rr - 1)) ^ rr' :=
            ENNReal.rpow_le_rpow h1 hrr'_pos.le
        _ = A_enn t ^ ((mm - rr) * rr') * ‖u (x, t)‖ₑ ^ rr := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hrr'_pos.le, ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, hrr_conj_mul]
    calc (∫⁻ x : Euc N, ‖g (x, t)‖ₑ ^ rr') ^ (1 / rr')
        ≤ (∫⁻ x : Euc N, A_enn t ^ ((mm - rr) * rr') * ‖u (x, t)‖ₑ ^ rr) ^ (1 / rr') :=
          ENNReal.rpow_le_rpow (lintegral_mono hle_x) (one_div_nonneg.2 hrr'_pos.le)
      _ = (A_enn t ^ ((mm - rr) * rr') * A_enn t ^ rr) ^ (1 / rr') := by
          rw [lintegral_const_mul' _ _
            (ENNReal.rpow_lt_top_of_nonneg
              (mul_nonneg (sub_pos.2 hrm_real).le hrr'_pos.le) (hA_ne_top t)).ne,
            hA_lint t]
      _ = A_enn t ^ (mm - rr) * A_enn t ^ (rr - 1) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hrr'_pos.le),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 1
          · congr 1; field_simp [hrr'_pos.ne']
          · congr 1
            conv_lhs => rw [← hrr_conj_mul]
            field_simp [hrr'_pos.ne']
      _ = A_enn t ^ (mm - 1) := by
          rw [← ENNReal.rpow_add_of_nonneg (mm - rr) (rr - 1)
            (sub_pos.2 hrm_real).le (sub_pos.2 hrr1).le]
          congr 1; ring
  have hg_norm_le : eMixedLpNorm g r' m' volume volume ≤ X ^ (mm - 1) := by
    rw [eMixedLpNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hm'0 hm't.ne hg_meas.eLpNorm_prod_left]
    have hle_t : ∀ᵐ t : ℝ,
        ‖eLpNorm (fun x : Euc N => g (x, t)) r' volume‖ₑ ^ mm' ≤ A_enn t ^ mm := by
      filter_upwards [hg_slice_le] with t ht
      rw [eNorm_eq_self]
      calc eLpNorm (fun x : Euc N => g (x, t)) r' volume ^ mm'
          ≤ (A_enn t ^ (mm - 1)) ^ mm' := ENNReal.rpow_le_rpow ht hmm'_pos.le
        _ = A_enn t ^ mm := by rw [← ENNReal.rpow_mul, hmm_conj_mul]
    calc (∫⁻ t : ℝ, ‖eLpNorm (fun x : Euc N => g (x, t)) r' volume‖ₑ ^ mm') ^ (1 / mm')
        ≤ (∫⁻ t : ℝ, A_enn t ^ mm) ^ (1 / mm') :=
          ENNReal.rpow_le_rpow (lintegral_mono_ae hle_t) (one_div_nonneg.2 hmm'_pos.le)
      _ = (X ^ mm) ^ (1 / mm') := by rw [← hX_mm]
      _ = X ^ (mm - 1) := by
          rw [← ENNReal.rpow_mul]
          congr 1
          conv_lhs => rw [← hmm_conj_mul]
          field_simp [hmm'_pos.ne']
  have hpair : X ^ mm ≤ K * X ^ (mm - 1) := by
    rw [hXr_eq]
    refine (hK k (MA ^ (mm - rr) * (k : ℝ) ^ (rr - 1)) hg_meas hg_bound hg_supp).trans ?_
    gcongr
  rcases eq_or_ne X 0 with hX0 | hX0
  · rw [hX0]; simp
  · have hpow0 : X ^ (mm - 1) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hX0) hX_lt.ne).ne'
    have hpowt : X ^ (mm - 1) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hmm1).le hX_lt.ne).ne
    have hmul_le : X * X ^ (mm - 1) ≤ K * X ^ (mm - 1) := by
      have hsplit : X ^ mm = X * X ^ (mm - 1) := by
        conv_lhs => rw [show mm = 1 + (mm - 1) by ring]
        rw [ENNReal.rpow_add_of_nonneg (x := X) 1 (mm - 1) zero_le_one (sub_pos.2 hmm1).le,
          ENNReal.rpow_one]
      rwa [← hsplit]
    calc X = X * (X ^ (mm - 1) * (X ^ (mm - 1))⁻¹) := by
          rw [ENNReal.mul_inv_cancel hpow0 hpowt, mul_one]
      _ = (X * X ^ (mm - 1)) * (X ^ (mm - 1))⁻¹ := (mul_assoc _ _ _).symm
      _ ≤ (K * X ^ (mm - 1)) * (X ^ (mm - 1))⁻¹ := by gcongr
      _ = K * (X ^ (mm - 1) * (X ^ (mm - 1))⁻¹) := mul_assoc _ _ _
      _ = K := by rw [ENNReal.mul_inv_cancel hpow0 hpowt, mul_one]

/-- **Full-range uniform-in-`λ` mixed-norm bound** (`1 < r < ∞`, `1 < m < ∞`) for the causal heat
resolvent spatial Hessian operator. -/
theorem exists_mixedLp_hessOp_le (N : ℕ) {r m : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hrt : r < ⊤) (hm1 : 1 < m) (hmt : m < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ} (hlam : 0 < lam) (v w : EuclideanSpace ℝ (Fin N)),
      ∃ S : Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) →L[ℝ]
          Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)),
        (∀ {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
          (hf2 : MemLp (fun z : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) =>
            (f (WithLp.ofLp z) : ℂ)) 2 volume)
          (hfr : MemLp f r volume),
          (fun z : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) =>
              ((S (hfr.toLp f) (WithLp.ofLp z) : ℝ) : ℂ)) =ᵐ[volume]
            heatResolventHessOpL2 hlam v w (hf2.toLp _)) ∧
        ∀ f : Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)),
          eMixedLpNorm (S f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) r m volume volume ≤
            ENNReal.ofReal C * ‖v‖ₑ * ‖w‖ₑ *
              eMixedLpNorm (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) r m volume volume := by
  rcases le_or_gt m r with hmr | hrm
  · exact exists_mixedLp_hessOp_le_of_le N hm1 hmr hrt
  · obtain ⟨r', m', hm'1, hm'r', hr't, hconj_r, hconj_m⟩ :=
      exists_holderConjugate_upper_range hr1 hrm hmt
    have hm't : m' < ⊤ := hm'r'.trans hr't
    have hr'1_fact : Fact (1 ≤ r') := ⟨hm'1.le.trans hm'r'.le⟩
    have hconj_r_inst : r.HolderConjugate r' := hconj_r
    have hconj_m_inst : m.HolderConjugate m' := hconj_m
    obtain ⟨C_diag, _, hC_diag⟩ := exists_heatResolventHessOp_lp N hr1 hrt
    obtain ⟨C', hC'0, hC'⟩ := exists_mixedLp_hessOp_le_of_le N hm'1 hm'r'.le hr't
    refine ⟨C', hC'0, fun {lam} hlam v w => ?_⟩
    obtain ⟨S, _, hS_eq⟩ := hC_diag hlam v w
    obtain ⟨S', hS'_eq, hS'_mixed⟩ := hC' hlam v w
    refine ⟨S, hS_eq, fun f => ?_⟩
    have hf_ae_vol : AEStronglyMeasurable (f : Euc N × ℝ → ℝ) (volume : Measure (Euc N × ℝ)) :=
      Lp.aestronglyMeasurable f
    set f₀ := hf_ae_vol.mk f
    have hf₀_sm : StronglyMeasurable f₀ := hf_ae_vol.stronglyMeasurable_mk
    have hf₀_ae_vol : (f : Euc N × ℝ → ℝ) =ᵐ[volume] f₀ := hf_ae_vol.ae_eq_mk
    have hf₀_ae_prod : (f : Euc N × ℝ → ℝ) =ᵐ[(volume : Measure (Euc N)).prod volume] f₀ := by
      rw [← Measure.volume_eq_prod]; exact hf₀_ae_vol
    let fn : ℕ → Euc N × ℝ → ℝ := fun n z =>
      if ‖z.1‖ ≤ (n : ℝ) ∧ |z.2| ≤ (n : ℝ) ∧ |f₀ z| ≤ (n : ℝ) then f₀ z else 0
    have hfn_sm : ∀ n, StronglyMeasurable (fn n) := fun n => by
      have hs1 : MeasurableSet {z : Euc N × ℝ | ‖z.1‖ ≤ (n : ℝ)} :=
        (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).measurableSet
      have hs2 : MeasurableSet {z : Euc N × ℝ | |z.2| ≤ (n : ℝ)} :=
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet
      have hs3 : MeasurableSet {z : Euc N × ℝ | |f₀ z| ≤ (n : ℝ)} :=
        measurableSet_le hf₀_sm.norm.measurable measurable_const
      exact hf₀_sm.ite (hs1.inter (hs2.inter hs3)) stronglyMeasurable_const
    have hfn_bound : ∀ n z, |fn n z| ≤ (n : ℝ) := fun n z => by
      dsimp only [fn]
      split_ifs with hz
      · exact hz.2.2
      · rw [abs_zero]; positivity
    have hfn_supp : ∀ (n : ℕ) (z : Euc N × ℝ),
        ‖z.1‖ > (n : ℝ) ∨ |z.2| > (n : ℝ) → fn n z = 0 := fun n z hz => by
      dsimp only [fn]
      split_ifs with hc
      · rcases hz with h1 | h2 <;> linarith [hc.1, hc.2.1]
      · rfl
    have hfn_r : ∀ n, MemLp (fn n) r (volume : Measure (Euc N × ℝ)) := fun n =>
      memLp_of_bounded_cpt n n (hfn_sm n).aestronglyMeasurable (hfn_bound n) (hfn_supp n) r
    have hfn_2 : ∀ n, MemLp (fun z : ST N => (fn n (WithLp.ofLp z) : ℂ)) 2 volume := fun n =>
      memLp_two_st_of_bounded_cpt n n (hfn_sm n).aestronglyMeasurable (hfn_bound n) (hfn_supp n)
    have hfn_mixed : ∀ n, MemMixedLp (fn n) r m volume volume := fun n =>
      memMixedLp_of_bounded_cpt n n (hfn_sm n).aestronglyMeasurable (hfn_bound n) (hfn_supp n) r m
    have hS_fn_bound : ∀ n,
        eMixedLpNorm (S ((hfn_r n).toLp (fn n)) : Euc N × ℝ → ℝ) r m volume volume ≤
          ENNReal.ofReal C' * ‖v‖ₑ * ‖w‖ₑ *
            eMixedLpNorm (f : Euc N × ℝ → ℝ) r m volume volume := fun n => by
      have hSf_meas : AEStronglyMeasurable (S ((hfn_r n).toLp (fn n)) : Euc N × ℝ → ℝ)
          ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
        rw [← Measure.volume_eq_prod]; exact Lp.aestronglyMeasurable _
      have hstep : eMixedLpNorm (S ((hfn_r n).toLp (fn n)) : Euc N × ℝ → ℝ) r m volume volume ≤
          ENNReal.ofReal C' * ‖v‖ₑ * ‖w‖ₑ * eMixedLpNorm (fn n) r m volume volume := by
        refine eMixedLpNorm_le_of_forall_bounded_cpt_pairing hr1 hrm hmt hr't hm't hSf_meas
          fun {g} k M hg_meas hg_bound hg_supp => ?_
        have hg2 : MemLp (fun z : ST N => (g (WithLp.ofLp z) : ℂ)) 2 volume :=
          memLp_two_st_of_bounded_cpt k M hg_meas hg_bound hg_supp
        have hg_rev_meas : AEStronglyMeasurable (g ∘ timeRev N)
            ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
          rw [← Measure.volume_eq_prod]
          have hg_vol : AEStronglyMeasurable g (volume : Measure (Euc N × ℝ)) := by
            rwa [Measure.volume_eq_prod]
          exact hg_vol.comp_measurePreserving (measurePreserving_timeRev N)
        have hg_rev_bound : ∀ z, |(g ∘ timeRev N) z| ≤ M := fun z => hg_bound (timeRev N z)
        have hg_rev_supp : ∀ z, ‖z.1‖ > (k : ℝ) ∨ |z.2| > (k : ℝ) → (g ∘ timeRev N) z = 0 :=
          fun z hz => hg_supp (timeRev N z) (by simpa [timeRev] using hz)
        have hgr' : MemLp (g ∘ timeRev N) r' volume :=
          memLp_of_bounded_cpt k M hg_rev_meas hg_rev_bound hg_rev_supp r'
        have hg_mixed : MemMixedLp g r' m' volume volume :=
          memMixedLp_of_bounded_cpt k M hg_meas hg_bound hg_supp r' m'
        rw [integral_hessOp_mul_eq hlam v w hS_eq hS'_eq (hfn_2 n) (hfn_r n) hg2 hgr']
        let ψ : Euc N × ℝ → ℝ := fun z => S' (hgr'.toLp (g ∘ timeRev N)) (timeRev N z)
        have hψ_meas : AEStronglyMeasurable ψ
            ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
          rw [← Measure.volume_eq_prod]
          exact (Lp.aestronglyMeasurable _).comp_measurePreserving (measurePreserving_timeRev N)
        have hS'g_meas : AEStronglyMeasurable
            (S' (hgr'.toLp (g ∘ timeRev N)) : Euc N × ℝ → ℝ)
            ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
          rw [← Measure.volume_eq_prod]; exact Lp.aestronglyMeasurable _
        have hgr'_ae_prod : (hgr'.toLp (g ∘ timeRev N) : Euc N × ℝ → ℝ) =ᵐ[volume.prod volume]
            g ∘ timeRev N := by
          rw [← Measure.volume_eq_prod]; exact hgr'.coeFn_toLp
        have hψ_norm : eMixedLpNorm ψ r' m' volume volume ≤
            ENNReal.ofReal C' * ‖v‖ₑ * ‖w‖ₑ * eMixedLpNorm g r' m' volume volume := by
          calc eMixedLpNorm ψ r' m' volume volume
              = eMixedLpNorm (S' (hgr'.toLp (g ∘ timeRev N)) : Euc N × ℝ → ℝ) r' m'
                  volume volume := eMixedLpNorm_comp_timeRev hS'g_meas r' m'
            _ ≤ ENNReal.ofReal C' * ‖v‖ₑ * ‖w‖ₑ *
                  eMixedLpNorm (hgr'.toLp (g ∘ timeRev N) : Euc N × ℝ → ℝ) r' m' volume volume :=
                hS'_mixed _
            _ = ENNReal.ofReal C' * ‖v‖ₑ * ‖w‖ₑ * eMixedLpNorm g r' m' volume volume := by
                rw [eMixedLpNorm_congr_ae hgr'_ae_prod, eMixedLpNorm_comp_timeRev hg_meas]
        have hψ_mixed : MemMixedLp ψ r' m' volume volume :=
          ⟨hψ_meas, hψ_norm.trans_lt (ENNReal.mul_lt_top
            (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
              ENNReal.coe_lt_top) hg_mixed.2)⟩
        have hholder : |∫ z : Euc N × ℝ, fn n z * ψ z| ≤
            mixedLpNorm (fn n) r m volume volume * mixedLpNorm ψ r' m' volume volume := by
          rw [Measure.volume_eq_prod]
          exact abs_integral_mul_le_mixedLpNorm_mul (hfn_mixed n) hψ_mixed
        calc ‖∫ z : Euc N × ℝ, fn n z * ψ z‖ₑ
            = ENNReal.ofReal |∫ z : Euc N × ℝ, fn n z * ψ z| := by
              rw [← Real.norm_eq_abs, ofReal_norm]
          _ ≤ ENNReal.ofReal (mixedLpNorm (fn n) r m volume volume *
                mixedLpNorm ψ r' m' volume volume) := ENNReal.ofReal_le_ofReal hholder
          _ = eMixedLpNorm (fn n) r m volume volume * eMixedLpNorm ψ r' m' volume volume := by
              rw [ENNReal.ofReal_mul (mixedLpNorm_nonneg _ _ _ _ _),
                ofReal_mixedLpNorm (hfn_mixed n), ofReal_mixedLpNorm hψ_mixed]
          _ ≤ eMixedLpNorm (fn n) r m volume volume *
                (ENNReal.ofReal C' * ‖v‖ₑ * ‖w‖ₑ * eMixedLpNorm g r' m' volume volume) := by
              gcongr
          _ = ENNReal.ofReal C' * ‖v‖ₑ * ‖w‖ₑ * eMixedLpNorm (fn n) r m volume volume *
                eMixedLpNorm g r' m' volume volume := by ring
      have hfn_le_f : eMixedLpNorm (fn n) r m volume volume ≤
          eMixedLpNorm (f : Euc N × ℝ → ℝ) r m volume volume := by
        rw [eMixedLpNorm_congr_ae hf₀_ae_prod]
        refine eMixedLpNorm_mono_ae (hfn_sm n).aestronglyMeasurable (ae_of_all _ fun z => ?_) r m
        dsimp only [fn]
        split_ifs
        · exact le_rfl
        · simp
      refine hstep.trans ?_
      gcongr
    have hf₀_r : MemLp f₀ r (volume : Measure (Euc N × ℝ)) := (Lp.memLp f).ae_eq hf₀_ae_vol
    have hfn_tendsto_Lp : Tendsto (fun n => (hfn_r n).toLp (fn n)) atTop (𝓝 f) := by
      have hed : Tendsto (fun n => eLpNorm (fn n - f₀) r (volume : Measure (Euc N × ℝ)))
          atTop (𝓝 0) :=
        TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hrt.ne
          (Eventually.of_forall fun n => (hfn_sm n).aestronglyMeasurable) hf₀_r
          (Eventually.of_forall fun n => ae_of_all _ fun z => by
            dsimp only [fn]
            split_ifs <;> simp)
          (ae_of_all _ fun z => by
            obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (max ‖z.1‖ |z.2|) |f₀ z|)
            refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩)
            have hn' : max (max ‖z.1‖ |z.2|) |f₀ z| ≤ (n : ℝ) := hN₀.trans (Nat.cast_le.2 hn)
            have h1 : ‖z.1‖ ≤ (n : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hn'
            have h2 : |z.2| ≤ (n : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hn'
            have h3 : |f₀ z| ≤ (n : ℝ) := (le_max_right _ _).trans hn'
            dsimp only [fn]
            simp only [h1, h2, h3, and_self, ↓reduceIte])
      refine tendsto_iff_edist_tendsto_0.2 (hed.congr fun n => ?_)
      rw [Lp.edist_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hfn_r n).coeFn_toLp, hf₀_ae_vol] with z hz1 hz2
      simp [hz1, hz2]
    have hS_tendsto : Tendsto (fun n => S ((hfn_r n).toLp (fn n))) atTop (𝓝 (S f)) :=
      (S.continuous.tendsto f).comp hfn_tendsto_Lp
    have hmeas_tendsto : TendstoInMeasure (volume : Measure (Euc N × ℝ))
        (fun n z => S ((hfn_r n).toLp (fn n)) z) atTop (fun z => S f z) :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := r) (zero_lt_one.trans hr1).ne'
        ((tendsto_iff_edist_tendsto_0.1 hS_tendsto).congr fun n => Lp.edist_def _ _)
    obtain ⟨ns, _, hns_ae⟩ := hmeas_tendsto.exists_seq_tendsto_ae
    have hSf_meas : AEStronglyMeasurable (S f : Euc N × ℝ → ℝ)
        ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]; exact Lp.aestronglyMeasurable (S f)
    have hSfn_meas : ∀ k, AEStronglyMeasurable
        (S ((hfn_r (ns k)).toLp (fn (ns k))) : Euc N × ℝ → ℝ)
        ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := fun k => by
      rw [← Measure.volume_eq_prod]; exact Lp.aestronglyMeasurable _
    exact eMixedLpNorm_le_of_ae_tendsto (zero_lt_one.trans hr1).ne' hrt.ne
      (zero_lt_one.trans hm1).ne' hmt.ne hSfn_meas hSf_meas (fun k => hS_fn_bound (ns k)) hns_ae

end FullRange

end PDE
