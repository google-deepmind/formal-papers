module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# The Stochastic Airy Form Space `L*`

Constructs the Hilbert space `AiryFormSpace` (`L*`) of functions `f : (0, ∞) → ℝ` with `f(0) = 0`,
weak derivative `f' ∈ L²(0, ∞)`, and `√(1 + x) f ∈ L²(0, ∞)`, realized as a closed submodule of
`WithLp 2 (AiryL2 × AiryL2)`.

## Main definitions

* `ProbabilityTheory.airyMeasure`: Lebesgue measure restricted to `(0, ∞)`.
* `ProbabilityTheory.AiryL2`: `L²(0, ∞)`.
* `ProbabilityTheory.AiryFormSpace`: the closed subspace of pairs `(g, w) ∈ L²(0, ∞) × L²(0, ∞)`
  satisfying `w(x) = √(1 + x) ∫_0^x g(t) dt` almost everywhere on `(0, ∞)`.
* `ProbabilityTheory.airyDeriv`, `ProbabilityTheory.airyWeight`, `ProbabilityTheory.airyEval`:
  derivative, weighted value, and continuous evaluation of an element of `AiryFormSpace`.
* `ProbabilityTheory.mulBoundedL2`: bounded multiplication operator on `AiryL2`.
* `ProbabilityTheory.airyFormInclusion`: compact, injective, dense-range inclusion
  `AiryFormSpace →L[ℝ] AiryL2`.

## Main results

* `ProbabilityTheory.isClosed_airyFormSubmodule` and `CompleteSpace AiryFormSpace`.
* `ProbabilityTheory.airyFormInclusion_injective`,
  `ProbabilityTheory.denseRange_airyFormInclusion`,
  `ProbabilityTheory.isCompactOperator_airyFormInclusion`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### Half-line Lebesgue measure and `L²(0, ∞)` -/

/-- Lebesgue measure restricted to the open half-line `(0, ∞)`. -/
def airyMeasure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

/-- Definitional expansion of `ProbabilityTheory.airyMeasure`. -/
theorem airyMeasure_def : airyMeasure = volume.restrict (Ioi (0 : ℝ)) := by rfl

/-- Almost every point under `airyMeasure` is strictly positive. -/
theorem ae_pos_airyMeasure : ∀ᵐ x ∂airyMeasure, (0 : ℝ) < x :=
  ae_restrict_mem measurableSet_Ioi

/-- Restricting an `airyMeasure`-a.e. property to any subset of `(0, ∞)`. -/
theorem ae_restrict_of_airyMeasure {s : Set ℝ} (hs : s ⊆ Ioi (0 : ℝ))
    {p : ℝ → Prop} (h : ∀ᵐ x ∂airyMeasure, p x) : ∀ᵐ x ∂volume.restrict s, p x :=
  ae_restrict_of_ae_restrict_of_subset hs h

/-- Monotonicity of restriction into `airyMeasure`. -/
theorem restrict_le_airyMeasure {s : Set ℝ} (hs : s ⊆ Ioi (0 : ℝ)) :
    volume.restrict s ≤ airyMeasure :=
  Measure.restrict_mono hs le_rfl

/-- Every bounded half-open interval has finite `airyMeasure`. -/
theorem airyMeasure_Ioc_lt_top (a b : ℝ) : airyMeasure (Ioc a b) < ∞ := by
  rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
  exact (measure_mono (inter_subset_left (s := Ioc a b))).trans_lt
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)

/-- Functions continuous on `(0, ∞)` are `AEStronglyMeasurable` for `airyMeasure`. -/
theorem aestronglyMeasurable_airyMeasure_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi (0 : ℝ))) : AEStronglyMeasurable f airyMeasure :=
  hf.aestronglyMeasurable measurableSet_Ioi

/-- The Hilbert space `L²(0, ∞)` of real-valued square-integrable functions on `(0, ∞)`. -/
abbrev AiryL2 : Type := Lp ℝ 2 airyMeasure

private lemma mulBoundedL2_memLp (m : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : AEStronglyMeasurable m airyMeasure) (hbd : ∀ᵐ x ∂airyMeasure, |m x| ≤ M)
    (f : AiryL2) : MemLp (fun x ↦ m x * f x) 2 airyMeasure := by
  refine ((Lp.memLp f).const_mul M).mono (hm.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hbd] with x hx
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM] using
    mul_le_mul_of_nonneg_right hx (abs_nonneg (f x))

/-- Bounded measurable multiplication operator on `AiryL2`. -/
def mulBoundedL2 (m : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : AEStronglyMeasurable m airyMeasure) (hbd : ∀ᵐ x ∂airyMeasure, |m x| ≤ M) :
    AiryL2 →L[ℝ] AiryL2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (mulBoundedL2_memLp m hM hm hbd f).toLp (fun x ↦ m x * f x)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (mulBoundedL2_memLp m hM hm hbd (f + g)),
          MemLp.coeFn_toLp (mulBoundedL2_memLp m hM hm hbd f),
          MemLp.coeFn_toLp (mulBoundedL2_memLp m hM hm hbd g),
          Lp.coeFn_add f g,
          Lp.coeFn_add ((mulBoundedL2_memLp m hM hm hbd f).toLp _)
            ((mulBoundedL2_memLp m hM hm hbd g).toLp _)] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢
        rw [h1, h5, h2, h3, h4, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (mulBoundedL2_memLp m hM hm hbd (c • f)),
          MemLp.coeFn_toLp (mulBoundedL2_memLp m hM hm hbd f),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((mulBoundedL2_memLp m hM hm hbd f).toLp _)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h3 h4 ⊢
        rw [h1, h4, h2, h3]; ring }
    M
    (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : eLpNorm (fun x ↦ m x * f x) 2 airyMeasure ≤
          eLpNorm (fun x ↦ M * f x) 2 airyMeasure := by
        refine eLpNorm_mono_ae (hm.mul (Lp.aestronglyMeasurable f)) ?_
        filter_upwards [hbd] with x hx
        simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM] using
          mul_le_mul_of_nonneg_right hx (abs_nonneg (f x))
      have h2 : eLpNorm ((mulBoundedL2_memLp m hM hm hbd f).toLp (fun x ↦ m x * f x)) 2
          airyMeasure ≤
          ENNReal.ofReal M * eLpNorm f 2 airyMeasure :=
        calc eLpNorm ((mulBoundedL2_memLp m hM hm hbd f).toLp (fun x ↦ m x * f x)) 2 airyMeasure
            = eLpNorm (fun x ↦ m x * f x) 2 airyMeasure :=
              eLpNorm_congr_ae (MemLp.coeFn_toLp (mulBoundedL2_memLp m hM hm hbd f))
          _ ≤ eLpNorm (fun x ↦ M * f x) 2 airyMeasure := h1
          _ = ENNReal.ofReal M * eLpNorm f 2 airyMeasure := by
              have hsmul : (fun x ↦ M * f x) = M • (f : ℝ → ℝ) := rfl
              rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hM]
      calc ‖(mulBoundedL2_memLp m hM hm hbd f).toLp (fun x ↦ m x * f x)‖
          = (eLpNorm ((mulBoundedL2_memLp m hM hm hbd f).toLp (fun x ↦ m x * f x)) 2
              airyMeasure).toReal := Lp.norm_def _
        _ ≤ (ENNReal.ofReal M * eLpNorm f 2 airyMeasure).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) h2
        _ = M * ‖f‖ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ← Lp.norm_def])

/-- Almost-everywhere evaluation of `mulBoundedL2`. -/
theorem mulBoundedL2_ae_eq (m : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : AEStronglyMeasurable m airyMeasure) (hbd : ∀ᵐ x ∂airyMeasure, |m x| ≤ M)
    (f : AiryL2) :
    (mulBoundedL2 m hM hm hbd f : ℝ → ℝ) =ᵐ[airyMeasure] fun x ↦ m x * f x :=
  MemLp.coeFn_toLp (mulBoundedL2_memLp m hM hm hbd f)

/-- Norm bound for `mulBoundedL2`. -/
theorem norm_mulBoundedL2_le (m : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : AEStronglyMeasurable m airyMeasure) (hbd : ∀ᵐ x ∂airyMeasure, |m x| ≤ M)
    (f : AiryL2) :
    ‖mulBoundedL2 m hM hm hbd f‖ ≤ M * ‖f‖ :=
  ((mulBoundedL2 m hM hm hbd).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hM _) (norm_nonneg f))

/-! ### Interval integration and Cauchy--Schwarz bounds for `AiryL2` -/

theorem integrableOn_Ioc_of_airyL2 (g : AiryL2) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (g : ℝ → ℝ) (Ioc a b) volume := by
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun x hx ↦ lt_of_le_of_lt ha hx.1
  have hmem : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioc a b)) :=
    (Lp.memLp g).mono_measure (Measure.restrict_mono hsub le_rfl)
  have _ : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  exact hmem.integrable one_le_two

theorem intervalIntegrable_of_airyL2 (g : AiryL2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (g : ℝ → ℝ) volume a b := by
  refine ⟨integrableOn_Ioc_of_airyL2 g ha, integrableOn_Ioc_of_airyL2 g hb⟩

theorem abs_integral_Ioc_airyL2_le (g : AiryL2) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |∫ t in a..b, (g : ℝ → ℝ) t| ≤ Real.sqrt (b - a) * ‖g‖ := by
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun x hx ↦ lt_of_le_of_lt ha hx.1
  have hind_mem : MemLp (Set.indicator (Ioc a b) (fun _ : ℝ ↦ (1 : ℝ))) 2 airyMeasure := by
    refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℝ) (Or.inr ?_)
    rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hsub, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let indL2 : AiryL2 := hind_mem.toLp _
  have hinner : ⟪indL2, g⟫_ℝ = ∫ t in a..b, (g : ℝ → ℝ) t := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hab]
    change ∫ x, ⟪indL2 x, g x⟫_ℝ ∂volume.restrict (Ioi (0 : ℝ)) = _
    calc ∫ x, ⟪indL2 x, g x⟫_ℝ ∂volume.restrict (Ioi (0 : ℝ))
        = ∫ x, Set.indicator (Ioc a b) (fun _ : ℝ ↦ (1 : ℝ)) x * g x
            ∂volume.restrict (Ioi (0 : ℝ)) := by
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hind_mem] with x hx
          rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
      _ = ∫ x in Ioc a b, g x := by
          have hmul : (fun x ↦ Set.indicator (Ioc a b) (fun _ : ℝ ↦ (1 : ℝ)) x * g x) =
              Set.indicator (Ioc a b) (fun x ↦ g x) := by
            funext x; by_cases hx : x ∈ Ioc a b <;> simp [hx]
          rw [hmul, integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr hsub]
  have hnorm_ind : ‖indL2‖ = Real.sqrt (b - a) := by
    have hsq : ‖indL2‖ ^ 2 = b - a := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      change ∫ x, ⟪indL2 x, indL2 x⟫_ℝ ∂volume.restrict (Ioi (0 : ℝ)) = _
      calc ∫ x, ⟪indL2 x, indL2 x⟫_ℝ ∂volume.restrict (Ioi (0 : ℝ))
          = ∫ x, Set.indicator (Ioc a b) (fun _ : ℝ ↦ (1 : ℝ)) x
              ∂volume.restrict (Ioi (0 : ℝ)) := by
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp hind_mem] with x hx
            rw [RCLike.inner_apply, conj_trivial, hx]
            by_cases hmem : x ∈ Ioc a b <;> simp [hmem]
        _ = (volume.restrict (Ioi (0 : ℝ))).real (Ioc a b) := by
            rw [integral_indicator_const (1 : ℝ) measurableSet_Ioc, smul_eq_mul, mul_one]
        _ = b - a := by
            rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
              inter_eq_left.mpr hsub, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    rw [← Real.sqrt_sq (norm_nonneg indL2), hsq]
  rw [← hinner, ← hnorm_ind]
  exact abs_real_inner_le_norm indL2 g

theorem abs_intervalIntegral_airyL2_le (g : AiryL2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |∫ t in a..b, (g : ℝ → ℝ) t| ≤ Real.sqrt |b - a| * ‖g‖ := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact abs_integral_Ioc_airyL2_le g ha hab
  · rw [intervalIntegral.integral_symm, abs_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact abs_integral_Ioc_airyL2_le g hb hba

private lemma intervalIntegral_airyL2_congr {g₁ g₂ : AiryL2} (h : g₁ = g₂) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (g₁ : ℝ → ℝ) t = ∫ t in (0 : ℝ)..x, (g₂ : ℝ → ℝ) t := by
  subst h; rfl

theorem intervalIntegral_airyL2_add (g₁ g₂ : AiryL2) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, ((g₁ + g₂ : AiryL2) : ℝ → ℝ) t =
      (∫ t in (0 : ℝ)..x, (g₁ : ℝ → ℝ) t) + ∫ t in (0 : ℝ)..x, (g₂ : ℝ → ℝ) t := by
  have hsub : Ioc (0 : ℝ) x ⊆ Ioi (0 : ℝ) := fun t ht ↦ ht.1
  have hae : ((g₁ + g₂ : AiryL2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] fun t ↦ g₁ t + g₂ t :=
    ae_restrict_of_airyMeasure hsub (Lp.coeFn_add g₁ g₂)
  rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le hx, integral_congr_ae hae,
    integral_add (integrableOn_Ioc_of_airyL2 g₁ le_rfl) (integrableOn_Ioc_of_airyL2 g₂ le_rfl)]

private lemma intervalIntegral_airyL2_smul (c : ℝ) (g : AiryL2) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, ((c • g : AiryL2) : ℝ → ℝ) t = c * ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t := by
  have hsub : Ioc (0 : ℝ) x ⊆ Ioi (0 : ℝ) := fun t ht ↦ ht.1
  have hae : ((c • g : AiryL2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] fun t ↦ c * g t :=
    ae_restrict_of_airyMeasure hsub (Lp.coeFn_smul c g)
  rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx,
    integral_congr_ae hae, integral_const_mul]

private lemma airyL2_eq_zero_of_forall_integral_eq_zero (g : AiryL2)
    (h : ∀ x : ℝ, 0 ≤ x → ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t = 0) : g = 0 := by
  apply Lp.ext
  have hzero : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) (n + 1 : ℕ)), (g : ℝ → ℝ) x = 0 := by
    intro n
    have hint : IntervalIntegrable (g : ℝ → ℝ) volume 0 (n + 1 : ℕ) :=
      intervalIntegrable_of_airyL2 g le_rfl (Nat.cast_nonneg _)
    have hldt := hint.ae_hasDerivAt_integral
    have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
    have hneN : ∀ᵐ x ∂volume, x ≠ ((n + 1 : ℕ) : ℝ) := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hldt, hne0, hneN] with x hx hx0 hxN hmem
    have hmem' : x ∈ uIcc (0 : ℝ) (n + 1 : ℕ) := by
      rw [uIcc_of_le (Nat.cast_nonneg _)]
      exact ⟨hmem.1.le, hmem.2⟩
    have h0mem : (0 : ℝ) ∈ uIcc (0 : ℝ) (n + 1 : ℕ) := by
      rw [uIcc_of_le (Nat.cast_nonneg _)]
      exact ⟨le_rfl, Nat.cast_nonneg _⟩
    have hderiv := hx hmem' 0 h0mem
    have hconst : HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, (g : ℝ → ℝ) t) 0 x := by
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hmem.1] with y hy
      exact h y (le_of_lt hy)
    exact hderiv.unique hconst
  have hall : ∀ᵐ x ∂airyMeasure, (g : ℝ → ℝ) x = 0 := by
    have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) (n + 1 : ℕ) := by
      ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, hx, hn.trans (by norm_cast; omega)⟩
    change ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), (g : ℝ → ℝ) x = 0
    rw [hunion, ae_restrict_iUnion_iff]
    exact hzero
  filter_upwards [hall, Lp.coeFn_zero ℝ 2 airyMeasure] with x hx hz
  rw [hx, hz]; rfl

/-! ### The closed subspace `AiryFormSpace` -/

/-- The closed linear subspace of `WithLp 2 (AiryL2 × AiryL2)` consisting of pairs `(g, w)`
satisfying `w(x) = √(1 + x) ∫_0^x g(t) dt` almost everywhere on `(0, ∞)`. -/
def airyFormSubmodule : Submodule ℝ (WithLp 2 (AiryL2 × AiryL2)) where
  carrier := {p | ∀ᵐ x ∂airyMeasure,
    p.ofLp.2 x = Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, p.ofLp.1 t}
  add_mem' {p q} hp hq := by
    have hpos : ∀ᵐ x ∂airyMeasure, (0 : ℝ) < x := ae_restrict_mem measurableSet_Ioi
    filter_upwards [hp, hq, hpos, Lp.coeFn_add p.ofLp.2 q.ofLp.2] with x hpx hqx hx hadd
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Pi.add_apply] at hadd ⊢
    rw [hadd, hpx, hqx, intervalIntegral_airyL2_add p.ofLp.1 q.ofLp.1 hx.le, mul_add]
  zero_mem' := by
    have hpos : ∀ᵐ x ∂airyMeasure, (0 : ℝ) < x := ae_restrict_mem measurableSet_Ioi
    filter_upwards [Lp.coeFn_zero ℝ 2 airyMeasure, hpos] with x hz hx
    have hsub : ∫ t in (0 : ℝ)..x, ((0 : AiryL2) : ℝ → ℝ) t = 0 := by
      rw [intervalIntegral.integral_of_le hx.le]
      have h0 : ((0 : AiryL2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] 0 := by
        have h1 := Lp.coeFn_zero ℝ 2 airyMeasure
        rw [airyMeasure_def] at h1
        exact ae_restrict_of_ae_restrict_of_subset (fun t ht ↦ ht.1) h1
      rw [integral_congr_ae h0]; exact integral_zero _ _
    simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero]
    rw [hz, hsub, mul_zero]; rfl
  smul_mem' c {p} hp := by
    have hpos : ∀ᵐ x ∂airyMeasure, (0 : ℝ) < x := ae_restrict_mem measurableSet_Ioi
    filter_upwards [hp, hpos, Lp.coeFn_smul c p.ofLp.2] with x hpx hx hsmul
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      at hsmul ⊢
    rw [hsmul, hpx, intervalIntegral_airyL2_smul c p.ofLp.1 hx.le]; ring

/-- `airyFormSubmodule` is closed in `WithLp 2 (AiryL2 × AiryL2)`. -/
theorem isClosed_airyFormSubmodule :
    IsClosed (airyFormSubmodule : Set (WithLp 2 (AiryL2 × AiryL2))) := by
  refine isSeqClosed_iff_isClosed.mp fun u p hu htend ↦ ?_
  have hfst : Tendsto (fun n ↦ (u n).ofLp.1) atTop (𝓝 p.ofLp.1) :=
    (continuous_fst.comp
      (WithLp.homeomorphProd 2 AiryL2 AiryL2).continuous).continuousAt.tendsto.comp htend
  have hsnd : Tendsto (fun n ↦ (u n).ofLp.2) atTop (𝓝 p.ofLp.2) :=
    (continuous_snd.comp
      (WithLp.homeomorphProd 2 AiryL2 AiryL2).continuous).continuousAt.tendsto.comp htend
  have hmeas : TendstoInMeasure airyMeasure (fun n x ↦ (u n).ofLp.2 x) atTop (fun x ↦ p.ofLp.2 x) :=
    tendstoInMeasure_of_tendsto_Lp hsnd
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂airyMeasure,
      ∀ k, (u (φ k)).ofLp.2 x = Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (u (φ k)).ofLp.1 t :=
    ae_all_iff.mpr fun k ↦ hu (φ k)
  have hpos : ∀ᵐ x ∂airyMeasure, (0 : ℝ) < x := ae_restrict_mem measurableSet_Ioi
  filter_upwards [hφ_ae, hall, hpos] with x hlim hrel hx
  have hint_lim : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..x, (u (φ k)).ofLp.1 t) atTop
      (𝓝 (∫ t in (0 : ℝ)..x, p.ofLp.1 t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hnorm : Tendsto (fun k ↦ ‖(u (φ k)).ofLp.1 - p.ofLp.1‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hfst.comp hφ_mono.tendsto_atTop)
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm (ε / Real.sqrt x) (div_pos hε hsqrt_pos)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hsub : (∫ t in (0 : ℝ)..x, (u (φ k)).ofLp.1 t) - ∫ t in (0 : ℝ)..x, p.ofLp.1 t =
        ∫ t in (0 : ℝ)..x, ((u (φ k)).ofLp.1 - p.ofLp.1 : AiryL2) t := by
      have h1 := intervalIntegral_airyL2_add ((u (φ k)).ofLp.1 - p.ofLp.1) p.ofLp.1 hx.le
      rw [sub_add_cancel] at h1; linarith
    rw [hsub]
    have hbd := abs_integral_Ioc_airyL2_le ((u (φ k)).ofLp.1 - p.ofLp.1) le_rfl hx.le
    rw [sub_zero] at hbd
    have hdist : ‖(u (φ k)).ofLp.1 - p.ofLp.1‖ < ε / Real.sqrt x := by
      simpa [Real.dist_eq] using hN k hk
    calc |∫ t in (0 : ℝ)..x, ((u (φ k)).ofLp.1 - p.ofLp.1 : AiryL2) t|
        ≤ Real.sqrt x * ‖(u (φ k)).ofLp.1 - p.ofLp.1‖ := hbd
      _ < Real.sqrt x * (ε / Real.sqrt x) := mul_lt_mul_of_pos_left hdist hsqrt_pos
      _ = ε := mul_div_cancel₀ ε hsqrt_pos.ne'
  have hlim2 : Tendsto (fun k ↦ (u (φ k)).ofLp.2 x) atTop
      (𝓝 (Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, p.ofLp.1 t)) := by
    simp_rw [hrel]
    exact tendsto_const_nhds.mul hint_lim
  exact tendsto_nhds_unique hlim hlim2

/-- The Hilbert space `L*` for the Stochastic Airy Operator. -/
abbrev AiryFormSpace : Type := ↥airyFormSubmodule

instance completeSpace_airyFormSpace : CompleteSpace AiryFormSpace :=
  isClosed_airyFormSubmodule.completeSpace_coe

/-- Derivative component `f' ∈ L²(0, ∞)` of `u ∈ AiryFormSpace`. -/
def airyDeriv (u : AiryFormSpace) : AiryL2 := u.val.ofLp.1

/-- Definitional expansion of `ProbabilityTheory.airyDeriv`. -/
theorem airyDeriv_def (u : AiryFormSpace) : airyDeriv u = u.val.ofLp.1 := by rfl

/-- Weighted function component `√(1 + x) f ∈ L²(0, ∞)` of `u ∈ AiryFormSpace`. -/
def airyWeight (u : AiryFormSpace) : AiryL2 := u.val.ofLp.2

/-- Definitional expansion of `ProbabilityTheory.airyWeight`. -/
theorem airyWeight_def (u : AiryFormSpace) : airyWeight u = u.val.ofLp.2 := by rfl

/-- Continuous pointwise evaluation `f(x) = ∫_0^x f'(t) dt` of `u ∈ AiryFormSpace`. -/
def airyEval (u : AiryFormSpace) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (airyDeriv u : ℝ → ℝ) t

/-- Definitional expansion of `ProbabilityTheory.airyEval`. -/
theorem airyEval_def (u : AiryFormSpace) (x : ℝ) :
    airyEval u x = ∫ t in (0 : ℝ)..x, (airyDeriv u : ℝ → ℝ) t := by rfl

@[simp] theorem airyDeriv_add (u v : AiryFormSpace) :
    airyDeriv (u + v) = airyDeriv u + airyDeriv v := by rfl

@[simp] theorem airyDeriv_smul (c : ℝ) (u : AiryFormSpace) :
    airyDeriv (c • u) = c • airyDeriv u := by rfl

@[simp] theorem airyDeriv_zero : airyDeriv 0 = 0 := by rfl

@[simp] theorem airyDeriv_sub (u v : AiryFormSpace) :
    airyDeriv (u - v) = airyDeriv u - airyDeriv v := by rfl

@[simp] theorem airyWeight_add (u v : AiryFormSpace) :
    airyWeight (u + v) = airyWeight u + airyWeight v := by rfl

@[simp] theorem airyWeight_smul (c : ℝ) (u : AiryFormSpace) :
    airyWeight (c • u) = c • airyWeight u := by rfl

@[simp] theorem airyWeight_zero : airyWeight 0 = 0 := by rfl

@[simp] theorem airyWeight_sub (u v : AiryFormSpace) :
    airyWeight (u - v) = airyWeight u - airyWeight v := by rfl

@[simp] theorem airyEval_zero_arg (u : AiryFormSpace) : airyEval u 0 = 0 := by
  simp [airyEval_def]

/-- Inner product formula on `AiryFormSpace`. -/
theorem airyFormSpace_inner_eq (u v : AiryFormSpace) :
    ⟪u, v⟫_ℝ = ⟪airyDeriv u, airyDeriv v⟫_ℝ + ⟪airyWeight u, airyWeight v⟫_ℝ := by rfl

/-- Squared norm formula on `AiryFormSpace`. -/
theorem airyFormSpace_norm_sq_eq (u : AiryFormSpace) :
    ‖u‖ ^ 2 = ‖airyDeriv u‖ ^ 2 + ‖airyWeight u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, airyFormSpace_inner_eq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem norm_airyDeriv_le (u : AiryFormSpace) : ‖airyDeriv u‖ ≤ ‖u‖ := by
  have h := airyFormSpace_norm_sq_eq u
  nlinarith [norm_nonneg (airyDeriv u), norm_nonneg (airyWeight u), norm_nonneg u]

theorem norm_airyWeight_le (u : AiryFormSpace) : ‖airyWeight u‖ ≤ ‖u‖ := by
  have h := airyFormSpace_norm_sq_eq u
  nlinarith [norm_nonneg (airyDeriv u), norm_nonneg (airyWeight u), norm_nonneg u]

/-- Almost-everywhere relation `airyWeight u x = √(1 + x) * airyEval u x`. -/
theorem airyWeight_ae_eq (u : AiryFormSpace) :
    (airyWeight u : ℝ → ℝ) =ᵐ[airyMeasure] fun x ↦ Real.sqrt (1 + x) * airyEval u x :=
  u.property

/-- Continuous linear map extracting `airyDeriv`. -/
def airyDerivCLM : AiryFormSpace →L[ℝ] AiryL2 :=
  LinearMap.mkContinuous
    { toFun := airyDeriv
      map_add' := airyDeriv_add
      map_smul' := airyDeriv_smul }
    1 (fun u ↦ by simpa using norm_airyDeriv_le u)

/-- Continuous linear map extracting `airyWeight`. -/
def airyWeightCLM : AiryFormSpace →L[ℝ] AiryL2 :=
  LinearMap.mkContinuous
    { toFun := airyWeight
      map_add' := airyWeight_add
      map_smul' := airyWeight_smul }
    1 (fun u ↦ by simpa using norm_airyWeight_le u)

@[simp] theorem airyDerivCLM_apply (u : AiryFormSpace) : airyDerivCLM u = airyDeriv u := by rfl

@[simp] theorem airyWeightCLM_apply (u : AiryFormSpace) : airyWeightCLM u = airyWeight u := by rfl

/-- `airyEval` is `1/2`-Hölder continuous on `[0, ∞)` with constant `‖airyDeriv u‖`. -/
theorem abs_airyEval_sub_le (u : AiryFormSpace) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |airyEval u y - airyEval u x| ≤ Real.sqrt |y - x| * ‖airyDeriv u‖ := by
  rw [airyEval_def, airyEval_def,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_airyL2 (airyDeriv u) le_rfl hy)
      (intervalIntegrable_of_airyL2 (airyDeriv u) le_rfl hx)]
  exact abs_intervalIntegral_airyL2_le (airyDeriv u) hx hy

/-- `airyEval u` is continuous on `[0, ∞)`. -/
theorem continuousOn_airyEval (u : AiryFormSpace) : ContinuousOn (airyEval u) (Ici (0 : ℝ)) := by
  refine Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ?_
  by_cases h0 : ‖airyDeriv u‖ = 0
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    rw [Real.dist_eq]
    have hbd := abs_airyEval_sub_le u hx hy
    rw [h0, mul_zero] at hbd
    exact hbd.trans_lt hε
  · have hpos : 0 < ‖airyDeriv u‖ := (norm_nonneg _).lt_of_ne' h0
    refine ⟨(ε / ‖airyDeriv u‖) ^ 2, by positivity, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    have hsqrt : Real.sqrt |y - x| < ε / ‖airyDeriv u‖ := by
      rw [← Real.sqrt_sq (div_nonneg hε.le hpos.le)]
      exact Real.sqrt_lt_sqrt (abs_nonneg _) hxy
    calc |airyEval u y - airyEval u x|
        ≤ Real.sqrt |y - x| * ‖airyDeriv u‖ := abs_airyEval_sub_le u hx hy
      _ < (ε / ‖airyDeriv u‖) * ‖airyDeriv u‖ := mul_lt_mul_of_pos_right hsqrt hpos
      _ = ε := div_mul_cancel₀ ε hpos.ne'

/-- Pointwise evaluation `u ↦ airyEval u x` as a continuous linear functional for `x ≥ 0`. -/
def airyEvalCLM {x : ℝ} (hx : 0 ≤ x) : AiryFormSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ airyEval u x
      map_add' := fun u v ↦ intervalIntegral_airyL2_add (airyDeriv u) (airyDeriv v) hx
      map_smul' := fun c u ↦ intervalIntegral_airyL2_smul c (airyDeriv u) hx }
    (Real.sqrt x)
    (fun u ↦ by
      change |airyEval u x| ≤ Real.sqrt x * ‖u‖
      have hbd := abs_airyEval_sub_le u le_rfl hx
      rw [airyEval_zero_arg, sub_zero, sub_zero, abs_of_nonneg hx] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left (norm_airyDeriv_le u) (Real.sqrt_nonneg x)))

@[simp] theorem airyEvalCLM_apply {x : ℝ} (hx : 0 ≤ x) (u : AiryFormSpace) :
    airyEvalCLM hx u = airyEval u x := by rfl

/-! ### Compact, injective, dense-range inclusion `AiryFormSpace →L[ℝ] AiryL2` -/

private lemma aestronglyMeasurable_inv_sqrt_one_add :
    AEStronglyMeasurable (fun x : ℝ ↦ (Real.sqrt (1 + x))⁻¹) airyMeasure :=
  ((Real.continuous_sqrt.measurable.comp
    (measurable_const.add measurable_id)).inv).aestronglyMeasurable

private lemma abs_inv_sqrt_one_add_le_one :
    ∀ᵐ x ∂airyMeasure, |(Real.sqrt (1 + x))⁻¹| ≤ (1 : ℝ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have h1 : 1 ≤ Real.sqrt (1 + x) := by
    exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_le_one_of_one_le₀ h1

/-- Canonical continuous linear inclusion `J : AiryFormSpace →L[ℝ] AiryL2`. -/
def airyFormInclusion : AiryFormSpace →L[ℝ] AiryL2 :=
  (mulBoundedL2 (fun x : ℝ ↦ (Real.sqrt (1 + x))⁻¹) zero_le_one
    aestronglyMeasurable_inv_sqrt_one_add abs_inv_sqrt_one_add_le_one).comp airyWeightCLM

/-- Almost-everywhere evaluation of `airyFormInclusion u` equals `airyEval u`. -/
theorem airyFormInclusion_ae_eq (u : AiryFormSpace) :
    (airyFormInclusion u : ℝ → ℝ) =ᵐ[airyMeasure] airyEval u := by
  have hpos : ∀ᵐ x ∂airyMeasure, (0 : ℝ) < x := ae_restrict_mem measurableSet_Ioi
  filter_upwards [mulBoundedL2_ae_eq _ zero_le_one aestronglyMeasurable_inv_sqrt_one_add
    abs_inv_sqrt_one_add_le_one (airyWeight u), airyWeight_ae_eq u, hpos] with x h1 h2 hx
  have hne : Real.sqrt (1 + x) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  change (airyFormInclusion u : ℝ → ℝ) x = airyEval u x
  rw [airyFormInclusion, ContinuousLinearMap.comp_apply, airyWeightCLM_apply]
  rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Contraction bound `‖airyFormInclusion u‖ ≤ ‖airyWeight u‖`. -/
theorem norm_airyFormInclusion_le_weight (u : AiryFormSpace) :
    ‖airyFormInclusion u‖ ≤ ‖airyWeight u‖ := by
  have h := norm_mulBoundedL2_le _ zero_le_one aestronglyMeasurable_inv_sqrt_one_add
    abs_inv_sqrt_one_add_le_one (airyWeight u)
  simpa only [one_mul, airyFormInclusion, ContinuousLinearMap.comp_apply, airyWeightCLM_apply]
    using h

/-- Contraction bound `‖airyFormInclusion u‖ ≤ ‖u‖`. -/
theorem norm_airyFormInclusion_le (u : AiryFormSpace) : ‖airyFormInclusion u‖ ≤ ‖u‖ :=
  (norm_airyFormInclusion_le_weight u).trans (norm_airyWeight_le u)

/-- `airyFormInclusion` is injective. -/
theorem airyFormInclusion_injective : Function.Injective airyFormInclusion := by
  intro u v huv
  have hsub : airyFormInclusion (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have h0 : airyEval (u - v) =ᵐ[airyMeasure] 0 := by
    filter_upwards [airyFormInclusion_ae_eq (u - v), Lp.coeFn_zero ℝ 2 airyMeasure] with x h1 h2
    rw [← h1, hsub, h2]
  have heval0 : ∀ x : ℝ, 0 ≤ x → airyEval (u - v) x = 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · exact airyEval_zero_arg _
    · by_contra hne
      have hcont := (continuousOn_airyEval (u - v)).continuousAt (Ici_mem_nhds hxpos)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (|airyEval (u - v) x| / 2)
        (half_pos (abs_pos.mpr hne))
      let a := max (x / 2) (x - δ / 2)
      let b := x + δ / 2
      have ha_pos : 0 < a := lt_max_of_lt_left (half_pos hxpos)
      have hab : a < b := by dsimp only [a, b]; exact max_lt (by linarith) (by linarith)
      have hne_on : ∀ y ∈ Ioo a b, airyEval (u - v) y ≠ 0 := by
        intro y hy hy0
        have hdist : dist y x < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor
          · have : x - δ / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
            linarith
          · have hy2 : y < x + δ / 2 := hy.2; linarith
        have h1 := hball hdist
        rw [Real.dist_eq, hy0, zero_sub, abs_neg] at h1
        linarith [abs_pos.mpr hne]
      have hvol_pos : 0 < airyMeasure (Ioo a b) := by
        rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr (fun y (hy : y ∈ Ioo a b) ↦ ha_pos.trans hy.1), Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      have hvol_zero : airyMeasure (Ioo a b) = 0 := by
        refine measure_mono_null
          (show Ioo a b ⊆ {y : ℝ | ¬airyEval (u - v) y = 0} from fun y hy ↦ hne_on y hy) ?_
        simpa [Filter.EventuallyEq, ae_iff] using h0
      exact hvol_pos.ne' hvol_zero
  have hd0 : airyDeriv (u - v) = 0 :=
    airyL2_eq_zero_of_forall_integral_eq_zero (airyDeriv (u - v)) heval0
  have hw0 : airyWeight (u - v) = 0 := by
    apply Lp.ext
    filter_upwards [airyWeight_ae_eq (u - v), ae_restrict_mem measurableSet_Ioi,
      Lp.coeFn_zero ℝ 2 airyMeasure] with x h1 hx h2
    rw [h1, heval0 x (le_of_lt hx), mul_zero, h2]; rfl
  have huv0 : u - v = 0 := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext hd0 hw0
  exact sub_eq_zero.mp huv0

/-- Helper constructor for elements of `AiryFormSpace` from a derivative `g : AiryL2` whose
primitive `f(x) = ∫_0^x g` has `√(1 + x) f ∈ L²(0, ∞)`. -/
def mkAiryFormSpace (g : AiryL2)
    (hw : MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t) 2 airyMeasure) :
    AiryFormSpace :=
  ⟨WithLp.toLp 2 (g, hw.toLp _), by
    filter_upwards [MemLp.coeFn_toLp hw] with x hx
    exact hx⟩

@[simp] theorem airyDeriv_mkAiryFormSpace (g : AiryL2)
    (hw : MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t) 2 airyMeasure) :
    airyDeriv (mkAiryFormSpace g hw) = g := by rfl

/-- Auxiliary trapezoid function in `AiryFormSpace` approximating `1_{(a, b)}`. -/
private lemma exists_trapezoid_in_airyFormSpace {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hgap : a + 2 * ε < b) :
    ∃ u : AiryFormSpace,
      (∀ x ≥ 0, 0 ≤ airyEval u x ∧ airyEval u x ≤ 1) ∧
      (∀ x ∈ Icc (a + ε) (b - ε), airyEval u x = 1) ∧
      (∀ x ≥ 0, x ∉ Ioo a b → airyEval u x = 0) := by
  let gfun : ℝ → ℝ := fun t ↦
    Set.indicator (Ioc a (a + ε)) (fun _ ↦ ε⁻¹) t -
      Set.indicator (Ioc (b - ε) b) (fun _ ↦ ε⁻¹) t
  have hmem1 : MemLp (Set.indicator (Ioc a (a + ε)) (fun _ : ℝ ↦ ε⁻¹)) 2 airyMeasure := by
    refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet ε⁻¹ (Or.inr ?_)
    rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
    exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc]))
  have hmem2 : MemLp (Set.indicator (Ioc (b - ε) b) (fun _ : ℝ ↦ ε⁻¹)) 2 airyMeasure := by
    refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet ε⁻¹ (Or.inr ?_)
    rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
    exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc]))
  let g : AiryL2 := (hmem1.sub hmem2).toLp gfun
  have hprim (x : ℝ) (hx : 0 ≤ x) :
      ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t =
        (max 0 (min x (a + ε) - a) - max 0 (min x b - (b - ε))) * ε⁻¹ := by
    have hae : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] gfun :=
      ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc 0 x) ↦ ht.1)
        (MemLp.coeFn_toLp (hmem1.sub hmem2))
    rw [intervalIntegral.integral_of_le hx, integral_congr_ae hae]
    have hint1 : IntegrableOn (Set.indicator (Ioc a (a + ε)) (fun _ : ℝ ↦ ε⁻¹)) (Ioc 0 x) volume :=
      by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc]
      exact integrableOn_const (hs :=
        ((measure_mono (inter_subset_left (s := Ioc a (a + ε)))).trans_lt
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne)
    have hint2 : IntegrableOn (Set.indicator (Ioc (b - ε) b) (fun _ : ℝ ↦ ε⁻¹)) (Ioc 0 x) volume :=
      by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc]
      exact integrableOn_const (hs :=
        ((measure_mono (inter_subset_left (s := Ioc (b - ε) b))).trans_lt
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne)
    rw [integral_sub hint1 hint2]
    have hcalc (c d : ℝ) (hc : 0 ≤ c) (hcd : c ≤ d) :
        ∫ t in Ioc (0 : ℝ) x, Set.indicator (Ioc c d) (fun _ : ℝ ↦ ε⁻¹) t =
          max 0 (min x d - c) * ε⁻¹ := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Ioc_inter_Ioc, max_eq_left hc, min_comm d x, setIntegral_const, smul_eq_mul,
        measureReal_def, Real.volume_Ioc]
      congr 1
      rcases le_or_gt (min x d - c) 0 with hle | hgt
      · rw [max_eq_left hle, ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero]
      · rw [max_eq_right hgt.le, ENNReal.toReal_ofReal hgt.le]
    rw [hcalc a (a + ε) ha.le (by linarith), hcalc (b - ε) b (by linarith) (by linarith), sub_mul]
  have hbdd : ∀ x ≥ 0, |∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t| ≤
      Set.indicator (Ioc (0 : ℝ) b) (fun _ : ℝ ↦ (1 : ℝ)) x := by
    intro x hx
    rw [hprim x hx]
    by_cases hxb : x ≤ b
    · by_cases hx0 : x = 0
      · subst hx0
        have hm1 : min (0 : ℝ) (a + ε) - a ≤ 0 := by linarith [min_le_left (0 : ℝ) (a + ε)]
        have hm2 : min (0 : ℝ) b - (b - ε) ≤ 0 := by linarith [min_le_left (0 : ℝ) b]
        rw [max_eq_left hm1, max_eq_left hm2, sub_self, zero_mul, abs_zero,
          Set.indicator_of_notMem (by simp)]
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        rw [Set.indicator_of_mem (show x ∈ Ioc 0 b from ⟨hxpos, hxb⟩)]
        have h1 : 0 ≤ max 0 (min x (a + ε) - a) * ε⁻¹ := by positivity
        have h1' : max 0 (min x (a + ε) - a) * ε⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ hε, one_mul, max_le_iff]
          exact ⟨hε.le, by linarith [min_le_right x (a + ε)]⟩
        have h2 : 0 ≤ max 0 (min x b - (b - ε)) * ε⁻¹ := by positivity
        have h2' : max 0 (min x b - (b - ε)) * ε⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ hε, one_mul, max_le_iff]
          exact ⟨hε.le, by linarith [min_le_right x b]⟩
        rw [sub_mul, abs_le]; constructor <;> linarith
    · rw [Set.indicator_of_notMem (by simp [hxb])]
      have hgt : b < x := not_le.mp hxb
      have hm1 : min x (a + ε) = a + ε := min_eq_right (by linarith)
      have hm2 : min x b = b := min_eq_right hgt.le
      rw [hm1, hm2]; simp
  have hw : MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t)
      2 airyMeasure := by
    have hcont : ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t) (Ici 0) := by
      refine Metric.continuousOn_iff.mpr fun x hx δ hδ ↦ ?_
      by_cases h0 : ‖g‖ = 0
      · exact ⟨1, zero_lt_one, fun y hy _ ↦ by
          rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_of_airyL2 g le_rfl hy) (intervalIntegrable_of_airyL2 g le_rfl hx)]
          have hbd := abs_intervalIntegral_airyL2_le g hx hy
          rw [h0, mul_zero] at hbd; exact hbd.trans_lt hδ⟩
      · have hpos : 0 < ‖g‖ := (norm_nonneg _).lt_of_ne' h0
        refine ⟨(δ / ‖g‖) ^ 2, by positivity, fun y hy hxy ↦ ?_⟩
        rw [Real.dist_eq] at hxy ⊢
        rw [intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_of_airyL2 g le_rfl hy) (intervalIntegrable_of_airyL2 g le_rfl hx)]
        have hsqrt : Real.sqrt |y - x| < δ / ‖g‖ := by
          rw [← Real.sqrt_sq (div_nonneg hδ.le hpos.le)]
          exact Real.sqrt_lt_sqrt (abs_nonneg _) hxy
        exact (abs_intervalIntegral_airyL2_le g hx hy).trans_lt
          ((mul_lt_mul_of_pos_right hsqrt hpos).trans_eq (div_mul_cancel₀ δ hpos.ne'))
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t) airyMeasure := by
      refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      exact (Continuous.continuousOn (by fun_prop)).mul (hcont.mono Ioi_subset_Ici_self)
    have hdom : MemLp (Set.indicator (Ioc (0 : ℝ) b) (fun _ : ℝ ↦ Real.sqrt (1 + b))) 2
        airyMeasure := by
      refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _ (Or.inr ?_)
      rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
      exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc]))
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hxb : x ≤ b
    · rw [Set.indicator_of_mem (show x ∈ Ioc 0 b from ⟨hx, hxb⟩)]
      have h1 : Real.sqrt (1 + x) ≤ Real.sqrt (1 + b) := Real.sqrt_le_sqrt (by linarith)
      have h2 := hbdd x hx.le
      rw [Set.indicator_of_mem (show x ∈ Ioc 0 b from ⟨hx, hxb⟩)] at h2
      calc Real.sqrt (1 + x) * |∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t|
          ≤ Real.sqrt (1 + b) * 1 := mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (1 + b) := mul_one _
    · rw [Set.indicator_of_notMem (by simp [hxb])]
      have h2 := hbdd x hx.le
      rw [Set.indicator_of_notMem (by simp [hxb])] at h2
      have hzero : |∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t| = 0 := le_antisymm h2 (abs_nonneg _)
      rw [hzero, mul_zero]
  refine ⟨mkAiryFormSpace g hw, ?_, ?_, ?_⟩
  · intro x hx
    rw [airyEval_def, airyDeriv_mkAiryFormSpace, hprim x hx, sub_mul]
    have h1 : 0 ≤ max 0 (min x (a + ε) - a) * ε⁻¹ := by positivity
    have h1' : max 0 (min x (a + ε) - a) * ε⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hε, one_mul, max_le_iff]
      exact ⟨hε.le, by linarith [min_le_right x (a + ε)]⟩
    have h2 : 0 ≤ max 0 (min x b - (b - ε)) * ε⁻¹ := by positivity
    have h2le1 : max 0 (min x b - (b - ε)) ≤ max 0 (min x (a + ε) - a) := by
      rcases le_or_gt x (b - ε) with hle | hgt
      · have : min x b - (b - ε) ≤ 0 := by linarith [min_le_left x b]
        rw [max_eq_left this]; exact le_max_left _ _
      · have : min x (a + ε) = a + ε := min_eq_right (by linarith)
        rw [this, show a + ε - a = ε by ring, max_eq_right hε.le]
        exact max_le hε.le (by linarith [min_le_right x b])
    exact ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_right h2le1 (inv_nonneg.mpr hε.le)), by linarith⟩
  · intro x hx
    rw [airyEval_def, airyDeriv_mkAiryFormSpace, hprim x (by linarith [hx.1])]
    have hm1 : min x (a + ε) = a + ε := min_eq_right hx.1
    have hm2 : min x b - (b - ε) ≤ 0 := by linarith [min_le_left x b, hx.2]
    rw [hm1, max_eq_left hm2, show a + ε - a = ε by ring, max_eq_right hε.le,
      sub_zero, mul_inv_cancel₀ hε.ne']
  · intro x hx hnot
    rw [airyEval_def, airyDeriv_mkAiryFormSpace, hprim x hx]
    rcases le_or_gt x a with hle | hgt
    · have hm1 : min x (a + ε) - a ≤ 0 := by linarith [min_le_left x (a + ε)]
      have hm2 : min x b - (b - ε) ≤ 0 := by linarith [min_le_left x b]
      rw [max_eq_left hm1, max_eq_left hm2]; simp
    · have hge : b ≤ x := not_lt.mp fun hlt ↦ hnot ⟨hgt, hlt⟩
      have hm1 : min x (a + ε) = a + ε := min_eq_right (by linarith)
      have hm2 : min x b = b := min_eq_right hge
      rw [hm1, hm2]; simp

/-- `airyFormInclusion` has dense range in `AiryL2`. -/
theorem denseRange_airyFormInclusion : DenseRange airyFormInclusion := by
  -- Show `(range J)ᗮ = ⊥` via trapezoid approximations and Lebesgue differentiation.
  have horth : (LinearMap.range (airyFormInclusion : AiryFormSpace →ₗ[ℝ] AiryL2))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    have hzero_u : ∀ u : AiryFormSpace, ∫ x, h x * airyEval u x ∂airyMeasure = 0 := fun u ↦ by
      have h0 : ⟪airyFormInclusion u, h⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ h).mp hh (airyFormInclusion u) ⟨u, rfl⟩
      rw [L2.inner_def] at h0
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [airyFormInclusion_ae_eq u] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx]
    have hIoo : ∀ a b : ℝ, 0 < a → a < b → ∫ x in Ioo a b, (h : ℝ → ℝ) x = 0 := by
      intro a b ha hab
      let εseq : ℕ → ℝ := fun n ↦ (b - a) / (4 * (n + 1 : ℝ))
      have hε_pos (n : ℕ) : 0 < εseq n := by positivity
      have hgap (n : ℕ) : a + 2 * εseq n < b := by
        have h1 : 2 * εseq n = (b - a) / (2 * (n + 1 : ℝ)) := by
          dsimp only [εseq]; field_simp; ring
        rw [h1]
        have h2 : (b - a) / (2 * (n + 1 : ℝ)) < b - a :=
          div_lt_self (sub_pos.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      choose useq hbd h1 h0 using fun n ↦ exists_trapezoid_in_airyFormSpace ha (hε_pos n) (hgap n)
      have hdom : Integrable (fun x : ℝ ↦ Set.indicator (Ioo a b) (fun y ↦ |(h : ℝ → ℝ) y|) x)
          airyMeasure := by
        change Integrable (Set.indicator (Ioo a b) (fun y ↦ |(h : ℝ → ℝ) y|))
          (volume.restrict (Ioi (0 : ℝ)))
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (fun x (hx : x ∈ Ioo a b) ↦ ha.trans hx.1)]
        exact (integrableOn_Ioc_of_airyL2 h ha.le).norm.mono_measure
          (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
      have htend : Tendsto (fun n ↦ ∫ x, h x * airyEval (useq n) x ∂airyMeasure) atTop
          (𝓝 (∫ x, Set.indicator (Ioo a b) (fun y ↦ h y) x ∂airyMeasure)) := by
        refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hdom (fun n ↦ ?_) ?_
        · refine (Lp.aestronglyMeasurable h).mul ?_
          exact (continuousOn_airyEval (useq n)).aestronglyMeasurable measurableSet_Ici
            |>.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hmem : x ∈ Ioo a b
          · rw [Set.indicator_of_mem hmem]
            have hle1 : |airyEval (useq n) x| ≤ 1 := by
              rw [abs_of_nonneg (hbd n x hx.le).1]; exact (hbd n x hx.le).2
            exact (mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)).trans_eq (mul_one _)
          · rw [Set.indicator_of_notMem hmem, h0 n x hx.le hmem, abs_zero, mul_zero]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
          by_cases hmem : x ∈ Ioo a b
          · rw [Set.indicator_of_mem hmem]
            refine tendsto_const_nhds.congr' ?_
            have hδ : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2)
            obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (4 * min (x - a) (b - x)))
            filter_upwards [eventually_ge_atTop N] with n hn
            have hε_lt : εseq n ≤ min (x - a) (b - x) := by
              have h4 : 0 < 4 * (n + 1 : ℝ) := by positivity
              rw [show εseq n = (b - a) / (4 * (n + 1 : ℝ)) from rfl, div_le_iff₀ h4]
              have hN' : (b - a) / (4 * min (x - a) (b - x)) < (n + 1 : ℝ) :=
                hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
              have h4m : 0 < 4 * min (x - a) (b - x) := by positivity
              have := (div_lt_iff₀ h4m).mp hN'
              linarith
            have hmem_Icc : x ∈ Icc (a + εseq n) (b - εseq n) :=
              ⟨by linarith [hε_lt.trans (min_le_left _ _)],
                by linarith [hε_lt.trans (min_le_right _ _)]⟩
            rw [h1 n x hmem_Icc, mul_one]
          · rw [Set.indicator_of_notMem hmem]
            simp_rw [h0 _ x hx.le hmem, mul_zero]
            exact tendsto_const_nhds
      have hlim0 : ∫ x, Set.indicator (Ioo a b) (fun y ↦ h y) x ∂airyMeasure = 0 := by
        have hconst : (fun n ↦ ∫ x, h x * airyEval (useq n) x ∂airyMeasure) = fun _ ↦ 0 :=
          funext fun n ↦ hzero_u (useq n)
        rw [hconst] at htend
        exact tendsto_nhds_unique htend tendsto_const_nhds
      change ∫ x, Set.indicator (Ioo a b) (fun y ↦ h y) x ∂volume.restrict (Ioi (0 : ℝ)) = 0
        at hlim0
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (fun x (hx : x ∈ Ioo a b) ↦ ha.trans hx.1)] at hlim0
      exact hlim0
    refine airyL2_eq_zero_of_forall_integral_eq_zero h fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    · rw [intervalIntegral.integral_of_le hx]
      have htend : Tendsto (fun n : ℕ ↦ ∫ t in Ioc (x / (n + 2 : ℝ)) x, (h : ℝ → ℝ) t) atTop
          (𝓝 (∫ t in Ioc (0 : ℝ) x, (h : ℝ → ℝ) t)) := by
        have hint : IntegrableOn (h : ℝ → ℝ) (Ioc 0 x) volume :=
          integrableOn_Ioc_of_airyL2 h le_rfl
        have hseq : ∀ n : ℕ, ∫ t in Ioc (x / (n + 2 : ℝ)) x, (h : ℝ → ℝ) t =
            ∫ t in Ioc (0 : ℝ) x, Set.indicator (Ioc (x / (n + 2 : ℝ)) x) (fun y ↦ h y) t := by
          intro n
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr (Ioc_subset_Ioc_left (by positivity))]
        simp_rw [hseq]
        refine tendsto_integral_of_dominated_convergence (fun y ↦ |(h : ℝ → ℝ) y|)
          (fun n ↦ (hint.aestronglyMeasurable.indicator measurableSet_Ioc)) hint.norm
          (fun n ↦ Eventually.of_forall fun y ↦ by
            by_cases hy : y ∈ Ioc (x / (n + 2 : ℝ)) x <;> simp [hy]) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (x / t)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hlt : x / (n + 2 : ℝ) < t := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
          have h1 : x / t < (n + 2 : ℝ) := hN.trans_le (by exact_mod_cast (hn.trans (by omega)))
          have := (div_lt_iff₀ ht.1).mp h1
          linarith
        exact (Set.indicator_of_mem (show t ∈ Ioc (x / (n + 2 : ℝ)) x from ⟨hlt, ht.2⟩) _).symm
      have hzero_seq : ∀ n : ℕ, ∫ t in Ioc (x / (n + 2 : ℝ)) x, (h : ℝ → ℝ) t = 0 := fun n ↦ by
        rw [← restrict_Ioo_eq_restrict_Ioc]
        exact hIoo (x / (n + 2 : ℝ)) x (by positivity)
          (div_lt_self hxpos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      simp_rw [hzero_seq] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
  -- From `(range J)ᗮ = ⊥` deduce `DenseRange J`.
  rw [DenseRange, dense_iff_closure_eq]
  have hcl : (LinearMap.range (airyFormInclusion : AiryFormSpace →ₗ[ℝ] AiryL2)).topologicalClosure =
      ⊤ := by
    have hcl_orth :
        ((LinearMap.range (airyFormInclusion : AiryFormSpace →ₗ[ℝ] AiryL2)).topologicalClosure)ᗮ =
          ⊥ :=
      le_bot_iff.mp ((Submodule.orthogonal_le (Submodule.le_topologicalClosure _)).trans_eq horth)
    rw [← Submodule.orthogonal_orthogonal (Submodule.topologicalClosure _), hcl_orth]
    exact Submodule.eq_top_iff'.mpr fun x ↦
      (Submodule.mem_orthogonal _ x).mpr fun y hy ↦ by
        rw [(Submodule.mem_bot ℝ).mp hy, inner_zero_left]
  have heq : closure (Set.range airyFormInclusion) =
      ((LinearMap.range (airyFormInclusion : AiryFormSpace →ₗ[ℝ] AiryL2)).topologicalClosure :
        Set AiryL2) := rfl
  rw [heq, hcl]; rfl

/-- Finite-rank piecewise-constant approximation of `airyFormInclusion` on `(0, M]` with step
`M / n`. -/
private def airyApproxOp (M n : ℕ) (hM : 0 < M) (hn : 0 < n) : AiryFormSpace →L[ℝ] AiryL2 :=
  ∑ k ∈ Finset.range n,
    (airyEvalCLM (x := (k : ℝ) * M / n) (by positivity)).smulRight
      ((memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℝ) (Or.inr (by
        rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
        exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (by
          simp [Real.volume_Ioc]))))).toLp
        (Set.indicator (Ioc ((k : ℝ) * M / n) (((k + 1 : ℕ) : ℝ) * M / n)) (fun _ ↦ 1)))

private lemma isCompactOperator_airyApproxOp (M n : ℕ) (hM : 0 < M) (hn : 0 < n) :
    IsCompactOperator (airyApproxOp M n hM hn) := by
  have hfin : ((airyApproxOp M n hM hn : AiryFormSpace →L[ℝ] AiryL2) :
      AiryFormSpace →ₗ[ℝ] AiryL2).HasFiniteRange := by
    let vec : ℕ → AiryL2 := fun k ↦
      (memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℝ) (Or.inr (by
        rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
        exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (by
          simp [Real.volume_Ioc]))))).toLp
        (Set.indicator (Ioc ((k : ℝ) * M / n) (((k + 1 : ℕ) : ℝ) * M / n)) (fun _ ↦ 1))
    have hle : LinearMap.range
        ((airyApproxOp M n hM hn : AiryFormSpace →L[ℝ] AiryL2) : AiryFormSpace →ₗ[ℝ] AiryL2) ≤
          Submodule.span ℝ (Set.range (fun k : Fin n ↦ vec k.val)) := by
      rintro _ ⟨u, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, airyApproxOp, FunLike.coe_sum,
        Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩
    have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (fun k : Fin n ↦ vec k.val))) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hfd : FiniteDimensional ℝ
        (LinearMap.range ((airyApproxOp M n hM hn : AiryFormSpace →L[ℝ] AiryL2) :
          AiryFormSpace →ₗ[ℝ] AiryL2)) := Submodule.finiteDimensional_of_le hle
    exact Module.Finite.iff_fg.mp hfd
  exact hfin.isCompactOperator

private lemma norm_sub_airyApproxOp_le (M n : ℕ) (hM : 0 < M) (hn : 0 < n) :
    ‖airyFormInclusion - airyApproxOp M n hM hn‖ ≤
      Real.sqrt ((1 + (M : ℝ))⁻¹ + ((M : ℝ) / n) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  have hsq : ‖(airyFormInclusion - airyApproxOp M n hM hn) u‖ ^ 2 ≤
      ((1 + (M : ℝ))⁻¹ + ((M : ℝ) / n) ^ 2) * ‖u‖ ^ 2 := by
    let δ : ℝ := (M : ℝ) / n
    have hδ : 0 < δ := by positivity
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * M / n
    have ht0 : t 0 = 0 := by simp [t]
    have htn : t n = M := by simp [t, hn.ne']
    have ht_step (k : ℕ) : t (k + 1) - t k = δ := by
      simp only [t, δ, Nat.cast_add, Nat.cast_one]; ring
    have ht_nonneg (k : ℕ) : 0 ≤ t k := by positivity
    -- Represent `(J u - J_{M,n} u)` a.e. as `airyEval u x - stepFn x`.
    let stepFn : ℝ → ℝ := fun x ↦
      ∑ k ∈ Finset.range n, airyEval u (t k) * Set.indicator (Ioc (t k) (t (k + 1))) (fun _ ↦ 1) x
    have hae_approx : (airyApproxOp M n hM hn u : ℝ → ℝ) =ᵐ[airyMeasure] stepFn := by
      let ind (k : ℕ) : AiryL2 :=
        (memLp_indicator_const (μ := airyMeasure) 2 measurableSet_Ioc.nullMeasurableSet
          (1 : ℝ) (Or.inr (by
            rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
            exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (by
              simp [Real.volume_Ioc]))))).toLp
          (Set.indicator (Ioc (t k) (t (k + 1))) (fun _ ↦ 1))
      have hsum : ∀ s : Finset ℕ,
          ((∑ k ∈ s, airyEval u (t k) • ind k : AiryL2) : ℝ → ℝ) =ᵐ[airyMeasure]
          fun x ↦ ∑ k ∈ s, airyEval u (t k) *
            Set.indicator (Ioc (t k) (t (k + 1))) (fun _ ↦ 1) x := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2 airyMeasure] with x hx
          simp only [Finset.sum_empty]
          exact hx
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have h_ind_ae : (ind a : ℝ → ℝ) =ᵐ[airyMeasure]
              Set.indicator (Ioc (t a) (t (a + 1))) (fun _ ↦ 1) := MemLp.coeFn_toLp _
          filter_upwards [Lp.coeFn_add (airyEval u (t a) • ind a)
              (∑ k ∈ s, airyEval u (t k) • ind k),
            Lp.coeFn_smul (airyEval u (t a)) (ind a), h_ind_ae, ih]
            with x hadd hsmul hlp hih
          simp only [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            at hadd hsmul ⊢
          rw [hadd, hsmul, hlp, hih]
      have heq_op : airyApproxOp M n hM hn u = ∑ k ∈ Finset.range n, airyEval u (t k) • ind k := by
        simp only [airyApproxOp, sum_apply,
          ContinuousLinearMap.smulRight_apply, airyEvalCLM_apply, ind, t]
      rw [heq_op]
      exact hsum (Finset.range n)
    have hae_diff : ((airyFormInclusion - airyApproxOp M n hM hn) u : ℝ → ℝ) =ᵐ[airyMeasure]
        fun x ↦ airyEval u x - stepFn x := by
      filter_upwards [Lp.coeFn_sub (airyFormInclusion u) (airyApproxOp M n hM hn u),
        airyFormInclusion_ae_eq u, hae_approx] with x hsub h1 h2
      simp only [sub_apply, Pi.sub_apply] at hsub ⊢
      rw [hsub, h1, h2]
    have hnorm_sq : ‖(airyFormInclusion - airyApproxOp M n hM hn) u‖ ^ 2 =
        ∫ x, (airyEval u x - stepFn x) ^ 2 ∂airyMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae_diff] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, sq]
    rw [hnorm_sq]
    have hint_diff : Integrable (fun x ↦ (airyEval u x - stepFn x) ^ 2) airyMeasure := by
      have hmem : MemLp (fun x ↦ airyEval u x - stepFn x) 2 airyMeasure :=
        (Lp.memLp ((airyFormInclusion - airyApproxOp M n hM hn) u)).ae_eq hae_diff
      exact hmem.integrable_sq
    -- Split `(0, ∞)` into `(0, M]` and `(M, ∞)`.
    have hsplit : ∫ x, (airyEval u x - stepFn x) ^ 2 ∂airyMeasure =
        (∫ x in Ioc (0 : ℝ) M, (airyEval u x - stepFn x) ^ 2) +
          ∫ x in Ioi (M : ℝ), (airyEval u x - stepFn x) ^ 2 := by
      have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) M ∪ Ioi (M : ℝ) := by
        ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
        exact ⟨fun hx ↦ (le_or_gt x M).imp (fun h ↦ ⟨hx, h⟩) id,
          fun h ↦ h.elim And.left (lt_trans (Nat.cast_pos.mpr hM))⟩
      have hdisj : Disjoint (Ioc (0 : ℝ) M) (Ioi (M : ℝ)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.2 hx2
      rw [airyMeasure_def, hunion, setIntegral_union hdisj measurableSet_Ioi
        (hint_diff.mono_measure
          (Measure.restrict_mono (by rw [hunion]; exact subset_union_left) le_rfl))
        (hint_diff.mono_measure
          (Measure.restrict_mono (by rw [hunion]; exact subset_union_right) le_rfl))]
    rw [hsplit]
    -- Part 1: Tail on `(M, ∞)` is bounded by `(1 + M)⁻¹ * ‖airyWeight u‖²`.
    have htail : ∫ x in Ioi (M : ℝ), (airyEval u x - stepFn x) ^ 2 ≤
        (1 + (M : ℝ))⁻¹ * ‖airyWeight u‖ ^ 2 := by
      have hstep0 : ∀ x ∈ Ioi (M : ℝ), stepFn x = 0 := fun x hx ↦ by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_le : t (k + 1) ≤ M := by
          have hk' : k + 1 ≤ n := Finset.mem_range.mp hk
          rw [← htn]; simp only [t]
          gcongr
        rw [Set.indicator_of_notMem (fun (hmem : x ∈ Ioc (t k) (t (k + 1))) ↦
          not_lt.mpr (hmem.2.trans hk_le) hx), mul_zero]
      have htail_eq : ∫ x in Ioi (M : ℝ), (airyEval u x - stepFn x) ^ 2 =
          ∫ x in Ioi (M : ℝ), airyEval u x ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hstep0 x hx, sub_zero]
      rw [htail_eq]
      have hw_sq : ‖airyWeight u‖ ^ 2 = ∫ x, (airyWeight u x) ^ 2 ∂airyMeasure := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
      have h1M_pos : 0 < 1 + (M : ℝ) := by positivity
      calc ∫ x in Ioi (M : ℝ), airyEval u x ^ 2
          ≤ ∫ x in Ioi (M : ℝ), (1 + (M : ℝ))⁻¹ * (airyWeight u x) ^ 2 := by
            refine setIntegral_mono_ae_restrict ?_ ?_ ?_
            · have hint1 := hint_diff.mono_measure (Measure.restrict_mono
                (Ioi_subset_Ioi (Nat.cast_nonneg M)) le_rfl)
              refine hint1.congr ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
              rw [hstep0 x hx, sub_zero]
            · exact ((Lp.memLp (airyWeight u)).integrable_sq.mono_measure
                (Measure.restrict_mono (Ioi_subset_Ioi (Nat.cast_nonneg M)) le_rfl)).const_mul _
            · have haew := ae_restrict_of_ae_restrict_of_subset
                (Ioi_subset_Ioi (Nat.cast_nonneg M)) (airyWeight_ae_eq u)
              filter_upwards [haew, ae_restrict_mem measurableSet_Ioi] with x hwx (hx : (M : ℝ) < x)
              rw [hwx, mul_pow, Real.sq_sqrt (by linarith)]
              have hle : (1 + (M : ℝ))⁻¹ * (1 + x) ≥ 1 := by
                rw [ge_iff_le, one_le_inv_mul₀ h1M_pos]; linarith
              nlinarith [sq_nonneg (airyEval u x)]
        _ = (1 + (M : ℝ))⁻¹ * ∫ x in Ioi (M : ℝ), (airyWeight u x) ^ 2 := integral_const_mul _ _
        _ ≤ (1 + (M : ℝ))⁻¹ * ∫ x, (airyWeight u x) ^ 2 ∂airyMeasure := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            change ∫ x in Ioi (M : ℝ), (airyWeight u x) ^ 2 ≤
              ∫ x in Ioi (0 : ℝ), (airyWeight u x) ^ 2
            exact setIntegral_mono_set (Lp.memLp (airyWeight u)).integrable_sq
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall (Ioi_subset_Ioi (Nat.cast_nonneg M)))
        _ = (1 + (M : ℝ))⁻¹ * ‖airyWeight u‖ ^ 2 := by rw [hw_sq]
    -- Part 2: Discretization error on `(0, M]` is bounded by `δ² * ‖airyDeriv u‖²`.
    have hbody : ∫ x in Ioc (0 : ℝ) M, (airyEval u x - stepFn x) ^ 2 ≤
        δ ^ 2 * ‖airyDeriv u‖ ^ 2 := by
      -- Express `(0, M]` as disjoint union of `(t k, t (k + 1)]` for `k < n`.
      have hpart : ∀ m : ℕ, m ≤ n →
          ∫ x in Ioc (0 : ℝ) (t m), (airyEval u x - stepFn x) ^ 2 =
            ∑ k ∈ Finset.range m, ∫ x in Ioc (t k) (t (k + 1)), (airyEval u x - stepFn x) ^ 2 := by
        intro m hm
        induction m with
        | zero => simp [ht0]
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
          have hunion : Ioc (0 : ℝ) (t (m + 1)) = Ioc (0 : ℝ) (t m) ∪ Ioc (t m) (t (m + 1)) :=
            (Ioc_union_Ioc_eq_Ioc (ht_nonneg m) (by linarith [ht_step m])).symm
          have hdisj : Disjoint (Ioc (0 : ℝ) (t m)) (Ioc (t m) (t (m + 1))) :=
            Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1.2 h2.1
          rw [hunion, setIntegral_union hdisj measurableSet_Ioc
            (hint_diff.mono_measure
              (Measure.restrict_mono (fun x (hx : x ∈ Ioc (0 : ℝ) (t m)) ↦ hx.1) le_rfl))
            (hint_diff.mono_measure
              (Measure.restrict_mono (fun x (hx : x ∈ Ioc (t m) (t (m + 1))) ↦
                lt_of_le_of_lt (ht_nonneg m) hx.1) le_rfl))]
      rw [← htn, hpart n le_rfl]
      have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
          ∫ x in Ioc (t k) (t (k + 1)), (airyEval u x - stepFn x) ^ 2 ≤
            δ ^ 2 * ∫ s in Ioc (t k) (t (k + 1)), (airyDeriv u s) ^ 2 := by
        have hstep_on : ∀ x ∈ Ioc (t k) (t (k + 1)), stepFn x = airyEval u (t k) := fun x hx ↦ by
          dsimp only [stepFn]
          rw [Finset.sum_eq_single k]
          · rw [Set.indicator_of_mem hx, mul_one]
          · intro j _ hjk
            have hnot : x ∉ Ioc (t j) (t (j + 1)) := by
              intro hj
              rcases lt_or_gt_of_ne hjk with hlt | hgt
              · have : t (j + 1) ≤ t k := by
                  simp only [t]; gcongr; exact_mod_cast hlt
                linarith [hx.1, hj.2]
              · have : t (k + 1) ≤ t j := by
                  simp only [t]; gcongr; exact_mod_cast hgt
                linarith [hx.2, hj.1]
            rw [Set.indicator_of_notMem hnot, mul_zero]
          · intro hnot; exact (hnot hk).elim
        have heq_int : ∫ x in Ioc (t k) (t (k + 1)), (airyEval u x - stepFn x) ^ 2 =
            ∫ x in Ioc (t k) (t (k + 1)), (airyEval u x - airyEval u (t k)) ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [hstep_on x hx]
        rw [heq_int]
        have hpoint (x : ℝ) (hx : x ∈ Ioc (t k) (t (k + 1))) :
            (airyEval u x - airyEval u (t k)) ^ 2 ≤
              δ * ∫ s in Ioc (t k) (t (k + 1)), (airyDeriv u s) ^ 2 := by
          have hsub : airyEval u x - airyEval u (t k) =
              ∫ s in Ioc (t k) x, (airyDeriv u : ℝ → ℝ) s := by
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_of_airyL2 (airyDeriv u) le_rfl (ht_nonneg k))
              (intervalIntegrable_of_airyL2 (airyDeriv u) (ht_nonneg k)
                (lt_of_le_of_lt (ht_nonneg k) hx.1).le)
            rw [airyEval_def, airyEval_def, ← hadj, add_sub_cancel_left,
              intervalIntegral.integral_of_le hx.1.le]
          rw [hsub]
          -- Cauchy-Schwarz on `Ioc (t k) x`: `(∫ 1 * g)² ≤ (x - t k) * ∫ g²`.
          have hint_g : IntegrableOn (airyDeriv u : ℝ → ℝ) (Ioc (t k) x) volume :=
            integrableOn_Ioc_of_airyL2 (airyDeriv u) (ht_nonneg k)
          have hint_g2 : IntegrableOn (fun s ↦ (airyDeriv u s) ^ 2) (Ioc (t k) x) volume :=
            (Lp.memLp (airyDeriv u)).integrable_sq.mono_measure
              (Measure.restrict_mono (fun s (hs : s ∈ Ioc (t k) x) ↦
                lt_of_le_of_lt (ht_nonneg k) hs.1) le_rfl)
          have hcs : (∫ s in Ioc (t k) x, (airyDeriv u s)) ^ 2 ≤
              (x - t k) * ∫ s in Ioc (t k) x, (airyDeriv u s) ^ 2 := by
            -- Apply `mul_self_nonneg` integrated: `∫ (g - c)² ≥ 0` with `c = (∫ g)/(x - t k)`.
            have hlen : 0 < x - t k := sub_pos.mpr hx.1
            let c := (∫ s in Ioc (t k) x, (airyDeriv u s)) / (x - t k)
            have hnonneg : 0 ≤ ∫ s in Ioc (t k) x, ((airyDeriv u s) - c) ^ 2 :=
              setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
            have hexp : ∫ s in Ioc (t k) x, ((airyDeriv u s) - c) ^ 2 =
                (∫ s in Ioc (t k) x, (airyDeriv u s) ^ 2) -
                  2 * c * (∫ s in Ioc (t k) x, (airyDeriv u s)) + c ^ 2 * (x - t k) := by
              have h1 : ∀ s, ((airyDeriv u s) - c) ^ 2 =
                  ((airyDeriv u s) ^ 2 - (2 * c) * (airyDeriv u s)) + c ^ 2 := fun _ ↦ by ring
              simp_rw [h1]
              have hc_int : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Ioc (t k) x) volume :=
                integrableOn_const (hs := by simp [Real.volume_Ioc])
              have hsub_int : IntegrableOn
                  (fun s ↦ (airyDeriv u s) ^ 2 - (2 * c) * (airyDeriv u s)) (Ioc (t k) x) volume :=
                hint_g2.sub (hint_g.const_mul (2 * c))
              rw [integral_add hsub_int hc_int,
                integral_sub hint_g2 (hint_g.const_mul (2 * c)),
                integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def,
                Real.volume_Ioc, ENNReal.toReal_ofReal hlen.le, mul_comm (x - t k)]
            rw [hexp] at hnonneg
            have hc_val : c * (x - t k) = ∫ s in Ioc (t k) x, (airyDeriv u s) :=
              div_mul_cancel₀ _ hlen.ne'
            nlinarith [sq_nonneg c]
          have hmono_int : ∫ s in Ioc (t k) x, (airyDeriv u s) ^ 2 ≤
              ∫ s in Ioc (t k) (t (k + 1)), (airyDeriv u s) ^ 2 := by
            refine setIntegral_mono_set
              ((Lp.memLp (airyDeriv u)).integrable_sq.mono_measure
                (Measure.restrict_mono (fun s (hs : s ∈ Ioc (t k) (t (k + 1))) ↦
                  lt_of_le_of_lt (ht_nonneg k) hs.1) le_rfl))
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall (Ioc_subset_Ioc_right hx.2))
          have hlen_le : x - t k ≤ δ := by linarith [hx.2, ht_step k]
          calc (∫ s in Ioc (t k) x, (airyDeriv u s)) ^ 2
              ≤ (x - t k) * ∫ s in Ioc (t k) x, (airyDeriv u s) ^ 2 := hcs
            _ ≤ δ * ∫ s in Ioc (t k) (t (k + 1)), (airyDeriv u s) ^ 2 :=
                mul_le_mul hlen_le hmono_int
                  (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _) hδ.le
        calc ∫ x in Ioc (t k) (t (k + 1)), (airyEval u x - airyEval u (t k)) ^ 2
            ≤ ∫ _ in Ioc (t k) (t (k + 1)),
                (δ * ∫ s in Ioc (t k) (t (k + 1)), (airyDeriv u s) ^ 2) := by
              refine setIntegral_mono_on ?_ (integrableOn_const (hs := by simp [Real.volume_Ioc]))
                measurableSet_Ioc hpoint
              exact (hint_diff.mono_measure (Measure.restrict_mono
                (fun x (hx : x ∈ Ioc (t k) (t (k + 1))) ↦
                  lt_of_le_of_lt (ht_nonneg k) hx.1) le_rfl)).congr
                (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
                    rw [hstep_on x hx])
          _ = δ ^ 2 * ∫ s in Ioc (t k) (t (k + 1)), (airyDeriv u s) ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, ht_step k,
                ENNReal.toReal_ofReal hδ.le]; ring
      calc ∑ k ∈ Finset.range n, ∫ x in Ioc (t k) (t (k + 1)), (airyEval u x - stepFn x) ^ 2
          ≤ ∑ k ∈ Finset.range n, δ ^ 2 * ∫ s in Ioc (t k) (t (k + 1)), (airyDeriv u s) ^ 2 :=
            Finset.sum_le_sum hterm
        _ = δ ^ 2 * ∑ k ∈ Finset.range n, ∫ s in Ioc (t k) (t (k + 1)), (airyDeriv u s) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = δ ^ 2 * ∫ s in Ioc (0 : ℝ) M, (airyDeriv u s) ^ 2 := by
            congr 1
            have hpart_d : ∀ m : ℕ,
                ∫ s in Ioc (0 : ℝ) (t m), (airyDeriv u s) ^ 2 =
                  ∑ k ∈ Finset.range m, ∫ s in Ioc (t k) (t (k + 1)), (airyDeriv u s) ^ 2 := by
              intro m
              induction m with
              | zero => simp [ht0]
              | succ m ih =>
                rw [Finset.sum_range_succ, ← ih]
                have hunion : Ioc (0 : ℝ) (t (m + 1)) =
                    Ioc (0 : ℝ) (t m) ∪ Ioc (t m) (t (m + 1)) :=
                  (Ioc_union_Ioc_eq_Ioc (ht_nonneg m) (by linarith [ht_step m])).symm
                have hdisj : Disjoint (Ioc (0 : ℝ) (t m)) (Ioc (t m) (t (m + 1))) :=
                  Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1.2 h2.1
                rw [hunion, setIntegral_union hdisj measurableSet_Ioc
                  ((Lp.memLp (airyDeriv u)).integrable_sq.mono_measure
                    (Measure.restrict_mono
                      (fun x (hx : x ∈ Ioc (0 : ℝ) (t m)) ↦ hx.1) le_rfl))
                  ((Lp.memLp (airyDeriv u)).integrable_sq.mono_measure
                    (Measure.restrict_mono (fun x (hx : x ∈ Ioc (t m) (t (m + 1))) ↦
                      lt_of_le_of_lt (ht_nonneg m) hx.1) le_rfl))]
            rw [← htn, hpart_d n]
        _ ≤ δ ^ 2 * ‖airyDeriv u‖ ^ 2 := by
            gcongr
            have hd_sq : ‖airyDeriv u‖ ^ 2 = ∫ s, (airyDeriv u s) ^ 2 ∂airyMeasure := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              refine integral_congr_ae (Eventually.of_forall fun _ ↦ by
                dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
            rw [hd_sq]
            change ∫ s in Ioc (0 : ℝ) M, (airyDeriv u s) ^ 2 ≤
              ∫ s in Ioi (0 : ℝ), (airyDeriv u s) ^ 2
            exact setIntegral_mono_set (Lp.memLp (airyDeriv u)).integrable_sq
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall fun x hx ↦ hx.1)
    have hnorm_u := airyFormSpace_norm_sq_eq u
    have h1 : (1 + (M : ℝ))⁻¹ * ‖airyWeight u‖ ^ 2 ≤ (1 + (M : ℝ))⁻¹ * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (airyDeriv u)]) (by positivity)
    have h2 : δ ^ 2 * ‖airyDeriv u‖ ^ 2 ≤ δ ^ 2 * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (airyWeight u)]) (sq_nonneg δ)
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg u)] at hsqrt
  exact hsqrt

/-- **Rellich compactness**: the inclusion `airyFormInclusion : AiryFormSpace →L[ℝ] AiryL2` is a
compact operator. -/
theorem isCompactOperator_airyFormInclusion : IsCompactOperator airyFormInclusion := by
  let seq : ℕ → AiryFormSpace →L[ℝ] AiryL2 := fun m ↦
    airyApproxOp (m + 1) ((m + 1) ^ 2) (Nat.succ_pos m) (by positivity)
  have htend : Tendsto seq atTop (𝓝 airyFormInclusion) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε ^ 2)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hbd := norm_sub_airyApproxOp_le (m + 1) ((m + 1) ^ 2) (Nat.succ_pos m) (by positivity)
    have hM1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    have hfrac : (((m + 1 : ℕ) : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ)) ^ 2 =
        (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      push_cast; field_simp
    have hbound : (1 + ((m + 1 : ℕ) : ℝ))⁻¹ + (((m + 1 : ℕ) : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ)) ^ 2 <
        ε ^ 2 := by
      rw [hfrac]
      have hm1 : 2 / ε ^ 2 < ((m + 1 : ℕ) : ℝ) :=
        hN.trans_le (by exact_mod_cast (hm.trans (Nat.le_succ m)))
      have hpos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
      have h1 : (1 + ((m + 1 : ℕ) : ℝ))⁻¹ < ε ^ 2 / 2 := by
        rw [inv_lt_comm₀ (by positivity) (by positivity)]
        have : 2 / ε ^ 2 < 1 + ((m + 1 : ℕ) : ℝ) := by linarith
        simpa [one_div, inv_div] using this
      have h2 : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ < ε ^ 2 / 2 := by
        rw [inv_lt_comm₀ (by positivity) (by positivity)]
        have hsq_ge : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have : 2 / ε ^ 2 < ((m + 1 : ℕ) : ℝ) ^ 2 := hm1.trans_le hsq_ge
        simpa [one_div, inv_div] using this
      linarith
    calc ‖airyFormInclusion - seq m‖
        ≤ Real.sqrt ((1 + ((m + 1 : ℕ) : ℝ))⁻¹ +
            (((m + 1 : ℕ) : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ)) ^ 2) := hbd
      _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) hbound
      _ = ε := Real.sqrt_sq hε.le
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall fun m ↦
    isCompactOperator_airyApproxOp (m + 1) ((m + 1) ^ 2) (Nat.succ_pos m) (by positivity))


end ProbabilityTheory
