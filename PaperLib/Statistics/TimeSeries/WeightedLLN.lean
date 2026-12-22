module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Martingale.Convergence

/-!
# Decreasing-Filtration $L^2$ Convergence and 1D Weighted $L^1$ Law of Large Numbers

This module develops probability and time-series infrastructure for:

1. Decreasing-filtration $L^2$ conditional expectation convergence
   (`ProbabilityTheory.tendsto_integral_sq_condExp_iInf`).
2. Two-sided strictly stationary real processes (`ProbabilityTheory.IsTwoSidedStationary`),
   past and remote-past $\sigma$-algebras (`ProbabilityTheory.pastSigmaInt`,
   `ProbabilityTheory.pastTailSigma`), finite martingale-difference orthogonality
   (`ProbabilityTheory.integral_sq_sum_fin_martingaleDiff`), shift invariance of remote-past
   conditional expectation constancy (`ProbabilityTheory.condExp_pastTailSigma_const_shift`),
   and a 1D weighted $L^1$ law of large numbers
   (`ProbabilityTheory.tendsto_integral_abs_weighted_sum_of_condExp_tail_eq`).

## Main declarations

- `ProbabilityTheory.tendsto_integral_sq_condExp_iInf`: second-moment integral form of $L^2$
  convergence of conditional expectations along an antitone sequence of sub-$\sigma$-algebras to
  the intersection $\sigma$-algebra.
- `ProbabilityTheory.IsTwoSidedStationary`, `ProbabilityTheory.pastSigmaInt`,
  `ProbabilityTheory.pastTailSigma`: two-sided strict stationarity and past/tail filtrations.
- `ProbabilityTheory.condExp_pastTailSigma_const_shift`: shift invariance of remote-past
  conditional expectation constancy for two-sided strictly stationary processes.
- `ProbabilityTheory.tendsto_integral_abs_weighted_sum_of_condExp_tail_eq`: 1D weighted $L^1$
  law of large numbers for adapted strictly stationary sequences with constant remote-past
  conditional expectation.

## References

* Yifu Tang, Claudia Kirch, Jeong Eun Lee, Renate Meyer, *Posterior consistency for the spectral
  density of non-Gaussian stationary time series*, arXiv:2103.01357 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Section 1: Decreasing-Filtration $L^2$ Conditional Expectation Convergence -/

section DecreasingCondExpL2

private lemma integral_sq_eq_eLpNorm_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, (f ω) ^ 2 ∂P = ((eLpNorm f 2 P).toReal) ^ 2 := by
  rw [← Lp.norm_toLp f hf, hf.norm_toLp_sq]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs]

/-- Second-moment integral form of decreasing-filtration $L^2$ conditional expectation
convergence: `∫ ω, (condExp (G m) P f ω - condExp (⨅ k, G k) P f ω) ^ 2 ∂P → 0` as `m → ∞`. -/
theorem tendsto_integral_sq_condExp_iInf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : ℕ → MeasurableSpace Ω) (hG_le : ∀ m, G m ≤ mΩ) (hG_anti : Antitone G)
    (f : Ω → ℝ) (hf : MemLp f 2 P) :
    Tendsto (fun m : ℕ ↦
      ∫ ω, (condExp (G m) P f ω - condExp (⨅ k, G k) P f ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hLp : Tendsto (fun m : ℕ ↦
      ((eLpNorm (fun ω ↦ condExp (G m) P f ω - condExp (⨅ k, G k) P f ω) 2 P).toReal) ^ 2)
      atTop (𝓝 0) := by
    have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (hf.tendsto_eLpNorm_condExp_iInf hG_anti (hG_le 0) one_le_two (by norm_num))
    simpa only [Function.comp_def, Pi.sub_def, ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] using h1.pow 2
  refine hLp.congr fun m ↦ (integral_sq_eq_eLpNorm_sq ?_).symm
  exact (hf.condExp one_le_two).sub (hf.condExp one_le_two)

end DecreasingCondExpL2

/-! ### Section 2: Two-Sided Stationary Processes and 1D Weighted $L^1$ LLN -/

section StationaryAndWeightedLLN

section StationaryDef

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A two-sided stochastic process `X : ℤ → Ω → α` is *strictly stationary* under `P` if every
coordinate `X k` is measurable and every integer time shift `s ↦ X (s + k)` preserves the path
distribution on `ℤ → α`. -/
def IsTwoSidedStationary (X : ℤ → Ω → α) (P : Measure Ω) : Prop :=
  (∀ k : ℤ, Measurable (X k)) ∧
    ∀ k : ℤ, P.map (fun ω s ↦ X (s + k) ω) = P.map (fun ω s ↦ X s ω)

/-- Definitional expansion of `IsTwoSidedStationary`. -/
lemma isTwoSidedStationary_def (X : ℤ → Ω → α) (P : Measure Ω) :
    IsTwoSidedStationary X P =
      ((∀ k : ℤ, Measurable (X k)) ∧
        ∀ k : ℤ, P.map (fun ω s ↦ X (s + k) ω) = P.map (fun ω s ↦ X s ω)) := rfl

/-- Characterization of `IsTwoSidedStationary`. -/
@[simp, grind =]
lemma isTwoSidedStationary_iff {X : ℤ → Ω → α} {P : Measure Ω} :
    IsTwoSidedStationary X P ↔
      (∀ k : ℤ, Measurable (X k)) ∧
        ∀ k : ℤ, P.map (fun ω s ↦ X (s + k) ω) = P.map (fun ω s ↦ X s ω) := Iff.rfl

lemma IsTwoSidedStationary.measurable {X : ℤ → Ω → α} {P : Measure Ω}
    (hX : IsTwoSidedStationary X P) (k : ℤ) : Measurable (X k) := hX.1 k

lemma IsTwoSidedStationary.measurable_path {X : ℤ → Ω → α} {P : Measure Ω}
    (hX : IsTwoSidedStationary X P) : Measurable (fun ω s ↦ X s ω) :=
  Measurable.of_eval hX.1

lemma IsTwoSidedStationary.map_shift_eq {X : ℤ → Ω → α} {P : Measure Ω}
    (hX : IsTwoSidedStationary X P) (k : ℤ) :
    P.map (fun ω s ↦ X (s + k) ω) = P.map (fun ω s ↦ X s ω) := hX.2 k

lemma IsTwoSidedStationary.identDistrib_shift {X : ℤ → Ω → α} {P : Measure Ω}
    (hX : IsTwoSidedStationary X P) (k : ℤ) :
    IdentDistrib (fun ω s ↦ X (s + k) ω) (fun ω s ↦ X s ω) P P :=
  ⟨(Measurable.of_eval fun s ↦ hX.1 (s + k)).aemeasurable,
    hX.measurable_path.aemeasurable, hX.2 k⟩

lemma IsTwoSidedStationary.identDistrib_coord {X : ℤ → Ω → α} {P : Measure Ω}
    (hX : IsTwoSidedStationary X P) (k : ℤ) : IdentDistrib (X k) (X 0) P P := by
  simpa only [Function.comp_def, zero_add] using
    (hX.identDistrib_shift k).comp (measurable_pi_apply (0 : ℤ))

lemma IsTwoSidedStationary.memLp_iff {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [BorelSpace E] {X : ℤ → Ω → E} {P : Measure Ω}
    (hX : IsTwoSidedStationary X P) (k : ℤ) (p : ℝ≥0∞) :
    MemLp (X k) p P ↔ MemLp (X 0) p P := (hX.identDistrib_coord k).memLp_iff

lemma IsTwoSidedStationary.integrable_iff {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] {X : ℤ → Ω → E} {P : Measure Ω}
    (hX : IsTwoSidedStationary X P) (k : ℤ) :
    Integrable (X k) P ↔ Integrable (X 0) P := (hX.identDistrib_coord k).integrable_iff

lemma IsTwoSidedStationary.integral_eq {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] {X : ℤ → Ω → E} {P : Measure Ω}
    (hX : IsTwoSidedStationary X P) (k : ℤ) :
    ∫ ω, X k ω ∂P = ∫ ω, X 0 ω ∂P := (hX.identDistrib_coord k).integral_eq

end StationaryDef

section PastTailSigma

/-- Past $\sigma$-algebra generated by coordinates `{i : ℤ // i ≤ k}` of `X : ℤ → Ω → ℝ`. -/
@[implicit_reducible]
def pastSigmaInt {Ω : Type*} (X : ℤ → Ω → ℝ) (k : ℤ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (s : {i : ℤ // i ≤ k}) ↦ X s.val ω) inferInstance

/-- Definitional expansion of `pastSigmaInt`. -/
lemma pastSigmaInt_def {Ω : Type*} (X : ℤ → Ω → ℝ) (k : ℤ) :
    pastSigmaInt X k =
      MeasurableSpace.comap (fun ω (s : {i : ℤ // i ≤ k}) ↦ X s.val ω) inferInstance := rfl

/-- Monotonicity of `pastSigmaInt` in the time index `k : ℤ`. -/
theorem pastSigmaInt_mono {Ω : Type*} (X : ℤ → Ω → ℝ) : Monotone (pastSigmaInt X) := by
  intro a b hab
  have hres : Measurable
      (fun (f : {i : ℤ // i ≤ b} → ℝ) (s : {i : ℤ // i ≤ a}) ↦ f ⟨s.val, s.property.trans hab⟩) :=
    Measurable.of_eval fun s ↦ measurable_pi_apply (⟨s.val, s.property.trans hab⟩ : {i : ℤ // i ≤
      b})
  rw [pastSigmaInt_def, pastSigmaInt_def,
    show (fun ω (s : {i : ℤ // i ≤ a}) ↦ X s.val ω) =
      (fun (f : {i : ℤ // i ≤ b} → ℝ) (s : {i : ℤ // i ≤ a}) ↦ f ⟨s.val, s.property.trans hab⟩) ∘
        (fun ω (s : {i : ℤ // i ≤ b}) ↦ X s.val ω) from rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hres.comap_le

/-- Every `pastSigmaInt X k` is a sub-$\sigma$-algebra of the ambient measurable space when
coordinates are measurable. -/
theorem pastSigmaInt_le {Ω : Type*} (mΩ : MeasurableSpace Ω) (X : ℤ → Ω → ℝ)
    (hX : ∀ k : ℤ, @Measurable Ω ℝ mΩ _ (X k)) (k : ℤ) : pastSigmaInt X k ≤ mΩ :=
  Measurable.comap_le (Measurable.of_eval fun s ↦ hX s.val)

/-- Coordinate `X j` is measurable with respect to `pastSigmaInt X k` whenever `j ≤ k`. -/
theorem measurable_pastSigmaInt_of_le {Ω : Type*} (X : ℤ → Ω → ℝ) {j k : ℤ} (hjk : j ≤ k) :
    Measurable[pastSigmaInt X k] (X j) :=
  (measurable_pi_apply (⟨j, hjk⟩ : {i : ℤ // i ≤ k})).comp
    (Measurable.of_comap_le (m₁ := pastSigmaInt X k) le_rfl)

/-- Remote-past tail $\sigma$-algebra `⨅ k : ℤ, pastSigmaInt X k`. -/
@[implicit_reducible]
def pastTailSigma {Ω : Type*} (X : ℤ → Ω → ℝ) : MeasurableSpace Ω :=
  ⨅ k : ℤ, pastSigmaInt X k

/-- Definitional expansion of `pastTailSigma`. -/
lemma pastTailSigma_def {Ω : Type*} (X : ℤ → Ω → ℝ) :
    pastTailSigma X = ⨅ k : ℤ, pastSigmaInt X k := rfl

theorem pastTailSigma_le_pastSigmaInt {Ω : Type*} (X : ℤ → Ω → ℝ) (k : ℤ) :
    pastTailSigma X ≤ pastSigmaInt X k := iInf_le (pastSigmaInt X) k

theorem pastTailSigma_le {Ω : Type*} (mΩ : MeasurableSpace Ω) (X : ℤ → Ω → ℝ)
    (hX : ∀ k : ℤ, @Measurable Ω ℝ mΩ _ (X k)) : pastTailSigma X ≤ mΩ :=
  (pastTailSigma_le_pastSigmaInt X 0).trans (pastSigmaInt_le mΩ X hX 0)

/-- The remote-past tail $\sigma$-algebra equals the intersection over `k - N` for `N : ℕ`. -/
theorem pastTailSigma_eq_iInf_sub {Ω : Type*} (V : ℤ → Ω → ℝ) (k : ℤ) :
    (⨅ N : ℕ, pastSigmaInt V (k - N)) = pastTailSigma V := by
  refine le_antisymm (le_iInf fun j ↦ ?_) (le_iInf fun N ↦ pastTailSigma_le_pastSigmaInt V (k - N))
  obtain ⟨N, hN⟩ := exists_nat_ge (k - j)
  exact (iInf_le (fun N : ℕ ↦ pastSigmaInt V (k - N)) N).trans (pastSigmaInt_mono V (by omega))

end PastTailSigma

section WeightedLLNHelpers

/-- Symmetric hard truncation `if |x| ≤ R then x else 0` at threshold `R : ℝ`. -/
private noncomputable def truncLevel (R x : ℝ) : ℝ := if |x| ≤ R then x else 0

private lemma measurable_truncLevel (R : ℝ) : Measurable (truncLevel R) :=
  measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const

private lemma abs_truncLevel_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |truncLevel R x| ≤ R := by
  by_cases hx : |x| ≤ R <;> simp [truncLevel, hx, hR]

private lemma abs_sub_truncLevel_le (R x : ℝ) : |x - truncLevel R x| ≤ |x| := by
  by_cases hx : |x| ≤ R <;> simp [truncLevel, hx]

private lemma tendsto_truncLevel_atTop (x : ℝ) :
    Tendsto (fun R : ℕ ↦ |x - truncLevel (R : ℝ) x|) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  exact tendsto_atTop_of_eventually_const (i₀ := N) fun R hR ↦ by
    simp [truncLevel, hN.trans (Nat.cast_le.mpr hR)]

private lemma isTwoSidedStationary_truncLevel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V : ℤ → Ω → ℝ} (hV : IsTwoSidedStationary V P) (R : ℝ) :
    IsTwoSidedStationary (fun k ω ↦ truncLevel R (V k ω)) P := by
  refine ⟨fun k ↦ (measurable_truncLevel R).comp (hV.1 k), fun k ↦ ?_⟩
  have hΦ : Measurable (fun (x : ℤ → ℝ) s ↦ truncLevel R (x s)) :=
    Measurable.of_eval fun s ↦ (measurable_truncLevel R).comp (measurable_pi_apply s)
  rw [show (fun ω s ↦ truncLevel R (V (s + k) ω)) =
      (fun (x : ℤ → ℝ) s ↦ truncLevel R (x s)) ∘ (fun ω s ↦ V (s + k) ω) from rfl,
    show (fun ω s ↦ truncLevel R (V s ω)) =
      (fun (x : ℤ → ℝ) s ↦ truncLevel R (x s)) ∘ (fun ω s ↦ V s ω) from rfl,
    ← Measure.map_map hΦ (Measurable.of_eval fun s ↦ hV.1 (s + k)),
    ← Measure.map_map hΦ hV.measurable_path, hV.2 k]

private lemma pastSigmaInt_le_of_adapted {Ω : Type*} {X V : ℤ → Ω → ℝ}
    (hV : ∀ k : ℤ, Measurable[pastSigmaInt X k] (V k)) (k : ℤ) :
    pastSigmaInt V k ≤ pastSigmaInt X k := by
  let _ : MeasurableSpace Ω := pastSigmaInt X k
  exact Measurable.comap_le
    (Measurable.of_eval fun s ↦ (hV s.val).mono (pastSigmaInt_mono X s.property) le_rfl)

private lemma pastTailSigma_le_of_adapted {Ω : Type*} {X V : ℤ → Ω → ℝ}
    (hV : ∀ k : ℤ, Measurable[pastSigmaInt X k] (V k)) :
    pastTailSigma V ≤ pastTailSigma X := iInf_mono (pastSigmaInt_le_of_adapted hV)

private lemma comap_equiv_eq_map_symm {α β : Type*} (e : α ≃ β) (m : MeasurableSpace β) :
    MeasurableSpace.comap e m = MeasurableSpace.map e.symm m := by
  ext s
  simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.map_def]
  exact ⟨fun ⟨t, ht, h⟩ ↦ by subst h; simpa using ht,
    fun hs ↦ ⟨e.symm ⁻¹' s, hs, by ext x; simp⟩⟩

/-- Pullback of conditional expectation along a measurable map `π : Ω → Ω'`. -/
theorem condExp_comap_ae_eq {Ω Ω' : Type*} {m : MeasurableSpace Ω'}
    [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {P : Measure Ω} [IsFiniteMeasure P]
    {π : Ω → Ω'} (hπ : Measurable π) (hm : m ≤ mΩ')
    {g : Ω' → ℝ} (hg : Integrable g (P.map π)) :
    P[g ∘ π | MeasurableSpace.comap π m] =ᵐ[P] (P.map π)[g | m] ∘ π := by
  have hm_le : MeasurableSpace.comap π m ≤ mΩ := fun s ⟨A, hA, hAs⟩ ↦ hAs ▸ hπ (hm A hA)
  have hcond_sm : StronglyMeasurable[m] ((P.map π)[g | m]) :=
    stronglyMeasurable_condExp (m := m) (m₀ := mΩ')
  have hcond_sm_amb : AEStronglyMeasurable ((P.map π)[g | m]) (P.map π) :=
    (hcond_sm.mono hm).aestronglyMeasurable
  have hcomp_sm : StronglyMeasurable[MeasurableSpace.comap π m] ((P.map π)[g | m] ∘ π) :=
    (hcond_sm.measurable.comp
      (Measurable.of_comap_le (m₁ := MeasurableSpace.comap π m) le_rfl)).stronglyMeasurable
  have hcond_int : Integrable ((P.map π)[g | m] ∘ π) P :=
    (integrable_map_measure hcond_sm_amb hπ.aemeasurable).mp integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le
    ((integrable_map_measure hg.aestronglyMeasurable hπ.aemeasurable).mp hg)
    (fun _ _ _ ↦ hcond_int.integrableOn) (fun s ⟨A, hA, hAs⟩ _ ↦ ?_)
    (hcomp_sm.aestronglyMeasurable (μ := P))).symm
  rw [← hAs]
  dsimp only [Function.comp_apply]
  rw [← setIntegral_map (hm A hA) hcond_sm_amb hπ.aemeasurable,
    setIntegral_condExp hm hg hA, setIntegral_map (hm A hA) hg.aestronglyMeasurable hπ.aemeasurable]

/-- Representation of `pastSigmaInt V m` as the comap of the canonical coordinate past
$\sigma$-algebra along the path map `ω s ↦ V s ω`. -/
theorem pastSigmaInt_eq_comap_path {Ω : Type*} (V : ℤ → Ω → ℝ) (m : ℤ) :
    pastSigmaInt V m =
      MeasurableSpace.comap (fun ω s ↦ V s ω) (pastSigmaInt (fun k (x : ℤ → ℝ) ↦ x k) m) := by
  rw [pastSigmaInt_def, pastSigmaInt_def, MeasurableSpace.comap_comp]; rfl

/-- Time-shift equivariance of the canonical coordinate past $\sigma$-algebra on `ℤ → ℝ`. -/
theorem comap_shiftInt_pastSigmaInt (k m : ℤ) :
    MeasurableSpace.comap (fun (x : ℤ → ℝ) s ↦ x (s + k))
      (pastSigmaInt (fun j (x : ℤ → ℝ) ↦ x j) m) =
      pastSigmaInt (fun j (x : ℤ → ℝ) ↦ x j) (m + k) := by
  let e : {i : ℤ // i ≤ m} ≃ {i : ℤ // i ≤ m + k} :=
    { toFun := fun s ↦ ⟨s.val + k, Int.add_le_add_right s.property k⟩
      invFun := fun t ↦ ⟨t.val - k, sub_le_iff_le_add.mpr t.property⟩
      left_inv := fun s ↦ Subtype.ext (add_sub_cancel_right s.val k)
      right_inv := fun t ↦ Subtype.ext (sub_add_cancel t.val k) }
  have hφ : Measurable (fun (f : {i : ℤ // i ≤ m + k} → ℝ) s ↦ f (e s)) :=
    Measurable.of_eval fun s ↦ measurable_pi_apply (e s)
  have hψ : Measurable (fun (g : {i : ℤ // i ≤ m} → ℝ) t ↦ g (e.symm t)) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply (e.symm t)
  rw [pastSigmaInt_def, pastSigmaInt_def, MeasurableSpace.comap_comp]
  refine le_antisymm ?_ ?_
  · rw [show ((fun (ω : ℤ → ℝ) (s : {i : ℤ // i ≤ m}) ↦ ω s.val) ∘
        fun (x : ℤ → ℝ) s ↦ x (s + k)) =
        (fun (f : {i : ℤ // i ≤ m + k} → ℝ) s ↦ f (e s)) ∘
          (fun (x : ℤ → ℝ) (t : {i : ℤ // i ≤ m + k}) ↦ x t.val) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le
  · rw [show (fun (x : ℤ → ℝ) (t : {i : ℤ // i ≤ m + k}) ↦ x t.val) =
        (fun (g : {i : ℤ // i ≤ m} → ℝ) t ↦ g (e.symm t)) ∘
          ((fun (ω : ℤ → ℝ) (s : {i : ℤ // i ≤ m}) ↦ ω s.val) ∘
            fun (x : ℤ → ℝ) s ↦ x (s + k)) by ext x t; simp [e],
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hψ.comap_le

private lemma comap_shiftInt_pastTailSigma (k : ℤ) :
    MeasurableSpace.comap (fun (x : ℤ → ℝ) s ↦ x (s + k))
      (pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)) =
      pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j) := by
  let e : (ℤ → ℝ) ≃ (ℤ → ℝ) :=
    { toFun := fun x s ↦ x (s + k), invFun := fun y t ↦ y (t - k),
      left_inv := fun x ↦ by ext s; simp, right_inv := fun y ↦ by ext t; simp }
  have hstep : ∀ j : ℤ,
      (pastSigmaInt (fun i (x : ℤ → ℝ) ↦ x i) j).map e.symm =
        pastSigmaInt (fun i (x : ℤ → ℝ) ↦ x i) (j + k) := fun j ↦
    (comap_equiv_eq_map_symm e _).symm.trans (comap_shiftInt_pastSigmaInt k j)
  change MeasurableSpace.comap e (⨅ j : ℤ, pastSigmaInt (fun i (x : ℤ → ℝ) ↦ x i) j) =
      ⨅ j : ℤ, pastSigmaInt (fun i (x : ℤ → ℝ) ↦ x i) j
  rw [comap_equiv_eq_map_symm e, MeasurableSpace.map_iInf]
  simp_rw [hstep]
  exact (Equiv.addRight k).iInf_congr fun _ ↦ rfl

private lemma integral_mul_eq_zero_of_martingaleDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : ℤ → MeasurableSpace Ω} (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ k, ℱ k ≤ mΩ)
    {U V : Ω → ℝ} {a b : ℤ} (hab : a < b)
    (hU_mem : MemLp U 2 P) (hV_mem : MemLp V 2 P)
    (hU_meas : StronglyMeasurable[ℱ a] U) (hV_cond : P[V | ℱ (b - 1)] =ᵐ[P] 0) :
    ∫ ω, U ω * V ω ∂P = 0 := by
  calc ∫ ω, U ω * V ω ∂P
      = ∫ ω, P[U * V | ℱ (b - 1)] ω ∂P := (integral_condExp (hℱ_le (b - 1))).symm
    _ = ∫ ω, U ω * P[V | ℱ (b - 1)] ω ∂P := integral_congr_ae
        (condExp_mul_of_stronglyMeasurable_left (hU_meas.mono (hℱ_mono (by omega)))
          (hU_mem.integrable_mul hV_mem) (hV_mem.integrable one_le_two))
    _ = ∫ ω, (0 : ℝ) ∂P := integral_congr_ae (hV_cond.mono fun ω hω ↦ by simp [hω])
    _ = 0 := integral_zero _ _

/-- Orthogonality of finite martingale-difference sums in $L^2$:
`∫ ω, (∑ k : Fin n, D k ω) ^ 2 ∂P = ∑ k : Fin n, ∫ ω, (D k ω) ^ 2 ∂P`. -/
theorem integral_sq_sum_fin_martingaleDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : ℤ → MeasurableSpace Ω} (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ k, ℱ k ≤ mΩ)
    {n : ℕ} {D : Fin n → Ω → ℝ} (hD_mem : ∀ k : Fin n, MemLp (D k) 2 P)
    (hD_meas : ∀ k : Fin n, StronglyMeasurable[ℱ (k.val : ℤ)] (D k))
    (hD_cond : ∀ k : Fin n, P[D k | ℱ ((k.val : ℤ) - 1)] =ᵐ[P] 0) :
    ∫ ω, (∑ k : Fin n, D k ω) ^ 2 ∂P = ∑ k : Fin n, ∫ ω, (D k ω) ^ 2 ∂P := by
  have hexp : ∀ ω, (∑ k : Fin n, D k ω) ^ 2 = ∑ j : Fin n, ∑ k : Fin n, D j ω * D k ω :=
    fun ω ↦ by rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ (f := fun j ω ↦ ∑ k : Fin n, D j ω * D k ω) fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hD_mem j).integrable_mul (hD_mem k)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum Finset.univ (f := fun k ω ↦ D j ω * D k ω) fun k _ ↦
      (hD_mem j).integrable_mul (hD_mem k), Finset.sum_eq_single j]
  · simp_rw [sq]
  · intro k _ hkj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj.symm) with h | h
    · exact integral_mul_eq_zero_of_martingaleDiff hℱ_mono hℱ_le
        (Int.ofNat_lt.mpr h) (hD_mem j) (hD_mem k) (hD_meas j) (hD_cond k)
    · rw [integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm (D j ω) (D k ω))]
      exact integral_mul_eq_zero_of_martingaleDiff hℱ_mono hℱ_le
        (Int.ofNat_lt.mpr h) (hD_mem k) (hD_mem j) (hD_meas k) (hD_cond j)
  · intro hnot; exact (hnot hj).elim

/-- Almost-everywhere $L^\infty$ contraction of conditional expectation:
if `|f ω| ≤ R` everywhere, then `|P[f | m] ω| ≤ R` almost everywhere. -/
theorem ae_abs_condExp_le_of_forall_le {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {f : Ω → ℝ} {R : ℝ} (hf_meas : AEStronglyMeasurable f P) (hf : ∀ ω, |f ω| ≤ R) :
    ∀ᵐ ω ∂P, |P[f | m] ω| ≤ R := by
  have hf_int : Integrable f P :=
    Integrable.of_bound hf_meas R (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hf ω)
  have hupper : P[f | m] ≤ᵐ[P] fun _ ↦ R := by
    simpa only [condExp_const hm R] using
      condExp_mono (m := m) hf_int (integrable_const R) (ae_of_all _ fun ω ↦ (abs_le.mp (hf ω)).2)
  have hlower : (fun _ ↦ -R) ≤ᵐ[P] P[f | m] := by
    simpa only [condExp_const hm (-R)] using
      condExp_mono (m := m) (integrable_const (-R)) hf_int
        (ae_of_all _ fun ω ↦ (abs_le.mp (hf ω)).1)
  filter_upwards [hlower, hupper] with ω h1 h2
  exact abs_le.mpr ⟨h1, h2⟩

private lemma integral_abs_condExp_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (f : Ω → ℝ) :
    ∫ ω, |P[f | m] ω| ∂P ≤ ∫ ω, |f ω| ∂P := by
  by_cases hf : Integrable f P
  · have h1 := eLpNorm_condExp_le_eLpNorm (μ := P) (m := m) (m0 := mΩ) f (p := 1) le_rfl
    rw [eLpNorm_one_eq_lintegral_eNorm integrable_condExp.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm integrable_condExp,
      ← ofReal_integral_norm_eq_lintegral_eNorm hf] at h1
    simpa only [Real.norm_eq_abs] using
      (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp h1
  · rw [condExp_of_not_integrable hf]
    simpa using integral_nonneg fun ω ↦ abs_nonneg (f ω)

private lemma weighted_martingaleDiff_l1_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℤ → MeasurableSpace Ω} (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ k : ℤ, ℱ k ≤ mΩ)
    {W : ℤ → Ω → ℝ} (hW_adapt : ∀ k : ℤ, Measurable[ℱ k] (W k))
    {R : ℝ} (hR : 0 ≤ R) (hW_bdd : ∀ k : ℤ, ∀ ω, |W k ω| ≤ R)
    {w : ℕ → ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ n k, |w n k| ≤ C)
    (n m : ℕ) (hn : 0 < n) :
    ∫ ω, |(1 / (n : ℝ)) *
      ∑ k : Fin n, w n k.val * (W (k.val + 1) ω - P[W (k.val + 1) | ℱ (k.val + 1 - m)] ω)|
      ∂P ≤ 2 * (m : ℝ) * C * R / Real.sqrt n := by
  have hW_meas : ∀ k : ℤ, Measurable (W k) := fun k ↦ (hW_adapt k).mono (hℱ_le k) le_rfl
  have hW_mem : ∀ k : ℤ, MemLp (W k) 2 P := fun k ↦
    MemLp.of_bound (hW_meas k).aestronglyMeasurable R
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hW_bdd k ω)
  have htel : ∀ (k : Fin n) (ω : Ω), W (k.val + 1) ω - P[W (k.val + 1) | ℱ (k.val + 1 - m)] ω =
      ∑ j ∈ Finset.range m,
        (P[W (k.val + 1) | ℱ (k.val + 1 - j)] ω - P[W (k.val + 1) | ℱ (k.val + 1 - j - 1)] ω) :=
    fun k ω ↦ by
      have h0 : P[W (k.val + 1) | ℱ (k.val + 1 - (0 : ℕ))] ω = W (k.val + 1) ω := by
        simp only [Nat.cast_zero, sub_zero]
        rw [condExp_of_stronglyMeasurable (hℱ_le _)
          (hW_adapt (k.val + 1)).stronglyMeasurable ((hW_mem (k.val + 1)).integrable one_le_two)]
      rw [← h0]
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring_nf
  let term : ℕ → Fin n → Ω → ℝ := fun j k ω ↦
    w n k.val * (P[W (k.val + 1) | ℱ (k.val + 1 - j)] ω - P[W (k.val + 1) | ℱ (k.val +
      1 - j - 1)] ω)
  have hterm_mem : ∀ j (k : Fin n), MemLp (term j k) 2 P := fun j k ↦
    (((hW_mem _).condExp one_le_two).sub ((hW_mem _).condExp one_le_two)).const_mul _
  have hterm_bdd : ∀ j (k : Fin n), ∀ᵐ ω ∂P, |term j k ω| ≤ 2 * C * R := fun j k ↦ by
    have hb1 := ae_abs_condExp_le_of_forall_le (P := P) (mΩ := mΩ) (hℱ_le (k.val + 1 - j))
      (hW_meas (k.val + 1)).aestronglyMeasurable (hW_bdd (k.val + 1))
    have hb2 := ae_abs_condExp_le_of_forall_le (P := P) (mΩ := mΩ) (hℱ_le (k.val + 1 - j - 1))
      (hW_meas (k.val + 1)).aestronglyMeasurable (hW_bdd (k.val + 1))
    filter_upwards [hb1, hb2] with ω h1 h2
    simp only [term, abs_mul]
    calc |w n k.val| * |P[W (k.val + 1) | ℱ (k.val + 1 - j)] ω -
          P[W (k.val + 1) | ℱ (k.val + 1 - j - 1)] ω|
        ≤ C * (2 * R) := by
          refine mul_le_mul (hw n k.val) ?_ (abs_nonneg _) hC
          linarith [abs_sub (P[W (k.val + 1) | ℱ (k.val + 1 - j)] ω)
            (P[W (k.val + 1) | ℱ (k.val + 1 - j - 1)] ω)]
      _ = 2 * C * R := by ring
  have hS_mem : ∀ j : ℕ, MemLp (fun ω ↦ ∑ k : Fin n, term j k ω) 2 P := fun j ↦ by
    simpa only [← Finset.sum_apply] using memLp_finsetSum' Finset.univ fun k _ ↦ hterm_mem j k
  have hsingle_j : ∀ j ∈ Finset.range m,
      ∫ ω, |(1 / (n : ℝ)) * ∑ k : Fin n, term j k ω| ∂P ≤ 2 * C * R / Real.sqrt n := fun j _ ↦ by
    let ℱj : ℤ → MeasurableSpace Ω := fun k ↦ ℱ (k + 1 - j)
    have hℱj_mono : Monotone ℱj := fun a b hab ↦ hℱ_mono (by omega)
    have hℱj_le : ∀ k, ℱj k ≤ mΩ := fun k ↦ hℱ_le (k + 1 - j)
    have hmeas : ∀ k : Fin n, StronglyMeasurable[ℱj (k.val : ℤ)] (term j k) := fun k ↦
      StronglyMeasurable.const_mul
        (stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono (hℱ_mono (by omega)))) _
    have hcond : ∀ k : Fin n, P[term j k | ℱj ((k.val : ℤ) - 1)] =ᵐ[P] 0 := fun k ↦ by
      have heq_idx : ((k.val : ℤ) - 1) + 1 - (j : ℤ) = (k.val : ℤ) + 1 - (j : ℤ) - 1 := by omega
      simp only [ℱj, heq_idx, term]
      have h1 : P[fun ω ↦ w n k.val * (P[W (k.val + 1) | ℱ (k.val + 1 - j)] ω -
          P[W (k.val + 1) | ℱ (k.val + 1 - j - 1)] ω) | ℱ (k.val + 1 - j - 1)] =ᵐ[P]
          w n k.val • P[P[W (k.val + 1) | ℱ (k.val + 1 - j)] -
            P[W (k.val + 1) | ℱ (k.val + 1 - j - 1)] | ℱ (k.val + 1 - j - 1)] :=
        condExp_smul (w n k.val) _ _
      have h2 := condExp_sub
        (integrable_condExp (m := ℱ (k.val + 1 - j)) (μ := P) (f := W (k.val + 1)))
        (integrable_condExp (m := ℱ (k.val + 1 - j - 1)) (μ := P) (f := W (k.val + 1)))
        (ℱ (k.val + 1 - j - 1))
      have h3 := condExp_condExp_of_le (μ := P) (f := W (k.val + 1))
        (hℱ_mono (show (k.val : ℤ) + 1 - j - 1 ≤ k.val + 1 - j by omega)) (hℱ_le _)
      have h4 := condExp_condExp_of_le (μ := P) (f := W (k.val + 1))
        (le_refl (ℱ (k.val + 1 - j - 1))) (hℱ_le _)
      filter_upwards [h1, h2, h3, h4] with ω ha hb hc hd
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha hb hc hd ⊢
      rw [ha, hb, Pi.sub_apply, hc, hd, sub_self, mul_zero]
    have hsq_eq : ∫ ω, ((1 / (n : ℝ)) * ∑ k : Fin n, term j k ω) ^ 2 ∂P =
        (1 / (n : ℝ)) ^ 2 * ∑ k : Fin n, ∫ ω, (term j k ω) ^ 2 ∂P := by
      rw [show (fun ω ↦ ((1 / (n : ℝ)) * ∑ k : Fin n, term j k ω) ^ 2) =
          fun ω ↦ (1 / (n : ℝ)) ^ 2 * (∑ k : Fin n, term j k ω) ^ 2 by ext ω; ring,
        integral_const_mul,
        integral_sq_sum_fin_martingaleDiff hℱj_mono hℱj_le (hterm_mem j) hmeas hcond]
    have hsq_le : (1 / (n : ℝ)) ^ 2 * ∑ k : Fin n, ∫ ω, (term j k ω) ^ 2 ∂P ≤
        (2 * C * R / Real.sqrt n) ^ 2 := by
      have hterm_sq : ∀ k : Fin n, ∫ ω, (term j k ω) ^ 2 ∂P ≤ (2 * C * R) ^ 2 := fun k ↦ by
        simpa only [Real.norm_eq_abs, sq_abs, integral_const, probReal_univ, one_smul] using
          integral_mono_ae ((hterm_mem j k).integrable_norm_pow two_ne_zero)
            (integrable_const ((2 * C * R) ^ 2)) ((hterm_bdd j k).mono fun ω hω ↦ by
              simpa only [Real.norm_eq_abs, sq_abs] using
                sq_le_sq' (by linarith [abs_nonneg (term j k ω)]) hω)
      calc (1 / (n : ℝ)) ^ 2 * ∑ k : Fin n, ∫ ω, (term j k ω) ^ 2 ∂P
          ≤ (1 / (n : ℝ)) ^ 2 * ∑ _ : Fin n, (2 * C * R) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm_sq k) (sq_nonneg _)
        _ = (2 * C * R / Real.sqrt n) ^ 2 := by
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            simp [Finset.sum_const, one_div, inv_pow, div_pow, Real.sq_sqrt hn_pos.le]; field_simp
    have hl1 : ∫ ω, |(1 / (n : ℝ)) * ∑ k : Fin n, term j k ω| ∂P ≤
        Real.sqrt (∫ ω, ((1 / (n : ℝ)) * ∑ k : Fin n, term j k ω) ^ 2 ∂P) := by
      simpa only [pow_one, mul_one, Real.norm_eq_abs, sq_abs] using
        (((hS_mem j).const_mul (1 / (n : ℝ))).integrable_norm_pow
          two_ne_zero).integral_norm_pow_le_sqrt_integral_norm_pow_two_mul (k := 1) (by simp)
    refine hl1.trans ?_
    rw [hsq_eq]; exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  have hterm_int : ∀ j, Integrable (fun ω ↦ |(1 / (n : ℝ)) * ∑ k : Fin n, term j k ω|) P :=
    fun j ↦ (((hS_mem j).const_mul _).integrable one_le_two).abs
  have hsum_int : Integrable
      (fun ω ↦ |∑ j ∈ Finset.range m, ((1 / (n : ℝ)) * ∑ k : Fin n, term j k ω)|) P := by
    simpa only [Finset.sum_apply] using
      ((memLp_finsetSum' (Finset.range m) fun j _ ↦ (hS_mem j).const_mul _).integrable
        one_le_two).abs
  calc ∫ ω, |(1 / (n : ℝ)) *
        ∑ k : Fin n, w n k.val * (W (k.val + 1) ω - P[W (k.val + 1) | ℱ (k.val + 1 - m)] ω)| ∂P
      = ∫ ω, |∑ j ∈ Finset.range m, ((1 / (n : ℝ)) * ∑ k : Fin n, term j k ω)| ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only; simp_rw [htel, Finset.mul_sum]; rw [Finset.sum_comm])
    _ ≤ ∫ ω, ∑ j ∈ Finset.range m, |(1 / (n : ℝ)) * ∑ k : Fin n, term j k ω| ∂P :=
        integral_mono_ae hsum_int (integrable_finsetSum (Finset.range m) fun j _ ↦ hterm_int j)
          (ae_of_all _ fun ω ↦ Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j ∈ Finset.range m, ∫ ω, |(1 / (n : ℝ)) * ∑ k : Fin n, term j k ω| ∂P :=
        integral_finsetSum (Finset.range m) fun j _ ↦ hterm_int j
    _ ≤ ∑ _ ∈ Finset.range m, 2 * C * R / Real.sqrt n := Finset.sum_le_sum hsingle_j
    _ = 2 * (m : ℝ) * C * R / Real.sqrt n := by
        simp [Finset.sum_const, Finset.card_range]; ring

/-- Shift invariance of remote-past conditional expectation constancy: if `V` is two-sided
strictly stationary with `V 0 ∈ L¹(P)` and `P[V 0 | pastTailSigma V] =ᵐ[P] fun _ ↦ μV`, then
`P[V k | pastTailSigma V] =ᵐ[P] fun _ ↦ μV` for all `k : ℤ`. -/
theorem condExp_pastTailSigma_const_shift {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℤ → Ω → ℝ}
    (hV : IsTwoSidedStationary V P) (hV0 : Integrable (V 0) P) {μV : ℝ}
    (hV_tail : P[V 0 | pastTailSigma V] =ᵐ[P] fun _ ↦ μV) (k : ℤ) :
    P[V k | pastTailSigma V] =ᵐ[P] fun _ ↦ μV := by
  let π : Ω → (ℤ → ℝ) := fun ω s ↦ V s ω
  let μV_law : Measure (ℤ → ℝ) := P.map π
  have hπ : Measurable π := hV.measurable_path
  have : IsProbabilityMeasure μV_law :=
    ⟨by rw [Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let idCoord : ℤ → (ℤ → ℝ) → ℝ := fun j x ↦ x j
  have hid_meas : ∀ j, Measurable (idCoord j) := fun j ↦ measurable_pi_apply j
  have htail_id_le : pastTailSigma idCoord ≤ MeasurableSpace.pi :=
    pastTailSigma_le MeasurableSpace.pi idCoord hid_meas
  have htail_V_le : pastTailSigma V ≤ mΩ := pastTailSigma_le mΩ V hV.1
  have hcoord0_int : Integrable (idCoord 0) μV_law :=
    (integrable_map_measure (hid_meas 0).aestronglyMeasurable hπ.aemeasurable).mpr hV0
  have hμV_tail : μV_law[idCoord 0 | pastTailSigma idCoord] =ᵐ[μV_law] fun _ ↦ μV := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq htail_id_le hcoord0_int
      (fun _ _ _ ↦ (integrable_const μV).integrableOn) (fun B hB _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    have hB_amb : MeasurableSet B := htail_id_le B hB
    have hπB_tail : MeasurableSet[pastTailSigma V] (π ⁻¹' B) := by
      rw [pastTailSigma_def, MeasurableSpace.measurableSet_iInf]
      intro m
      rw [pastSigmaInt_eq_comap_path V m]
      exact ⟨B, (pastTailSigma_le_pastSigmaInt idCoord m) B hB, rfl⟩
    rw [setIntegral_map hB_amb (hid_meas 0).aestronglyMeasurable hπ.aemeasurable,
      ← setIntegral_condExp htail_V_le hV0 hπB_tail,
      setIntegral_congr_ae (htail_V_le (π ⁻¹' B) hπB_tail) (hV_tail.mono fun ω h _ ↦ h),
      ← setIntegral_map hB_amb stronglyMeasurable_const.aestronglyMeasurable hπ.aemeasurable]
  refine (ae_eq_condExp_of_forall_setIntegral_eq htail_V_le ((hV.integrable_iff k).mpr hV0)
    (fun _ _ _ ↦ (integrable_const μV).integrableOn) (fun A hA _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  have hA_amb : MeasurableSet A := htail_V_le A hA
  have hA0 : MeasurableSet[pastSigmaInt V 0] A := (pastTailSigma_le_pastSigmaInt V 0) A hA
  rw [pastSigmaInt_eq_comap_path V 0] at hA0
  obtain ⟨B₀, hB₀, hπB₀⟩ := hA0
  have hB₀_amb : MeasurableSet B₀ :=
    (pastSigmaInt_le MeasurableSpace.pi idCoord hid_meas 0) B₀ hB₀
  let g : (ℤ → ℝ) → ℝ := B₀.indicator (fun _ ↦ 1)
  have hg_meas : Measurable g := measurable_const.indicator hB₀_amb
  have hg_bdd : ∀ x, |g x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ B₀ <;> simp [g, hx]
  have hg_mem : MemLp g 2 μV_law := MemLp.of_bound hg_meas.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hg_bdd x)
  have hg_comp : g ∘ π = A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : ω ∈ A
    · have hπx : π ω ∈ B₀ := by rw [← hπB₀] at hω; exact hω
      simp [g, hω, hπx]
    · have hπx : π ω ∉ B₀ := by rw [← hπB₀] at hω; exact hω
      simp [g, hω, hπx]
  let φ : (ℤ → ℝ) → ℝ := μV_law[g | pastTailSigma idCoord]
  have hφ_sm : StronglyMeasurable[pastTailSigma idCoord] φ :=
    stronglyMeasurable_condExp (m := pastTailSigma idCoord)
  have hφ_meas : Measurable φ := hφ_sm.measurable.mono htail_id_le le_rfl
  let G' : ℕ → MeasurableSpace (ℤ → ℝ) := fun m ↦ pastSigmaInt idCoord (-(m : ℤ))
  have hG'_le : ∀ m, G' m ≤ MeasurableSpace.pi :=
    fun m ↦ pastSigmaInt_le MeasurableSpace.pi idCoord hid_meas _
  have hG'_anti : Antitone G' := fun a b hab ↦
    pastSigmaInt_mono idCoord (neg_le_neg (Int.ofNat_le.mpr hab))
  have hL2 := tendsto_integral_sq_condExp_iInf G' hG'_le hG'_anti g hg_mem
  rw [show (⨅ m : ℕ, G' m) = pastTailSigma idCoord by
    simpa only [zero_sub] using pastTailSigma_eq_iInf_sub idCoord 0] at hL2
  have hconst_eq : ∀ m : ℕ,
      ∫ x, (μV_law[g | G' m] x - φ x) ^ 2 ∂μV_law = ∫ ω, (g (π ω) - φ (π ω)) ^ 2 ∂P := fun m ↦ by
    have hm_meas : Measurable (μV_law[g | G' m]) :=
      (stronglyMeasurable_condExp (m := G' m)).measurable.mono (hG'_le m) le_rfl
    refine (integral_map (hπ.aemeasurable (μ := P))
      ((hm_meas.sub hφ_meas).pow_const 2).aestronglyMeasurable).trans (integral_congr_ae ?_)
    have hce1 : μV_law[g | G' m] ∘ π =ᵐ[P] P[g ∘ π | pastSigmaInt V (-(m : ℤ))] := by
      rw [pastSigmaInt_eq_comap_path V (-(m : ℤ))]
      exact (condExp_comap_ae_eq hπ (hG'_le m) (hg_mem.integrable one_le_two)).symm
    have hce2 : P[g ∘ π | pastSigmaInt V (-(m : ℤ))] = g ∘ π :=
      condExp_of_stronglyMeasurable (pastSigmaInt_le mΩ V hV.1 _)
        (hg_comp ▸ stronglyMeasurable_const.indicator ((pastTailSigma_le_pastSigmaInt V _) A hA))
        ((integrable_map_measure hg_meas.aestronglyMeasurable (hπ.aemeasurable (μ := P))).mp
          (hg_mem.integrable one_le_two))
    filter_upwards [hce1] with ω h1
    dsimp only [Function.comp_apply, Pi.pow_apply, Pi.sub_apply] at h1 ⊢
    rw [h1, hce2]; rfl
  have hsq_zero : ∫ ω, (g (π ω) - φ (π ω)) ^ 2 ∂P = 0 :=
    tendsto_const_nhds_iff.mp (hL2.congr hconst_eq)
  have hsq_int : Integrable (fun ω ↦ (g (π ω) - φ (π ω)) ^ 2) P := by
    have hmem : MemLp (fun ω ↦ g (π ω) - φ (π ω)) 2 P :=
      ((memLp_map_measure_iff hg_meas.aestronglyMeasurable hπ.aemeasurable).mp hg_mem).sub
        ((memLp_map_measure_iff hφ_meas.aestronglyMeasurable hπ.aemeasurable).mp
          (hg_mem.condExp one_le_two))
    simpa only [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow two_ne_zero
  have hae_gφ : g ∘ π =ᵐ[P] φ ∘ π := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun ω ↦ sq_nonneg _) hsq_int).mp hsq_zero] with ω hω
    simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at hω; exact hω
  let φ₀ : (ℤ → ℝ) → ℝ := fun x ↦ truncLevel 1 (φ x)
  have hφ₀_sm : StronglyMeasurable[pastTailSigma idCoord] φ₀ :=
    ((measurable_truncLevel 1).comp hφ_sm.measurable).stronglyMeasurable
  have hφ₀_meas : Measurable φ₀ := hφ₀_sm.measurable.mono htail_id_le le_rfl
  have hφ_bdd : ∀ᵐ x ∂μV_law, |φ x| ≤ 1 :=
    ae_abs_condExp_le_of_forall_le htail_id_le hg_meas.aestronglyMeasurable hg_bdd
  have hφ₀_ae : φ₀ =ᵐ[μV_law] φ := hφ_bdd.mono fun x hx ↦ by simp [φ₀, truncLevel, hx]
  have hφ₀_comp : A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] φ₀ ∘ π := by
    have hcomp_ae : φ₀ ∘ π =ᵐ[P] φ ∘ π := ae_of_ae_map hπ.aemeasurable hφ₀_ae
    exact hg_comp ▸ hae_gφ.trans hcomp_ae.symm
  let T : (ℤ → ℝ) → (ℤ → ℝ) := fun x s ↦ x (s + (-k))
  have hT : Measurable T := Measurable.of_eval fun s ↦ measurable_pi_apply (s + (-k))
  have hμV_T : μV_law.map T = μV_law := by rw [Measure.map_map hT hπ]; exact hV.2 (-k)
  have hφ₀T_sm : StronglyMeasurable[pastTailSigma idCoord] (φ₀ ∘ T) := by
    refine Measurable.stronglyMeasurable ?_
    rw [← comap_shiftInt_pastTailSigma (-k)]
    exact hφ₀_sm.measurable.comp (Measurable.of_comap_le (m₁ := MeasurableSpace.comap T _) le_rfl)
  have hφ₀T_meas : Measurable (φ₀ ∘ T) := hφ₀T_sm.measurable.mono htail_id_le le_rfl
  have hpull : ∫ x, (φ₀ ∘ T) x * idCoord 0 x ∂μV_law = ∫ x, (φ₀ ∘ T) x * μV ∂μV_law := by
    have hprod_int : Integrable ((φ₀ ∘ T) * idCoord 0) μV_law :=
      hcoord0_int.bdd_mul hφ₀T_meas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          simpa [Real.norm_eq_abs] using abs_truncLevel_le zero_le_one (φ (T x)))
    calc ∫ x, (φ₀ ∘ T) x * idCoord 0 x ∂μV_law
        = ∫ x, μV_law[(φ₀ ∘ T) * idCoord 0 | pastTailSigma idCoord] x ∂μV_law :=
            (integral_condExp htail_id_le).symm
      _ = ∫ x, (φ₀ ∘ T) x * μV_law[idCoord 0 | pastTailSigma idCoord] x ∂μV_law :=
            integral_congr_ae
              (condExp_mul_of_stronglyMeasurable_left hφ₀T_sm hprod_int hcoord0_int)
      _ = ∫ x, (φ₀ ∘ T) x * μV ∂μV_law :=
            integral_congr_ae (hμV_tail.mono fun x hx ↦ by simp [hx])
  have hstep1 : ∫ x, φ₀ x * idCoord k x ∂μV_law = ∫ x, (φ₀ ∘ T) x * idCoord 0 x ∂μV_law := by
    have hmap := integral_map (hT.aemeasurable (μ := μV_law))
      (hφ₀_meas.mul (hid_meas k)).aestronglyMeasurable
    rw [hμV_T] at hmap
    exact hmap.trans (integral_congr_ae (ae_of_all _ fun x ↦ by simp [T, idCoord]))
  have hstep2 : ∫ x, (φ₀ ∘ T) x * μV ∂μV_law = ∫ x, φ₀ x * μV ∂μV_law := by
    have hmap := integral_map (hT.aemeasurable (μ := μV_law))
      (hφ₀_meas.mul (measurable_const (a := μV))).aestronglyMeasurable
    rw [hμV_T] at hmap; exact hmap.symm
  have hind_mul : ∀ (f : Ω → ℝ),
      ∫ ω in A, f ω ∂P = ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω * f ω ∂P := fun f ↦ by
    rw [← integral_indicator hA_amb]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω])
  symm
  calc ∫ ω in A, V k ω ∂P
      = ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω * V k ω ∂P := hind_mul (V k)
    _ = ∫ ω, φ₀ (π ω) * V k ω ∂P :=
          integral_congr_ae (hφ₀_comp.mono fun ω hω ↦ by simp [hω])
    _ = ∫ x, φ₀ x * idCoord k x ∂μV_law :=
          (integral_map (hπ.aemeasurable (μ := P))
            (hφ₀_meas.mul (hid_meas k)).aestronglyMeasurable).symm
    _ = ∫ x, (φ₀ ∘ T) x * idCoord 0 x ∂μV_law := hstep1
    _ = ∫ x, (φ₀ ∘ T) x * μV ∂μV_law := hpull
    _ = ∫ x, φ₀ x * μV ∂μV_law := hstep2
    _ = ∫ ω, φ₀ (π ω) * μV ∂P :=
          integral_map (hπ.aemeasurable (μ := P))
            (hφ₀_meas.mul measurable_const).aestronglyMeasurable
    _ = ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω * μV ∂P :=
          integral_congr_ae (hφ₀_comp.mono fun ω hω ↦ by simp [hω])
    _ = ∫ ω in A, μV ∂P := (hind_mul (fun _ ↦ μV)).symm

private lemma condExp_pastSigmaInt_sub_pastTailSigma_l1_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ℤ → Ω → ℝ} (hV : IsTwoSidedStationary V P)
    {R : ℝ} (hR : 0 ≤ R) (k : ℤ) (m : ℕ) :
    let W : ℤ → Ω → ℝ := fun j ω ↦ truncLevel R (V j ω)
    ∫ ω, |P[W k | pastSigmaInt V (k - m)] ω - P[W k | pastTailSigma V] ω| ∂P =
      ∫ ω, |P[W 0 | pastSigmaInt V (-(m : ℤ))] ω - P[W 0 | pastTailSigma V] ω| ∂P := by
  intro W
  have hW_mem : ∀ j : ℤ, MemLp (W j) 2 P := fun j ↦
    MemLp.of_bound ((measurable_truncLevel R).comp (hV.1 j)).aestronglyMeasurable R
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_truncLevel_le hR (V j ω))
  let π : Ω → (ℤ → ℝ) := fun ω s ↦ V s ω
  let T : (ℤ → ℝ) → (ℤ → ℝ) := fun x s ↦ x (s + k)
  let μV : Measure (ℤ → ℝ) := P.map π
  have hπ : Measurable π := hV.measurable_path
  have hT : Measurable T := Measurable.of_eval fun s ↦ measurable_pi_apply (s + k)
  have hμV_T : μV.map T = μV := by rw [Measure.map_map hT hπ]; exact hV.2 k
  let idCoord : ℤ → (ℤ → ℝ) → ℝ := fun i x ↦ x i
  have hid_meas : ∀ i, Measurable (idCoord i) := fun i ↦ measurable_pi_apply i
  have htrunc_int : ∀ j : ℤ, Integrable (fun x : ℤ → ℝ ↦ truncLevel R (x j)) μV := fun j ↦
    (integrable_map_measure ((measurable_truncLevel R).comp (hid_meas j)).aestronglyMeasurable
      hπ.aemeasurable).mpr ((hW_mem j).integrable one_le_two)
  let f : ℕ → (ℤ → ℝ) → ℝ := fun j ↦
    μV[fun x : ℤ → ℝ ↦ truncLevel R (x 0) | pastSigmaInt idCoord (-(j : ℤ))]
  have hj_le : ∀ j : ℕ, pastSigmaInt idCoord (-(j : ℤ)) ≤ MeasurableSpace.pi :=
    fun j ↦ pastSigmaInt_le MeasurableSpace.pi idCoord hid_meas _
  have hf_meas : ∀ j : ℕ, Measurable (f j) := fun j ↦
    (stronglyMeasurable_condExp (m := pastSigmaInt idCoord (-(j : ℤ)))).measurable.mono
      (hj_le j) le_rfl
  have hce_shift : ∀ j : ℕ,
      P[W k | pastSigmaInt V (k - j)] =ᵐ[P] f j ∘ (fun ω s ↦ V (s + k) ω) := fun j ↦ by
    have hidx : (k : ℤ) - (j : ℤ) = -(j : ℤ) + k := by omega
    have ha1 : P[W k | pastSigmaInt V (-(j : ℤ) + k)] =ᵐ[P]
        μV[fun x : ℤ → ℝ ↦ truncLevel R (x k) | pastSigmaInt idCoord (-(j : ℤ) + k)] ∘ π := by
      rw [pastSigmaInt_eq_comap_path V (-(j : ℤ) + k)]
      exact condExp_comap_ae_eq hπ (pastSigmaInt_le MeasurableSpace.pi idCoord hid_meas _)
        (htrunc_int k)
    have ha2 : μV[fun x : ℤ → ℝ ↦ truncLevel R (x k) |
        pastSigmaInt idCoord (-(j : ℤ) + k)] =ᵐ[μV] f j ∘ T := by
      rw [show (fun x : ℤ → ℝ ↦ truncLevel R (x k)) =
          (fun x : ℤ → ℝ ↦ truncLevel R (x 0)) ∘ T by ext x; simp [T],
        ← comap_shiftInt_pastSigmaInt k (-(j : ℤ))]
      simpa only [hμV_T] using
        condExp_comap_ae_eq (P := μV) hT (hj_le j) (hμV_T.symm ▸ htrunc_int 0)
    exact hidx ▸ ha1.trans (ae_of_ae_map hπ.aemeasurable ha2)
  have hce_zero : ∀ j : ℕ, P[W 0 | pastSigmaInt V (-(j : ℤ))] =ᵐ[P] f j ∘ π := fun j ↦ by
    rw [pastSigmaInt_eq_comap_path V (-(j : ℤ))]
    exact condExp_comap_ae_eq hπ (hj_le j) (htrunc_int 0)
  have hfinite : ∀ N : ℕ,
      ∫ ω, |P[W k | pastSigmaInt V (k - m)] ω - P[W k | pastSigmaInt V (k - N)] ω| ∂P =
        ∫ ω, |P[W 0 | pastSigmaInt V (-(m : ℤ))] ω -
          P[W 0 | pastSigmaInt V (-(N : ℤ))] ω| ∂P := fun N ↦ by
    have hlabs_meas : Measurable (fun x : ℤ → ℝ ↦ |f m x - f N x|) :=
      continuous_abs.measurable.comp ((hf_meas m).sub (hf_meas N))
    have heqk : (fun ω ↦ |P[W k | pastSigmaInt V (k - m)] ω -
        P[W k | pastSigmaInt V (k - N)] ω|) =ᵐ[P]
        (fun x : ℤ → ℝ ↦ |f m x - f N x|) ∘ (fun ω s ↦ V (s + k) ω) := by
      filter_upwards [hce_shift m, hce_shift N] with ω h1 h2; simp [h1, h2]
    have heq0 : (fun ω ↦ |P[W 0 | pastSigmaInt V (-(m : ℤ))] ω -
        P[W 0 | pastSigmaInt V (-(N : ℤ))] ω|) =ᵐ[P]
        (fun x : ℤ → ℝ ↦ |f m x - f N x|) ∘ π := by
      filter_upwards [hce_zero m, hce_zero N] with ω h1 h2; simp [h1, h2]
    rw [integral_congr_ae heqk, integral_congr_ae heq0]
    change ∫ a, (fun x : ℤ → ℝ ↦ |f m x - f N x|) ((fun ω s ↦ V (s + k) ω) a) ∂P =
      ∫ a, (fun x : ℤ → ℝ ↦ |f m x - f N x|) (π a) ∂P
    rw [← integral_map (Measurable.of_eval fun s ↦ hV.1 (s + k)).aemeasurable
        hlabs_meas.aestronglyMeasurable,
      ← integral_map hπ.aemeasurable hlabs_meas.aestronglyMeasurable, hV.2 k]
  have htend : ∀ j : ℤ,
      Tendsto (fun N : ℕ ↦
        ∫ ω, |P[W j | pastSigmaInt V (j - m)] ω - P[W j | pastSigmaInt V (j - N)] ω| ∂P)
        atTop
        (𝓝 (∫ ω, |P[W j | pastSigmaInt V (j - m)] ω - P[W j | pastTailSigma V] ω| ∂P)) :=
    fun j ↦ by
      let Gj : ℕ → MeasurableSpace Ω := fun N ↦ pastSigmaInt V (j - N)
      have hL2 := tendsto_integral_sq_condExp_iInf Gj
        (fun N ↦ pastSigmaInt_le mΩ V hV.1 (j - N)) (fun a b hab ↦ pastSigmaInt_mono V (by omega))
        (W j) (hW_mem j)
      rw [pastTailSigma_eq_iInf_sub V j] at hL2
      have hL1 : Tendsto (fun N : ℕ ↦
          ∫ ω, |P[W j | Gj N] ω - P[W j | pastTailSigma V] ω| ∂P) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [Function.comp_def, Real.sqrt_zero] using
            (Real.continuous_sqrt.tendsto 0).comp hL2)
          (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun N ↦ by
            have hsub : MemLp (P[W j | Gj N] - P[W j | pastTailSigma V]) 2 P :=
              ((hW_mem j).condExp one_le_two).sub ((hW_mem j).condExp one_le_two)
            simpa only [Pi.sub_apply, pow_one, mul_one, Real.norm_eq_abs, sq_abs] using
              (hsub.integrable_norm_pow
                two_ne_zero).integral_norm_pow_le_sqrt_integral_norm_pow_two_mul (k := 1) (by simp)
      rw [Metric.tendsto_atTop] at hL1 ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hL1 ε hε
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hN' := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hN'
      have hsub_int : (∫ ω, |P[W j | pastSigmaInt V (j - m)] ω - P[W j | Gj N] ω| ∂P) -
          ∫ ω, |P[W j | pastSigmaInt V (j - m)] ω - P[W j | pastTailSigma V] ω| ∂P =
          ∫ ω, (|P[W j | pastSigmaInt V (j - m)] ω - P[W j | Gj N] ω| -
            |P[W j | pastSigmaInt V (j - m)] ω - P[W j | pastTailSigma V] ω|) ∂P :=
        (integral_sub (integrable_condExp.sub integrable_condExp).abs
          (integrable_condExp.sub integrable_condExp).abs).symm
      rw [Real.dist_eq, hsub_int]
      refine (abs_integral_le_integral_abs.trans (integral_mono_ae
        ((integrable_condExp.sub integrable_condExp).abs.sub
          (integrable_condExp.sub integrable_condExp).abs).abs
        (integrable_condExp.sub integrable_condExp).abs (ae_of_all _ fun ω ↦ ?_))).trans_lt hN'
      simp only [Pi.sub_apply]
      rw [abs_sub_comm (P[W j | Gj N] ω) (P[W j | pastTailSigma V] ω)]
      simpa only [sub_sub_sub_cancel_left] using abs_abs_sub_abs_le_abs_sub
        (P[W j | pastSigmaInt V (j - m)] ω - P[W j | Gj N] ω)
        (P[W j | pastSigmaInt V (j - m)] ω - P[W j | pastTailSigma V] ω)
  have hk_tend := htend k
  simp_rw [hfinite] at hk_tend
  exact tendsto_nhds_unique hk_tend (by simpa only [zero_sub] using htend 0)

private lemma integral_abs_weighted_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ k, |w k| ≤ C) {f : Fin n → Ω → ℝ}
    (hf_int : ∀ k, Integrable (f k) P) {M : ℝ} (hf_le : ∀ k, ∫ ω, |f k ω| ∂P ≤ M) :
    ∫ ω, |(1 / (n : ℝ)) * ∑ k : Fin n, w k * f k ω| ∂P ≤ C * M := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc ∫ ω, |(1 / (n : ℝ)) * ∑ k : Fin n, w k * f k ω| ∂P
      ≤ ∫ ω, (1 / (n : ℝ)) * ∑ k : Fin n, C * |f k ω| ∂P := by
        refine integral_mono_ae
          ((integrable_finsetSum Finset.univ fun k _ ↦ (hf_int k).const_mul (w k)).const_mul _).abs
          ((integrable_finsetSum Finset.univ fun k _ ↦ (hf_int k).abs.const_mul C).const_mul _)
          (ae_of_all _ fun ω ↦ ?_)
        simp only [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw k) (abs_nonneg _))) (by positivity)
    _ = (1 / (n : ℝ)) * ∑ k : Fin n, C * ∫ ω, |f k ω| ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ
          (f := fun (k : Fin n) ω ↦ C * |f k ω|) fun k _ ↦ (hf_int k).abs.const_mul C]
        simp_rw [integral_const_mul]
    _ ≤ (1 / (n : ℝ)) * ∑ _ : Fin n, C * M := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hf_le k) hC) (by positivity)
    _ = C * M := by simp [Finset.sum_const]; field_simp

end WeightedLLNHelpers

/-- **1D Weighted $L^1$ Law of Large Numbers under Remote-Past Conditional Expectation Constancy.**
Let `V : ℤ → Ω → ℝ` be a strictly stationary two-sided process on a probability space `(Ω, mΩ, P)`
such that each `V k` is `pastSigmaInt X k`-measurable, `V 0 ∈ L¹(P)`, and
`condExp (pastTailSigma X) P (V 0) =ᵐ[P] fun _ ↦ μV`. For any uniformly bounded weight array
`|w n k| ≤ C`, the weighted averages `(1 / n) * ∑ k : Fin n, w n k * (V (k + 1) - μV)` converge
to `0` in $L^1(P)$ as `n → ∞`. -/
theorem tendsto_integral_abs_weighted_sum_of_condExp_tail_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X V : ℤ → Ω → ℝ} (hX_meas : ∀ k : ℤ, Measurable (X k))
    (hV_stat : IsTwoSidedStationary V P) (hV_meas : ∀ k : ℤ, Measurable[pastSigmaInt X k] (V k))
    (hV_mem : MemLp (V 0) 1 P) {μV : ℝ}
    (hV_tail : condExp (pastTailSigma X) P (V 0) =ᵐ[P] fun _ ↦ μV)
    {w : ℕ → ℕ → ℝ} {C : ℝ} (hw : ∀ n k, |w n k| ≤ C) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |(1 / (n : ℝ)) * ∑ k : Fin n, w n k.val * (V (k.val + 1) ω - μV)| ∂P)
      atTop (𝓝 0) := by
  classical
  have hC : 0 ≤ C := (abs_nonneg (w 0 0)).trans (hw 0 0)
  have hV0_int : Integrable (V 0) P := memLp_one_iff_integrable.mp hV_mem
  have hV_tail_V : P[V 0 | pastTailSigma V] =ᵐ[P] fun _ ↦ μV := by
    have hle1 : pastTailSigma V ≤ pastTailSigma X := pastTailSigma_le_of_adapted hV_meas
    have hle2 : pastTailSigma X ≤ mΩ := pastTailSigma_le mΩ X hX_meas
    have hcongr := condExp_congr_ae hV_tail (m := pastTailSigma V)
    rw [condExp_const (hle1.trans hle2) μV] at hcongr
    exact (condExp_condExp_of_le hle1 hle2 (f := V 0) (μ := P)).symm.trans hcongr
  have hVk_tail := condExp_pastTailSigma_const_shift hV_stat hV0_int hV_tail_V
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htrunc_tend : Tendsto (fun R : ℕ ↦ ∫ ω, |V 0 ω - truncLevel (R : ℝ) (V 0 ω)| ∂P)
      atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ |V 0 ω|)
      (fun R ↦ (continuous_abs.measurable.comp
        ((hV_stat.1 0).sub ((measurable_truncLevel R).comp (hV_stat.1 0)))).aestronglyMeasurable)
      hV0_int.norm (fun R ↦ ae_of_all _ fun ω ↦ by
        dsimp only [Function.comp_apply, Pi.sub_apply]
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_sub_truncLevel_le R (V 0 ω))
      (ae_of_all _ fun ω ↦ tendsto_truncLevel_atTop (V 0 ω))
  obtain ⟨Rnat, hRnat⟩ := Metric.tendsto_atTop.mp htrunc_tend (ε / (8 * (C + 1))) (by positivity)
  let R : ℝ := ((Rnat + 1 : ℕ) : ℝ)
  have hR_pos : 0 < R := by positivity
  have hR_bound : ∫ ω, |V 0 ω - truncLevel R (V 0 ω)| ∂P < ε / (8 * (C + 1)) := by
    have h1 := hRnat (Rnat + 1) (Nat.le_succ Rnat)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h1
    simpa [R] using h1
  let W : ℤ → Ω → ℝ := fun k ω ↦ truncLevel R (V k ω)
  have hW_stat : IsTwoSidedStationary W P := isTwoSidedStationary_truncLevel hV_stat R
  have hW0_mem : MemLp (W 0) 2 P := MemLp.of_bound (hW_stat.1 0).aestronglyMeasurable R
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_truncLevel_le hR_pos.le (V 0 ω))
  let G : ℕ → MeasurableSpace Ω := fun m ↦ pastSigmaInt V (-(m : ℤ))
  have hW_remote : Tendsto (fun m : ℕ ↦
      ∫ ω, |P[W 0 | G m] ω - P[W 0 | pastTailSigma V] ω| ∂P) atTop (𝓝 0) := by
    have hL2 := tendsto_integral_sq_condExp_iInf G
      (fun m ↦ pastSigmaInt_le mΩ V hV_stat.1 (-(m : ℤ)))
      (fun a b hab ↦ pastSigmaInt_mono V (neg_le_neg (Int.ofNat_le.mpr hab))) (W 0) hW0_mem
    rw [show (⨅ m : ℕ, G m) = pastTailSigma V by
      simpa only [zero_sub] using pastTailSigma_eq_iInf_sub V 0] at hL2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hL2)
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun m ↦ by
        have hsub : MemLp (P[W 0 | G m] - P[W 0 | pastTailSigma V]) 2 P :=
          (hW0_mem.condExp one_le_two).sub (hW0_mem.condExp one_le_two)
        simpa only [Pi.sub_apply, pow_one, mul_one, Real.norm_eq_abs, sq_abs] using
          (hsub.integrable_norm_pow
            two_ne_zero).integral_norm_pow_le_sqrt_integral_norm_pow_two_mul (k := 1) (by simp)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hW_remote (ε / (4 * (C + 1))) (by positivity)
  have hm_bound : ∫ ω, |P[W 0 | G m] ω - P[W 0 | pastTailSigma V] ω| ∂P < ε / (4 * (C + 1)) := by
    have h1 := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h1
    exact h1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((8 * (m : ℝ) * C * R / ε) ^ 2)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le one_pos ((le_max_right N₀ 1).trans hn)
  have hn_N₀ : (8 * (m : ℝ) * C * R / ε) ^ 2 < (n : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hW_int : ∀ k : ℤ, Integrable (W k) P := fun k ↦
    (hW_stat.integrable_iff k).mpr (hW0_mem.integrable one_le_two)
  have hV_int : ∀ k : ℤ, Integrable (V k) P := fun k ↦ (hV_stat.integrable_iff k).mpr hV0_int
  have hshift_tail : ∀ k : ℤ, ∫ ω, |V k ω - W k ω| ∂P = ∫ ω, |V 0 ω - W 0 ω| ∂P := fun k ↦ by
    have hid : IdentDistrib (fun ω ↦ V k ω - W k ω) (fun ω ↦ V 0 ω - W 0 ω) P P := by
      have hsub_meas : Measurable (fun x : ℤ → ℝ ↦ x 0 - truncLevel R (x 0)) :=
        (measurable_pi_apply (0 : ℤ)).sub ((measurable_truncLevel R).comp (measurable_pi_apply 0))
      rw [show (fun ω ↦ V k ω - W k ω) =
          (fun x : ℤ → ℝ ↦ x 0 - truncLevel R (x 0)) ∘ (fun ω s ↦ V (s + k) ω) by ext ω; simp [W],
        show (fun ω ↦ V 0 ω - W 0 ω) =
          (fun x : ℤ → ℝ ↦ x 0 - truncLevel R (x 0)) ∘ (fun ω s ↦ V s ω) by ext ω; simp [W]]
      exact (hV_stat.identDistrib_shift k).comp hsub_meas
    simpa only [Real.norm_eq_abs] using hid.norm.integral_eq
  let f1 : Fin n → Ω → ℝ := fun k ω ↦ V (k.val + 1) ω - W (k.val + 1) ω
  let f2 : Fin n → Ω → ℝ := fun k ω ↦
    W (k.val + 1) ω - P[W (k.val + 1) | pastSigmaInt V (k.val + 1 - m)] ω
  let f3 : Fin n → Ω → ℝ := fun k ω ↦
    P[W (k.val + 1) | pastSigmaInt V (k.val + 1 - m)] ω - P[W (k.val + 1) | pastTailSigma V] ω
  let f4 : Fin n → Ω → ℝ := fun k ↦
    P[W (k.val + 1) | pastTailSigma V] - P[V (k.val + 1) | pastTailSigma V]
  let T1 : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * ∑ k : Fin n, w n k.val * f1 k ω
  let T2 : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * ∑ k : Fin n, w n k.val * f2 k ω
  let T3 : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * ∑ k : Fin n, w n k.val * f3 k ω
  let T4 : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * ∑ k : Fin n, w n k.val * f4 k ω
  have hT_int : ∀ g : Fin n → Ω → ℝ, (∀ k, Integrable (g k) P) →
      Integrable (fun ω ↦ (1 / (n : ℝ)) * ∑ k : Fin n, w n k.val * g k ω) P :=
    fun g hg ↦ (integrable_finsetSum Finset.univ fun k _ ↦ (hg k).const_mul (w n k.val)).const_mul _
  have hT1_int := hT_int f1 fun k ↦ (hV_int _).sub (hW_int _)
  have hT2_int := hT_int f2 fun k ↦ (hW_int _).sub integrable_condExp
  have hT3_int := hT_int f3 fun _ ↦ integrable_condExp.sub integrable_condExp
  have hT4_int := hT_int f4 fun _ ↦ integrable_condExp.sub integrable_condExp
  have hae_decomp : (fun ω ↦ |(1 / (n : ℝ)) * ∑ k : Fin n, w n k.val * (V (k.val +
    1) ω - μV)|) =ᵐ[P]
      fun ω ↦ |T1 ω + T2 ω + T3 ω + T4 ω| := by
    filter_upwards [ae_all_iff.mpr fun k : Fin n ↦ hVk_tail (k.val + 1)] with ω hω
    congr 1
    simp only [T1, T2, T3, T4, f1, f2, f3, f4, Pi.sub_apply, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hω k]; ring
  have h_tri : ∫ ω, |T1 ω + T2 ω + T3 ω + T4 ω| ∂P ≤
      (∫ ω, |T1 ω| ∂P) + (∫ ω, |T2 ω| ∂P) + (∫ ω, |T3 ω| ∂P) + (∫ ω, |T4 ω| ∂P) := by
    have htri2 : ∀ (u v : Ω → ℝ), Integrable u P → Integrable v P →
        ∫ ω, |u ω + v ω| ∂P ≤ (∫ ω, |u ω| ∂P) + ∫ ω, |v ω| ∂P := fun u v hu hv ↦
      (integral_mono_ae (hu.add hv).abs (hu.abs.add hv.abs)
        (ae_of_all _ fun ω ↦ abs_add_le _ _)).trans_eq (integral_add hu.abs hv.abs)
    have h12 := htri2 (fun ω ↦ T1 ω + T2 ω + T3 ω) T4
      ((hT1_int.add hT2_int).add hT3_int) hT4_int
    have h123 := htri2 (fun ω ↦ T1 ω + T2 ω) T3 (hT1_int.add hT2_int) hT3_int
    have h12' := htri2 T1 T2 hT1_int hT2_int
    linarith
  have hT1_le : ∫ ω, |T1 ω| ∂P ≤ C * ∫ ω, |V 0 ω - W 0 ω| ∂P :=
    integral_abs_weighted_sum_le hn_pos hC (fun k ↦ hw n k.val)
      (fun k ↦ (hV_int _).sub (hW_int _)) (fun k ↦ (hshift_tail (k.val + 1)).le)
  have hT2_le : ∫ ω, |T2 ω| ∂P ≤ 2 * (m : ℝ) * C * R / Real.sqrt n :=
    weighted_martingaleDiff_l1_bound (pastSigmaInt_mono V) (pastSigmaInt_le mΩ V hV_stat.1)
      (fun k ↦ (measurable_truncLevel R).comp (measurable_pastSigmaInt_of_le V le_rfl))
      hR_pos.le (fun k ω ↦ abs_truncLevel_le hR_pos.le (V k ω)) hC hw n m hn_pos
  have hT3_le : ∫ ω, |T3 ω| ∂P ≤
      C * ∫ ω, |P[W 0 | G m] ω - P[W 0 | pastTailSigma V] ω| ∂P :=
    integral_abs_weighted_sum_le hn_pos hC (fun k ↦ hw n k.val)
      (fun _ ↦ integrable_condExp.sub integrable_condExp)
      (fun k ↦ (condExp_pastSigmaInt_sub_pastTailSigma_l1_eq hV_stat hR_pos.le (k.val + 1) m).le)
  have hT4_le : ∫ ω, |T4 ω| ∂P ≤ C * ∫ ω, |V 0 ω - W 0 ω| ∂P := by
    refine integral_abs_weighted_sum_le hn_pos hC (fun k ↦ hw n k.val)
      (fun _ ↦ integrable_condExp.sub integrable_condExp)
      (M := ∫ ω, |V 0 ω - W 0 ω| ∂P) fun k ↦ ?_
    rw [integral_congr_ae ((condExp_sub (hW_int (k.val + 1)) (hV_int (k.val + 1))
      (pastTailSigma V)).symm.mono fun ω hω ↦ congrArg abs hω)]
    refine (integral_abs_condExp_le (W (k.val + 1) - V (k.val + 1))).trans_eq ?_
    rw [show (fun ω ↦ |(W (k.val + 1) - V (k.val + 1)) ω|) =
        fun ω ↦ |V (k.val + 1) ω - W (k.val + 1) ω| by ext ω; simp [abs_sub_comm], hshift_tail]
  have hterm1_lt : C * ∫ ω, |V 0 ω - W 0 ω| ∂P < ε / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hR_bound.le hC
    have h2 : C * (ε / (8 * (C + 1))) ≤ 1 * (ε / 8) := by
      rw [show C * (ε / (8 * (C + 1))) = (C / (C + 1)) * (ε / 8) by field_simp]
      exact mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (lt_add_one C).le)
        (by positivity)
    linarith
  have hterm2_lt : 2 * (m : ℝ) * C * R / Real.sqrt n < ε / 4 := by
    have hsqrt_gt : 8 * (m : ℝ) * C * R / ε < Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * (m : ℝ) * C * R / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_N₀
    rcases eq_or_lt_of_le (by positivity : 0 ≤ 2 * (m : ℝ) * C * R) with hzero | hpos
    · rw [← hzero, zero_div]; positivity
    · have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
      rw [div_lt_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 4)]
      have hmul := mul_lt_mul_of_pos_right hsqrt_gt hε
      rw [div_mul_cancel₀ _ hε.ne'] at hmul; linarith
  have hterm3_lt : C * ∫ ω, |P[W 0 | G m] ω - P[W 0 | pastTailSigma V] ω| ∂P < ε / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hm_bound.le hC
    have h2 : C * (ε / (4 * (C + 1))) < 1 * (ε / 4) := by
      rw [show C * (ε / (4 * (C + 1))) = (C / (C + 1)) * (ε / 4) by field_simp]
      exact mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (lt_add_one C))
        (by positivity)
    linarith
  rw [integral_congr_ae hae_decomp]; linarith

end StationaryAndWeightedLLN

end ProbabilityTheory
