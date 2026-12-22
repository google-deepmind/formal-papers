module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.SeveralComplexVariables.WeakCompoundHormander
import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The $L^2$ $\overline{\partial}$-Neumann Operator on Pseudoconvex Domains

This module develops the Hilbert-space $L^2$ $\overline{\partial}$-complex and the
$\overline{\partial}$-Neumann operator $N_q$ on square-integrable $(0, q)$-forms over open
domains $\Omega \subseteq \mathbb{C}^n$ (Hörmander 1965, *Acta Math.* 113; Chen–Shaw 2001;
Straube 2010).

## Main declarations

* `Complex.L2DolbeaultForm`, `Complex.HasL2WeakDbar`, `Complex.HasL2DbarAdjointPrev` (closedness,
  uniqueness on open sets, and `∂̄² = 0` / `(∂̄*)² = 0`).
* `Complex.dbarNeumannFormDomain`, `Complex.dbarNeumannSesqForm`, `Complex.dbarNeumannQuadForm`,
  `Complex.HasDbarNeumannCoercivity`, and `Complex.dbarNeumannOperator` ($N_q$, self-adjointness,
  variational identity, norm bound $c^{-1}$, injectivity, and Hörmander coercivity on bounded
  pseudoconvex open sets).

## References

* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Complex

/-! ### Square-Integrable $(0, q)$-Forms, Weak $\overline{\partial}$, and Adjoint -/

section L2WeakOperators

/-- Hilbert space of square-integrable Dolbeault `(0, q)`-forms on `Ω ⊆ EuclideanSpace ℂ (Fin n)`,
modeled as the `ℓ²`-product over strictly increasing multi-indices `Fin q ↪o Fin n` of
`Lp ℂ 2 (volume.restrict Ω)`. -/
abbrev L2DolbeaultForm (n q : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) : Type :=
  PiLp 2 (fun _ : Fin q ↪o Fin n ↦
    MeasureTheory.Lp ℂ 2 ((MeasureTheory.volume : Measure (EuclideanSpace ℂ (Fin n))).restrict Ω))

/-- Maximal distributional relation `∂̄ u = w` on `Ω` for `u : L2DolbeaultForm n q Ω` and
`w : L2DolbeaultForm n (q + 1) Ω`, tested against smooth compactly supported scalar functions
supported in `Ω`. -/
def HasL2WeakDbar {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (u : L2DolbeaultForm n q Ω) (w : L2DolbeaultForm n (q + 1) Ω) : Prop :=
  ∀ η : EuclideanSpace ℂ (Fin n) → ℂ,
    ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
    ∀ I : Fin (q + 1) ↪o Fin n,
      ∫ z in Ω, (w I : EuclideanSpace ℂ (Fin n) → ℂ) z * η z =
        -∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
          ∫ z in Ω, (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
            dbarCoord η (I r) z

/-- Explicit unfolding of `Complex.HasL2WeakDbar`. -/
theorem hasL2WeakDbar_def {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (u : L2DolbeaultForm n q Ω) (w : L2DolbeaultForm n (q + 1) Ω) :
    HasL2WeakDbar Ω u w =
      (∀ η : EuclideanSpace ℂ (Fin n) → ℂ,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
        ∀ I : Fin (q + 1) ↪o Fin n,
          ∫ z in Ω, (w I : EuclideanSpace ℂ (Fin n) → ℂ) z * η z =
            -∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
              ∫ z in Ω, (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
                dbarCoord η (I r) z) := by unfold HasL2WeakDbar; rfl

/-- Characterization of `Complex.HasL2WeakDbar`. -/
@[simp, grind =]
theorem hasL2WeakDbar_iff {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : L2DolbeaultForm n q Ω} {w : L2DolbeaultForm n (q + 1) Ω} :
    HasL2WeakDbar Ω u w ↔
      ∀ η : EuclideanSpace ℂ (Fin n) → ℂ,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
        ∀ I : Fin (q + 1) ↪o Fin n,
          ∫ z in Ω, (w I : EuclideanSpace ℂ (Fin n) → ℂ) z * η z =
            -∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
              ∫ z in Ω, (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
                dbarCoord η (I r) z := by unfold HasL2WeakDbar; exact Iff.rfl

private abbrev SmoothTestIn {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :=
  {η : EuclideanSpace ℂ (Fin n) → ℂ //
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω}

private noncomputable def conjTest {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {η : EuclideanSpace ℂ (Fin n) → ℂ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) : SmoothTestIn Ω :=
  ⟨fun z ↦ conj (η z), conjCLE.toContinuousLinearMap.contDiff.comp hη,
    hηc.comp_left (map_zero _), (tsupport_comp_subset (map_zero _) η).trans hηs⟩

private lemma continuous_dbarCoord_of_contDiff {n : ℕ}
    {η : EuclideanSpace ℂ (Fin n) → ℂ} (hη : ContDiff ℝ 1 η) (j : Fin n) :
    Continuous fun z ↦ dbarCoord η j z := by
  have d := hη.continuous_fderiv one_ne_zero
  simp only [dbarCoord_def, conjWirtingerDeriv_apply]
  exact (((d.clm_apply continuous_const).add
    ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)

private lemma tsupport_dbarCoord_subset {n : ℕ}
    (η : EuclideanSpace ℂ (Fin n) → ℂ) (j : Fin n) :
    tsupport (fun z ↦ dbarCoord η j z) ⊆ tsupport η :=
  closure_minimal (fun _ hz ↦ by_contra fun hz0 ↦ hz <| by
    change dbarCoord η j _ = 0
    rw [dbarCoord_def, (notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq,
      conjWirtingerDeriv_apply]
    simp) (isClosed_tsupport η)

private lemma hasCompactSupport_dbarCoord {n : ℕ}
    {η : EuclideanSpace ℂ (Fin n) → ℂ} (hηc : HasCompactSupport η) (j : Fin n) :
    HasCompactSupport fun z ↦ dbarCoord η j z :=
  hηc.of_isClosed_subset (isClosed_tsupport _) (tsupport_dbarCoord_subset η j)

private lemma contDiff_dbarCoord {n : ℕ}
    {η : EuclideanSpace ℂ (Fin n) → ℂ} (hη : ContDiff ℝ ∞ η) (j : Fin n) :
    ContDiff ℝ ∞ fun z ↦ dbarCoord η j z := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ η) := hη.fderiv_right (m := ∞) (by simp)
  let g1 (z : EuclideanSpace ℂ (Fin n)) : ℂ := fderiv ℝ η z (EuclideanSpace.single j 1)
  let g2 (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
    fderiv ℝ η z (Complex.I • EuclideanSpace.single j 1)
  have heq : (fun z ↦ dbarCoord η j z) = fun z ↦ (2 : ℂ)⁻¹ * (g1 z + Complex.I * g2 z) := by
    ext z; simp [dbarCoord_def, conjWirtingerDeriv_apply, g1, g2]
  rw [heq]
  exact contDiff_const.mul ((hdf.clm_apply contDiff_const).add
    (contDiff_const.mul (hdf.clm_apply contDiff_const)))

private lemma memLp_restrict_of_continuous_compact {n : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin n))) {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    MemLp g 2 ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict Ω) :=
  (hg.memLp_of_hasCompactSupport hgc).restrict Ω

private lemma inner_conj_toLp_eq_setIntegral {n : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin n))) {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (v : Lp ℂ 2 ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict Ω)) :
    ⟪(memLp_restrict_of_continuous_compact Ω (continuous_conj.comp hg)
        (hgc.comp_left (map_zero _))).toLp (fun z ↦ conj (g z)), v⟫_ℂ =
      ∫ z in Ω, (v : EuclideanSpace ℂ (Fin n) → ℂ) z * g z := by
  have hm : MemLp (fun z ↦ conj (g z)) 2 (volume.restrict Ω) :=
    memLp_restrict_of_continuous_compact Ω (continuous_conj.comp hg)
      (hgc.comp_left (map_zero _))
  rw [L2.inner_def]
  refine integral_congr_ae ((MemLp.coeFn_toLp hm).mono fun z hz ↦ ?_)
  dsimp only at hz ⊢
  rw [hz, RCLike.inner_apply, conj_conj, mul_comm]

private noncomputable def weakDbarGraphCLM {n q : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (η : SmoothTestIn Ω) (I : Fin (q + 1) ↪o Fin n) :
    (L2DolbeaultForm n q Ω × L2DolbeaultForm n (q + 1) Ω) →L[ℂ] ℂ :=
  let P := L2DolbeaultForm n q Ω × L2DolbeaultForm n (q + 1) Ω
  let mη := memLp_restrict_of_continuous_compact Ω
    (continuous_conj.comp η.property.1.continuous) (η.property.2.1.comp_left (map_zero _))
  let lhs : P →L[ℂ] ℂ := (innerSL ℂ (mη.toLp fun z ↦ conj (η.val z))).comp
    ((PiLp.proj 2 (fun _ : Fin (q + 1) ↪o Fin n ↦ Lp ℂ 2 (volume.restrict Ω)) I).comp
      (ContinuousLinearMap.snd ℂ _ _))
  let term (r : Fin (q + 1)) : P →L[ℂ] ℂ :=
    let md := memLp_restrict_of_continuous_compact Ω
      (continuous_conj.comp (continuous_dbarCoord_of_contDiff (η.property.1.of_le (by simp)) (I r)))
      ((hasCompactSupport_dbarCoord η.property.2.1 (I r)).comp_left (map_zero _))
    ((-1 : ℂ) ^ (r : ℕ)) •
      ((innerSL ℂ (md.toLp fun z ↦ conj (dbarCoord η.val (I r) z))).comp
        ((PiLp.proj 2 (fun _ : Fin q ↪o Fin n ↦ Lp ℂ 2 (volume.restrict Ω))
          (removeOrderEmb I r)).comp (ContinuousLinearMap.fst ℂ _ _)))
  lhs - (-∑ r : Fin (q + 1), term r)

private lemma hasL2WeakDbar_iff_forall_weakDbarGraphCLM_eq_zero {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : L2DolbeaultForm n q Ω} {w : L2DolbeaultForm n (q + 1) Ω} :
    HasL2WeakDbar Ω u w ↔
      ∀ (η : SmoothTestIn Ω) (I : Fin (q + 1) ↪o Fin n),
        weakDbarGraphCLM Ω η I (u, w) = 0 := by
  have heval (η : SmoothTestIn Ω) (I : Fin (q + 1) ↪o Fin n) :
      weakDbarGraphCLM Ω η I (u, w) = 0 ↔
        ∫ z in Ω, (w I : EuclideanSpace ℂ (Fin n) → ℂ) z * η.val z =
          -∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
            ∫ z in Ω, (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
              dbarCoord η.val (I r) z := by
    simp only [weakDbarGraphCLM, sub_apply, neg_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', PiLp.proj_apply, innerSL_apply_apply, smul_eq_mul, sub_eq_zero]
    rw [inner_conj_toLp_eq_setIntegral Ω η.property.1.continuous η.property.2.1 (w I)]
    simp_rw [inner_conj_toLp_eq_setIntegral Ω
      (continuous_dbarCoord_of_contDiff (η.property.1.of_le (by simp)) _)
      (hasCompactSupport_dbarCoord η.property.2.1 _)]
  exact ⟨fun h η I ↦ (heval η I).2 (h η.val η.property.1 η.property.2.1 η.property.2.2 I),
    fun h η hη hηc hηs I ↦ (heval ⟨η, hη, hηc, hηs⟩ I).1 (h ⟨η, hη, hηc, hηs⟩ I)⟩

/-- `∂̄ 0 = 0` in `L2DolbeaultForm`. -/
theorem hasL2WeakDbar_zero {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    HasL2WeakDbar Ω (0 : L2DolbeaultForm n q Ω) 0 :=
  hasL2WeakDbar_iff_forall_weakDbarGraphCLM_eq_zero.2 fun η I ↦
    map_zero (weakDbarGraphCLM Ω η I)

/-- Additivity of `Complex.HasL2WeakDbar`. -/
theorem HasL2WeakDbar.add {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u₁ u₂ : L2DolbeaultForm n q Ω} {w₁ w₂ : L2DolbeaultForm n (q + 1) Ω}
    (h₁ : HasL2WeakDbar Ω u₁ w₁) (h₂ : HasL2WeakDbar Ω u₂ w₂) :
    HasL2WeakDbar Ω (u₁ + u₂) (w₁ + w₂) :=
  hasL2WeakDbar_iff_forall_weakDbarGraphCLM_eq_zero.2 fun η I ↦ by
    change weakDbarGraphCLM Ω η I ((u₁, w₁) + (u₂, w₂)) = 0
    rw [map_add, hasL2WeakDbar_iff_forall_weakDbarGraphCLM_eq_zero.1 h₁ η I,
      hasL2WeakDbar_iff_forall_weakDbarGraphCLM_eq_zero.1 h₂ η I, add_zero]

/-- Scalar-multiplication compatibility of `Complex.HasL2WeakDbar`. -/
theorem HasL2WeakDbar.smul {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : L2DolbeaultForm n q Ω} {w : L2DolbeaultForm n (q + 1) Ω}
    (h : HasL2WeakDbar Ω u w) (c : ℂ) : HasL2WeakDbar Ω (c • u) (c • w) :=
  hasL2WeakDbar_iff_forall_weakDbarGraphCLM_eq_zero.2 fun η I ↦ by
    change weakDbarGraphCLM Ω η I (c • (u, w)) = 0
    rw [map_smul, hasL2WeakDbar_iff_forall_weakDbarGraphCLM_eq_zero.1 h η I, smul_zero]

/-- Negation compatibility of `Complex.HasL2WeakDbar`. -/
theorem HasL2WeakDbar.neg {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : L2DolbeaultForm n q Ω} {w : L2DolbeaultForm n (q + 1) Ω} (h : HasL2WeakDbar Ω u w) :
    HasL2WeakDbar Ω (-u) (-w) := by simpa using h.smul (-1 : ℂ)

/-- Subtraction compatibility of `Complex.HasL2WeakDbar`. -/
theorem HasL2WeakDbar.sub {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u₁ u₂ : L2DolbeaultForm n q Ω} {w₁ w₂ : L2DolbeaultForm n (q + 1) Ω}
    (h₁ : HasL2WeakDbar Ω u₁ w₁) (h₂ : HasL2WeakDbar Ω u₂ w₂) :
    HasL2WeakDbar Ω (u₁ - u₂) (w₁ - w₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- The graph of `Complex.HasL2WeakDbar` is closed in
`L2DolbeaultForm n q Ω × L2DolbeaultForm n (q + 1) Ω`. -/
theorem isClosed_graph_hasL2WeakDbar {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsClosed {p : L2DolbeaultForm n q Ω × L2DolbeaultForm n (q + 1) Ω |
      HasL2WeakDbar Ω p.1 p.2} := by
  have heq : {p : L2DolbeaultForm n q Ω × L2DolbeaultForm n (q + 1) Ω |
        HasL2WeakDbar Ω p.1 p.2} =
      ⋂ (η : SmoothTestIn Ω) (I : Fin (q + 1) ↪o Fin n),
        LinearMap.ker (weakDbarGraphCLM Ω η I).toLinearMap := by
    ext ⟨u, w⟩; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hasL2WeakDbar_iff_forall_weakDbarGraphCLM_eq_zero]; rfl
  rw [heq]
  exact isClosed_iInter fun η ↦ isClosed_iInter fun I ↦ (weakDbarGraphCLM Ω η I).isClosed_ker

private lemma l2DolbeaultForm_zero_apply_ae {n q : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (I : Fin q ↪o Fin n) :
    ((0 : L2DolbeaultForm n q Ω) I : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[volume.restrict Ω] 0 := by
  rw [PiLp.zero_apply]; exact Lp.coeFn_zero ℂ 2 (volume.restrict Ω)

private lemma l2DolbeaultForm_zero_mul_ae_zero {n q : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (I : Fin q ↪o Fin n)
    (g : EuclideanSpace ℂ (Fin n) → ℂ) :
    ∫ z in Ω, ((0 : L2DolbeaultForm n q Ω) I : EuclideanSpace ℂ (Fin n) → ℂ) z * g z = 0 :=
  integral_eq_zero_of_ae ((l2DolbeaultForm_zero_apply_ae Ω I).mono fun z hz ↦ by
    dsimp only; rw [hz, Pi.zero_apply, zero_mul])

private lemma locallyIntegrableOn_of_memLp_restrict {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : MemLp f 2 (μ.restrict U)) :
    LocallyIntegrableOn f U μ := by
  have : IsLocallyFiniteMeasure (μ.restrict U) :=
    Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  intro x hx
  obtain ⟨s, hs, hfs⟩ := (hf.locallyIntegrable one_le_two) x
  refine ⟨s ∩ U, nhdsWithin_le_nhds (Filter.inter_mem hs (hU.mem_nhds hx)), ?_⟩
  rw [IntegrableOn, ← Measure.restrict_restrict_of_subset Set.inter_subset_right]
  exact hfs.mono_set Set.inter_subset_left

private lemma lp_eq_zero_of_forall_smooth_compact_integral_eq_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (v : Lp ℂ 2 ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict Ω))
    (h : ∀ η : EuclideanSpace ℂ (Fin n) → ℂ,
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
        ∫ z in Ω, (v : EuclideanSpace ℂ (Fin n) → ℂ) z * η z = 0) :
    v = 0 := by
  let f : EuclideanSpace ℂ (Fin n) → ℂ := Ω.indicator (v : EuclideanSpace ℂ (Fin n) → ℂ)
  have hf_loc : LocallyIntegrableOn f Ω volume :=
    locallyIntegrableOn_congr_ae (locallyIntegrableOn_of_memLp_restrict hΩ (Lp.memLp v))
      ((ae_restrict_iff' hΩ.measurableSet).2 (.of_forall fun z hz ↦
        (Set.indicator_of_mem hz _).symm))
  have hreal (g : EuclideanSpace ℂ (Fin n) → ℝ) (hg : ContDiff ℝ ∞ g)
      (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ω) : ∫ z, g z • f z = 0 := by
    have h0 := h (fun z ↦ (g z : ℂ)) (Complex.ofRealCLM.contDiff.comp hg)
      (hgc.comp_left Complex.ofReal_zero) ((tsupport_comp_subset Complex.ofReal_zero g).trans hgs)
    rw [← h0, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun z hz ↦ by
      simp [f, Set.indicator_of_notMem hz]]
    exact setIntegral_congr_fun hΩ.measurableSet fun z hz ↦ by
      simp [f, Set.indicator_of_mem hz, Complex.real_smul, mul_comm]
  refine Lp.ext ?_
  filter_upwards [ae_restrict_of_ae (hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf_loc hreal),
    Lp.coeFn_zero ℂ 2 (volume.restrict Ω), ae_restrict_mem hΩ.measurableSet] with z hz1 hz2 hzΩ
  rw [hz2, Pi.zero_apply]
  simpa [f, Set.indicator_of_mem hzΩ] using hz1 hzΩ

/-- Weak `∂̄`-derivatives in `L2DolbeaultForm` are unique on open sets `Ω`. -/
theorem HasL2WeakDbar.unique {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : L2DolbeaultForm n q Ω} {w₁ w₂ : L2DolbeaultForm n (q + 1) Ω}
    (h₁ : HasL2WeakDbar Ω u w₁) (h₂ : HasL2WeakDbar Ω u w₂) :
    w₁ = w₂ := by
  rw [← sub_eq_zero]
  have h0 : HasL2WeakDbar Ω 0 (w₁ - w₂) := by simpa using h₁.sub h₂
  ext1 I
  refine lp_eq_zero_of_forall_smooth_compact_integral_eq_zero hΩ ((w₁ - w₂) I)
    fun η hη hηc hηs ↦ ?_
  have hR (r : Fin (q + 1)) :=
    l2DolbeaultForm_zero_mul_ae_zero Ω (removeOrderEmb I r) (fun z ↦ dbarCoord η (I r) z)
  have h0' := h0 η hη hηc hηs I
  simp_rw [hR, mul_zero, Finset.sum_const_zero, neg_zero] at h0'
  exact h0'

private lemma sum_fin_succ_pair_antisymm' {q : ℕ} (F : Fin (q + 2) → Fin (q + 1) → ℂ)
    (hanti : ∀ i j : Fin (q + 1), i ≤ j → F j.succ i + F i.castSucc j = 0) :
    ∑ r : Fin (q + 2), ∑ s : Fin (q + 1), F r s = 0 := by
  classical
  have hsplit (r : Fin (q + 2)) : ∑ s : Fin (q + 1), F r s =
      (∑ s ∈ Finset.univ.filter (fun s : Fin (q + 1) ↦ s.castSucc < r), F r s) +
      (∑ s ∈ Finset.univ.filter (fun s : Fin (q + 1) ↦ r ≤ s.castSucc), F r s) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin (q + 1) ↦ s.castSucc < r)]
    congr 2; ext s; simp [not_lt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ r : Fin (q + 2),
      ∑ s ∈ Finset.univ.filter (fun s : Fin (q + 1) ↦ s.castSucc < r), F r s) =
      ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) ↦ i ≤ j), F j.succ i := by
    rw [Fin.sum_univ_succ,
      show Finset.univ.filter (fun s : Fin (q + 1) ↦ s.castSucc < (0 : Fin (q + 2))) = ∅ by
        ext s; simp, Finset.sum_empty, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr
      (by ext i; simp [Fin.castSucc_lt_succ_iff]) fun _ _ ↦ rfl
  have h2 : (∑ r : Fin (q + 2),
      ∑ s ∈ Finset.univ.filter (fun s : Fin (q + 1) ↦ r ≤ s.castSucc), F r s) =
      ∑ j : Fin (q + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) ↦ i ≤ j), F i.castSucc j := by
    rw [Fin.sum_univ_castSucc,
      show Finset.univ.filter (fun s : Fin (q + 1) ↦ Fin.last (q + 1) ≤ s.castSucc) = ∅ by
        ext s; simp [Fin.le_def]; omega, Finset.sum_empty, add_zero]
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      simp [Fin.castSucc_le_castSucc_iff]
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i hi ↦ hanti i j (Finset.mem_filter.mp hi).2

/-- **Distributional complex property $\overline{\partial}^2 = 0$**: if `HasL2WeakDbar Ω u w`, then
`HasL2WeakDbar Ω w 0`. -/
theorem hasL2WeakDbar_zero_of_hasL2WeakDbar {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : L2DolbeaultForm n q Ω} {w : L2DolbeaultForm n (q + 1) Ω}
    (h : HasL2WeakDbar Ω u w) :
    HasL2WeakDbar Ω w 0 := by
  intro η hη hηc hηs K
  rw [l2DolbeaultForm_zero_mul_ae_zero Ω K η]
  have hexp (r : Fin (q + 2)) :
      ∫ z in Ω, (w (removeOrderEmb K r) : EuclideanSpace ℂ (Fin n) → ℂ) z * dbarCoord η (K r) z =
        -∑ s : Fin (q + 1), (-1 : ℂ) ^ (s : ℕ) *
          ∫ z in Ω, (u (removeOrderEmb (removeOrderEmb K r) s) :
            EuclideanSpace ℂ (Fin n) → ℂ) z *
            dbarCoord (dbarCoord η (K r)) (removeOrderEmb K r s) z :=
    h (dbarCoord η (K r)) (contDiff_dbarCoord hη (K r)) (hasCompactSupport_dbarCoord hηc (K r))
      ((tsupport_dbarCoord_subset η (K r)).trans hηs) (removeOrderEmb K r)
  simp_rw [hexp, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  symm
  refine sum_fin_succ_pair_antisymm'
    (fun r s ↦ (-1 : ℂ) ^ (r : ℕ) * ((-1 : ℂ) ^ (s : ℕ) *
      ∫ z in Ω, (u (removeOrderEmb (removeOrderEmb K r) s) :
        EuclideanSpace ℂ (Fin n) → ℂ) z *
        dbarCoord (dbarCoord η (K r)) (removeOrderEmb K r s) z))
    fun i j hij ↦ ?_
  have h1 : removeOrderEmb K j.succ i = K i.castSucc := by
    simp [removeOrderEmb_apply, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hij)]
  have h2 : removeOrderEmb K i.castSucc j = K j.succ := by
    simp [removeOrderEmb_apply,
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hij)]
  have hint_eq :
      ∫ z in Ω, (u (removeOrderEmb (removeOrderEmb K j.succ) i) :
          EuclideanSpace ℂ (Fin n) → ℂ) z *
          dbarCoord (dbarCoord η (K j.succ)) (removeOrderEmb K j.succ i) z =
        ∫ z in Ω, (u (removeOrderEmb (removeOrderEmb K i.castSucc) j) :
          EuclideanSpace ℂ (Fin n) → ℂ) z *
          dbarCoord (dbarCoord η (K i.castSucc)) (removeOrderEmb K i.castSucc j) z := by
    rw [removeOrderEmb_removeOrderEmb_of_le K hij, h1, h2]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [dbarCoord_comm (hη.contDiffAt.of_le (by simp)) (K j.succ) (K i.castSucc)]
  rw [hint_eq]
  simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
  ring

/-- Hilbert-space adjoint relation `∂̄* u = v` for `u : L2DolbeaultForm n (k + 1) Ω` and
`v : L2DolbeaultForm n k Ω`, requiring `⟪dg, u⟫ = ⟪g, v⟫` for every pair `(g, dg)` satisfying
`HasL2WeakDbar Ω g dg`. -/
def HasL2DbarAdjointPrev {n k : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (u : L2DolbeaultForm n (k + 1) Ω) (v : L2DolbeaultForm n k Ω) : Prop :=
  ∀ (g : L2DolbeaultForm n k Ω) (dg : L2DolbeaultForm n (k + 1) Ω),
    HasL2WeakDbar Ω g dg → ⟪dg, u⟫_ℂ = ⟪g, v⟫_ℂ

/-- Explicit unfolding of `Complex.HasL2DbarAdjointPrev`. -/
theorem hasL2DbarAdjointPrev_def {n k : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (u : L2DolbeaultForm n (k + 1) Ω) (v : L2DolbeaultForm n k Ω) :
    HasL2DbarAdjointPrev Ω u v =
      (∀ (g : L2DolbeaultForm n k Ω) (dg : L2DolbeaultForm n (k + 1) Ω),
        HasL2WeakDbar Ω g dg → ⟪dg, u⟫_ℂ = ⟪g, v⟫_ℂ) := by unfold HasL2DbarAdjointPrev; rfl

/-- Characterization of `Complex.HasL2DbarAdjointPrev`. -/
@[simp, grind =]
theorem hasL2DbarAdjointPrev_iff {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : L2DolbeaultForm n (k + 1) Ω} {v : L2DolbeaultForm n k Ω} :
    HasL2DbarAdjointPrev Ω u v ↔
      ∀ (g : L2DolbeaultForm n k Ω) (dg : L2DolbeaultForm n (k + 1) Ω),
        HasL2WeakDbar Ω g dg → ⟪dg, u⟫_ℂ = ⟪g, v⟫_ℂ := by
  unfold HasL2DbarAdjointPrev; exact Iff.rfl

/-- `∂̄* 0 = 0` in `L2DolbeaultForm`. -/
theorem hasL2DbarAdjointPrev_zero {n k : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    HasL2DbarAdjointPrev Ω (0 : L2DolbeaultForm n (k + 1) Ω) 0 := fun _ _ _ ↦ by simp

/-- Additivity of `Complex.HasL2DbarAdjointPrev`. -/
theorem HasL2DbarAdjointPrev.add {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u₁ u₂ : L2DolbeaultForm n (k + 1) Ω} {v₁ v₂ : L2DolbeaultForm n k Ω}
    (h₁ : HasL2DbarAdjointPrev Ω u₁ v₁) (h₂ : HasL2DbarAdjointPrev Ω u₂ v₂) :
    HasL2DbarAdjointPrev Ω (u₁ + u₂) (v₁ + v₂) := fun g dg hg ↦ by
  rw [inner_add_right, inner_add_right, h₁ g dg hg, h₂ g dg hg]

/-- Scalar-multiplication compatibility of `Complex.HasL2DbarAdjointPrev`. -/
theorem HasL2DbarAdjointPrev.smul {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : L2DolbeaultForm n (k + 1) Ω} {v : L2DolbeaultForm n k Ω}
    (h : HasL2DbarAdjointPrev Ω u v) (c : ℂ) :
    HasL2DbarAdjointPrev Ω (c • u) (c • v) := fun g dg hg ↦ by
  rw [inner_smul_right, inner_smul_right, h g dg hg]

/-- Negation compatibility of `Complex.HasL2DbarAdjointPrev`. -/
theorem HasL2DbarAdjointPrev.neg {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : L2DolbeaultForm n (k + 1) Ω} {v : L2DolbeaultForm n k Ω}
    (h : HasL2DbarAdjointPrev Ω u v) :
    HasL2DbarAdjointPrev Ω (-u) (-v) := by simpa using h.smul (-1 : ℂ)

/-- Subtraction compatibility of `Complex.HasL2DbarAdjointPrev`. -/
theorem HasL2DbarAdjointPrev.sub {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u₁ u₂ : L2DolbeaultForm n (k + 1) Ω} {v₁ v₂ : L2DolbeaultForm n k Ω}
    (h₁ : HasL2DbarAdjointPrev Ω u₁ v₁) (h₂ : HasL2DbarAdjointPrev Ω u₂ v₂) :
    HasL2DbarAdjointPrev Ω (u₁ - u₂) (v₁ - v₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- The graph of `Complex.HasL2DbarAdjointPrev` is closed in
`L2DolbeaultForm n (k + 1) Ω × L2DolbeaultForm n k Ω`. -/
theorem isClosed_graph_hasL2DbarAdjointPrev {n k : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsClosed {p : L2DolbeaultForm n (k + 1) Ω × L2DolbeaultForm n k Ω |
      HasL2DbarAdjointPrev Ω p.1 p.2} := by
  let L (g : L2DolbeaultForm n k Ω) (dg : L2DolbeaultForm n (k + 1) Ω) :
      (L2DolbeaultForm n (k + 1) Ω × L2DolbeaultForm n k Ω) →L[ℂ] ℂ :=
    (innerSL ℂ dg).comp (ContinuousLinearMap.fst ℂ _ _) -
      (innerSL ℂ g).comp (ContinuousLinearMap.snd ℂ _ _)
  have heq : {p : L2DolbeaultForm n (k + 1) Ω × L2DolbeaultForm n k Ω |
        HasL2DbarAdjointPrev Ω p.1 p.2} =
      ⋂ (g : L2DolbeaultForm n k Ω) (dg : L2DolbeaultForm n (k + 1) Ω)
        (_ : HasL2WeakDbar Ω g dg), LinearMap.ker (L g dg).toLinearMap := by
    ext ⟨u, v⟩; simp [HasL2DbarAdjointPrev, L, sub_eq_zero]
  rw [heq]
  exact isClosed_iInter fun g ↦ isClosed_iInter fun dg ↦ isClosed_iInter fun _ ↦
    (L g dg).isClosed_ker

/-- **Hilbert-space adjoint complex property $(\overline{\partial}^*)^2 = 0$**: if
`HasL2DbarAdjointPrev Ω u v`, then `HasL2DbarAdjointPrev Ω v 0`. -/
theorem hasL2DbarAdjointPrev_zero_of_hasL2DbarAdjointPrev {n k : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : L2DolbeaultForm n (k + 2) Ω} {v : L2DolbeaultForm n (k + 1) Ω}
    (h : HasL2DbarAdjointPrev Ω u v) :
    HasL2DbarAdjointPrev Ω v 0 := fun g dg hg ↦ by
  rw [← h dg 0 (hasL2WeakDbar_zero_of_hasL2WeakDbar hg), inner_zero_left, inner_zero_right]

/-! ### Coordinate Bridge to `HasWeakDelBarFormOn` and Smooth Compact Test Forms -/

private lemma piMeasEquiv_symm_apply {n : ℕ} (w : Fin n → ℂ) :
    (piMeasEquiv n).symm w = (piEquiv n).symm w := rfl

private lemma preimage_piMeasEquiv_symm {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    (piMeasEquiv n).symm ⁻¹' Ω = piEquiv n '' Ω := by
  ext z
  refine ⟨fun hz ↦ ⟨(piEquiv n).symm z, hz, (piEquiv n).apply_symm_apply z⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  change (piMeasEquiv n).symm (piEquiv n w) ∈ Ω
  rwa [piMeasEquiv_symm_apply, (piEquiv n).symm_apply_apply]

private lemma measurableSet_image_piEquiv {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : MeasurableSet Ω) : MeasurableSet (piEquiv n '' Ω) := by
  rw [← preimage_piMeasEquiv_symm]
  exact (piMeasEquiv n).symm.measurable hΩ

private lemma orderEmbEquivPowersetCard_coe {n k : ℕ} (I : Fin k ↪o Fin n) :
    (orderEmbEquivPowersetCard n k I).val = orderEmbToFinset I := rfl

private lemma measurePreserving_piMeasEquiv_symm_restrict {n : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    MeasurePreserving (piMeasEquiv n).symm
      ((piMeasure n).restrict (piEquiv n '' Ω))
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict Ω) := by
  have h := (measurePreserving_piMeasEquiv_symm n).restrict_preimage_emb
    (piMeasEquiv n).symm.measurableEmbedding Ω
  rwa [preimage_piMeasEquiv_symm] at h

private lemma measurePreserving_piMeasEquiv_restrict {n : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    MeasurePreserving (piMeasEquiv n)
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict Ω)
      ((piMeasure n).restrict (piEquiv n '' Ω)) :=
  (measurePreserving_piMeasEquiv_symm_restrict Ω).symm (piMeasEquiv n).symm

private lemma setIntegral_image_piEquiv {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (f : EuclideanSpace ℂ (Fin n) → E) :
    ∫ w in piEquiv n '' Ω, f ((piEquiv n).symm w) ∂(piMeasure n) = ∫ z in Ω, f z := by
  have h := (measurePreserving_piMeasEquiv_symm n).setIntegral_preimage_emb
    (piMeasEquiv n).symm.measurableEmbedding f Ω
  rwa [preimage_piMeasEquiv_symm] at h

private lemma memLp_lift_l2DolbeaultForm {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (u : L2DolbeaultForm n q Ω) {S : Finset (Fin n)}
    (hS : S ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
    MemLp (liftDolbeaultForm (fun J z ↦ (u J : EuclideanSpace ℂ (Fin n) → ℂ) z) S) 2
      ((piMeasure n).restrict (piEquiv n '' Ω)) := by
  have hcard : S.card = q := (Finset.mem_powersetCard.1 hS).2
  have heq : liftDolbeaultForm (fun K z ↦ (u K : EuclideanSpace ℂ (Fin n) → ℂ) z) S =
      (u (S.orderEmbOfFin hcard) : EuclideanSpace ℂ (Fin n) → ℂ) ∘ (piMeasEquiv n).symm :=
    funext fun w ↦ liftDolbeaultForm_apply_of_card _ hcard w
  rw [heq]
  exact (Lp.memLp (u (S.orderEmbOfFin hcard))).comp_measurePreserving
    (measurePreserving_piMeasEquiv_symm_restrict Ω)

private lemma norm_sq_l2DolbeaultForm_eq_sum_integral_lift {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : MeasurableSet Ω)
    (u : L2DolbeaultForm n q Ω) :
    ‖u‖ ^ 2 =
      ∑ S ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ∫ w in piEquiv n '' Ω,
          ‖liftDolbeaultForm (fun J z ↦ (u J : EuclideanSpace ℂ (Fin n) → ℂ) z) S w‖ ^ 2
            ∂(piMeasure n) := by
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_attach (powersetCard q Finset.univ)]
  refine Fintype.sum_equiv (orderEmbEquivPowersetCard n q) _ _ fun J ↦ ?_
  have hint : ‖u J‖ ^ 2 = ∫ z in Ω, ‖(u J : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (u J), RCLike.re_to_complex, L2.inner_def,
      ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (u J) (u J))]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only
      rw [Complex.reCLM_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)])
  rw [hint, ← setIntegral_image_piEquiv Ω (fun z ↦ ‖(u J : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ^ 2)]
  refine setIntegral_congr_fun (measurableSet_image_piEquiv hΩ) fun w _ ↦ ?_
  change ‖(u J : EuclideanSpace ℂ (Fin n) → ℂ) ((piEquiv n).symm w)‖ ^ 2 =
    ‖liftDolbeaultForm (fun K z ↦ (u K : EuclideanSpace ℂ (Fin n) → ℂ) z)
      (orderEmbEquivPowersetCard n q J).val w‖ ^ 2
  rw [orderEmbEquivPowersetCard_coe, liftDolbeaultForm_orderEmbToFinset]

private lemma setIntegral_lift_mul_comp_piEquiv {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (w : L2DolbeaultForm n q Ω) (I : Fin q ↪o Fin n)
    {ηt : (Fin n → ℂ) → ℂ} (hηt_ts : tsupport ηt ⊆ piEquiv n '' Ω) :
    ∫ y, liftDolbeaultForm (fun K z ↦ (w K : EuclideanSpace ℂ (Fin n) → ℂ) z)
        (orderEmbToFinset I) y * ηt y ∂(piMeasure n) =
      ∫ z in Ω, (w I : EuclideanSpace ℂ (Fin n) → ℂ) z * ηt (piEquiv n z) := by
  have hU : IsOpen (piEquiv n '' Ω) := (piEquiv n).toHomeomorph.isOpenMap Ω hΩ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := piEquiv n '' Ω) fun y hy ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hηt_ts hm)],
    ← setIntegral_image_piEquiv Ω (fun z ↦ (w I : EuclideanSpace ℂ (Fin n) → ℂ) z *
      ηt (piEquiv n z))]
  refine setIntegral_congr_fun hU.measurableSet fun y _ ↦ ?_
  rw [liftDolbeaultForm_orderEmbToFinset, (piEquiv n).apply_symm_apply]

private lemma sum_lift_mul_conjWirtingerDeriv {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (u : L2DolbeaultForm n q Ω) (I : Fin (q + 1) ↪o Fin n)
    {ηt : (Fin n → ℂ) → ℂ} (hηt_ts : tsupport ηt ⊆ piEquiv n '' Ω) :
    -∑ j ∈ orderEmbToFinset I, (-1 : ℂ) ^ #{i ∈ orderEmbToFinset I | i < j} *
        ∫ y, liftDolbeaultForm (fun K z ↦ (u K : EuclideanSpace ℂ (Fin n) → ℂ) z)
          ((orderEmbToFinset I).erase j) y *
          conjWirtingerDeriv ηt y (Pi.single j 1) ∂(piMeasure n) =
      -∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
        ∫ z in Ω, (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
          dbarCoord (ηt ∘ piEquiv n) (I r) z := by
  have hU : IsOpen (piEquiv n '' Ω) := (piEquiv n).toHomeomorph.isOpenMap Ω hΩ
  rw [neg_inj, orderEmbToFinset_def I, Finset.sum_image fun _ _ _ _ heq ↦ I.injective heq,
    ← orderEmbToFinset_def I]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [card_filter_lt_orderEmbToFinset I r, ← orderEmbToFinset_removeOrderEmb I r]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := piEquiv n '' Ω) fun y hy ↦ by
    simp [(notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hy (hηt_ts hm)).conjWirtingerDeriv_eq],
    ← setIntegral_image_piEquiv Ω (fun z ↦
      (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
        dbarCoord (ηt ∘ piEquiv n) (I r) z)]
  refine setIntegral_congr_fun hU.measurableSet fun y _ ↦ ?_
  rw [liftDolbeaultForm_orderEmbToFinset]
  congr 1
  have hcomp : conjWirtingerDeriv ηt y (Pi.single (I r) 1) =
      conjWirtingerDeriv (fun w ↦ (ηt ∘ piEquiv n) ((piEquiv n).symm w))
        (piEquiv n ((piEquiv n).symm y)) (Pi.single (I r) 1) := by simp
  rw [hcomp, conjWirtingerDeriv_comp_piEquiv_symm (I r)]

private lemma hasL2WeakDbar_iff_hasWeakDelBarFormOn {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (u : L2DolbeaultForm n q Ω) (w : L2DolbeaultForm n (q + 1) Ω) :
    HasL2WeakDbar Ω u w ↔
      HasWeakDelBarFormOn (piMeasure n) (piEquiv n '' Ω) q
        (liftDolbeaultForm fun J z ↦ (u J : EuclideanSpace ℂ (Fin n) → ℂ) z)
        (liftDolbeaultForm fun I z ↦ (w I : EuclideanSpace ℂ (Fin n) → ℂ) z) := by
  let U : Set (Fin n → ℂ) := piEquiv n '' Ω
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap Ω hΩ
  refine ⟨fun h ↦ ⟨fun _ hK ↦ locallyIntegrableOn_of_memLp_restrict hU
      (memLp_lift_l2DolbeaultForm u hK),
    fun _ hI ↦ locallyIntegrableOn_of_memLp_restrict hU (memLp_lift_l2DolbeaultForm w hI),
    fun ηt hηt hηtc hηts S hS ↦ ?_⟩, fun ⟨_, _, hweak⟩ η hη hηc hηs I ↦ ?_⟩
  · let I : Fin (q + 1) ↪o Fin n := (orderEmbEquivPowersetCard n (q + 1)).symm ⟨S, hS⟩
    have hIS : orderEmbToFinset I = S :=
      congrArg Subtype.val ((orderEmbEquivPowersetCard n (q + 1)).apply_symm_apply ⟨S, hS⟩)
    have hη_ts : tsupport (ηt ∘ piEquiv n) ⊆ Ω := by
      change tsupport (ηt ∘ (piEquiv n).toHomeomorph) ⊆ Ω
      rw [tsupport_comp_eq_preimage ηt (piEquiv n).toHomeomorph]
      rintro z hz; obtain ⟨y, hy, hyeq⟩ := hηts hz; rwa [(piEquiv n).injective hyeq] at hy
    rw [← hIS, setIntegral_lift_mul_comp_piEquiv hΩ w I hηts,
      sum_lift_mul_conjWirtingerDeriv hΩ u I hηts]
    exact h (ηt ∘ piEquiv n)
      (hηt.comp ((piEquiv n).toContinuousLinearMap.restrictScalars ℝ).contDiff)
      (hηtc.comp_homeomorph (piEquiv n).toHomeomorph) hη_ts I
  · let ηt : (Fin n → ℂ) → ℂ := η ∘ (piEquiv n).symm
    have hηt_ts : tsupport ηt ⊆ U := by
      change tsupport (η ∘ (piEquiv n).symm.toHomeomorph) ⊆ U
      rw [tsupport_comp_eq_preimage η (piEquiv n).symm.toHomeomorph]
      exact fun y hy ↦ ⟨(piEquiv n).symm y, hηs hy, (piEquiv n).apply_symm_apply y⟩
    have hcomp_η : ηt ∘ piEquiv n = η := funext fun z ↦ by simp [ηt]
    have hid := hweak ηt
      (hη.comp ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff)
      (hηc.comp_homeomorph (piEquiv n).symm.toHomeomorph) hηt_ts
      (orderEmbToFinset I) (orderEmbToFinset_mem_powersetCard I)
    rwa [setIntegral_lift_mul_comp_piEquiv hΩ w I hηt_ts,
      sum_lift_mul_conjWirtingerDeriv hΩ u I hηt_ts, hcomp_η] at hid

private noncomputable def singleSmoothL2 {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (J₀ : Fin q ↪o Fin n) (η : SmoothTestIn Ω) : L2DolbeaultForm n q Ω :=
  WithLp.toLp 2 fun J ↦
    if J = J₀ then
      (memLp_restrict_of_continuous_compact Ω η.property.1.continuous η.property.2.1).toLp η.val
    else 0

private lemma inner_singleSmoothL2 {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (J₀ : Fin q ↪o Fin n) (η : SmoothTestIn Ω) (f : L2DolbeaultForm n q Ω) :
    ⟪singleSmoothL2 Ω J₀ η, f⟫_ℂ =
      ∫ z in Ω, conj (η.val z) * (f J₀ : EuclideanSpace ℂ (Fin n) → ℂ) z := by
  have hm := memLp_restrict_of_continuous_compact Ω η.property.1.continuous η.property.2.1
  rw [PiLp.inner_apply, Finset.sum_eq_single J₀
    (fun J _ hne ↦ by simp [singleSmoothL2, hne]) (fun h ↦ absurd (Finset.mem_univ J₀) h)]
  simp only [singleSmoothL2, WithLp.ofLp_toLp, ↓reduceIte, L2.inner_def]
  refine integral_congr_ae ((MemLp.coeFn_toLp hm).mono fun z hz ↦ ?_)
  dsimp only; rw [hz, RCLike.inner_apply, starRingEnd_apply, mul_comm]

private lemma integral_mul_eq_inner_singleSmoothL2_conjTest {n q : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (J₀ : Fin q ↪o Fin n)
    {η : EuclideanSpace ℂ (Fin n) → ℂ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) (f : L2DolbeaultForm n q Ω) :
    ∫ z in Ω, (f J₀ : EuclideanSpace ℂ (Fin n) → ℂ) z * η z =
      ⟪singleSmoothL2 Ω J₀ (conjTest hη hηc hηs), f⟫_ℂ := by
  rw [inner_singleSmoothL2]
  exact integral_congr_ae (.of_forall fun z ↦ by simp [conjTest, mul_comm])

private lemma exists_hasL2WeakDbar_singleSmoothL2 {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (J₀ : Fin q ↪o Fin n) (η : SmoothTestIn Ω) :
    ∃ dw : L2DolbeaultForm n (q + 1) Ω, HasL2WeakDbar Ω (singleSmoothL2 Ω J₀ η) dw := by
  let f : DolbeaultForm n q := fun J z ↦ if J = J₀ then η.val z else 0
  have hf_sm (J : Fin q ↪o Fin n) : ContDiff ℝ ∞ (f J) := by
    dsimp only [f]; split_ifs; exacts [η.property.1, contDiff_const]
  have hdf_cont (I : Fin (q + 1) ↪o Fin n) : Continuous (dbar f I) := by
    rw [funext (dbar_apply f I)]
    exact continuous_finsetSum Finset.univ fun r _ ↦
      continuous_const.mul (continuous_dbarCoord_of_contDiff ((hf_sm _).of_le (by simp)) (I r))
  have hdf_cpt (I : Fin (q + 1) ↪o Fin n) : HasCompactSupport (dbar f I) :=
    η.property.2.1.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun z hz ↦ by
      by_contra hnot
      have h0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      exact hz (by
        rw [dbar_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hf0 : f (removeOrderEmb I r) =ᶠ[𝓝 z] 0 :=
          h0.mono fun y hy ↦ by dsimp only [f]; split_ifs <;> simp [hy]
        rw [dbarCoord_def, hf0.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp))
      (isClosed_tsupport _))
  have hmem_dw (I) := memLp_restrict_of_continuous_compact Ω (hdf_cont I) (hdf_cpt I)
  let dw : L2DolbeaultForm n (q + 1) Ω := WithLp.toLp 2 fun I ↦ (hmem_dw I).toLp (dbar f I)
  refine ⟨dw, (hasL2WeakDbar_iff_hasWeakDelBarFormOn hΩ _ dw).2 ?_⟩
  let U : Set (Fin n → ℂ) := piEquiv n '' Ω
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap Ω hΩ
  have hft_c1 (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      ContDiffOn ℝ 1 (liftDolbeaultForm f K) U := by
    rw [funext (liftDolbeaultForm_apply_of_card f (Finset.mem_powersetCard.1 hK).2)]
    exact ((hf_sm _).of_le (by simp)).comp
      ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff |>.contDiffOn
  refine (HasWeakDelBarFormOn.of_contDiffOn (μ := piMeasure n) hU hft_c1).congr_ae hU ?_ ?_
  · intro K hK
    have hcard : K.card = q := (Finset.mem_powersetCard.1 hK).2
    have hm_η := memLp_restrict_of_continuous_compact Ω η.property.1.continuous η.property.2.1
    have hae_J : (singleSmoothL2 Ω J₀ η (K.orderEmbOfFin hcard) : EuclideanSpace ℂ (Fin n) → ℂ)
        =ᵐ[volume.restrict Ω] f (K.orderEmbOfFin hcard) := by
      simp only [singleSmoothL2, WithLp.ofLp_toLp, f]
      by_cases hJ : K.orderEmbOfFin hcard = J₀
      · simp only [hJ, ↓reduceIte]; exact MemLp.coeFn_toLp hm_η
      · simp only [hJ, ↓reduceIte]; exact Lp.coeFn_zero ℂ 2 (volume.restrict Ω)
    exact ((measurePreserving_piMeasEquiv_symm_restrict Ω).quasiMeasurePreserving.ae_eq_comp
      hae_J.symm).mono fun w hw ↦ by
        rw [liftDolbeaultForm_apply_of_card _ hcard, liftDolbeaultForm_apply_of_card _ hcard]
        exact hw
  · intro M hM
    let I : Fin (q + 1) ↪o Fin n := (orderEmbEquivPowersetCard n (q + 1)).symm ⟨M, hM⟩
    have hIM : orderEmbToFinset I = M :=
      congrArg Subtype.val ((orderEmbEquivPowersetCard n (q + 1)).apply_symm_apply ⟨M, hM⟩)
    refine ((measurePreserving_piMeasEquiv_symm_restrict Ω).quasiMeasurePreserving.ae_eq_comp
      (MemLp.coeFn_toLp (hmem_dw I)).symm).mono fun w hw ↦ ?_
    have hw_eq : w = piEquiv n ((piEquiv n).symm w) := ((piEquiv n).apply_symm_apply w).symm
    rw [← hIM, liftDolbeaultForm_orderEmbToFinset]
    conv_lhs => rw [hw_eq, delBarCoeff_liftDolbeaultForm]
    exact hw

/-- Hilbert-space `∂̄*`-adjoints in `L2DolbeaultForm` are unique on open sets `Ω`. -/
theorem HasL2DbarAdjointPrev.unique {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) {u : L2DolbeaultForm n (k + 1) Ω} {v₁ v₂ : L2DolbeaultForm n k Ω}
    (h₁ : HasL2DbarAdjointPrev Ω u v₁) (h₂ : HasL2DbarAdjointPrev Ω u v₂) :
    v₁ = v₂ := by
  rw [← sub_eq_zero]
  have h0 : HasL2DbarAdjointPrev Ω 0 (v₁ - v₂) := by simpa using h₁.sub h₂
  ext1 J₀
  refine lp_eq_zero_of_forall_smooth_compact_integral_eq_zero hΩ ((v₁ - v₂) J₀)
    fun η hη hηc hηs ↦ ?_
  obtain ⟨dw, hdw⟩ := exists_hasL2WeakDbar_singleSmoothL2 hΩ J₀ (conjTest hη hηc hηs)
  have hid := h0 (singleSmoothL2 Ω J₀ (conjTest hη hηc hηs)) dw hdw
  rw [inner_zero_right] at hid
  exact (integral_mul_eq_inner_singleSmoothL2_conjTest Ω J₀ hη hηc hηs (v₁ - v₂)).trans hid.symm

private lemma exists_hasL2DbarAdjointPrev_singleSmoothL2 {n k : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (J₀ : Fin (k + 1) ↪o Fin n) (η : SmoothTestIn Ω) :
    ∃ v : L2DolbeaultForm n k Ω, HasL2DbarAdjointPrev Ω (singleSmoothL2 Ω J₀ η) v := by
  let s := conjTest η.property.1 η.property.2.1 η.property.2.2
  let v_fn (K : Fin k ↪o Fin n) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
    -∑ r : Fin (k + 1),
      if removeOrderEmb J₀ r = K then (-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord s.val (J₀ r) z) else 0
  have hv_cont (K : Fin k ↪o Fin n) : Continuous (v_fn K) :=
    (continuous_finsetSum Finset.univ fun r _ ↦ by
      split_ifs
      · exact continuous_const.mul
          (continuous_conj.comp (continuous_dbarCoord_of_contDiff (s.property.1.of_le (by simp))
              (J₀ r)))
      · exact continuous_const).neg
  have hv_cpt (K : Fin k ↪o Fin n) : HasCompactSupport (v_fn K) :=
    s.property.2.1.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun z hz ↦ by
      by_contra hnot
      have h0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      exact hz (by
        dsimp only [v_fn]; rw [neg_eq_zero]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        split_ifs
        · rw [dbarCoord_def, h0.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp
        · rfl)) (isClosed_tsupport s.val))
  have hm_v (K) := memLp_restrict_of_continuous_compact Ω (hv_cont K) (hv_cpt K)
  let v : L2DolbeaultForm n k Ω := WithLp.toLp 2 fun K ↦ (hm_v K).toLp (v_fn K)
  refine ⟨v, fun g dg hg ↦ ?_⟩
  have hid := congrArg conj (hg s.val s.property.1 s.property.2.1 s.property.2.2 J₀)
  have hL : conj (∫ z in Ω, (dg J₀ : EuclideanSpace ℂ (Fin n) → ℂ) z * s.val z) =
      ⟪dg, singleSmoothL2 Ω J₀ η⟫_ℂ := by
    rw [← inner_conj_symm, inner_singleSmoothL2]
    exact congrArg conj (integral_congr_ae (.of_forall fun z ↦ by simp [s, conjTest, mul_comm]))
  have hd (r : Fin (k + 1)) :
      MemLp (fun z ↦ conj (dbarCoord s.val (J₀ r) z)) 2 (volume.restrict Ω) :=
    memLp_restrict_of_continuous_compact Ω
      (continuous_conj.comp (continuous_dbarCoord_of_contDiff (s.property.1.of_le (by simp))
          (J₀ r)))
      ((hasCompactSupport_dbarCoord s.property.2.1 (J₀ r)).comp_left (map_zero _))
  have hterm_int (K : Fin k ↪o Fin n) (r : Fin (k + 1)) :
      IntegrableOn (fun z ↦ conj ((g K : EuclideanSpace ℂ (Fin n) → ℂ) z) *
        (if removeOrderEmb J₀ r = K then
          (-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord s.val (J₀ r) z) else 0)) Ω volume := by
    split_ifs
    · exact ((L2.integrable_inner (𝕜 := ℂ) (g K) ((hd r).toLp _)).const_mul
        ((-1 : ℂ) ^ (r : ℕ))).congr ((MemLp.coeFn_toLp (hd r)).mono fun z hz ↦ by
          dsimp only; rw [hz, RCLike.inner_apply, starRingEnd_apply]; ring)
    · simp only [mul_zero, integrableOn_zero]
  have hK_sum (K : Fin k ↪o Fin n) :
      ⟪g K, v K⟫_ℂ = -∑ r : Fin (k + 1), ∫ z in Ω, conj ((g K : EuclideanSpace ℂ (Fin n) → ℂ) z) *
        (if removeOrderEmb J₀ r = K then
          (-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord s.val (J₀ r) z) else 0) := by
    have hK_int : ⟪g K, v K⟫_ℂ =
        ∫ z in Ω, conj ((g K : EuclideanSpace ℂ (Fin n) → ℂ) z) * v_fn K z := by
      simp only [v, L2.inner_def]
      refine integral_congr_ae ((MemLp.coeFn_toLp (hm_v K)).mono fun z hz ↦ ?_)
      dsimp only; rw [hz, RCLike.inner_apply, starRingEnd_apply, mul_comm]
    rw [hK_int]; simp_rw [v_fn, mul_neg, Finset.mul_sum]
    rw [integral_neg, MeasureTheory.integral_finsetSum _ fun r _ ↦ hterm_int K r]
  have hr_eval (r : Fin (k + 1)) :
      (∑ K : Fin k ↪o Fin n, ∫ z in Ω, conj ((g K : EuclideanSpace ℂ (Fin n) → ℂ) z) *
          (if removeOrderEmb J₀ r = K then
            (-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord s.val (J₀ r) z) else 0)) =
        (-1 : ℂ) ^ (r : ℕ) * conj (∫ z in Ω, (g (removeOrderEmb J₀ r) :
          EuclideanSpace ℂ (Fin n) → ℂ) z * dbarCoord s.val (J₀ r) z) := by
    rw [Finset.sum_eq_single (removeOrderEmb J₀ r)
      (fun K _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
    rw [show (fun z ↦ conj ((g (removeOrderEmb J₀ r) : EuclideanSpace ℂ (Fin n) → ℂ) z) *
        ((-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord s.val (J₀ r) z))) =
        fun z ↦ (-1 : ℂ) ^ (r : ℕ) *
          conj ((g (removeOrderEmb J₀ r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
            dbarCoord s.val (J₀ r) z) from funext fun z ↦ by rw [map_mul]; ring]
    rw [integral_const_mul, ← integral_conj]
  have hR : conj (-∑ r : Fin (k + 1), (-1 : ℂ) ^ (r : ℕ) *
        ∫ z in Ω, (g (removeOrderEmb J₀ r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
          dbarCoord s.val (J₀ r) z) = ⟪g, v⟫_ℂ := by
    rw [PiLp.inner_apply]; simp_rw [hK_sum, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]; simp_rw [hr_eval]
    simp only [map_neg, map_sum, map_mul, map_pow, map_one]
  exact (hL.symm.trans hid).trans hR

end L2WeakOperators

/-! ### Dirichlet–Neumann Energy Form, Coercivity, and Operator $N_q$ -/

section DbarNeumann

private noncomputable def weakDbarRep {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (u : L2DolbeaultForm n q Ω) : L2DolbeaultForm n (q + 1) Ω :=
  @dite _ (∃ w, HasL2WeakDbar Ω u w) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

private noncomputable def weakDbarAdjRep {n k : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (u : L2DolbeaultForm n (k + 1) Ω) : L2DolbeaultForm n k Ω :=
  @dite _ (∃ v, HasL2DbarAdjointPrev Ω u v) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

private lemma hasL2WeakDbar_weakDbarRep {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : L2DolbeaultForm n q Ω} (h : ∃ w, HasL2WeakDbar Ω u w) :
    HasL2WeakDbar Ω u (weakDbarRep Ω u) := by
  rw [weakDbarRep]; split_ifs; exact h.choose_spec

private lemma weakDbarRep_eq_of_hasL2WeakDbar {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) {u : L2DolbeaultForm n q Ω} {w : L2DolbeaultForm n (q + 1) Ω}
    (hw : HasL2WeakDbar Ω u w) : weakDbarRep Ω u = w :=
  (hasL2WeakDbar_weakDbarRep ⟨w, hw⟩).unique hΩ hw

private lemma hasL2DbarAdjointPrev_weakDbarAdjRep {n k : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} {u : L2DolbeaultForm n (k + 1) Ω}
    (h : ∃ v, HasL2DbarAdjointPrev Ω u v) :
    HasL2DbarAdjointPrev Ω u (weakDbarAdjRep Ω u) := by
  rw [weakDbarAdjRep]; split_ifs; exact h.choose_spec

private lemma weakDbarAdjRep_eq_of_hasL2DbarAdjointPrev {n k : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : L2DolbeaultForm n (k + 1) Ω} {v : L2DolbeaultForm n k Ω}
    (hv : HasL2DbarAdjointPrev Ω u v) : weakDbarAdjRep Ω u = v :=
  (hasL2DbarAdjointPrev_weakDbarAdjRep ⟨v, hv⟩).unique hΩ hv

/-- The **$\overline{\partial}$-Neumann form domain** $\mathcal{D}_q(\Omega)$ in
`L2DolbeaultForm n q Ω`: $\mathrm{dom}(\overline{\partial}_0)$ when `q = 0`, and
$\mathrm{dom}(\overline{\partial}_q) \cap \mathrm{dom}(\overline{\partial}_q^*)$ when
`q = k + 1`. -/
def dbarNeumannFormDomain {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) (q : ℕ) :
    Submodule ℂ (L2DolbeaultForm n q Ω) :=
  match q with
  | 0 =>
    { carrier := {u | ∃ w : L2DolbeaultForm n 1 Ω, HasL2WeakDbar Ω u w}
      zero_mem' := ⟨0, hasL2WeakDbar_zero Ω⟩
      add_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦ ⟨w₁ + w₂, h₁.add h₂⟩
      smul_mem' := fun c _ ⟨w, h⟩ ↦ ⟨c • w, h.smul c⟩ }
  | k + 1 =>
    { carrier := {u | (∃ w : L2DolbeaultForm n (k + 2) Ω, HasL2WeakDbar Ω u w) ∧
        (∃ v : L2DolbeaultForm n k Ω, HasL2DbarAdjointPrev Ω u v)}
      zero_mem' := ⟨⟨0, hasL2WeakDbar_zero Ω⟩, ⟨0, hasL2DbarAdjointPrev_zero Ω⟩⟩
      add_mem' := fun ⟨⟨w₁, hw₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨w₂, hw₂⟩, ⟨v₂, hv₂⟩⟩ ↦
        ⟨⟨w₁ + w₂, hw₁.add hw₂⟩, ⟨v₁ + v₂, hv₁.add hv₂⟩⟩
      smul_mem' := fun c _ ⟨⟨w, hw⟩, ⟨v, hv⟩⟩ ↦ ⟨⟨c • w, hw.smul c⟩, ⟨c • v, hv.smul c⟩⟩ }

/-- Membership characterization for `Complex.dbarNeumannFormDomain` at degree `0`. -/
theorem mem_dbarNeumannFormDomain_zero_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : L2DolbeaultForm n 0 Ω} :
    u ∈ dbarNeumannFormDomain Ω 0 ↔ ∃ w : L2DolbeaultForm n 1 Ω, HasL2WeakDbar Ω u w := by
  unfold dbarNeumannFormDomain; exact Iff.rfl

/-- Membership characterization for `Complex.dbarNeumannFormDomain` at degree `k + 1`. -/
theorem mem_dbarNeumannFormDomain_succ_iff {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : L2DolbeaultForm n (k + 1) Ω} :
    u ∈ dbarNeumannFormDomain Ω (k + 1) ↔
      (∃ w : L2DolbeaultForm n (k + 2) Ω, HasL2WeakDbar Ω u w) ∧
      (∃ v : L2DolbeaultForm n k Ω, HasL2DbarAdjointPrev Ω u v) := by
  unfold dbarNeumannFormDomain; exact Iff.rfl

/-- The **Dirichlet–Neumann sesquilinear form** $Q_q(u_1, u_2)$ on `L2DolbeaultForm n q Ω`,
given by `⟪∂̄ u₁, ∂̄ u₂⟫` at `q = 0` and `⟪∂̄ u₁, ∂̄ u₂⟫ + ⟪∂̄* u₁, ∂̄* u₂⟫` at `q = k + 1`. -/
noncomputable def dbarNeumannSesqForm {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (u₁ u₂ : L2DolbeaultForm n q Ω) : ℂ :=
  match q with
  | 0 => ⟪weakDbarRep Ω u₁, weakDbarRep Ω u₂⟫_ℂ
  | _ + 1 => ⟪weakDbarRep Ω u₁, weakDbarRep Ω u₂⟫_ℂ + ⟪weakDbarAdjRep Ω u₁, weakDbarAdjRep Ω u₂⟫_ℂ

/-- The **Dirichlet–Neumann quadratic form** $Q_q(u) = \mathrm{Re}\,Q_q(u, u)$ on
`L2DolbeaultForm n q Ω`. -/
noncomputable def dbarNeumannQuadForm {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (u : L2DolbeaultForm n q Ω) : ℝ :=
  (dbarNeumannSesqForm Ω u u).re

/-- Explicit function-level unfolding of `Complex.dbarNeumannQuadForm`. -/
theorem dbarNeumannQuadForm_def {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    dbarNeumannQuadForm (n := n) (q := q) Ω = fun u ↦ (dbarNeumannSesqForm Ω u u).re := by
  unfold dbarNeumannQuadForm; rfl

/-- Pointwise evaluation of `Complex.dbarNeumannQuadForm`. -/
@[simp]
theorem dbarNeumannQuadForm_apply {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (u : L2DolbeaultForm n q Ω) :
    dbarNeumannQuadForm Ω u = (dbarNeumannSesqForm Ω u u).re := by
  unfold dbarNeumannQuadForm; rfl

/-- Canonical expression for `Complex.dbarNeumannSesqForm` at degree `0` on open sets `Ω`. -/
theorem dbarNeumannSesqForm_zero_eq {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u₁ u₂ : L2DolbeaultForm n 0 Ω} {w₁ w₂ : L2DolbeaultForm n 1 Ω}
    (h₁ : HasL2WeakDbar Ω u₁ w₁) (h₂ : HasL2WeakDbar Ω u₂ w₂) :
    dbarNeumannSesqForm Ω u₁ u₂ = ⟪w₁, w₂⟫_ℂ := by
  dsimp only [dbarNeumannSesqForm]
  rw [weakDbarRep_eq_of_hasL2WeakDbar hΩ h₁, weakDbarRep_eq_of_hasL2WeakDbar hΩ h₂]

/-- Canonical expression for `Complex.dbarNeumannSesqForm` at degree `k + 1` on open sets `Ω`. -/
theorem dbarNeumannSesqForm_succ_eq {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u₁ u₂ : L2DolbeaultForm n (k + 1) Ω} {w₁ w₂ : L2DolbeaultForm n (k + 2) Ω}
    {v₁ v₂ : L2DolbeaultForm n k Ω}
    (hw₁ : HasL2WeakDbar Ω u₁ w₁) (hw₂ : HasL2WeakDbar Ω u₂ w₂)
    (hv₁ : HasL2DbarAdjointPrev Ω u₁ v₁) (hv₂ : HasL2DbarAdjointPrev Ω u₂ v₂) :
    dbarNeumannSesqForm Ω u₁ u₂ = ⟪w₁, w₂⟫_ℂ + ⟪v₁, v₂⟫_ℂ := by
  dsimp only [dbarNeumannSesqForm]
  rw [weakDbarRep_eq_of_hasL2WeakDbar hΩ hw₁, weakDbarRep_eq_of_hasL2WeakDbar hΩ hw₂,
    weakDbarAdjRep_eq_of_hasL2DbarAdjointPrev hΩ hv₁,
    weakDbarAdjRep_eq_of_hasL2DbarAdjointPrev hΩ hv₂]

/-- Canonical expression for `Complex.dbarNeumannQuadForm` at degree `0` on open sets `Ω`. -/
theorem dbarNeumannQuadForm_zero_eq {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : L2DolbeaultForm n 0 Ω} {w : L2DolbeaultForm n 1 Ω} (hw : HasL2WeakDbar Ω u w) :
    dbarNeumannQuadForm Ω u = ‖w‖ ^ 2 := by
  rw [dbarNeumannQuadForm_apply, dbarNeumannSesqForm_zero_eq hΩ hw hw, ← RCLike.re_to_complex]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) w

/-- Canonical expression for `Complex.dbarNeumannQuadForm` at degree `k + 1` on open sets `Ω`. -/
theorem dbarNeumannQuadForm_succ_eq {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : L2DolbeaultForm n (k + 1) Ω} {w : L2DolbeaultForm n (k + 2) Ω} {v : L2DolbeaultForm n k Ω}
    (hw : HasL2WeakDbar Ω u w) (hv : HasL2DbarAdjointPrev Ω u v) :
    dbarNeumannQuadForm Ω u = ‖w‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [dbarNeumannQuadForm_apply, dbarNeumannSesqForm_succ_eq hΩ hw hw hv hv, Complex.add_re,
    ← RCLike.re_to_complex, ← RCLike.re_to_complex, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

/-- The Dirichlet–Neumann quadratic form is nonnegative everywhere. -/
theorem dbarNeumannQuadForm_nonneg {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (u : L2DolbeaultForm n q Ω) :
    0 ≤ dbarNeumannQuadForm Ω u := by
  rw [dbarNeumannQuadForm_apply]
  cases q with
  | zero =>
    dsimp only [dbarNeumannSesqForm]
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]; positivity
  | succ _ =>
    dsimp only [dbarNeumannSesqForm]
    rw [Complex.add_re, ← RCLike.re_to_complex, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq, inner_self_eq_norm_sq]; positivity

private lemma dbarNeumannSesqForm_zero_right {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (φ : L2DolbeaultForm n q Ω) :
    dbarNeumannSesqForm Ω φ 0 = 0 := by
  cases q <;> dsimp only [dbarNeumannSesqForm]
  · rw [weakDbarRep_eq_of_hasL2WeakDbar hΩ (hasL2WeakDbar_zero Ω), inner_zero_right]
  · rw [weakDbarRep_eq_of_hasL2WeakDbar hΩ (hasL2WeakDbar_zero Ω),
      weakDbarAdjRep_eq_of_hasL2DbarAdjointPrev hΩ (hasL2DbarAdjointPrev_zero Ω),
      inner_zero_right, inner_zero_right, add_zero]

/-- **$\overline{\partial}$-Neumann coercivity**: `Ω` is open and there exists `c > 0` such that
`c * ‖u‖² ≤ dbarNeumannQuadForm Ω u` for every `u ∈ dbarNeumannFormDomain Ω q`. -/
def HasDbarNeumannCoercivity {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) (q : ℕ) : Prop :=
  IsOpen Ω ∧
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ dbarNeumannFormDomain Ω q, c * ‖u‖ ^ 2 ≤ dbarNeumannQuadForm Ω u

/-- Explicit unfolding of `Complex.HasDbarNeumannCoercivity`. -/
theorem hasDbarNeumannCoercivity_def {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) (q : ℕ) :
    HasDbarNeumannCoercivity Ω q =
      (IsOpen Ω ∧ ∃ c : ℝ, 0 < c ∧
        ∀ u ∈ dbarNeumannFormDomain Ω q, c * ‖u‖ ^ 2 ≤ dbarNeumannQuadForm Ω u) := by
  unfold HasDbarNeumannCoercivity; rfl

/-- Characterization of `Complex.HasDbarNeumannCoercivity`. -/
theorem hasDbarNeumannCoercivity_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))} {q : ℕ} :
    HasDbarNeumannCoercivity Ω q ↔
      IsOpen Ω ∧
        ∃ c : ℝ, 0 < c ∧
          ∀ u ∈ dbarNeumannFormDomain Ω q, c * ‖u‖ ^ 2 ≤ dbarNeumannQuadForm Ω u := by
  unfold HasDbarNeumannCoercivity; exact Iff.rfl

private lemma cauchySeq_of_coercive_tendsto {H E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Submodule ℂ H} (J : D →ₗ[ℂ] E) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ u : D, c * ‖u.val‖ ^ 2 ≤ ‖J u‖ ^ 2)
    {u_seq : ℕ → D} {y : E} (hJu : Tendsto (fun m ↦ J (u_seq m)) atTop (𝓝 y)) :
    ∃ u : H, Tendsto (fun m ↦ (u_seq m).val) atTop (𝓝 u) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hJu.cauchySeq (√c * ε) (by positivity)
  refine ⟨M, fun m hm l hl ↦ ?_⟩
  have hdist := hM m hm l hl
  rw [dist_eq_norm, ← map_sub] at hdist
  have hsq : c * ‖(u_seq m).val - (u_seq l).val‖ ^ 2 < c * ε ^ 2 :=
    calc c * ‖(u_seq m).val - (u_seq l).val‖ ^ 2 ≤ ‖J (u_seq m - u_seq l)‖ ^ 2 :=
          hcoerc (u_seq m - u_seq l)
      _ < (√c * ε) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (J (u_seq m - u_seq l))]) hdist
      _ = c * ε ^ 2 := by rw [mul_pow, Real.sq_sqrt hc.le]
  have hlt : ‖(u_seq m).val - (u_seq l).val‖ ^ 2 < ε ^ 2 := by nlinarith
  rw [dist_eq_norm]
  exact (abs_lt_of_sq_lt_sq' hlt hε.le).2

private noncomputable def buildCoerciveOperator {H E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Submodule ℂ H) (J : D →ₗ[ℂ] E)
    (hJ_closed : IsClosed (LinearMap.range J : Set E))
    (c : ℝ) (hc : 0 < c) (hcoerc : ∀ u : D, c * ‖u.val‖ ^ 2 ≤ ‖J u‖ ^ 2) :
    { N : H →L[ℂ] H //
      IsSelfAdjoint N ∧ (∀ f : H, 0 ≤ (⟪f, N f⟫_ℂ).re) ∧
      ∀ f : H, ∃ u : D, N f = u.val ∧ ∀ φ : D, ⟪J φ, J u⟫_ℂ = ⟪φ.val, f⟫_ℂ } := by
  let W : Submodule ℂ E := LinearMap.range J
  have : CompleteSpace W := hJ_closed.completeSpace_coe
  have hJ_inj : Function.Injective J := fun u₁ u₂ hJu ↦ by
    have hle := hcoerc (u₁ - u₂)
    rw [map_sub, hJu, sub_self, norm_zero, zero_pow two_ne_zero] at hle
    exact sub_eq_zero.1 <| Subtype.ext <| norm_eq_zero.1 <|
      sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))
  let S_pre (y : W) : D := y.property.choose
  have hS_pre (y : W) : J (S_pre y) = y.val := y.property.choose_spec
  have hadd (y₁ y₂ : W) : S_pre (y₁ + y₂) = S_pre y₁ + S_pre y₂ :=
    hJ_inj (by rw [hS_pre, map_add, hS_pre, hS_pre]; rfl)
  have hsmul (a : ℂ) (y : W) : S_pre (a • y) = a • S_pre y :=
    hJ_inj (by rw [hS_pre, map_smul, hS_pre]; rfl)
  let S_lin : W →ₗ[ℂ] H :=
    { toFun := fun y ↦ (S_pre y).val
      map_add' := fun y₁ y₂ ↦ congrArg Subtype.val (hadd y₁ y₂)
      map_smul' := fun a y ↦ congrArg Subtype.val (hsmul a y) }
  have hS_bd (y : W) : ‖S_lin y‖ ≤ √(c⁻¹) * ‖y‖ := by
    have hle := hcoerc (S_pre y)
    rw [hS_pre] at hle
    have hsq : ‖S_lin y‖ ^ 2 ≤ (√(c⁻¹) * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hc.le)]
      calc ‖(S_pre y).val‖ ^ 2 = c⁻¹ * (c * ‖(S_pre y).val‖ ^ 2) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * ‖y.val‖ ^ 2 := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hc.le)
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2
  let S : W →L[ℂ] H := S_lin.mkContinuous (√(c⁻¹)) hS_bd
  refine ⟨S.comp S.adjoint, ?_, fun f ↦ ?_, fun f ↦ ⟨S_pre (S.adjoint f), rfl, fun φ ↦ ?_⟩⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff']
    change (S.comp S.adjoint).adjoint = S.comp S.adjoint
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  · change 0 ≤ (⟪f, S (S.adjoint f)⟫_ℂ).re
    rw [← ContinuousLinearMap.adjoint_inner_left, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact sq_nonneg _
  · let yφ : W := ⟨J φ, φ, rfl⟩
    have hSφ : S yφ = φ.val := congrArg Subtype.val (hJ_inj (hS_pre yφ))
    calc ⟪J φ, J (S_pre (S.adjoint f))⟫_ℂ
        = ⟪yφ, S.adjoint f⟫_ℂ := by rw [show J φ = yφ.val from rfl, hS_pre]; rfl
      _ = ⟪S yφ, f⟫_ℂ := ContinuousLinearMap.adjoint_inner_right S yφ f
      _ = ⟪φ.val, f⟫_ℂ := by rw [hSφ]

private noncomputable def dbarNeumannData {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hc : HasDbarNeumannCoercivity Ω q) :
    { N : L2DolbeaultForm n q Ω →L[ℂ] L2DolbeaultForm n q Ω //
      IsSelfAdjoint N ∧ (∀ f : L2DolbeaultForm n q Ω, 0 ≤ (⟪f, N f⟫_ℂ).re) ∧
      (∀ f : L2DolbeaultForm n q Ω, N f ∈ dbarNeumannFormDomain Ω q) ∧
      ∀ f φ : L2DolbeaultForm n q Ω, φ ∈ dbarNeumannFormDomain Ω q →
        dbarNeumannSesqForm Ω φ (N f) = ⟪φ, f⟫_ℂ } := by
  let hΩ : IsOpen Ω := hc.1
  let c : ℝ := hc.2.choose
  have hc_pos : 0 < c := hc.2.choose_spec.1
  have hbound := hc.2.choose_spec.2
  cases q with
  | zero =>
    let D := dbarNeumannFormDomain Ω 0
    let J : D →ₗ[ℂ] L2DolbeaultForm n 1 Ω :=
      { toFun := fun u ↦ weakDbarRep Ω u.val
        map_add' := fun u₁ u₂ ↦ weakDbarRep_eq_of_hasL2WeakDbar hΩ
          ((hasL2WeakDbar_weakDbarRep u₁.property).add (hasL2WeakDbar_weakDbarRep u₂.property))
        map_smul' := fun a u ↦ weakDbarRep_eq_of_hasL2WeakDbar hΩ
          ((hasL2WeakDbar_weakDbarRep u.property).smul a) }
    have hcoerc (u : D) : c * ‖u.val‖ ^ 2 ≤ ‖J u‖ ^ 2 := by
      have hq : dbarNeumannQuadForm Ω u.val = ‖J u‖ ^ 2 := by
        dsimp only [dbarNeumannQuadForm, dbarNeumannSesqForm]
        rw [← RCLike.re_to_complex]; exact inner_self_eq_norm_sq (𝕜 := ℂ) (J u)
      exact hq ▸ hbound u.val u.property
    have hJ_closed : IsClosed (LinearMap.range J : Set (L2DolbeaultForm n 1 Ω)) := by
      refine IsSeqClosed.isClosed fun {s y} hs hy ↦ ?_
      choose u_seq hu_seq using hs
      have hJu : Tendsto (fun m ↦ J (u_seq m)) atTop (𝓝 y) := by simpa [hu_seq] using hy
      obtain ⟨u, hu_lim⟩ := cauchySeq_of_coercive_tendsto J hc_pos hcoerc hJu
      have hlim : HasL2WeakDbar Ω u y :=
        (isClosed_graph_hasL2WeakDbar Ω).mem_of_tendsto (hu_lim.prodMk_nhds hJu)
          (.of_forall fun m ↦ hasL2WeakDbar_weakDbarRep (u_seq m).property)
      exact ⟨⟨u, ⟨y, hlim⟩⟩, weakDbarRep_eq_of_hasL2WeakDbar hΩ hlim⟩
    obtain ⟨N, hN_sa, hN_nn, hN_var⟩ := buildCoerciveOperator D J hJ_closed c hc_pos hcoerc
    refine ⟨N, hN_sa, hN_nn, fun f ↦ (hN_var f).choose_spec.1 ▸ (hN_var f).choose.property,
      fun f φ hφ ↦ ?_⟩
    obtain ⟨u, hu_eq, hu_inn⟩ := hN_var f; exact hu_eq ▸ hu_inn ⟨φ, hφ⟩
  | succ k =>
    let D := dbarNeumannFormDomain Ω (k + 1)
    let J : D →ₗ[ℂ] WithLp 2 (L2DolbeaultForm n (k + 2) Ω × L2DolbeaultForm n k Ω) :=
      { toFun := fun u ↦ WithLp.toLp 2 (weakDbarRep Ω u.val, weakDbarAdjRep Ω u.val)
        map_add' := fun u₁ u₂ ↦ WithLp.ofLp_injective 2 (by
          have h1 := weakDbarRep_eq_of_hasL2WeakDbar hΩ
            ((hasL2WeakDbar_weakDbarRep u₁.property.1).add
                (hasL2WeakDbar_weakDbarRep u₂.property.1))
          have h2 := weakDbarAdjRep_eq_of_hasL2DbarAdjointPrev hΩ
            ((hasL2DbarAdjointPrev_weakDbarAdjRep u₁.property.2).add
              (hasL2DbarAdjointPrev_weakDbarAdjRep u₂.property.2))
          simp only [WithLp.ofLp_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
          exact ⟨h1, h2⟩)
        map_smul' := fun a u ↦ WithLp.ofLp_injective 2 (by
          have h1 := weakDbarRep_eq_of_hasL2WeakDbar hΩ
              ((hasL2WeakDbar_weakDbarRep u.property.1).smul a)
          have h2 := weakDbarAdjRep_eq_of_hasL2DbarAdjointPrev hΩ
            ((hasL2DbarAdjointPrev_weakDbarAdjRep u.property.2).smul a)
          simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd]
          exact ⟨h1, h2⟩) }
    have hinn_eq (φ u : D) : ⟪J φ, J u⟫_ℂ = dbarNeumannSesqForm Ω φ.val u.val := by
      rw [WithLp.prod_inner_apply]; rfl
    have hcoerc (u : D) : c * ‖u.val‖ ^ 2 ≤ ‖J u‖ ^ 2 := by
      have hq : dbarNeumannQuadForm Ω u.val = ‖J u‖ ^ 2 := by
        rw [dbarNeumannQuadForm_apply, ← hinn_eq u u, ← RCLike.re_to_complex]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (J u)
      exact hq ▸ hbound u.val u.property
    have hJ_closed : IsClosed (LinearMap.range J :
        Set (WithLp 2 (L2DolbeaultForm n (k + 2) Ω × L2DolbeaultForm n k Ω))) := by
      refine IsSeqClosed.isClosed fun {s y} hs hy ↦ ?_
      choose u_seq hu_seq using hs
      have hJu : Tendsto (fun m ↦ J (u_seq m)) atTop (𝓝 y) := by simpa [hu_seq] using hy
      obtain ⟨u, hu_lim⟩ := cauchySeq_of_coercive_tendsto J hc_pos hcoerc hJu
      have hw_lim : HasL2WeakDbar Ω u y.ofLp.1 :=
        (isClosed_graph_hasL2WeakDbar Ω).mem_of_tendsto
          (hu_lim.prodMk_nhds ((WithLp.fstL 2 ℂ (L2DolbeaultForm n (k + 2) Ω)
            (L2DolbeaultForm n k Ω)).continuous.continuousAt.tendsto.comp hJu))
          (.of_forall fun m ↦ hasL2WeakDbar_weakDbarRep (u_seq m).property.1)
      have hv_lim : HasL2DbarAdjointPrev Ω u y.ofLp.2 :=
        (isClosed_graph_hasL2DbarAdjointPrev Ω).mem_of_tendsto
          (hu_lim.prodMk_nhds ((WithLp.sndL 2 ℂ (L2DolbeaultForm n (k + 2) Ω)
            (L2DolbeaultForm n k Ω)).continuous.continuousAt.tendsto.comp hJu))
          (.of_forall fun m ↦ hasL2DbarAdjointPrev_weakDbarAdjRep (u_seq m).property.2)
      refine ⟨⟨u, ⟨⟨y.ofLp.1, hw_lim⟩, ⟨y.ofLp.2, hv_lim⟩⟩⟩, WithLp.ofLp_injective 2 (Prod.ext
        (weakDbarRep_eq_of_hasL2WeakDbar hΩ hw_lim)
        (weakDbarAdjRep_eq_of_hasL2DbarAdjointPrev hΩ hv_lim))⟩
    obtain ⟨N, hN_sa, hN_nn, hN_var⟩ := buildCoerciveOperator D J hJ_closed c hc_pos hcoerc
    refine ⟨N, hN_sa, hN_nn, fun f ↦ (hN_var f).choose_spec.1 ▸ (hN_var f).choose.property,
      fun f φ hφ ↦ ?_⟩
    obtain ⟨u, hu_eq, hu_inn⟩ := hN_var f
    rw [hu_eq, ← hinn_eq ⟨φ, hφ⟩ u]; exact hu_inn ⟨φ, hφ⟩

/-- The **$L^2$ $\overline{\partial}$-Neumann operator**
$N_q : L^2_{(0, q)}(\Omega) \to L^2_{(0, q)}(\Omega)$, constructed via Riesz/Friedrichs duality
$N_q = S_q S_q^*$ whenever `HasDbarNeumannCoercivity Ω q` holds, and `0` otherwise. -/
noncomputable def dbarNeumannOperator {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) (q : ℕ) :
    L2DolbeaultForm n q Ω →L[ℂ] L2DolbeaultForm n q Ω :=
  @dite _ (HasDbarNeumannCoercivity Ω q) (Classical.propDecidable _)
    (fun h ↦ (dbarNeumannData h).val) (fun _ ↦ 0)

private lemma dbarNeumannOperator_eq_of_coercive {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hc : HasDbarNeumannCoercivity Ω q) : dbarNeumannOperator Ω q = (dbarNeumannData hc).val := by
  rw [dbarNeumannOperator]; split_ifs; rfl

/-- Outside the coercive regime, `Complex.dbarNeumannOperator` vanishes. -/
theorem dbarNeumannOperator_of_not_coercive {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))} {q : ℕ}
    (h : ¬ HasDbarNeumannCoercivity Ω q) : dbarNeumannOperator Ω q = 0 := by
  rw [dbarNeumannOperator]; split_ifs; rfl

/-- Under $\overline{\partial}$-Neumann coercivity, `N_q f` belongs to the form domain
`dbarNeumannFormDomain Ω q` for every `f : L2DolbeaultForm n q Ω`. -/
theorem dbarNeumannOperator_mem_formDomain {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hc : HasDbarNeumannCoercivity Ω q) (f : L2DolbeaultForm n q Ω) :
    dbarNeumannOperator Ω q f ∈ dbarNeumannFormDomain Ω q := by
  rw [dbarNeumannOperator_eq_of_coercive hc]; exact (dbarNeumannData hc).property.2.2.1 f

/-- **Riesz variational identity**: under coercivity, `Q_q(φ, N_q f) = ⟪φ, f⟫` for every test form
`φ ∈ dbarNeumannFormDomain Ω q`. -/
theorem dbarNeumannSesqForm_dbarNeumannOperator {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hc : HasDbarNeumannCoercivity Ω q) (f : L2DolbeaultForm n q Ω)
    {φ : L2DolbeaultForm n q Ω} (hφ : φ ∈ dbarNeumannFormDomain Ω q) :
    dbarNeumannSesqForm Ω φ (dbarNeumannOperator Ω q f) = ⟪φ, f⟫_ℂ := by
  rw [dbarNeumannOperator_eq_of_coercive hc]; exact (dbarNeumannData hc).property.2.2.2 f φ hφ

/-- `Complex.dbarNeumannOperator` is self-adjoint on `L2DolbeaultForm n q Ω`. -/
theorem isSelfAdjoint_dbarNeumannOperator {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsSelfAdjoint (dbarNeumannOperator Ω q) := by
  by_cases h : HasDbarNeumannCoercivity Ω q
  · rw [dbarNeumannOperator_eq_of_coercive h]; exact (dbarNeumannData h).property.1
  · rw [dbarNeumannOperator_of_not_coercive h]; exact IsSelfAdjoint.zero _

/-- `Complex.dbarNeumannOperator` is positive semidefinite: `0 ≤ Re ⟪f, N_q f⟫`. -/
theorem re_inner_dbarNeumannOperator_nonneg {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (f : L2DolbeaultForm n q Ω) : 0 ≤ (⟪f, dbarNeumannOperator Ω q f⟫_ℂ).re := by
  by_cases h : HasDbarNeumannCoercivity Ω q
  · rw [dbarNeumannOperator_eq_of_coercive h]; exact (dbarNeumannData h).property.2.1 f
  · simp [dbarNeumannOperator_of_not_coercive h]

/-- **Operator norm bound**: if `c > 0` satisfies the coercivity lower bound on
`dbarNeumannFormDomain Ω q`, then `‖dbarNeumannOperator Ω q‖ ≤ c⁻¹`. -/
theorem norm_dbarNeumannOperator_le {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hc : HasDbarNeumannCoercivity Ω q) {c : ℝ} (hc_pos : 0 < c)
    (hbound : ∀ u ∈ dbarNeumannFormDomain Ω q, c * ‖u‖ ^ 2 ≤ dbarNeumannQuadForm Ω u) :
    ‖dbarNeumannOperator Ω q‖ ≤ c⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc_pos.le) fun f ↦ ?_
  set Nf := dbarNeumannOperator Ω q f
  by_cases hNf : Nf = 0
  · simp only [hNf, norm_zero]; positivity
  · have hmem := dbarNeumannOperator_mem_formDomain hc f
    have hco := hbound Nf hmem
    have hcs : (dbarNeumannSesqForm Ω Nf Nf).re ≤ ‖Nf‖ * ‖f‖ := by
      rw [dbarNeumannSesqForm_dbarNeumannOperator hc f hmem]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm Nf f)
    rw [dbarNeumannQuadForm_apply] at hco
    have hmul : c * ‖Nf‖ ≤ ‖f‖ := by have := norm_pos_iff.2 hNf; nlinarith
    calc ‖Nf‖ = c⁻¹ * (c * ‖Nf‖) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hc_pos.le)

/-- **Injectivity of `N_q`**: under $\overline{\partial}$-Neumann coercivity,
`N_q f = 0 ↔ f = 0`. -/
theorem dbarNeumannOperator_eq_zero_iff {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hc : HasDbarNeumannCoercivity Ω q) {f : L2DolbeaultForm n q Ω} :
    dbarNeumannOperator Ω q f = 0 ↔ f = 0 := by
  refine ⟨fun hf0 ↦ ?_, fun hf0 ↦ by rw [hf0, map_zero]⟩
  have hΩ : IsOpen Ω := hc.1
  ext1 J₀
  refine lp_eq_zero_of_forall_smooth_compact_integral_eq_zero hΩ (f J₀) fun η hη hηc hηs ↦ ?_
  let φ := singleSmoothL2 Ω J₀ (conjTest hη hηc hηs)
  have hφ_mem : φ ∈ dbarNeumannFormDomain Ω q := by
    cases q with
    | zero =>
      exact mem_dbarNeumannFormDomain_zero_iff.2 (exists_hasL2WeakDbar_singleSmoothL2 hΩ _ _)
    | succ _ =>
      exact mem_dbarNeumannFormDomain_succ_iff.2 ⟨exists_hasL2WeakDbar_singleSmoothL2 hΩ _ _,
        exists_hasL2DbarAdjointPrev_singleSmoothL2 Ω _ _⟩
  have hid : ⟪φ, f⟫_ℂ = 0 := by
    rw [← dbarNeumannSesqForm_dbarNeumannOperator hc f hφ_mem, hf0]
    exact dbarNeumannSesqForm_zero_right hΩ φ
  exact (integral_mul_eq_inner_singleSmoothL2_conjTest Ω J₀ hη hηc hηs f).trans hid

/-- Under $\overline{\partial}$-Neumann coercivity, `N_q ≠ 0` whenever `L2DolbeaultForm n q Ω` is
nontrivial. -/
theorem dbarNeumannOperator_ne_zero {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hc : HasDbarNeumannCoercivity Ω q) [Nontrivial (L2DolbeaultForm n q Ω)] :
    dbarNeumannOperator Ω q ≠ 0 := fun hzero ↦ by
  obtain ⟨f, hf⟩ := exists_ne (0 : L2DolbeaultForm n q Ω)
  exact hf ((dbarNeumannOperator_eq_zero_iff hc).1 (by simp [hzero]))

/-! ### Hörmander's $L^2$ Coercivity on Bounded Pseudoconvex Domains -/

private noncomputable def ofLiftMemLp {n m : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (u : Finset (Fin n) → (Fin n → ℂ) → ℂ)
    (hu : ∀ K ∈ powersetCard m (Finset.univ : Finset (Fin n)),
      MemLp (u K) 2 ((piMeasure n).restrict (piEquiv n '' Ω))) : L2DolbeaultForm n m Ω :=
  WithLp.toLp 2 fun J ↦
    ((hu (orderEmbToFinset J) (orderEmbToFinset_mem_powersetCard J)).comp_measurePreserving
      (measurePreserving_piMeasEquiv_restrict Ω)).toLp
      fun z ↦ u (orderEmbToFinset J) (piEquiv n z)

private lemma lift_ofLiftMemLp_ae {n m : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (u : Finset (Fin n) → (Fin n → ℂ) → ℂ)
    (hu : ∀ K ∈ powersetCard m (Finset.univ : Finset (Fin n)),
      MemLp (u K) 2 ((piMeasure n).restrict (piEquiv n '' Ω)))
    {S : Finset (Fin n)} (hS : S ∈ powersetCard m (Finset.univ : Finset (Fin n))) :
    liftDolbeaultForm (fun J z ↦ (ofLiftMemLp u hu J : EuclideanSpace ℂ (Fin n) → ℂ) z) S =ᵐ[
      (piMeasure n).restrict (piEquiv n '' Ω)] u S := by
  have hcard : S.card = m := (Finset.mem_powersetCard.1 hS).2
  have hJS : orderEmbToFinset (S.orderEmbOfFin hcard) = S := by
    rw [orderEmbToFinset_def]; exact Finset.image_orderEmbOfFin_univ S hcard
  have hae : (ofLiftMemLp u hu (S.orderEmbOfFin hcard) : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[
      volume.restrict Ω] fun z ↦ u S (piEquiv n z) := by
    simp only [ofLiftMemLp, WithLp.ofLp_toLp]
    exact (MemLp.coeFn_toLp _).mono fun z hz ↦ by simpa [hJS] using hz
  refine ((measurePreserving_piMeasEquiv_symm_restrict Ω).quasiMeasurePreserving.ae_eq_comp
    hae).mono fun w hw ↦ ?_
  dsimp only; rw [liftDolbeaultForm_apply_of_card _ hcard]; simpa [piMeasEquiv_symm_apply] using hw

private lemma exists_l2WeakDbar_primitive_of_isBounded_of_isPseudoconvex {n m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ_open : IsOpen Ω) {C : ℝ}
    (hsolve : ∀ vt : Finset (Fin n) → (Fin n → ℂ) → ℂ,
      (∀ I ∈ powersetCard (m + 1) (Finset.univ : Finset (Fin n)),
        MemLp (vt I) 2 ((piMeasure n).restrict (piEquiv n '' Ω))) →
      HasWeakDelBarFormOn (piMeasure n) (piEquiv n '' Ω) (m + 1) vt 0 →
      ∃ u : Finset (Fin n) → (Fin n → ℂ) → ℂ,
        HasWeakDelBarFormOn (piMeasure n) (piEquiv n '' Ω) m u vt ∧
        (∀ K ∈ powersetCard m (Finset.univ : Finset (Fin n)),
          MemLp (u K) 2 ((piMeasure n).restrict (piEquiv n '' Ω))) ∧
        ∑ K ∈ powersetCard m (Finset.univ : Finset (Fin n)),
            ∫ z in piEquiv n '' Ω, ‖u K z‖ ^ 2 ∂(piMeasure n) ≤
          C * ∑ I ∈ powersetCard (m + 1) (Finset.univ : Finset (Fin n)),
            ∫ z in piEquiv n '' Ω, ‖vt I z‖ ^ 2 ∂(piMeasure n))
    {v : L2DolbeaultForm n (m + 1) Ω} (hv : HasL2WeakDbar Ω v 0) :
    ∃ p : L2DolbeaultForm n m Ω, HasL2WeakDbar Ω p v ∧ ‖p‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
  let U : Set (Fin n → ℂ) := piEquiv n '' Ω
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap Ω hΩ_open
  let vt := liftDolbeaultForm fun I z ↦ (v I : EuclideanSpace ℂ (Fin n) → ℂ) z
  have hvt_cl : HasWeakDelBarFormOn (piMeasure n) U (m + 1) vt 0 := by
    refine ((hasL2WeakDbar_iff_hasWeakDelBarFormOn hΩ_open v 0).1 hv).congr_ae hU
      (fun _ _ ↦ EventuallyEq.rfl) fun K hK ↦ ?_
    have hcard : K.card = m + 2 := (Finset.mem_powersetCard.1 hK).2
    refine ((measurePreserving_piMeasEquiv_symm_restrict Ω).quasiMeasurePreserving.ae_eq_comp
      (l2DolbeaultForm_zero_apply_ae Ω (K.orderEmbOfFin hcard))).mono fun w hw ↦ ?_
    rw [liftDolbeaultForm_apply_of_card _ hcard]; exact hw
  obtain ⟨u, hu_weak, hu_mem, hu_est⟩ :=
    hsolve vt (fun _ hI ↦ memLp_lift_l2DolbeaultForm v hI) hvt_cl
  let p := ofLiftMemLp u hu_mem
  have hp_norm : ‖p‖ ^ 2 = ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)),
      ∫ w in U, ‖u S w‖ ^ 2 ∂(piMeasure n) := by
    rw [norm_sq_l2DolbeaultForm_eq_sum_integral_lift hΩ_open.measurableSet p]
    refine Finset.sum_congr rfl fun S hS ↦
      integral_congr_ae ((lift_ofLiftMemLp_ae u hu_mem hS).mono fun w hw ↦ ?_)
    dsimp only [p]; rw [hw]
  rw [← hp_norm, ← norm_sq_l2DolbeaultForm_eq_sum_integral_lift hΩ_open.measurableSet v] at hu_est
  exact ⟨p, (hasL2WeakDbar_iff_hasWeakDelBarFormOn hΩ_open p v).2
    (hu_weak.congr_ae hU (fun S hS ↦ (lift_ofLiftMemLp_ae u hu_mem hS).symm)
      fun _ _ ↦ EventuallyEq.rfl), hu_est⟩

private lemma sq_le_of_sq_sq_le_mul {a E : ℝ} (ha : 0 ≤ a) (hE : 0 ≤ E)
    (h : (a ^ 2) ^ 2 ≤ E * a ^ 2) : a ^ 2 ≤ E := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simpa using hE
  · exact le_of_mul_le_mul_right (by simpa [sq] using h) (sq_pos_of_pos hpos)

/-- **Hörmander's $L^2$ coercivity on bounded pseudoconvex open sets**: for any `1 ≤ q` and any
bounded pseudoconvex open set `Ω ⊆ EuclideanSpace ℂ (Fin n)`, `(Ω, q)` satisfies
`Complex.HasDbarNeumannCoercivity`. -/
theorem hasDbarNeumannCoercivity_of_isBounded_of_isPseudoconvex {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω) (hΩ : IsPseudoconvex Ω)
    (hq : 1 ≤ q) :
    HasDbarNeumannCoercivity Ω q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  let Z : Submodule ℂ (L2DolbeaultForm n (k + 1) Ω) :=
    { carrier := {w | HasL2WeakDbar Ω w 0}
      zero_mem' := hasL2WeakDbar_zero Ω
      add_mem' := fun {a b} ha hb ↦ by simpa using ha.add hb
      smul_mem' := fun c {a} ha ↦ by simpa using ha.smul c }
  have : CompleteSpace Z := ((isClosed_graph_hasL2WeakDbar Ω).preimage
    (continuous_id.prodMk continuous_const)).completeSpace_coe
  obtain ⟨C₁, hC₁, hsolve₁⟩ := exists_weak_dbar_l2_of_isBounded_of_isPseudoconvex (q := k) hbdd hΩ
  obtain ⟨C₂, hC₂, hsolve₂⟩ :=
    exists_weak_dbar_l2_of_isBounded_of_isPseudoconvex (q := k + 1) hbdd hΩ
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨hΩ_open, C⁻¹, inv_pos.2 hC_pos, fun u hu ↦ ?_⟩
  obtain ⟨⟨w, hw⟩, ⟨v, hv⟩⟩ := mem_dbarNeumannFormDomain_succ_iff.1 hu
  let u₁ := Z.starProjection u; let u₂ := u - u₁
  have hu₁_mem : u₁ ∈ Z := Submodule.starProjection_apply_mem Z u
  have hu₂_orth : u₂ ∈ Zᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hinn12 : ⟪u₁, u₂⟫_ℂ = 0 := (Z.mem_orthogonal u₂).1 hu₂_orth u₁ hu₁_mem
  have hpyth : ‖u‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
    rw [show u = u₁ + u₂ by simp [u₂]]
    simpa only [← sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u₁ u₂ hinn12
  obtain ⟨g, hg_dbar, hg_norm⟩ :=
    exists_l2WeakDbar_primitive_of_isBounded_of_isPseudoconvex hΩ_open hsolve₁ hu₁_mem
  have hu₁_bd : ‖u₁‖ ^ 2 ≤ C₁ * ‖v‖ ^ 2 := by
    have hle : ‖u₁‖ ^ 2 ≤ ‖g‖ * ‖v‖ := by
      have hinn : ⟪u₁, u₁⟫_ℂ = ⟪g, v⟫_ℂ := by
        calc ⟪u₁, u₁⟫_ℂ = ⟪u₁, u₁ + u₂⟫_ℂ := by rw [inner_add_right, hinn12, add_zero]
          _ = ⟪u₁, u⟫_ℂ := by simp [u₂]
          _ = ⟪g, v⟫_ℂ := hv g u₁ hg_dbar
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) u₁, RCLike.re_to_complex, hinn]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm g v)
    refine sq_le_of_sq_sq_le_mul (norm_nonneg u₁) (by positivity) ?_
    calc (‖u₁‖ ^ 2) ^ 2 ≤ (‖g‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle 2
      _ = ‖g‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (C₁ * ‖u₁‖ ^ 2) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hg_norm (sq_nonneg _)
      _ = C₁ * ‖v‖ ^ 2 * ‖u₁‖ ^ 2 := by ring
  obtain ⟨h, hh_dbar, hh_norm⟩ := exists_l2WeakDbar_primitive_of_isBounded_of_isPseudoconvex
    hΩ_open hsolve₂ (hasL2WeakDbar_zero_of_hasL2WeakDbar hw)
  have hu₂_bd : ‖u₂‖ ^ 2 ≤ C₂ * ‖w‖ ^ 2 := by
    have h0 : ⟪u₂ - h, u₂⟫_ℂ = 0 := (Z.mem_orthogonal u₂).1 hu₂_orth (u₂ - h) (by
      change HasL2WeakDbar Ω (u - u₁ - h) 0
      simpa using (by simpa using hw.sub hu₁_mem : HasL2WeakDbar Ω (u - u₁) w).sub hh_dbar)
    have hle : ‖u₂‖ ^ 2 ≤ ‖h‖ * ‖u₂‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) u₂, RCLike.re_to_complex,
        show ⟪u₂, u₂⟫_ℂ = ⟪h, u₂⟫_ℂ by rwa [inner_sub_left, sub_eq_zero] at h0]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm h u₂)
    refine sq_le_of_sq_sq_le_mul (norm_nonneg u₂) (by positivity) ?_
    calc (‖u₂‖ ^ 2) ^ 2 ≤ (‖h‖ * ‖u₂‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle 2
      _ = ‖h‖ ^ 2 * ‖u₂‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (C₂ * ‖w‖ ^ 2) * ‖u₂‖ ^ 2 := mul_le_mul_of_nonneg_right hh_norm (sq_nonneg _)
  have hsum : ‖u‖ ^ 2 ≤ C * dbarNeumannQuadForm Ω u := by
    rw [dbarNeumannQuadForm_succ_eq hΩ_open hw hv]
    nlinarith [le_max_left C₁ C₂, le_max_right C₁ C₂, sq_nonneg ‖v‖, sq_nonneg ‖w‖]
  calc C⁻¹ * ‖u‖ ^ 2 ≤ C⁻¹ * (C * dbarNeumannQuadForm Ω u) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hC_pos.le)
    _ = dbarNeumannQuadForm Ω u := by field_simp [hC_pos.ne']

/-- On any nonempty bounded pseudoconvex open set `Ω ⊆ EuclideanSpace ℂ (Fin n)` and degree
`1 ≤ q ≤ n`, the $\overline{\partial}$-Neumann operator `dbarNeumannOperator Ω q` is nonzero. -/
theorem dbarNeumannOperator_ne_zero_of_nonempty {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω) (hΩ : IsPseudoconvex Ω)
    (hne : Ω.Nonempty) (hq1 : 1 ≤ q) (hqn : q ≤ n) : dbarNeumannOperator Ω q ≠ 0 := by
  have hfin : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  have hmem : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 (volume.restrict Ω) :=
    memLp_const 1
  let f₀ : L2DolbeaultForm n q Ω :=
    WithLp.toLp 2 fun J ↦ if J = Fin.castLEOrderEmb hqn then hmem.toLp (fun _ ↦ 1) else 0
  have hf₀_ne : f₀ ≠ 0 := fun hf0 ↦ by
    have hI₀ : f₀ (Fin.castLEOrderEmb hqn) = 0 := by simp [hf0]
    simp only [f₀, ↓reduceIte] at hI₀
    have hae : (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) =ᵐ[volume.restrict Ω] 0 :=
      hmem.coeFn_toLp.symm.trans (hI₀ ▸ Lp.coeFn_zero ℂ 2 (volume.restrict Ω))
    have hpos : 0 < (volume.restrict Ω) Set.univ := by
      rw [Measure.restrict_apply_univ]; exact hΩ.isOpen.measure_pos volume hne
    have : NeZero (volume.restrict Ω) := ⟨fun h ↦ by simp [h] at hpos⟩
    obtain ⟨_, hz⟩ := hae.exists; exact one_ne_zero hz
  have : Nontrivial (L2DolbeaultForm n q Ω) := ⟨⟨f₀, 0, hf₀_ne⟩⟩
  exact dbarNeumannOperator_ne_zero
    (hasDbarNeumannCoercivity_of_isBounded_of_isPseudoconvex hbdd hΩ hq1)

end DbarNeumann

end Complex
