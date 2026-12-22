module

public import PaperLib.Analysis.SeveralComplexVariables.DbarNeumannOperator
public import Mathlib.Topology.UniformSpace.Compact

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundMollifier
import PaperLib.Analysis.SeveralComplexVariables.DbarNeumannCompactness.TranslationModulus
import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm
import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Estimate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.LeviForm

/-!
# Interior Rellich Compactness for the $\overline{\partial}$-Neumann Form Domain

This module establishes interior compactness (`TotallyBounded`) of smoothly cut-off families of
$(0, k+1)$-forms bounded in the $\overline{\partial}$-Neumann graph norm on an open domain
$\Omega \subseteq \mathbb{C}^n$.

## Main declarations

* `PaperLib.Complex.cutoffL2Form`: multiplication of an $L^2$ $(0, q)$-form by a bounded continuous
  real function.
* `PaperLib.Complex.totallyBounded_cutoff_of_bounded_dbarNeumann`: if $S \subseteq
  \mathrm{Dom}(Q_{k+1})$ is uniformly bounded in the graph norm $\|u\|^2 + Q_{k+1}(u) \le C$ and
  $\chi \in C^\infty_c(\Omega)$ is real-valued, then $\{\chi u : u \in S\}$ is totally bounded in
  $L^2_{(0, k+1)}(\Omega)$.

## Proof outline

1. Bridge `HasL2DbarAdjointPrev Ω u v` to flat-weight `HasWeakDelBarAdjOn (piMeasure n) U 0 k`.
2. Apply `morrey_kohn_hormander_identity` with weight $\varphi = 0$, together with
   `delBarCoeff_mollifyForm_cutoff_eq`, `weightedDelBarAdj_mollifyForm_cutoff_eq`, and Young's
   convolution inequality, to obtain a uniform $L^2$ bound on all antiholomorphic derivatives of
   the mollified cut-off form `mollifyForm μ m (χ * g I)`.
3. Use `integral_norm_wirtingerDeriv_sq_eq_conjWirtingerDeriv_sq` and the fundamental theorem of
   calculus along line segments to deduce a uniform $L^2$ translation-modulus estimate
   $\int \|h(z + y) - h(z)\|^2 \le C_\chi (\|u\|^2 + \|\overline{\partial} u\|^2 +
   \|\overline{\partial}^* u\|^2) \|y\|^2$.
4. Approximate uniformly in $L^2$ by fixed-radius mollifications `mollifyForm μ m (h I)`, apply
   `BoundedContinuousFunction.arzela_ascoli` on a compact thickening of `tsupport χ`, and conclude
   total boundedness in `L2DolbeaultForm n (k + 1) Ω`.

## References

* E. J. Straube, *Lectures on the $L^2$-Sobolev Theory of the $\overline{\partial}$-Neumann
  Problem*, ESI Lectures in Mathematics and Physics, European Mathematical Society, 2010,
  Section 2.2 and Theorem 4.8.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland,
  1990, Chapter IV.
* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex ComplexConjugate Filter Finset InnerProductSpace MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Convolution ENNReal Pointwise Topology

namespace PaperLib.Complex

/-! ### Cutoff Multiplication on `L2DolbeaultForm` -/

section CutoffL2Form

private lemma cutoffL2Form_memLp {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ : Continuous χ)
    (hχ_bd : ∃ C : ℝ, ∀ z, ‖χ z‖ ≤ C) (u : L2DolbeaultForm n q Ω)
    (I : Fin q ↪o Fin n) :
    MemLp (fun z ↦ (χ z : ℂ) * (u I : EuclideanSpace ℂ (Fin n) → ℂ) z) 2
      (volume.restrict Ω) :=
  MemLp.of_le_mul (c := max hχ_bd.choose (0 : ℝ)) (Lp.memLp (u I))
    ((Complex.continuous_ofReal.comp hχ).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (u I)))
    (.of_forall fun z ↦ by
      change ‖(χ z : ℂ) * (u I : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ≤
        max hχ_bd.choose (0 : ℝ) * ‖(u I : EuclideanSpace ℂ (Fin n) → ℂ) z‖
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right
        ((hχ_bd.choose_spec z).trans (le_max_left _ _)) (norm_nonneg _))

/-- Multiplication of an `L2DolbeaultForm n q Ω` by a bounded continuous real function `χ`. -/
noncomputable def cutoffL2Form {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (χ : EuclideanSpace ℂ (Fin n) → ℝ) (hχ : Continuous χ)
    (hχ_bd : ∃ C : ℝ, ∀ z, ‖χ z‖ ≤ C) (u : L2DolbeaultForm n q Ω) :
    L2DolbeaultForm n q Ω :=
  WithLp.toLp 2 fun I ↦ (cutoffL2Form_memLp hχ hχ_bd u I).toLp _

/-- Almost-everywhere evaluation of a component of `PaperLib.Complex.cutoffL2Form`. -/
theorem cutoffL2Form_apply_ae {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ : Continuous χ)
    (hχ_bd : ∃ C : ℝ, ∀ z, ‖χ z‖ ≤ C) (u : L2DolbeaultForm n q Ω)
    (I : Fin q ↪o Fin n) :
    (cutoffL2Form Ω χ hχ hχ_bd u I : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[volume.restrict Ω]
      fun z ↦ (χ z : ℂ) * (u I : EuclideanSpace ℂ (Fin n) → ℂ) z :=
  (cutoffL2Form_memLp hχ hχ_bd u I).coeFn_toLp

/-- `PaperLib.Complex.cutoffL2Form` preserves addition. -/
theorem cutoffL2Form_add {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ : Continuous χ)
    (hχ_bd : ∃ C : ℝ, ∀ z, ‖χ z‖ ≤ C) (u v : L2DolbeaultForm n q Ω) :
    cutoffL2Form Ω χ hχ hχ_bd (u + v) =
      cutoffL2Form Ω χ hχ hχ_bd u + cutoffL2Form Ω χ hχ hχ_bd v := by
  ext1 I
  apply Lp.ext
  filter_upwards [cutoffL2Form_apply_ae hχ hχ_bd (u + v) I,
    cutoffL2Form_apply_ae hχ hχ_bd u I, cutoffL2Form_apply_ae hχ hχ_bd v I,
    Lp.coeFn_add (u I) (v I),
    Lp.coeFn_add (cutoffL2Form Ω χ hχ hχ_bd u I) (cutoffL2Form Ω χ hχ hχ_bd v I)] with
    z hzuv hzu hzv huv hadd
  change (cutoffL2Form Ω χ hχ hχ_bd (u + v) I : _ → ℂ) z =
    ((cutoffL2Form Ω χ hχ hχ_bd u I + cutoffL2Form Ω χ hχ hχ_bd v I : Lp ℂ 2 _) : _ → ℂ) z
  rw [hzuv, hadd, Pi.add_apply, hzu, hzv]
  have huv' : ((u + v) I : _ → ℂ) z = (u I : _ → ℂ) z + (v I : _ → ℂ) z := huv
  rw [huv', mul_add]

/-- `PaperLib.Complex.cutoffL2Form` preserves subtraction. -/
theorem cutoffL2Form_sub {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ : Continuous χ)
    (hχ_bd : ∃ C : ℝ, ∀ z, ‖χ z‖ ≤ C) (u v : L2DolbeaultForm n q Ω) :
    cutoffL2Form Ω χ hχ hχ_bd (u - v) =
      cutoffL2Form Ω χ hχ hχ_bd u - cutoffL2Form Ω χ hχ hχ_bd v := by
  ext1 I
  apply Lp.ext
  filter_upwards [cutoffL2Form_apply_ae hχ hχ_bd (u - v) I,
    cutoffL2Form_apply_ae hχ hχ_bd u I, cutoffL2Form_apply_ae hχ hχ_bd v I,
    Lp.coeFn_sub (u I) (v I),
    Lp.coeFn_sub (cutoffL2Form Ω χ hχ hχ_bd u I) (cutoffL2Form Ω χ hχ hχ_bd v I)] with
    z hzuv hzu hzv huv hsub
  change (cutoffL2Form Ω χ hχ hχ_bd (u - v) I : _ → ℂ) z =
    ((cutoffL2Form Ω χ hχ hχ_bd u I - cutoffL2Form Ω χ hχ hχ_bd v I : Lp ℂ 2 _) : _ → ℂ) z
  rw [hzuv, hsub, Pi.sub_apply, hzu, hzv]
  have huv' : ((u - v) I : _ → ℂ) z = (u I : _ → ℂ) z - (v I : _ → ℂ) z := huv
  rw [huv', mul_sub]

/-- `PaperLib.Complex.cutoffL2Form` with constant `1` is the identity. -/
theorem cutoffL2Form_one {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hbd : ∃ C : ℝ, ∀ _ : EuclideanSpace ℂ (Fin n), ‖(1 : ℝ)‖ ≤ C)
    (u : L2DolbeaultForm n q Ω) :
    cutoffL2Form Ω (fun _ ↦ 1) continuous_const hbd u = u := by
  ext1 I
  apply Lp.ext
  filter_upwards [cutoffL2Form_apply_ae continuous_const hbd u I] with z hz
  rw [hz, Complex.ofReal_one, one_mul]

/-- Norm bound for `PaperLib.Complex.cutoffL2Form`. -/
theorem norm_cutoffL2Form_le {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ : Continuous χ)
    (hχ_bd : ∃ C : ℝ, ∀ z, ‖χ z‖ ≤ C) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z, ‖χ z‖ ≤ M)
    (u : L2DolbeaultForm n q Ω) :
    ‖cutoffL2Form Ω χ hχ hχ_bd u‖ ≤ M * ‖u‖ := by
  have hsq : ‖cutoffL2Form Ω χ hχ hχ_bd u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ ↦ ?_
    have hcomp : ‖cutoffL2Form Ω χ hχ hχ_bd u I‖ ≤ M * ‖u I‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      have he : eLpNorm (cutoffL2Form Ω χ hχ hχ_bd u I : _ → ℂ) 2 (volume.restrict Ω) ≤
          ENNReal.ofReal M * eLpNorm (u I : _ → ℂ) 2 (volume.restrict Ω) := by
        calc eLpNorm (cutoffL2Form Ω χ hχ hχ_bd u I : _ → ℂ) 2 (volume.restrict Ω)
            = eLpNorm (fun z ↦ (χ z : ℂ) * (u I : _ → ℂ) z) 2 (volume.restrict Ω) :=
              eLpNorm_congr_ae (cutoffL2Form_apply_ae hχ hχ_bd u I)
          _ ≤ eLpNorm (M • (u I : _ → ℂ)) 2 (volume.restrict Ω) := by
              refine eLpNorm_mono
                ((Complex.continuous_ofReal.comp hχ).aestronglyMeasurable.mul
                  (Lp.aestronglyMeasurable (u I))) fun z ↦ ?_
              change ‖(χ z : ℂ) * (u I : _ → ℂ) z‖ ≤ ‖M • (u I : _ → ℂ) z‖
              rw [norm_mul, Complex.norm_real, norm_smul, Real.norm_of_nonneg hM0]
              exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)
          _ = ENNReal.ofReal M * eLpNorm (u I : _ → ℂ) 2 (volume.restrict Ω) := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
      have hfin : ENNReal.ofReal M * eLpNorm (u I : _ → ℂ) 2 (volume.restrict Ω) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (u I))
      calc (eLpNorm (cutoffL2Form Ω χ hχ hχ_bd u I : _ → ℂ) 2 (volume.restrict Ω)).toReal
          ≤ (ENNReal.ofReal M * eLpNorm (u I : _ → ℂ) 2 (volume.restrict Ω)).toReal :=
            ENNReal.toReal_mono hfin he
        _ = M * (eLpNorm (u I : _ → ℂ) 2 (volume.restrict Ω)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0]
    calc ‖cutoffL2Form Ω χ hχ hχ_bd u I‖ ^ 2 ≤ (M * ‖u I‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcomp 2
      _ = M ^ 2 * ‖u I‖ ^ 2 := mul_pow M ‖u I‖ 2
  nlinarith [norm_nonneg (cutoffL2Form Ω χ hχ hχ_bd u), mul_nonneg hM0 (norm_nonneg u)]

end CutoffL2Form

/-! ### Measure & Adjoint Bridge to Coordinate Space -/

section AdjointBridge

private lemma preimage_piMeasEquiv_symm_ir {n : ℕ} (S : Set (EuclideanSpace ℂ (Fin n))) :
    (piMeasEquiv n).symm ⁻¹' S = piEquiv n '' S := by
  ext z
  refine ⟨fun hz ↦ ⟨(piEquiv n).symm z, hz, (piEquiv n).apply_symm_apply z⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  change (piEquiv n).symm (piEquiv n w) ∈ S
  rwa [(piEquiv n).symm_apply_apply]

private lemma measurePreserving_piMeasEquiv_symm_restrict_ir {n : ℕ}
    (S : Set (EuclideanSpace ℂ (Fin n))) :
    MeasurePreserving (piMeasEquiv n).symm
      ((piMeasure n).restrict (piEquiv n '' S))
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict S) := by
  have h := (measurePreserving_piMeasEquiv_symm n).restrict_preimage_emb
    (piMeasEquiv n).symm.measurableEmbedding S
  rwa [preimage_piMeasEquiv_symm_ir] at h

private lemma setIntegral_image_piEquiv_ir {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set (EuclideanSpace ℂ (Fin n))) (f : EuclideanSpace ℂ (Fin n) → E) :
    ∫ w in piEquiv n '' S, f ((piEquiv n).symm w) ∂(piMeasure n) = ∫ z in S, f z := by
  have h := (measurePreserving_piMeasEquiv_symm n).setIntegral_preimage_emb
    (piMeasEquiv n).symm.measurableEmbedding f S
  rwa [preimage_piMeasEquiv_symm_ir] at h

private lemma memLp_lift_l2DolbeaultForm_ir {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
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
    (measurePreserving_piMeasEquiv_symm_restrict_ir Ω)

private lemma locallyIntegrableOn_of_memLp_restrict_ir {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : MemLp f 2 (μ.restrict U)) :
    LocallyIntegrableOn f U μ := by
  have _ : IsLocallyFiniteMeasure (μ.restrict U) :=
    Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  intro x hx
  obtain ⟨s, hs, hfs⟩ := (hf.locallyIntegrable one_le_two) x
  refine ⟨s ∩ U, nhdsWithin_le_nhds (Filter.inter_mem hs (hU.mem_nhds hx)), ?_⟩
  rw [IntegrableOn, ← Measure.restrict_restrict_of_subset Set.inter_subset_right]
  exact hfs.mono_set Set.inter_subset_left

private lemma orderEmbToFinset_orderEmbOfFin_ir {n q : ℕ} {S : Finset (Fin n)}
    (hS : S.card = q) : orderEmbToFinset (S.orderEmbOfFin hS) = S := by
  ext x; simp [orderEmbToFinset_def, Finset.image_orderEmbOfFin_univ]

private lemma orderEmbToFinset_injective_ir {n q : ℕ} {I₁ I₂ : Fin q ↪o Fin n}
    (h : orderEmbToFinset I₁ = orderEmbToFinset I₂) : I₁ = I₂ :=
  (orderEmbEquivPowersetCard n q).injective (Subtype.ext h)

private lemma dbarCoord_comp_piEquiv_ir {n : ℕ} (ηt : (Fin n → ℂ) → ℂ) (j : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    dbarCoord (ηt ∘ piEquiv n) j z = conjWirtingerDeriv ηt (piEquiv n z) (Pi.single j 1) := by
  have h := conjWirtingerDeriv_comp_piEquiv_symm (g := ηt ∘ piEquiv n) (z := z) j
  have heq : (fun w : Fin n → ℂ ↦ (ηt ∘ piEquiv n) ((piEquiv n).symm w)) = ηt := by
    ext w; simp
  rw [heq] at h
  exact h.symm

private lemma hasWeakDelBarFormOn_of_hasL2WeakDbar_ir {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : L2DolbeaultForm n q Ω} {w : L2DolbeaultForm n (q + 1) Ω}
    (hw : HasL2WeakDbar Ω u w) :
    HasWeakDelBarFormOn (piMeasure n) (piEquiv n '' Ω) q
      (liftDolbeaultForm fun J z ↦ (u J : EuclideanSpace ℂ (Fin n) → ℂ) z)
      (liftDolbeaultForm fun I z ↦ (w I : EuclideanSpace ℂ (Fin n) → ℂ) z) := by
  have hU : IsOpen (piEquiv n '' Ω) := (piEquiv n).toHomeomorph.isOpenMap Ω hΩ
  refine ⟨fun K hK ↦ locallyIntegrableOn_of_memLp_restrict_ir hU
      (memLp_lift_l2DolbeaultForm_ir u hK),
    fun I hI ↦ locallyIntegrableOn_of_memLp_restrict_ir hU
      (memLp_lift_l2DolbeaultForm_ir w hI),
    fun ηt hηt hηt_cpt hηt_ts S hS ↦ ?_⟩
  have hcard : S.card = q + 1 := (Finset.mem_powersetCard.1 hS).2
  let I : Fin (q + 1) ↪o Fin n := S.orderEmbOfFin hcard
  have hS_eq : orderEmbToFinset I = S := orderEmbToFinset_orderEmbOfFin_ir hcard
  rw [← hS_eq]
  let η : EuclideanSpace ℂ (Fin n) → ℂ := ηt ∘ piEquiv n
  have hη_sm : ContDiff ℝ ∞ η :=
    hηt.comp ((piEquiv n).toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hη_cpt : HasCompactSupport η := hηt_cpt.comp_homeomorph (piEquiv n).toHomeomorph
  have hη_ts : tsupport η ⊆ Ω := by
    have hsub : tsupport η ⊆ piEquiv n ⁻¹' tsupport ηt :=
      closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz <| by
        change ηt (piEquiv n z) = 0; exact image_eq_zero_of_notMem_tsupport hz0)
        ((isClosed_tsupport ηt).preimage (piEquiv n).continuous)
    intro z hz
    obtain ⟨w', hw', hweq⟩ := hηt_ts (hsub hz)
    rwa [← (piEquiv n).injective hweq]
  have hL : ∫ y, liftDolbeaultForm (fun K z ↦ (w K : EuclideanSpace ℂ (Fin n) → ℂ) z)
        (orderEmbToFinset I) y * ηt y ∂(piMeasure n) =
      ∫ z in Ω, (w I : EuclideanSpace ℂ (Fin n) → ℂ) z * η z := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := piEquiv n '' Ω) fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hηt_ts hm)],
      ← setIntegral_image_piEquiv_ir Ω (fun z ↦ (w I : EuclideanSpace ℂ (Fin n) → ℂ) z * η z)]
    refine setIntegral_congr_fun hU.measurableSet fun y _ ↦ ?_
    rw [liftDolbeaultForm_orderEmbToFinset, show η ((piEquiv n).symm y) = ηt y by
      simp [η]]
  have hR : -∑ j ∈ orderEmbToFinset I, (-1 : ℂ) ^ #{i ∈ orderEmbToFinset I | i < j} *
        ∫ y, liftDolbeaultForm (fun K z ↦ (u K : EuclideanSpace ℂ (Fin n) → ℂ) z)
          ((orderEmbToFinset I).erase j) y *
          conjWirtingerDeriv ηt y (Pi.single j 1) ∂(piMeasure n) =
      -∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
        ∫ z in Ω, (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
          dbarCoord η (I r) z := by
    rw [neg_inj, orderEmbToFinset_def I, Finset.sum_image fun _ _ _ _ heq ↦ I.injective heq,
      ← orderEmbToFinset_def I]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [card_filter_lt_orderEmbToFinset I r, ← orderEmbToFinset_removeOrderEmb I r]
    congr 1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := piEquiv n '' Ω) fun y hy ↦ by
        have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hy (hηt_ts hm)
        simp [hev.conjWirtingerDeriv_eq],
      ← setIntegral_image_piEquiv_ir Ω (fun z ↦
        (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z * dbarCoord η (I r) z)]
    refine setIntegral_congr_fun hU.measurableSet fun y _ ↦ ?_
    rw [liftDolbeaultForm_orderEmbToFinset]
    congr 1
    have hd := dbarCoord_comp_piEquiv_ir ηt (I r) ((piEquiv n).symm y)
    rw [(piEquiv n).apply_symm_apply] at hd
    exact hd.symm
  rw [hL, hR]
  exact (hasL2WeakDbar_iff.1 hw) η hη_sm hη_cpt hη_ts I

private lemma hasWeakDelBarAdjOn_zero_of_hasL2DbarAdjointPrev {n k : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : L2DolbeaultForm n (k + 1) Ω} {v : L2DolbeaultForm n k Ω}
    (hv : HasL2DbarAdjointPrev Ω u v) :
    HasWeakDelBarAdjOn (piMeasure n) (piEquiv n '' Ω) 0 k
      (liftDolbeaultForm fun I z ↦ (u I : EuclideanSpace ℂ (Fin n) → ℂ) z)
      (liftDolbeaultForm fun J z ↦ (v J : EuclideanSpace ℂ (Fin n) → ℂ) z) := by
  classical
  have hU : IsOpen (piEquiv n '' Ω) := (piEquiv n).toHomeomorph.isOpenMap Ω hΩ
  refine ⟨fun I hI ↦ locallyIntegrableOn_of_memLp_restrict_ir hU
      (memLp_lift_l2DolbeaultForm_ir u hI),
    fun K hK ↦ locallyIntegrableOn_of_memLp_restrict_ir hU
      (memLp_lift_l2DolbeaultForm_ir v hK),
    fun K hK w hw_c2 hw_cpt hw_ts ↦ ?_⟩
  have hK_card : K.card = k := (Finset.mem_powersetCard.1 hK).2
  let g_pi : Finset (Fin n) → (Fin n → ℂ) → ℂ := fun J z ↦ if J = K then w z else 0
  have hg_pi_c1 (J : Finset (Fin n)) (_ : J ∈ powersetCard k (Finset.univ : Finset (Fin n))) :
      ContDiffOn ℝ 1 (g_pi J) (piEquiv n '' Ω) := by
    dsimp only [g_pi]
    split_ifs
    · exact (hw_c2.of_le (by norm_num)).contDiffOn
    · exact contDiffOn_const
  have hweak_pi : HasWeakDelBarFormOn (piMeasure n) (piEquiv n '' Ω) k g_pi (delBarCoeff g_pi) :=
    HasWeakDelBarFormOn.of_contDiffOn hU hg_pi_c1
  have hts_g (J : Finset (Fin n)) : tsupport (g_pi J) ⊆ tsupport w := by
    dsimp only [g_pi]; split_ifs
    · exact subset_rfl
    · simp
  have hcont_dbar_pi (I : Finset (Fin n)) : Continuous (delBarCoeff g_pi I) := by
    rw [funext (delBarCoeff_def g_pi I)]
    refine continuous_finsetSum I fun j _ ↦ continuous_const.mul ?_
    dsimp only [g_pi]
    split_ifs
    · have hdf := (hw_c2.of_le (by norm_num)).continuous_fderiv one_ne_zero
      simp only [conjWirtingerDeriv_apply]
      exact (((hdf.clm_apply continuous_const).add
        ((hdf.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
    · have h0 : (fun z : Fin n → ℂ ↦
          conjWirtingerDeriv (fun _ : Fin n → ℂ ↦ (0 : ℂ)) z (Pi.single j 1)) = 0 := by
        ext z; simp
      rw [h0]; exact continuous_const
  have hts_dg (I : Finset (Fin n)) : tsupport (delBarCoeff g_pi I) ⊆ tsupport w := by
    refine closure_minimal (fun y hy ↦ by_contra fun hy0 ↦ hy ?_) (isClosed_tsupport w)
    rw [delBarCoeff_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hev : g_pi (I.erase j) =ᶠ[𝓝 y] 0 := by
      dsimp only [g_pi]; split_ifs
      · exact notMem_tsupport_iff_eventuallyEq.1 hy0
      · exact EventuallyEq.rfl
    rw [hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp
  have hmem_g (J : Fin k ↪o Fin n) :
      MemLp (g_pi (orderEmbToFinset J) ∘ piEquiv n) 2 (volume.restrict Ω) := by
    have hc : Continuous (g_pi (orderEmbToFinset J) ∘ piEquiv n) := by
      have : Continuous (g_pi (orderEmbToFinset J)) := by
        dsimp only [g_pi]; split_ifs
        · exact hw_c2.continuous
        · exact continuous_const
      exact this.comp (piEquiv n).continuous
    have hcpt_pi : HasCompactSupport (g_pi (orderEmbToFinset J)) :=
      HasCompactSupport.of_support_subset_isCompact hw_cpt.isCompact
        ((subset_tsupport _).trans (hts_g _))
    have hcpt : HasCompactSupport (g_pi (orderEmbToFinset J) ∘ piEquiv n) :=
      hcpt_pi.comp_homeomorph (piEquiv n).toHomeomorph
    exact (hc.memLp_of_hasCompactSupport hcpt).restrict Ω
  have hmem_dg (I : Fin (k + 1) ↪o Fin n) :
      MemLp (delBarCoeff g_pi (orderEmbToFinset I) ∘ piEquiv n) 2 (volume.restrict Ω) := by
    have hc : Continuous (delBarCoeff g_pi (orderEmbToFinset I) ∘ piEquiv n) :=
      (hcont_dbar_pi _).comp (piEquiv n).continuous
    have hcpt_pi : HasCompactSupport (delBarCoeff g_pi (orderEmbToFinset I)) :=
      HasCompactSupport.of_support_subset_isCompact hw_cpt.isCompact
        ((subset_tsupport _).trans (hts_dg _))
    have hcpt : HasCompactSupport (delBarCoeff g_pi (orderEmbToFinset I) ∘ piEquiv n) :=
      hcpt_pi.comp_homeomorph (piEquiv n).toHomeomorph
    exact (hc.memLp_of_hasCompactSupport hcpt).restrict Ω
  let g : L2DolbeaultForm n k Ω := WithLp.toLp 2 fun J ↦ (hmem_g J).toLp _
  let dg : L2DolbeaultForm n (k + 1) Ω := WithLp.toLp 2 fun I ↦ (hmem_dg I).toLp _
  have hdg_weak : HasL2WeakDbar Ω g dg := by
    rw [hasL2WeakDbar_iff]
    intro η hη_sm hη_cpt hη_ts I
    let ηt : (Fin n → ℂ) → ℂ := η ∘ (piEquiv n).symm
    have hηt_sm : ContDiff ℝ ∞ ηt :=
      hη_sm.comp ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
    have hηt_cpt : HasCompactSupport ηt := hη_cpt.comp_homeomorph (piEquiv n).symm.toHomeomorph
    have hηt_ts : tsupport ηt ⊆ piEquiv n '' Ω := by
      have hsub : tsupport ηt ⊆ (piEquiv n).symm ⁻¹' tsupport η :=
        closure_minimal (fun y hy ↦ by_contra fun hy0 ↦ hy <| by
          change η ((piEquiv n).symm y) = 0; exact image_eq_zero_of_notMem_tsupport hy0)
          ((isClosed_tsupport η).preimage (piEquiv n).symm.continuous)
      intro y hy
      exact ⟨(piEquiv n).symm y, hη_ts (hsub hy), (piEquiv n).apply_symm_apply y⟩
    have hI_mem : orderEmbToFinset I ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, card_orderEmbToFinset I⟩
    have hpi_eq := hweak_pi.2.2 ηt hηt_sm hηt_cpt hηt_ts (orderEmbToFinset I) hI_mem
    have hL : ∫ z in Ω, (dg I : EuclideanSpace ℂ (Fin n) → ℂ) z * η z =
        ∫ y, delBarCoeff g_pi (orderEmbToFinset I) y * ηt y ∂(piMeasure n) := by
      have hae : ∫ z in Ω, (dg I : EuclideanSpace ℂ (Fin n) → ℂ) z * η z =
          ∫ z in Ω, delBarCoeff g_pi (orderEmbToFinset I) (piEquiv n z) * η z :=
        setIntegral_congr_ae hΩ.measurableSet
          ((ae_restrict_iff' hΩ.measurableSet).1 (hmem_dg I).coeFn_toLp |>.mono fun z hz hzΩ ↦ by
            change ((hmem_dg I).toLp _ : _ → ℂ) z * η z = _
            rw [hz hzΩ]; rfl)
      rw [hae, ← setIntegral_image_piEquiv_ir Ω,
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := piEquiv n '' Ω) fun y hy ↦ by
          have h0 : η ((piEquiv n).symm y) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              hy ⟨_, hη_ts hm, (piEquiv n).apply_symm_apply y⟩
          rw [h0, mul_zero]]
      exact integral_congr_ae (.of_forall fun y ↦ by simp [ηt])
    have hR : -∑ r : Fin (k + 1), (-1 : ℂ) ^ (r : ℕ) *
          ∫ z in Ω, (g (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
            dbarCoord η (I r) z =
        -∑ j ∈ orderEmbToFinset I, (-1 : ℂ) ^ #{i ∈ orderEmbToFinset I | i < j} *
          ∫ y, g_pi ((orderEmbToFinset I).erase j) y *
            conjWirtingerDeriv ηt y (Pi.single j 1) ∂(piMeasure n) := by
      rw [neg_inj, orderEmbToFinset_def I, Finset.sum_image fun _ _ _ _ heq ↦ I.injective heq,
        ← orderEmbToFinset_def I]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [card_filter_lt_orderEmbToFinset I r, ← orderEmbToFinset_removeOrderEmb I r]
      congr 1
      have hae : ∫ z in Ω, (g (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
            dbarCoord η (I r) z =
          ∫ z in Ω, g_pi (orderEmbToFinset (removeOrderEmb I r)) (piEquiv n z) *
            dbarCoord η (I r) z :=
        setIntegral_congr_ae hΩ.measurableSet
          ((ae_restrict_iff' hΩ.measurableSet).1 (hmem_g (removeOrderEmb I r)).coeFn_toLp |>.mono
            fun z hz hzΩ ↦ by
              change ((hmem_g _).toLp _ : _ → ℂ) z * _ = _
              rw [hz hzΩ]; rfl)
      rw [hae, ← setIntegral_image_piEquiv_ir Ω]
      have hd_eq (y : Fin n → ℂ) :
          dbarCoord η (I r) ((piEquiv n).symm y) = conjWirtingerDeriv ηt y (Pi.single (I r) 1) := by
        have hcomp : η = ηt ∘ piEquiv n := by ext z; simp [ηt]
        rw [hcomp, dbarCoord_comp_piEquiv_ir, (piEquiv n).apply_symm_apply]
      have hcongr : ∫ y in piEquiv n '' Ω,
            g_pi (orderEmbToFinset (removeOrderEmb I r)) (piEquiv n ((piEquiv n).symm y)) *
              dbarCoord η (I r) ((piEquiv n).symm y) ∂(piMeasure n) =
          ∫ y in piEquiv n '' Ω,
            g_pi (orderEmbToFinset (removeOrderEmb I r)) y *
              conjWirtingerDeriv ηt y (Pi.single (I r) 1) ∂(piMeasure n) :=
        setIntegral_congr_fun hU.measurableSet fun y _ ↦ by
          rw [(piEquiv n).apply_symm_apply, hd_eq y]
      rw [hcongr]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (s := piEquiv n '' Ω) fun y hy ↦ by
        have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hy (hηt_ts hm)
        rw [hev.conjWirtingerDeriv_eq]; simp
    rw [hL, hR, hpi_eq]
  have hadj_eq := (hasL2DbarAdjointPrev_iff.1 hv) g dg hdg_weak
  -- Evaluate `⟪g, v⟫_ℂ`
  let K₀ : Fin k ↪o Fin n := K.orderEmbOfFin hK_card
  have hK₀_set : orderEmbToFinset K₀ = K := orderEmbToFinset_orderEmbOfFin_ir hK_card
  have hRHS_inner : ⟪g, v⟫_ℂ =
      ∫ y, conj (w y) * liftDolbeaultForm (fun J z ↦ (v J : EuclideanSpace ℂ (Fin n) → ℂ) z) K y *
        Real.exp (-(0 : (Fin n → ℂ) → ℝ) y) ∂(piMeasure n) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single K₀]
    · rw [L2.inner_def]
      have hae : ∫ z in Ω, ⟪(g K₀ : _ → ℂ) z, (v K₀ : _ → ℂ) z⟫_ℂ =
          ∫ z in Ω, conj (w (piEquiv n z)) * (v K₀ : _ → ℂ) z :=
        setIntegral_congr_ae hΩ.measurableSet
          ((ae_restrict_iff' hΩ.measurableSet).1 (hmem_g K₀).coeFn_toLp |>.mono fun z hz hzΩ ↦ by
            rw [RCLike.inner_apply']
            change conj (((hmem_g K₀).toLp _ : _ → ℂ) z) * _ = _
            rw [hz hzΩ]; simp [g_pi, hK₀_set])
      rw [hae, ← setIntegral_image_piEquiv_ir Ω,
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := piEquiv n '' Ω) fun y hy ↦ by
          have : w y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hw_ts hm)
          dsimp only; rw [(piEquiv n).apply_symm_apply, this, map_zero, zero_mul]]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [Pi.zero_apply, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one,
        (piEquiv n).apply_symm_apply, ← hK₀_set, liftDolbeaultForm_orderEmbToFinset]
    · intro J _ hJK
      have hJ_ne : orderEmbToFinset J ≠ K := fun heq ↦
        hJK (orderEmbToFinset_injective_ir (heq.trans hK₀_set.symm))
      have hg0 : g J = 0 := by
        apply Lp.ext
        filter_upwards [(hmem_g J).coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with z hz1 hz2
        change ((hmem_g J).toLp _ : _ → ℂ) z = _
        rw [hz1, hz2]; simp [g_pi, hJ_ne]
      rw [hg0, inner_zero_left]
    · intro h; exact absurd (Finset.mem_univ K₀) h
  -- Evaluate `⟪dg, u⟫_ℂ`
  have hLHS_inner : ⟪dg, u⟫_ℂ =
      ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
        ∫ y, conj (conjWirtingerDeriv w y (Pi.single j 1)) *
          liftDolbeaultForm (fun I z ↦ (u I : EuclideanSpace ℂ (Fin n) → ℂ) z) (insert j K) y *
          Real.exp (-(0 : (Fin n → ℂ) → ℝ) y) ∂(piMeasure n) := by
    rw [PiLp.inner_apply]
    have hterm (I : Fin (k + 1) ↪o Fin n) :
        ⟪dg I, u I⟫_ℂ =
          ∫ y, conj (delBarCoeff g_pi (orderEmbToFinset I) y) *
            liftDolbeaultForm (fun J z ↦ (u J : EuclideanSpace ℂ (Fin n) → ℂ) z)
              (orderEmbToFinset I) y ∂(piMeasure n) := by
      rw [L2.inner_def]
      have hae : ∫ z in Ω, ⟪(dg I : _ → ℂ) z, (u I : _ → ℂ) z⟫_ℂ =
          ∫ z in Ω, conj (delBarCoeff g_pi (orderEmbToFinset I) (piEquiv n z)) *
            (u I : _ → ℂ) z :=
        setIntegral_congr_ae hΩ.measurableSet
          ((ae_restrict_iff' hΩ.measurableSet).1 (hmem_dg I).coeFn_toLp |>.mono fun z hz hzΩ ↦ by
            rw [RCLike.inner_apply']
            change conj (((hmem_dg I).toLp _ : _ → ℂ) z) * _ = _
            rw [hz hzΩ]; rfl)
      rw [hae, ← setIntegral_image_piEquiv_ir Ω,
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := piEquiv n '' Ω) fun y hy ↦ by
          have h0 : delBarCoeff g_pi (orderEmbToFinset I) y = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hw_ts (hts_dg _ hm))
          dsimp only; rw [(piEquiv n).apply_symm_apply, h0, map_zero, zero_mul]]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [(piEquiv n).apply_symm_apply, liftDolbeaultForm_orderEmbToFinset]
    simp_rw [hterm]
    -- Reindex sum over `I : Fin (k + 1) ↪o Fin n` to `S ∈ powersetCard (k + 1) univ`
    have hbij_emb :
        (∑ I : Fin (k + 1) ↪o Fin n,
          ∫ y, conj (delBarCoeff g_pi (orderEmbToFinset I) y) *
            liftDolbeaultForm (fun J z ↦ (u J : EuclideanSpace ℂ (Fin n) → ℂ) z)
              (orderEmbToFinset I) y ∂(piMeasure n)) =
        ∑ S ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
          ∫ y, conj (delBarCoeff g_pi S y) *
            liftDolbeaultForm (fun J z ↦ (u J : EuclideanSpace ℂ (Fin n) → ℂ) z) S y
              ∂(piMeasure n) := by
      refine Finset.sum_bij (fun I _ ↦ orderEmbToFinset I) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro I _
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, card_orderEmbToFinset I⟩
      · intro I₁ _ I₂ _ h; exact orderEmbToFinset_injective_ir h
      · intro S hS
        exact ⟨S.orderEmbOfFin (Finset.mem_powersetCard.1 hS).2, Finset.mem_univ _,
          orderEmbToFinset_orderEmbOfFin_ir _⟩
    rw [hbij_emb]
    -- Only `S = insert j K` for `j ∈ Finset.univ \ K` contributes.
    have hinj : Set.InjOn (fun j : Fin n ↦ insert j K) ↑(Finset.univ \ K) := by
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      have h1 : j₁ ∈ insert j₂ K := by rw [← heq]; exact Finset.mem_insert_self j₁ K
      rcases Finset.mem_insert.1 h1 with rfl | hmem
      · rfl
      · exact absurd hmem (Finset.mem_sdiff.1 hj₁).2
    have himg_sub : (Finset.univ \ K).image (fun j : Fin n ↦ insert j K) ⊆
        powersetCard (k + 1) (Finset.univ : Finset (Fin n)) := by
      intro S hS
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hS
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2, hK_card]⟩
    have hzero_out : ∀ S ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
        S ∉ (Finset.univ \ K).image (fun j : Fin n ↦ insert j K) →
          ∫ y, conj (delBarCoeff g_pi S y) *
            liftDolbeaultForm (fun J z ↦ (u J : EuclideanSpace ℂ (Fin n) → ℂ) z) S y
              ∂(piMeasure n) = 0 := by
      intro S _ hSnot
      have hdel0 (y : Fin n → ℂ) : delBarCoeff g_pi S y = 0 := by
        rw [delBarCoeff_def]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : S.erase j ≠ K := fun heq ↦ hSnot <| Finset.mem_image.2
          ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, heq ▸ Finset.notMem_erase j S⟩,
            by rw [← heq, Finset.insert_erase hj]⟩
        have hg0 : g_pi (S.erase j) = 0 := by ext z; simp [g_pi, hne]
        rw [hg0, conjWirtingerDeriv_apply]
        change (-1 : ℂ) ^ #{i ∈ S | i < j} * ((2 : ℂ)⁻¹ • (fderiv ℝ (fun _ ↦ (0 : ℂ)) y _ + _)) = 0
        simp
      simp [hdel0]
    rw [← Finset.sum_subset himg_sub hzero_out, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjK : j ∉ K := (Finset.mem_sdiff.1 hj).2
    have hdel_ins (y : Fin n → ℂ) :
        delBarCoeff g_pi (insert j K) y =
          (-1 : ℂ) ^ #{i ∈ K | i < j} * conjWirtingerDeriv w y (Pi.single j 1) := by
      rw [delBarCoeff_def, Finset.sum_eq_single j]
      · have hflt : {i ∈ insert j K | i < j} = {i ∈ K | i < j} := by
          rw [Finset.filter_insert, ite_eq_right (lt_irrefl j)]
        rw [hflt, Finset.erase_insert hjK]
        simp [g_pi]
      · intro j' hj' hne
        have hne_K : (insert j K).erase j' ≠ K := fun heq ↦ by
          have hj_mem : j ∈ (insert j K).erase j' :=
            Finset.mem_erase.2 ⟨hne.symm, Finset.mem_insert_self j K⟩
          exact hjK (heq ▸ hj_mem)
        have hg0 : g_pi ((insert j K).erase j') = 0 := by ext z; simp [g_pi, hne_K]
        rw [hg0, conjWirtingerDeriv_apply]
        change (-1 : ℂ) ^ #{i ∈ insert j K | i < j'} *
          ((2 : ℂ)⁻¹ • (fderiv ℝ (fun _ ↦ (0 : ℂ)) y _ + _)) = 0
        simp
      · intro h; exact absurd (Finset.mem_insert_self j K) h
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [hdel_ins y]
    simp only [map_mul, map_pow, map_neg, map_one, Pi.zero_apply, neg_zero, Real.exp_zero,
      Complex.ofReal_one, mul_one, mul_assoc]
  rw [← hLHS_inner, ← hRHS_inner, hadj_eq]

end AdjointBridge

/-! ### Rellich–Kolmogorov Total Boundedness in `Lp` and `L2DolbeaultForm` -/

section RellichCompactness

private lemma totallyBounded_lp_of_uniform_translation_modulus {n : ℕ}
    {μ : Measure (Fin n → ℂ)} [μ.IsAddHaarMeasure]
    {K₀ : Set (Fin n → ℂ)} (hK₀ : IsCompact K₀) {A B : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    {S : Set (Lp ℂ 2 μ)}
    (hS : ∀ f ∈ S, ∃ f₀ : (Fin n → ℂ) → ℂ,
      (f : (Fin n → ℂ) → ℂ) =ᵐ[μ] f₀ ∧ tsupport f₀ ⊆ K₀ ∧
      ∫ z, ‖f₀ z‖ ^ 2 ∂μ ≤ A ∧
      ∀ y : Fin n → ℂ, ∫ z, ‖f₀ (z + y) - f₀ z‖ ^ 2 ∂μ ≤ B * ‖y‖ ^ 2) :
    TotallyBounded S := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  -- Choose a single mollifier index `m` with `rOut ≤ 1` and `√(B * rOut²) < ε / 3`
  have hr_lim := ContDiffBump.tendsto_rOut_shrinking (c := (0 : Fin n → ℂ)) one_pos
  have hev1 : ∀ᶠ m in atTop,
      (ContDiffBump.shrinking (c := (0 : Fin n → ℂ)) one_pos m).rOut ≤ 1 :=
    (hr_lim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hev2 : ∀ᶠ m in atTop,
      B * ((ContDiffBump.shrinking (c := (0 : Fin n → ℂ)) one_pos m).rOut) ^ 2 < (ε / 3) ^ 2 := by
    have hlim : Tendsto (fun m ↦ B *
        ((ContDiffBump.shrinking (c := (0 : Fin n → ℂ)) one_pos m).rOut) ^ 2) atTop (𝓝 0) := by
      simpa using (hr_lim.pow 2).const_mul B
    exact hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 3) ^ 2))
  obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
  let ρ := ContDiffBump.shrinking (c := (0 : Fin n → ℂ)) one_pos m
  let κ : (Fin n → ℂ) → ℝ := ρ.normed μ
  have hκ_sm : ContDiff ℝ ∞ κ := ρ.contDiff_normed (n := (⊤ : ℕ∞))
  have hκ_cpt : HasCompactSupport κ := ρ.hasCompactSupport_normed
  let K₁ : Set (Fin n → ℂ) := K₀ + closedBall (0 : Fin n → ℂ) 1
  have hK₁_cpt : IsCompact K₁ := hK₀.add (isCompact_closedBall 0 1)
  have _ : CompactSpace K₁ := isCompact_iff_compactSpace.1 hK₁_cpt
  -- Uniform `L∞` and Lipschitz bounds on `mollifyForm μ m f₀`
  have hκ_mem : MemLp κ 2 μ := hκ_sm.continuous.memLp_of_hasCompactSupport hκ_cpt
  set Cκ : ℝ := Real.sqrt (∫ y, ‖κ y‖ ^ 2 ∂μ)
  have hCκ_nn : 0 ≤ Cκ := Real.sqrt_nonneg _
  have hfdκ_cont : Continuous fun y ↦ ‖fderiv ℝ κ y‖ :=
    ((hκ_sm.of_le (by simp)).continuous_fderiv one_ne_zero).norm
  have hfdκ_cpt : HasCompactSupport fun y ↦ ‖fderiv ℝ κ y‖ :=
    (hκ_cpt.fderiv ℝ).norm
  have hfdκ_sq_int : Integrable (fun y ↦ ‖fderiv ℝ κ y‖ ^ 2) μ :=
    ((continuous_pow 2).comp hfdκ_cont).integrable_of_hasCompactSupport
      (hfdκ_cpt.comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num))
  set Lκ : ℝ := Real.sqrt (∫ y, ‖fderiv ℝ κ y‖ ^ 2 ∂μ)
  have hLκ_nn : 0 ≤ Lκ := Real.sqrt_nonneg _
  -- Helper: Cauchy–Schwarz `‖∫ y, a (x - y) * g y‖ ≤ √(∫ ‖a‖²) * √(∫ ‖g‖²)`
  have hcs_conv {a : (Fin n → ℂ) → ℝ} (_ha_sq : Integrable (fun y ↦ ‖a y‖ ^ 2) μ)
      (ha_cont : Continuous a) (ha_cpt : HasCompactSupport a)
      {g : (Fin n → ℂ) → ℂ} (hg : MemLp g 2 μ) (x : Fin n → ℂ) :
      ∫ y, ‖a (x - y)‖ * ‖g y‖ ∂μ ≤
        Real.sqrt (∫ y, ‖a y‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖g y‖ ^ 2 ∂μ) := by
    have ha_mem : MemLp (fun y ↦ a (x - y)) 2 μ :=
      (ha_cont.memLp_of_hasCompactSupport ha_cpt).comp_measurePreserving
        (Measure.measurePreserving_sub_left μ x)
    have hinner_eq : ∫ y, ‖a (x - y)‖ * ‖g y‖ ∂μ =
        ⟪ha_mem.norm.toLp _, hg.norm.toLp _⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ha_mem.norm.coeFn_toLp, hg.norm.coeFn_toLp] with y hy1 hy2
      change ‖a (x - y)‖ * ‖g y‖ = ⟪(ha_mem.norm.toLp _ : _ → ℝ) y, (hg.norm.toLp _ : _ → ℝ) y⟫_ℝ
      rw [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hcs := real_inner_le_norm (ha_mem.norm.toLp _) (hg.norm.toLp _)
    have hnorm_a : ‖ha_mem.norm.toLp _‖ = Real.sqrt (∫ y, ‖a y‖ ^ 2 ∂μ) := by
      have hsq : ‖ha_mem.norm.toLp _‖ ^ 2 = ∫ y, ‖a y‖ ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have h1 : ∫ y, ⟪(ha_mem.norm.toLp _ : _ → ℝ) y, (ha_mem.norm.toLp _ : _ → ℝ) y⟫_ℝ ∂μ =
            ∫ y, ‖a (x - y)‖ ^ 2 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [ha_mem.norm.coeFn_toLp] with y hy
          rw [hy, RCLike.inner_apply, conj_trivial, sq]
        rw [h1]
        exact integral_sub_left_eq_self (fun y ↦ ‖a y‖ ^ 2) μ x
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hnorm_g : ‖hg.norm.toLp _‖ = Real.sqrt (∫ y, ‖g y‖ ^ 2 ∂μ) := by
      have hsq : ‖hg.norm.toLp _‖ ^ 2 = ∫ y, ‖g y‖ ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg.norm.coeFn_toLp] with y hy
        change ⟪(hg.norm.toLp _ : _ → ℝ) y, (hg.norm.toLp _ : _ → ℝ) y⟫_ℝ = _
        rw [hy, RCLike.inner_apply, conj_trivial, sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hinner_eq, ← hnorm_a, ← hnorm_g]
    exact hcs
  -- Choose canonical representatives `rep f` for each `f ∈ S`
  choose rep hrep_ae hrep_ts hrep_L2 hrep_mod using hS
  have hrep_mem (f : Lp ℂ 2 μ) (hf : f ∈ S) : MemLp (rep f hf) 2 μ :=
    (Lp.memLp f).ae_eq (hrep_ae f hf)
  -- For each `f ∈ S`, build bounded continuous function `bcf f hf : K₁ →ᵇ ℂ`
  let bcf (f : Lp ℂ 2 μ) (hf : f ∈ S) : K₁ →ᵇ ℂ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K₁ ↦ mollifyForm μ m (rep f hf) x.val,
        (contDiff_mollifyForm ((hrep_mem f hf).locallyIntegrable one_le_two) m).continuous.comp
          continuous_subtypeVal⟩
  let A_set : Set (K₁ →ᵇ ℂ) := {F | ∃ (f : Lp ℂ 2 μ) (hf : f ∈ S), F = bcf f hf}
  -- Uniform bound on `A_set`
  have hA_bd : ∀ (F : K₁ →ᵇ ℂ) (x : K₁), F ∈ A_set →
      F x ∈ Metric.closedBall (0 : ℂ) (Cκ * Real.sqrt A) := by
    rintro F x ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖mollifyForm μ m (rep f hf) x.val‖ ≤ Cκ * Real.sqrt A
    rw [mollifyForm_eq_integral]
    have h1 : ‖∫ y, rep f hf y * mollKer μ m x.val y ∂μ‖ ≤
        ∫ y, ‖κ (x.val - y)‖ * ‖rep f hf y‖ ∂μ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hm : mollKer μ m x.val y = (κ (x.val - y) : ℂ) := rfl
      rw [norm_mul, hm, Complex.norm_real, mul_comm]
    exact h1.trans
      ((hcs_conv hκ_mem.norm.integrable_sq hκ_sm.continuous hκ_cpt (hrep_mem f hf) x.val).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hrep_L2 f hf)) hCκ_nn))
  -- Uniform Lipschitz bound on `A_set` (hence `Equicontinuous`)
  have hA_lip : ∀ (F : K₁ →ᵇ ℂ) (_ : F ∈ A_set) (x₁ x₂ : K₁),
      dist (F x₁) (F x₂) ≤ (Lκ * Real.sqrt A) * dist x₁ x₂ := by
    rintro F ⟨f, hf, rfl⟩ x₁ x₂
    have hdiff := contDiff_mollifyForm ((hrep_mem f hf).locallyIntegrable one_le_two) m
    have hfd_bd (x : Fin n → ℂ) : ‖fderiv ℝ (mollifyForm μ m (rep f hf)) x‖ ≤ Lκ * Real.sqrt A := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg hLκ_nn (Real.sqrt_nonneg _)) fun w ↦ ?_
      have hfd_eq : fderiv ℝ (mollifyForm μ m (rep f hf)) x w =
          ∫ y, fderiv ℝ κ (x - y) w • rep f hf y ∂μ := by
        have hmf : mollifyForm μ m (rep f hf) =
            κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] rep f hf := rfl
        rw [hmf, ← convolution_flip,
          (hκ_cpt.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
            ((hrep_mem f hf).locallyIntegrable one_le_two) (hκ_sm.of_le (by simp)) x).fderiv,
          convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip
            ((hrep_mem f hf).locallyIntegrable one_le_two) (hκ_cpt.fderiv ℝ)
            ((hκ_sm.of_le (by simp)).continuous_fderiv one_ne_zero) x w]
        rfl
      rw [hfd_eq]
      have h1 : ‖∫ y, fderiv ℝ κ (x - y) w • rep f hf y ∂μ‖ ≤
          (∫ y, ‖fderiv ℝ κ (x - y)‖ * ‖rep f hf y‖ ∂μ) * ‖w‖ := by
        rw [← integral_mul_const]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom_int : Integrable (fun y ↦ ‖fderiv ℝ κ (x - y)‖ * ‖rep f hf y‖ * ‖w‖) μ := by
          have ha_mem : MemLp (fun y ↦ ‖fderiv ℝ κ (x - y)‖) 2 μ :=
            (hfdκ_cont.memLp_of_hasCompactSupport hfdκ_cpt).comp_measurePreserving
              (Measure.measurePreserving_sub_left μ x)
          have hprod := L2.integrable_inner (𝕜 := ℝ) (ha_mem.toLp _) ((hrep_mem f hf).norm.toLp _)
          refine (hprod.congr ?_).mul_const ‖w‖
          filter_upwards [ha_mem.coeFn_toLp, (hrep_mem f hf).norm.coeFn_toLp] with y hy1 hy2
          change ⟪(ha_mem.toLp _ : _ → ℝ) y, ((hrep_mem f hf).norm.toLp _ : _ → ℝ) y⟫_ℝ = _
          rw [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm]
        have hL_int : Integrable (fun y ↦ ‖fderiv ℝ κ (x - y) w • rep f hf y‖) μ :=
          Integrable.mono' hdom_int
            ((((((hκ_sm.of_le (by simp)).continuous_fderiv one_ne_zero).comp
              (continuous_const.sub continuous_id)).clm_apply
                continuous_const).aestronglyMeasurable.smul
              (hrep_mem f hf).aestronglyMeasurable).norm)
            (.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul]
              calc ‖fderiv ℝ κ (x - y) w‖ * ‖rep f hf y‖
                  ≤ (‖fderiv ℝ κ (x - y)‖ * ‖w‖) * ‖rep f hf y‖ :=
                    mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg _)
                _ = ‖fderiv ℝ κ (x - y)‖ * ‖rep f hf y‖ * ‖w‖ := by ring)
        refine integral_mono hL_int hdom_int fun y ↦ ?_
        rw [norm_smul]
        calc ‖fderiv ℝ κ (x - y) w‖ * ‖rep f hf y‖
            ≤ (‖fderiv ℝ κ (x - y)‖ * ‖w‖) * ‖rep f hf y‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg _)
          _ = ‖fderiv ℝ κ (x - y)‖ * ‖rep f hf y‖ * ‖w‖ := by ring
      have h2 := hcs_conv (a := fun y ↦ ‖fderiv ℝ κ y‖)
        (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hfdκ_sq_int)
        hfdκ_cont hfdκ_cpt (hrep_mem f hf) x
      simp only [Real.norm_of_nonneg (norm_nonneg _)] at h2
      calc ‖∫ y, fderiv ℝ κ (x - y) w • rep f hf y ∂μ‖
          ≤ (∫ y, ‖fderiv ℝ κ (x - y)‖ * ‖rep f hf y‖ ∂μ) * ‖w‖ := h1
        _ ≤ (Lκ * Real.sqrt A) * ‖w‖ :=
            mul_le_mul_of_nonneg_right
              (h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hrep_L2 f hf)) hLκ_nn))
              (norm_nonneg w)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
      (fun x _ ↦ hdiff.differentiable (by simp) x) (fun x _ ↦ hfd_bd x) convex_univ
      (Set.mem_univ x₂.val) (Set.mem_univ x₁.val)
    change dist (mollifyForm μ m (rep f hf) x₁.val) (mollifyForm μ m (rep f hf) x₂.val) ≤ _
    simpa only [dist_eq_norm, Subtype.dist_eq] using hmvt
  have hA_equi : Equicontinuous (fun (F : A_set) (x : K₁) ↦ F.val x) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro η hη
    refine ⟨η / (Lκ * Real.sqrt A + 1), div_pos hη (by positivity), fun y hy ⟨F, hF⟩ ↦ ?_⟩
    have hLpos : 0 < Lκ * Real.sqrt A + 1 := by positivity
    calc dist (F x) (F y) ≤ (Lκ * Real.sqrt A) * dist x y := hA_lip F hF x y
      _ = (Lκ * Real.sqrt A) * dist y x := by rw [dist_comm]
      _ < (Lκ * Real.sqrt A + 1) * (η / (Lκ * Real.sqrt A + 1)) := by
          have h1 : (Lκ * Real.sqrt A) * dist y x ≤ (Lκ * Real.sqrt A + 1) * dist y x :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          exact h1.trans_lt (mul_lt_mul_of_pos_left hy hLpos)
      _ = η := mul_div_cancel₀ η hLpos.ne'
  have hA_tb : TotallyBounded A_set :=
    (BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : ℂ) (Cκ * Real.sqrt A))
      (isCompact_closedBall _ _) A_set hA_bd hA_equi).totallyBounded.subset subset_closure
  -- Cover `A_set` by finitely many sup-norm balls of radius `η` with `η * √(μ K₁) < ε / 3`
  set M_vol : ℝ := Real.sqrt (μ K₁).toReal
  have hM_vol_nn : 0 ≤ M_vol := Real.sqrt_nonneg _
  set η : ℝ := (ε / 3) / (M_vol + 1)
  have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
  obtain ⟨T_A, hTA_fin, hTA_cov⟩ := (Metric.totallyBounded_iff.1 hA_tb) (η / 2) (by linarith)
  -- For each `G ∈ T_A` whose `(η / 2)`-ball meets `A_set`, pick a witness `f_G ∈ S`
  let pick (G : K₁ →ᵇ ℂ) : Lp ℂ 2 μ :=
    if h : ∃ (f : Lp ℂ 2 μ) (hf : f ∈ S), bcf f hf ∈ Metric.ball G (η / 2) then h.choose else 0
  let T : Set (Lp ℂ 2 μ) := pick '' T_A
  refine ⟨T, hTA_fin.image pick, fun f hf ↦ ?_⟩
  have hbcf_mem : bcf f hf ∈ A_set := ⟨f, hf, rfl⟩
  obtain ⟨G, hGT, hGball⟩ := Set.mem_iUnion₂.1 (hTA_cov hbcf_mem)
  have hhex : ∃ (f' : Lp ℂ 2 μ) (hf' : f' ∈ S), bcf f' hf' ∈ Metric.ball G (η / 2) :=
    ⟨f, hf, hGball⟩
  let f₀ : Lp ℂ 2 μ := hhex.choose
  have hf₀ : f₀ ∈ S := hhex.choose_spec.choose
  have hf₀_ball : bcf f₀ hf₀ ∈ Metric.ball G (η / 2) := hhex.choose_spec.choose_spec
  have hpick_eq : pick G = f₀ := by simp only [pick, hhex, ↓reduceDIte, f₀]
  refine Set.mem_iUnion₂.2 ⟨f₀, ⟨G, hGT, hpick_eq⟩, ?_⟩
  rw [Metric.mem_ball]
  -- Bound `dist f f₀ ≤ dist f (moll f) + dist (moll f) (moll f₀) + dist (moll f₀) f₀ < ε`
  have hmoll_mem (g : Lp ℂ 2 μ) (hg : g ∈ S) : MemLp (mollifyForm μ m (rep g hg)) 2 μ :=
    (contDiff_mollifyForm ((hrep_mem g hg).locallyIntegrable one_le_two) m).continuous
      |>.memLp_of_hasCompactSupport
        (.of_support_subset_isCompact hK₁_cpt
          ((subset_tsupport _).trans (tsupport_mollifyForm_subset (hrep_ts g hg) hm1)))
  have hdist_moll (g : Lp ℂ 2 μ) (hg : g ∈ S) :
      dist g ((hmoll_mem g hg).toLp _) < ε / 3 := by
    have hsq : (dist g ((hmoll_mem g hg).toLp _)) ^ 2 =
        ∫ x, ‖mollifyForm μ m (rep g hg) x - rep g hg x‖ ^ 2 ∂μ := by
      rw [dist_comm, dist_eq_norm, Lp.norm_def]
      have hdiff : MemLp (fun x ↦ mollifyForm μ m (rep g hg) x - rep g hg x) 2 μ :=
        (hmoll_mem g hg).sub (hrep_mem g hg)
      have he_eq : eLpNorm (((hmoll_mem g hg).toLp _ - g : Lp ℂ 2 μ) : _ → ℂ) 2 μ =
          eLpNorm (fun x ↦ mollifyForm μ m (rep g hg) x - rep g hg x) 2 μ := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hmoll_mem g hg).toLp _) g,
          (hmoll_mem g hg).coeFn_toLp, hrep_ae g hg] with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3]
      rw [he_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hdiff.aestronglyMeasurable]
      have h1 : ∫⁻ x, ‖mollifyForm μ m (rep g hg) x - rep g hg x‖ₑ ^ (2 : ℝ) ∂μ =
          ENNReal.ofReal (∫ x, ‖mollifyForm μ m (rep g hg) x - rep g hg x‖ ^ 2 ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hdiff.norm.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        norm_cast
      have hnn : 0 ≤ ∫ x, ‖mollifyForm μ m (rep g hg) x - rep g hg x‖ ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      simp only [ENNReal.toReal_ofNat]
      rw [h1, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
        ← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    have hmod_neg (y : Fin n → ℂ) :
        ∫ x, ‖rep g hg (x - y) - rep g hg x‖ ^ 2 ∂μ ≤ B * ‖y‖ ^ 2 := by
      simpa only [sub_eq_add_neg, norm_neg] using hrep_mod g hg (-y)
    have hle := (integral_norm_sq_mollifyForm_sub_le m (hrep_mem g hg) hB hmod_neg).trans_lt hm2
    rw [← hsq] at hle
    nlinarith [dist_nonneg (x := g) (y := (hmoll_mem g hg).toLp _)]
  have hdist_mid :
      dist ((hmoll_mem f hf).toLp _) ((hmoll_mem f₀ hf₀).toLp _) < ε / 3 := by
    have hsup : dist (bcf f hf) (bcf f₀ hf₀) < η := by
      calc dist (bcf f hf) (bcf f₀ hf₀)
          ≤ dist (bcf f hf) G + dist G (bcf f₀ hf₀) := dist_triangle _ _ _
        _ < η / 2 + η / 2 := add_lt_add hGball (by rwa [dist_comm])
        _ = η := add_halves η
    have hpt_le (x : Fin n → ℂ) :
        ‖mollifyForm μ m (rep f hf) x - mollifyForm μ m (rep f₀ hf₀) x‖ ≤
          K₁.indicator (fun _ ↦ η) x := by
      by_cases hx : x ∈ K₁
      · rw [Set.indicator_of_mem hx]
        have h1 : dist (bcf f hf ⟨x, hx⟩) (bcf f₀ hf₀ ⟨x, hx⟩) ≤ dist (bcf f hf) (bcf f₀ hf₀) :=
          BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : K₁)
        simpa [bcf, dist_eq_norm] using (h1.trans hsup.le)
      · rw [Set.indicator_of_notMem hx]
        have h1 : mollifyForm μ m (rep f hf) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            hx (tsupport_mollifyForm_subset (hrep_ts f hf) hm1 hm)
        have h2 : mollifyForm μ m (rep f₀ hf₀) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            hx (tsupport_mollifyForm_subset (hrep_ts f₀ hf₀) hm1 hm)
        simp [h1, h2]
    have hsq_le : (dist ((hmoll_mem f hf).toLp _) ((hmoll_mem f₀ hf₀).toLp _)) ^ 2 ≤
        η ^ 2 * (μ K₁).toReal := by
      have hdiff : MemLp (fun x ↦ mollifyForm μ m (rep f hf) x -
          mollifyForm μ m (rep f₀ hf₀) x) 2 μ :=
        (hmoll_mem f hf).sub (hmoll_mem f₀ hf₀)
      have hsq : (dist ((hmoll_mem f hf).toLp _) ((hmoll_mem f₀ hf₀).toLp _)) ^ 2 =
          ∫ x, ‖mollifyForm μ m (rep f hf) x - mollifyForm μ m (rep f₀ hf₀) x‖ ^ 2 ∂μ := by
        rw [dist_eq_norm, Lp.norm_def]
        have he_eq :
            eLpNorm (((hmoll_mem f hf).toLp _ - (hmoll_mem f₀ hf₀).toLp _ : Lp ℂ 2 μ) : _ → ℂ) 2 μ =
            eLpNorm (fun x ↦
              mollifyForm μ m (rep f hf) x - mollifyForm μ m (rep f₀ hf₀) x) 2 μ := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub ((hmoll_mem f hf).toLp _) ((hmoll_mem f₀ hf₀).toLp _),
            (hmoll_mem f hf).coeFn_toLp, (hmoll_mem f₀ hf₀).coeFn_toLp] with x hx1 hx2 hx3
          rw [hx1, Pi.sub_apply, hx2, hx3]
        rw [he_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hdiff.aestronglyMeasurable]
        have h1 : ∫⁻ x, ‖mollifyForm μ m (rep f hf) x -
            mollifyForm μ m (rep f₀ hf₀) x‖ₑ ^ (2 : ℝ) ∂μ =
            ENNReal.ofReal (∫ x, ‖mollifyForm μ m (rep f hf) x -
              mollifyForm μ m (rep f₀ hf₀) x‖ ^ 2 ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hdiff.norm.integrable_sq
            (.of_forall fun _ ↦ sq_nonneg _)]
          refine lintegral_congr fun x ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
          norm_cast
        have hnn : 0 ≤ ∫ x, ‖mollifyForm μ m (rep f hf) x -
            mollifyForm μ m (rep f₀ hf₀) x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        simp only [ENNReal.toReal_ofNat]
        rw [h1, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num),
          ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
          ← Real.rpow_natCast, ← Real.rpow_mul hnn]
        norm_num
      rw [hsq]
      have hind_int : Integrable (K₁.indicator fun _ ↦ η ^ 2) μ :=
        (integrable_indicator_iff hK₁_cpt.measurableSet).2
          ((integrableOn_const_iff (by simp)).2 (Or.inr hK₁_cpt.measure_lt_top))
      calc ∫ x, ‖mollifyForm μ m (rep f hf) x - mollifyForm μ m (rep f₀ hf₀) x‖ ^ 2 ∂μ
          ≤ ∫ x, K₁.indicator (fun _ ↦ η ^ 2) x ∂μ := by
            refine integral_mono hdiff.norm.integrable_sq hind_int fun x ↦ ?_
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpt_le x) 2
            by_cases hx : x ∈ K₁
            · simpa [Set.indicator_of_mem hx] using h1
            · simpa [Set.indicator_of_notMem hx] using h1
        _ = η ^ 2 * (μ K₁).toReal := by
            rw [integral_indicator hK₁_cpt.measurableSet, setIntegral_const, smul_eq_mul,
              Measure.real, mul_comm]
    have hlt : η * M_vol < ε / 3 := by
      dsimp only [η]
      have hpos : 0 < M_vol + 1 := by positivity
      calc (ε / 3) / (M_vol + 1) * M_vol
          < (ε / 3) / (M_vol + 1) * (M_vol + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos (by linarith) hpos)
        _ = ε / 3 := div_mul_cancel₀ _ hpos.ne'
    have hsq_lt :
        (dist ((hmoll_mem f hf).toLp _) ((hmoll_mem f₀ hf₀).toLp _)) ^ 2 < (ε / 3) ^ 2 := by
      calc (dist ((hmoll_mem f hf).toLp _) ((hmoll_mem f₀ hf₀).toLp _)) ^ 2
          ≤ η ^ 2 * (μ K₁).toReal := hsq_le
        _ = (η * M_vol) ^ 2 := by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
        _ < (ε / 3) ^ 2 := pow_lt_pow_left₀ hlt (mul_nonneg hη_pos.le hM_vol_nn) two_ne_zero
    nlinarith [dist_nonneg (x := (hmoll_mem f hf).toLp _) (y := (hmoll_mem f₀ hf₀).toLp _)]
  calc dist f f₀
      ≤ dist f ((hmoll_mem f hf).toLp _) +
          dist ((hmoll_mem f hf).toLp _) f₀ := dist_triangle _ _ _
    _ ≤ dist f ((hmoll_mem f hf).toLp _) +
          (dist ((hmoll_mem f hf).toLp _) ((hmoll_mem f₀ hf₀).toLp _) +
            dist ((hmoll_mem f₀ hf₀).toLp _) f₀) := by
        gcongr; exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by
        have h3 := hdist_moll f₀ hf₀
        rw [dist_comm] at h3
        linarith [hdist_moll f hf, hdist_mid, h3]
    _ = ε := by ring

/-- **Interior Rellich compactness for the $\overline{\partial}$-Neumann form domain**:
if `Ω ⊆ ℂⁿ` is open, `χ ∈ C^∞_c(Ω)` is real-valued, and `S ⊆ dbarNeumannFormDomain Ω (k + 1)` has
uniformly bounded graph norm `‖u‖² + dbarNeumannQuadForm Ω u ≤ C`, then
`cutoffL2Form Ω χ '' S` is totally bounded in `L2DolbeaultForm n (k + 1) Ω`. -/
theorem totallyBounded_cutoff_of_bounded_dbarNeumann {n k : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ Ω)
    (hχ_bd : ∃ M : ℝ, ∀ z, ‖χ z‖ ≤ M)
    {S : Set (L2DolbeaultForm n (k + 1) Ω)} {C : ℝ}
    (hS : ∀ u ∈ S, u ∈ dbarNeumannFormDomain Ω (k + 1) ∧
      ‖u‖ ^ 2 + dbarNeumannQuadForm Ω u ≤ C) :
    TotallyBounded ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd) '' S) := by
  classical
  let μ : Measure (Fin n → ℂ) := piMeasure n
  let U : Set (Fin n → ℂ) := piEquiv n '' Ω
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap Ω hΩ
  let χ_pi : (Fin n → ℂ) → ℝ := χ ∘ (piEquiv n).symm
  have hχ_pi_sm : ContDiff ℝ ∞ χ_pi :=
    hχ_sm.comp ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hχ_pi_cpt : HasCompactSupport χ_pi :=
    hχ_cpt.comp_homeomorph (piEquiv n).symm.toHomeomorph
  have hχ_pi_ts : tsupport χ_pi ⊆ U := by
    have hsub : tsupport χ_pi ⊆ (piEquiv n).symm ⁻¹' tsupport χ :=
      closure_minimal (fun y hy ↦ by_contra fun hy0 ↦ hy <| by
        change χ ((piEquiv n).symm y) = 0; exact image_eq_zero_of_notMem_tsupport hy0)
        ((isClosed_tsupport χ).preimage (piEquiv n).symm.continuous)
    intro y hy
    exact ⟨(piEquiv n).symm y, hχ_sub (hsub hy), (piEquiv n).apply_symm_apply y⟩
  obtain ⟨M₀, hM₀⟩ := hχ_pi_cpt.exists_bound_of_continuousOn hχ_pi_sm.continuous.continuousOn
  set A₀ : ℝ := max M₀ 0
  have hA₀_nn : 0 ≤ A₀ := le_max_right _ _
  have hχ_pi_le (y : Fin n → ℂ) : ‖χ_pi y‖ ≤ A₀ := by
    by_cases hy : y ∈ tsupport χ_pi
    · exact (hM₀ y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact hA₀_nn
  obtain ⟨C_mod, hC_mod_nn, hC_mod⟩ :=
    l2_translation_modulus_cutoff_coord (k := k) (μ := μ) hU hχ_pi_sm hχ_pi_cpt hχ_pi_ts
  set C₀ : ℝ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  -- Helper: `L²` norm squared in coordinate space matches `‖u‖²`
  have hnorm_sq_eq {q : ℕ} (f : L2DolbeaultForm n q Ω) :
      ∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ y in U, ‖liftDolbeaultForm (fun I z ↦ (f I : EuclideanSpace ℂ (Fin n) → ℂ) z) J y‖ ^ 2
            ∂μ = ‖f‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    symm
    refine Finset.sum_bij (fun I _ ↦ orderEmbToFinset I) ?_ ?_ ?_ ?_
    · intro I _
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, card_orderEmbToFinset I⟩
    · intro I₁ _ I₂ _ h; exact orderEmbToFinset_injective_ir h
    · intro J hJ
      exact ⟨J.orderEmbOfFin (Finset.mem_powersetCard.1 hJ).2, Finset.mem_univ _,
        orderEmbToFinset_orderEmbOfFin_ir _⟩
    · intro I _
      have h1 : ∫ y in U, ‖liftDolbeaultForm
            (fun K z ↦ (f K : EuclideanSpace ℂ (Fin n) → ℂ) z) (orderEmbToFinset I) y‖ ^ 2 ∂μ =
          ∫ z in Ω, ‖(f I : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ^ 2 := by
        rw [← setIntegral_image_piEquiv_ir Ω]
        refine setIntegral_congr_fun hU.measurableSet fun y _ ↦ ?_
        rw [liftDolbeaultForm_orderEmbToFinset]
      rw [h1, Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable (f I))]
      have h2 : ∫⁻ z in Ω, ‖(f I : EuclideanSpace ℂ (Fin n) → ℂ) z‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ z in Ω, ‖(f I : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal (Lp.memLp (f I)).norm.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun z ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        norm_cast
      have hnn : 0 ≤ ∫ z in Ω, ‖(f I : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      simp only [ENNReal.toReal_ofNat]
      rw [h2, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
        ← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
  -- For each component `I : Fin (k + 1) ↪o Fin n`, the coordinate-space image is totally bounded
  have hcomp_tb (I : Fin (k + 1) ↪o Fin n) :
      TotallyBounded ((fun u : L2DolbeaultForm n (k + 1) Ω ↦
        (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u) I) '' S) := by
    -- Push forward to `Lp ℂ 2 μ` via zero-extension outside `U`
    have htoPi_mem (f : Lp ℂ 2 (volume.restrict Ω)) :
        MemLp (U.indicator ((f : EuclideanSpace ℂ (Fin n) → ℂ) ∘ (piEquiv n).symm)) 2 μ := by
      have hg_U : MemLp ((f : EuclideanSpace ℂ (Fin n) → ℂ) ∘ (piEquiv n).symm) 2 (μ.restrict U) :=
        (Lp.memLp f).comp_measurePreserving (measurePreserving_piMeasEquiv_symm_restrict_ir Ω)
      have hm : AEStronglyMeasurable
          (U.indicator ((f : EuclideanSpace ℂ (Fin n) → ℂ) ∘ (piEquiv n).symm)) μ :=
        (aestronglyMeasurable_indicator_iff hU.measurableSet).2 hg_U.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hm]
      have hsq : Integrable (U.indicator fun y ↦ ‖((f : _ → ℂ) ∘ (piEquiv n).symm) y‖ ^ 2) μ :=
        (integrable_indicator_iff hU.measurableSet).2 hg_U.norm.integrable_sq
      refine hsq.congr (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ U <;> simp [hy]
    let toPi (f : Lp ℂ 2 (volume.restrict Ω)) : Lp ℂ 2 μ := (htoPi_mem f).toLp _
    have htoPi_isom (f₁ f₂ : Lp ℂ 2 (volume.restrict Ω)) :
        dist (toPi f₁) (toPi f₂) = dist f₁ f₂ := by
      have hsq_eq : (dist (toPi f₁) (toPi f₂)) ^ 2 = (dist f₁ f₂) ^ 2 := by
        have hlhs : (dist (toPi f₁) (toPi f₂)) ^ 2 =
            ∫ y in U, ‖(f₁ : _ → ℂ) ((piEquiv n).symm y) -
              (f₂ : _ → ℂ) ((piEquiv n).symm y)‖ ^ 2 ∂μ := by
          rw [dist_eq_norm, Lp.norm_def]
          have hdiff_U : MemLp (fun y ↦ (f₁ : _ → ℂ) ((piEquiv n).symm y) -
              (f₂ : _ → ℂ) ((piEquiv n).symm y)) 2 (μ.restrict U) :=
            ((Lp.memLp f₁).comp_measurePreserving
              (measurePreserving_piMeasEquiv_symm_restrict_ir Ω)).sub
              ((Lp.memLp f₂).comp_measurePreserving
                (measurePreserving_piMeasEquiv_symm_restrict_ir Ω))
          have hdiff_ind : MemLp (U.indicator fun y ↦ (f₁ : _ → ℂ) ((piEquiv n).symm y) -
              (f₂ : _ → ℂ) ((piEquiv n).symm y)) 2 μ := by
            have hm : AEStronglyMeasurable (U.indicator fun y ↦ (f₁ : _ → ℂ) ((piEquiv n).symm y) -
                (f₂ : _ → ℂ) ((piEquiv n).symm y)) μ :=
              (aestronglyMeasurable_indicator_iff hU.measurableSet).2 hdiff_U.aestronglyMeasurable
            rw [memLp_two_iff_integrable_sq_norm hm]
            refine ((integrable_indicator_iff hU.measurableSet).2 hdiff_U.norm.integrable_sq).congr
              (.of_forall fun y ↦ ?_)
            by_cases hy : y ∈ U <;> simp [hy]
          have he_eq : eLpNorm (((toPi f₁ - toPi f₂ : Lp ℂ 2 μ) : _ → ℂ)) 2 μ =
              eLpNorm (U.indicator fun y ↦ (f₁ : _ → ℂ) ((piEquiv n).symm y) -
                (f₂ : _ → ℂ) ((piEquiv n).symm y)) 2 μ := by
            refine eLpNorm_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (toPi f₁) (toPi f₂),
              (htoPi_mem f₁).coeFn_toLp, (htoPi_mem f₂).coeFn_toLp] with y hy0 hy1 hy2
            rw [hy0, Pi.sub_apply]
            change ((toPi f₁ : Lp ℂ 2 μ) : _ → ℂ) y - ((toPi f₂ : Lp ℂ 2 μ) : _ → ℂ) y = _
            rw [hy1, hy2]
            by_cases hy : y ∈ U <;> simp [hy]
          rw [he_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hdiff_ind.aestronglyMeasurable]
          have h1 : ∫⁻ y, ‖U.indicator (fun y ↦ (f₁ : _ → ℂ) ((piEquiv n).symm y) -
              (f₂ : _ → ℂ) ((piEquiv n).symm y)) y‖ₑ ^ (2 : ℝ) ∂μ =
              ENNReal.ofReal (∫ y in U, ‖(f₁ : _ → ℂ) ((piEquiv n).symm y) -
                (f₂ : _ → ℂ) ((piEquiv n).symm y)‖ ^ 2 ∂μ) := by
            rw [← integral_indicator hU.measurableSet,
              ofReal_integral_eq_lintegral_ofReal
                ((integrable_indicator_iff hU.measurableSet).2 hdiff_U.norm.integrable_sq)
                (.of_forall fun y ↦ by by_cases hy : y ∈ U <;> simp [hy])]
            refine lintegral_congr fun y ↦ ?_
            by_cases hy : y ∈ U
            · simp only [Set.indicator_of_mem hy]
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
              norm_cast
            · simp [Set.indicator_of_notMem hy]
          have hnn : 0 ≤ ∫ y in U, ‖(f₁ : _ → ℂ) ((piEquiv n).symm y) -
              (f₂ : _ → ℂ) ((piEquiv n).symm y)‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
          simp only [ENNReal.toReal_ofNat]
          rw [h1, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num),
            ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
            ← Real.rpow_natCast, ← Real.rpow_mul hnn]
          norm_num
        have hrhs : (dist f₁ f₂) ^ 2 = ∫ z in Ω, ‖(f₁ : _ → ℂ) z - (f₂ : _ → ℂ) z‖ ^ 2 := by
          rw [dist_eq_norm, Lp.norm_def]
          have hdiff : MemLp (fun z ↦ (f₁ : _ → ℂ) z - (f₂ : _ → ℂ) z) 2 (volume.restrict Ω) :=
            (Lp.memLp f₁).sub (Lp.memLp f₂)
          have he_eq : eLpNorm (((f₁ - f₂ : Lp ℂ 2 _) : _ → ℂ)) 2 (volume.restrict Ω) =
              eLpNorm (fun z ↦ (f₁ : _ → ℂ) z - (f₂ : _ → ℂ) z) 2 (volume.restrict Ω) :=
            eLpNorm_congr_ae (Lp.coeFn_sub f₁ f₂)
          rw [he_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hdiff.aestronglyMeasurable]
          have h1 : ∫⁻ z in Ω, ‖(f₁ : _ → ℂ) z - (f₂ : _ → ℂ) z‖ₑ ^ (2 : ℝ) =
              ENNReal.ofReal (∫ z in Ω, ‖(f₁ : _ → ℂ) z - (f₂ : _ → ℂ) z‖ ^ 2) := by
            rw [ofReal_integral_eq_lintegral_ofReal hdiff.norm.integrable_sq
              (.of_forall fun _ ↦ sq_nonneg _)]
            refine lintegral_congr fun z ↦ ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
            norm_cast
          have hnn : 0 ≤ ∫ z in Ω, ‖(f₁ : _ → ℂ) z - (f₂ : _ → ℂ) z‖ ^ 2 :=
            integral_nonneg fun _ ↦ sq_nonneg _
          simp only [ENNReal.toReal_ofNat]
          rw [h1, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num),
            ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
            ← Real.rpow_natCast, ← Real.rpow_mul hnn]
          norm_num
        rw [hlhs, hrhs, ← setIntegral_image_piEquiv_ir Ω]
      nlinarith [dist_nonneg (x := toPi f₁) (y := toPi f₂), dist_nonneg (x := f₁) (y := f₂)]
    have htb_pi : TotallyBounded (toPi '' ((fun u : L2DolbeaultForm n (k + 1) Ω ↦
        (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u) I) '' S)) := by
      refine totallyBounded_lp_of_uniform_translation_modulus hχ_pi_cpt
        (mul_nonneg (sq_nonneg A₀) hC₀_nn) (mul_nonneg hC_mod_nn hC₀_nn) ?_
      rintro _ ⟨_, ⟨u, huS, rfl⟩, rfl⟩
      obtain ⟨hu_dom, hu_bd⟩ := hS u huS
      obtain ⟨⟨w, hw⟩, ⟨v, hv⟩⟩ := mem_dbarNeumannFormDomain_succ_iff.1 hu_dom
      have hQ_eq : dbarNeumannQuadForm Ω u = ‖w‖ ^ 2 + ‖v‖ ^ 2 :=
        dbarNeumannQuadForm_succ_eq hΩ hw hv
      let g_pi := liftDolbeaultForm (fun J z ↦ (u J : EuclideanSpace ℂ (Fin n) → ℂ) z)
      let β_pi := liftDolbeaultForm (fun M z ↦ (w M : EuclideanSpace ℂ (Fin n) → ℂ) z)
      let θ_pi := liftDolbeaultForm (fun K z ↦ (v K : EuclideanSpace ℂ (Fin n) → ℂ) z)
      let f₀ : (Fin n → ℂ) → ℂ := fun y ↦ (χ_pi y : ℂ) * g_pi (orderEmbToFinset I) y
      refine ⟨f₀, ?_, ?_, ?_, ?_⟩
      · have hae_cut := cutoffL2Form_apply_ae hχ_sm.continuous hχ_bd u I
        have hae_pi : (fun y ↦ ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u I : _ → ℂ)
              ((piEquiv n).symm y))) =ᵐ[μ.restrict U]
            (fun y ↦ (χ_pi y : ℂ) * g_pi (orderEmbToFinset I) y) := by
          have h1 :=
            (measurePreserving_piMeasEquiv_symm_restrict_ir Ω).quasiMeasurePreserving.ae_eq_comp
              hae_cut
          filter_upwards [h1] with y hy
          dsimp only [Function.comp_def, χ_pi, g_pi]
          rw [liftDolbeaultForm_orderEmbToFinset]
          exact hy
        filter_upwards [(htoPi_mem (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u I)).coeFn_toLp,
          (ae_restrict_iff' hU.measurableSet).1 hae_pi] with y hy1 hy2
        change ((toPi (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u I) : Lp ℂ 2 μ) : _ → ℂ) y = f₀ y
        rw [hy1]
        by_cases hy : y ∈ U
        · rw [Set.indicator_of_mem hy]; exact hy2 hy
        · rw [Set.indicator_of_notMem hy]
          have h0 : χ_pi y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hχ_pi_ts hm)
          simp [f₀, h0]
      · exact closure_minimal (fun y hy ↦ by_contra fun hy0 ↦ hy <| by
          simp [f₀, image_eq_zero_of_notMem_tsupport hy0]) hχ_pi_cpt.isClosed
      · have hzero : ∀ y, y ∉ U → ‖f₀ y‖ ^ 2 = 0 := fun y hy ↦ by
          have h0 : χ_pi y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hχ_pi_ts hm)
          simp [f₀, h0]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
        have hI_mem : orderEmbToFinset I ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, card_orderEmbToFinset I⟩
        have hpt (y : Fin n → ℂ) : ‖f₀ y‖ ^ 2 ≤ A₀ ^ 2 * ‖g_pi (orderEmbToFinset I) y‖ ^ 2 := by
          dsimp only [f₀]
          rw [norm_mul, Complex.norm_real, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hχ_pi_le y) 2) (sq_nonneg _)
        have hf₀_int : IntegrableOn (fun y ↦ ‖f₀ y‖ ^ 2) U μ :=
          Integrable.mono'
            ((memLp_lift_l2DolbeaultForm_ir u hI_mem).norm.integrable_sq.const_mul (A₀ ^ 2))
            (((Complex.continuous_ofReal.comp hχ_pi_sm.continuous).aestronglyMeasurable.restrict.mul
              (memLp_lift_l2DolbeaultForm_ir u hI_mem).aestronglyMeasurable).norm.pow 2)
            (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
        calc ∫ y in U, ‖f₀ y‖ ^ 2 ∂μ
            ≤ ∫ y in U, A₀ ^ 2 * ‖g_pi (orderEmbToFinset I) y‖ ^ 2 ∂μ :=
              setIntegral_mono_on hf₀_int
                ((memLp_lift_l2DolbeaultForm_ir u hI_mem).norm.integrable_sq.const_mul (A₀ ^ 2))
                hU.measurableSet fun y _ ↦ hpt y
          _ = A₀ ^ 2 * ∫ y in U, ‖g_pi (orderEmbToFinset I) y‖ ^ 2 ∂μ := integral_const_mul _ _
          _ ≤ A₀ ^ 2 * ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
                ∫ y in U, ‖g_pi J y‖ ^ 2 ∂μ :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun J ↦ ∫ y in U, ‖g_pi J y‖ ^ 2 ∂μ)
                  (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hI_mem)
                (sq_nonneg _)
          _ = A₀ ^ 2 * ‖u‖ ^ 2 := by rw [hnorm_sq_eq u]
          _ ≤ A₀ ^ 2 * C₀ := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              linarith [dbarNeumannQuadForm_nonneg Ω u, le_max_left C 0]
      · intro y
        have hI_mem : orderEmbToFinset I ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, card_orderEmbToFinset I⟩
        have hmod := hC_mod
          (fun J hJ ↦ memLp_lift_l2DolbeaultForm_ir u hJ)
          (fun M hM ↦ memLp_lift_l2DolbeaultForm_ir w hM)
          (fun K hK ↦ memLp_lift_l2DolbeaultForm_ir v hK)
          (hasWeakDelBarFormOn_of_hasL2WeakDbar_ir hΩ hw)
          (hasWeakDelBarAdjOn_zero_of_hasL2DbarAdjointPrev hΩ hv)
          (orderEmbToFinset I) hI_mem y
        rw [hnorm_sq_eq u, hnorm_sq_eq w, hnorm_sq_eq v] at hmod
        have hle : ‖u‖ ^ 2 + ‖w‖ ^ 2 + ‖v‖ ^ 2 ≤ C₀ := by
          linarith [le_max_left C 0]
        calc ∫ z, ‖f₀ (z + y) - f₀ z‖ ^ 2 ∂μ
            ≤ C_mod * (‖u‖ ^ 2 + ‖w‖ ^ 2 + ‖v‖ ^ 2) * ‖y‖ ^ 2 := hmod
          _ ≤ C_mod * C₀ * ‖y‖ ^ 2 := by
              gcongr
    -- Pull back total boundedness through the isometry `toPi`
    rw [Metric.totallyBounded_iff]
    intro ε hε
    let A_img : Set (Lp ℂ 2 (volume.restrict Ω)) :=
      (fun u : L2DolbeaultForm n (k + 1) Ω ↦
        (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u) I) '' S
    obtain ⟨T_pi, hT_fin, hT_cov⟩ := (Metric.totallyBounded_iff.1 htb_pi) (ε / 2) (by linarith)
    let pickA (g : Lp ℂ 2 μ) : Lp ℂ 2 (volume.restrict Ω) :=
      if h : ∃ a ∈ A_img, toPi a ∈ Metric.ball g (ε / 2) then h.choose else 0
    refine ⟨pickA '' T_pi, hT_fin.image pickA, fun a ha ↦ ?_⟩
    obtain ⟨g, hgT, hgball⟩ := Set.mem_iUnion₂.1 (hT_cov ⟨a, ha, rfl⟩)
    have hhex : ∃ a' ∈ A_img, toPi a' ∈ Metric.ball g (ε / 2) := ⟨a, ha, hgball⟩
    refine Set.mem_iUnion₂.2 ⟨pickA g, ⟨g, hgT, rfl⟩, ?_⟩
    have hpickA : pickA g = hhex.choose := by simp only [pickA, hhex, ↓reduceDIte]
    rw [Metric.mem_ball, hpickA, ← htoPi_isom]
    calc dist (toPi a) (toPi hhex.choose)
        ≤ dist (toPi a) g + dist g (toPi hhex.choose) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hgball (by rw [dist_comm]; exact hhex.choose_spec.2)
      _ = ε := add_halves ε
  -- Combine componentwise total boundedness into `L2DolbeaultForm n (k + 1) Ω`
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let N : ℕ := Fintype.card (Fin (k + 1) ↪o Fin n)
  by_cases hN0 : N = 0
  · have _ : IsEmpty (Fin (k + 1) ↪o Fin n) := Fintype.card_eq_zero_iff.1 hN0
    refine ⟨{0}, Set.finite_singleton 0, fun f _ ↦ ?_⟩
    refine Set.mem_iUnion₂.2 ⟨0, Set.mem_singleton 0, ?_⟩
    rw [Metric.mem_ball, show f = 0 by ext1 I; exact IsEmpty.elim ‹_› I, dist_self]
    exact hε
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
    set δ : ℝ := ε / (2 * Real.sqrt (N : ℝ))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hcov_comp (I : Fin (k + 1) ↪o Fin n) :
        ∃ t : Finset (Lp ℂ 2 (volume.restrict Ω)),
          ((fun u : L2DolbeaultForm n (k + 1) Ω ↦
            (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u) I) '' S) ⊆
            ⋃ c ∈ t, Metric.ball c δ := by
      obtain ⟨T_I, hTI_fin, hTI_cov⟩ := (Metric.totallyBounded_iff.1 (hcomp_tb I)) δ hδ_pos
      exact ⟨hTI_fin.toFinset, by simpa using hTI_cov⟩
    choose tI htI using hcov_comp
    let grid : Finset (∀ I : Fin (k + 1) ↪o Fin n, Lp ℂ 2 (volume.restrict Ω)) :=
      Fintype.piFinset tI
    let pickCell (c : ∀ I : Fin (k + 1) ↪o Fin n, Lp ℂ 2 (volume.restrict Ω)) :
        L2DolbeaultForm n (k + 1) Ω :=
      if h : ∃ u ∈ S, ∀ I, dist ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u) I) (c I) < δ
      then cutoffL2Form Ω χ hχ_sm.continuous hχ_bd h.choose else 0
    refine ⟨(grid.image pickCell : Set (L2DolbeaultForm n (k + 1) Ω)),
      Finset.finite_toSet _, fun f hf ↦ ?_⟩
    obtain ⟨u, huS, rfl⟩ := hf
    have hc_ex (I : Fin (k + 1) ↪o Fin n) :
        ∃ c ∈ tI I, dist ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u) I) c < δ := by
      have hmem := htI I ⟨u, huS, rfl⟩
      obtain ⟨c, hc, hball⟩ := Set.mem_iUnion₂.1 hmem
      exact ⟨c, hc, hball⟩
    choose c hc_mem hc_dist using hc_ex
    have hc_grid : c ∈ grid := Fintype.mem_piFinset.2 hc_mem
    have hhex : ∃ u' ∈ S, ∀ I, dist ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u') I) (c I) < δ :=
      ⟨u, huS, hc_dist⟩
    refine Set.mem_iUnion₂.2 ⟨pickCell c, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc_grid), ?_⟩
    rw [Metric.mem_ball]
    have hpick : pickCell c = cutoffL2Form Ω χ hχ_sm.continuous hχ_bd hhex.choose := by
      simp only [pickCell, hhex, ↓reduceDIte]
    rw [hpick]
    have hsq : (dist (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u)
        (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd hhex.choose)) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
      have hcomp_lt (I : Fin (k + 1) ↪o Fin n) :
          ‖(cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u -
            cutoffL2Form Ω χ hχ_sm.continuous hχ_bd hhex.choose) I‖ ^ 2 < (2 * δ) ^ 2 := by
        have h1 : ‖(cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u -
              cutoffL2Form Ω χ hχ_sm.continuous hχ_bd hhex.choose) I‖ =
            dist ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u) I)
              ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd hhex.choose) I) := by
          rw [dist_eq_norm]; rfl
        rw [h1]
        have htri : dist ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u) I)
              ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd hhex.choose) I) < 2 * δ := by
          calc _ ≤ dist ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u) I) (c I) +
                  dist (c I) ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd hhex.choose) I) :=
                dist_triangle _ _ _
            _ < δ + δ := add_lt_add (hc_dist I) (by rw [dist_comm]; exact hhex.choose_spec.2 I)
            _ = 2 * δ := by ring
        exact pow_lt_pow_left₀ htri dist_nonneg two_ne_zero
      have hne : (Finset.univ : Finset (Fin (k + 1) ↪o Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hN0))
      calc ∑ I : Fin (k + 1) ↪o Fin n,
              ‖(cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u -
                cutoffL2Form Ω χ hχ_sm.continuous hχ_bd hhex.choose) I‖ ^ 2
          < ∑ _I : Fin (k + 1) ↪o Fin n, (2 * δ) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty hne fun I _ ↦ hcomp_lt I
        _ = (N : ℝ) * (2 * δ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ε ^ 2 := by
            dsimp only [δ]
            have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
            have hneN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.2 hNpos).ne'
            field_simp [hneN]
            rw [hsqN]
    nlinarith [dist_nonneg (x := cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u)
      (y := cutoffL2Form Ω χ hχ_sm.continuous hχ_bd hhex.choose)]

end RellichCompactness

end PaperLib.Complex


