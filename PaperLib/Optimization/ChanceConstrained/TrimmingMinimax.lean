module

public import PaperLib.Optimization.ChanceConstrained.TrimmingDuality
public import PaperLib.Optimization.ChanceConstrained.WassersteinWorstCase

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.Sion
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Worst-Case CVaR Minimax Exchange and Finite-LP DRJCC Certification for Trimmings Sets

Reusable minimax and chance-constraint certification theory for trimmings-based 1-Wasserstein
distributionally robust optimization, building on
`PaperLib.Optimization.ChanceConstrained.TrimmingDuality` and
`PaperLib.Optimization.ChanceConstrained.WassersteinWorstCase`:

1. **Worst-case CVaR minimax exchange**: Sion minimax exchange over weakly compact trimmings-based
   Wasserstein balls embedded in `WeakDual ℝ (Ξ →ᵇ ℝ)`
   (`ChanceConstrained.sSup_rvExpectedShortfall_eq_sInf_cvar`).
2. **Conservative DRJCC implication**: uniform Expected Shortfall `≤ 0` over
   `ChanceConstrained.trimmingsWassersteinBall` certifies the distributionally robust chance
   constraint `1 - ε ≤ Q.real {x | φ x.snd ≤ 0}`
   (`ChanceConstrained.forall_measureReal_le_of_sSup_rvExpectedShortfall_le_zero`).
3. **Combined finite-LP CVaR duality and DRJCC certification**: combining the minimax exchange with
   exact contextual trimmings LP duality gives the value identity
   `ChanceConstrained.sSup_rvExpectedShortfall_max_affine_eq_sInf_dual`, the `≤ 0` equivalence
   `ChanceConstrained.sSup_rvExpectedShortfall_max_affine_le_zero_iff_sInf_dual`, the attained
   existential LP characterization
   `ChanceConstrained.sInf_cvar_max_affine_dual_le_zero_iff_exists`, and the end-to-end DRJCC
   certificate `ChanceConstrained.forall_measureReal_max_affine_le_of_exists_dual_le_zero`.
4. **Non-vacuity and budget-sharpness witness**: concrete `ℝ × PiLp 1 (Fin 2 → ℝ)` witness
   (`ChanceConstrained.trimmings_cvar_drjcc_fin2_witness`) certifying DRJCC feasibility at
   `ρ = 1 / 4` where the loss takes strictly positive values on `S`, together with a budget-sharp
   violation at `ρ = 1 / 2`.

## Main declarations

- `ChanceConstrained.sSup_rvExpectedShortfall_eq_sInf_cvar`,
  `ChanceConstrained.forall_measureReal_le_of_sSup_rvExpectedShortfall_le_zero`,
  `ChanceConstrained.sSup_rvExpectedShortfall_max_affine_eq_sInf_dual`,
  `ChanceConstrained.sSup_rvExpectedShortfall_max_affine_le_zero_iff_sInf_dual`,
  `ChanceConstrained.sInf_cvar_max_affine_dual_le_zero_iff_exists`,
  `ChanceConstrained.forall_measureReal_max_affine_le_of_exists_dual_le_zero`,
  `ChanceConstrained.trimmings_cvar_drjcc_fin2_witness`.

## References

* Adrián Esteban-Pérez, Juan M. Morales, *Distributionally Robust Optimal Power Flow with
  Contextual Information*, arXiv:2109.07896 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ChanceConstrained

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction Matrix

/-! ### 1. Worst-case CVaR minimax exchange and DRJCC implication -/

section TrimmingsCVaR

private lemma continuous_piLp_ofLp_local {ι : Type*} :
    Continuous (WithLp.ofLp : PiLp 1 (fun _ : ι ↦ ℝ) → (ι → ℝ)) :=
  (PiLp.homeomorph 1 (fun _ : ι ↦ ℝ)).continuous

private lemma continuous_withLp_snd_local {Z ι : Type*} [TopologicalSpace Z] :
    Continuous (WithLp.snd : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) → PiLp 1 (fun _ : ι ↦ ℝ)) :=
  WithLp.continuous_snd 1 Z (PiLp 1 (fun _ : ι ↦ ℝ))

private lemma continuous_finset_sup'_apply_local {X κ : Type*} [TopologicalSpace X] {s : Finset κ}
    (hs : s.Nonempty) {f : κ → X → ℝ} (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun x ↦ s.sup' hs (fun k ↦ f k x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simpa using hf k (Finset.mem_singleton_self k)
  | cons k t _ ht ih =>
    have heq : (fun x ↦ (Finset.cons k t ‹_›).sup' (Finset.cons_nonempty _) (fun j ↦ f j x)) =
        fun x ↦ max (f k x) (t.sup' ht (fun j ↦ f j x)) := by ext x; exact Finset.sup'_cons ht _
    rw [heq]; exact (hf k (Finset.mem_cons_self k t)).max
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma polishSpace_withLp_prod_piLp {Z ι : Type*} [MetricSpace Z] [PolishSpace Z]
    [Finite ι] : PolishSpace (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) := by
  let _ := Fintype.ofFinite ι
  let _ : PolishSpace (PiLp 1 (fun _ : ι ↦ ℝ)) :=
    (PiLp.homeomorph 1 (fun _ : ι ↦ ℝ)).isClosedEmbedding.polishSpace
  exact (WithLp.homeomorphProd 1 Z (PiLp 1 (fun _ : ι ↦ ℝ))).isClosedEmbedding.polishSpace

private lemma iSup_coe_eq_coe_sSup {α : Type*} {s : Set α} (hs : s.Nonempty) {f : α → ℝ}
    (hbdd : BddAbove (f '' s)) : (⨆ a ∈ s, (f a : EReal)) = ((sSup (f '' s) : ℝ) : EReal) := by
  let U : EReal := ⨆ a ∈ s, (f a : EReal)
  have hle : U ≤ (sSup (f '' s) : ℝ) :=
    iSup₂_le fun a ha ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨a, ha, rfl⟩)
  have hnb : U ≠ ⊥ := by
    obtain ⟨a₀, ha₀⟩ := hs
    exact fun hb ↦ EReal.coe_ne_bot (f a₀)
      (le_bot_iff.mp (hb ▸ le_iSup₂ (f := fun a (_ : a ∈ s) ↦ (f a : EReal)) a₀ ha₀))
  have heq := (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle) hnb).symm
  refine le_antisymm hle ?_; change ((sSup (f '' s) : ℝ) : EReal) ≤ U
  rw [heq, EReal.coe_le_coe_iff]
  exact csSup_le (hs.image _) fun _ ⟨a, ha, hfa⟩ ↦ hfa ▸ EReal.coe_le_coe_iff.mp
    ((le_iSup₂ (f := fun x (_ : x ∈ s) ↦ (f x : EReal)) a ha).trans_eq heq)

private lemma iInf_coe_eq_coe_sInf {α : Type*} {s : Set α} (hs : s.Nonempty) {f : α → ℝ}
    (hbdd : BddBelow (f '' s)) : (⨅ a ∈ s, (f a : EReal)) = ((sInf (f '' s) : ℝ) : EReal) := by
  let V : EReal := ⨅ a ∈ s, (f a : EReal)
  have hge : ((sInf (f '' s) : ℝ) : EReal) ≤ V :=
    le_iInf₂ fun a ha ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨a, ha, rfl⟩)
  have hnt : V ≠ ⊤ := by
    obtain ⟨a₀, ha₀⟩ := hs; exact ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (iInf₂_le (f := fun a (_ : a ∈ s) ↦ (f a : EReal)) a₀ ha₀)
  have heq := (EReal.coe_toReal hnt (fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.mp (hb ▸ hge)))).symm
  refine le_antisymm ?_ hge; change V ≤ ((sInf (f '' s) : ℝ) : EReal)
  rw [heq, EReal.coe_le_coe_iff]
  exact le_csInf (hs.image _) fun _ ⟨a, ha, hfa⟩ ↦ hfa ▸ EReal.coe_le_coe_iff.mp
    (heq ▸ iInf₂_le (f := fun x (_ : x ∈ s) ↦ (f x : EReal)) a ha)

private noncomputable def toWeakDualBCF {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] (Q : ProbabilityMeasure Ξ) : WeakDual ℝ (Ξ →ᵇ ℝ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun f : Ξ →ᵇ ℝ ↦ ∫ x, f x ∂(Q : Measure Ξ)
      map_add' := fun f g ↦ integral_add (f.integrable _) (g.integrable _)
      map_smul' := fun c f ↦ by simp [integral_const_mul] }
    1 fun f ↦ by simpa [Real.norm_eq_abs] using f.norm_integral_le_norm (Q : Measure Ξ)

private lemma continuous_toWeakDualBCF {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] : Continuous (toWeakDualBCF (Ξ := Ξ)) :=
  WeakDual.continuous_of_continuous_eval fun f ↦
    ProbabilityMeasure.continuous_integral f

private noncomputable def excessBCF {Z ι : Type*} [TopologicalSpace Z]
    {φ : PiLp 1 (fun _ : ι ↦ ℝ) → ℝ} (hφ : Continuous φ) (M τ : ℝ) :
    WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max (min (φ x.snd) M - τ) 0,
      (((hφ.comp continuous_withLp_snd_local).min continuous_const).sub continuous_const).max
        continuous_const⟩
    (2 * max (M - τ) 0) fun x y ↦ by
      have hx0 : 0 ≤ max (min (φ x.snd) M - τ) 0 := le_max_right _ _
      have hy0 : 0 ≤ max (min (φ y.snd) M - τ) 0 := le_max_right _ _
      have hxM : max (min (φ x.snd) M - τ) 0 ≤ max (M - τ) 0 :=
        max_le_max_right 0 (sub_le_sub_right (min_le_right _ _) τ)
      have hyM : max (min (φ y.snd) M - τ) 0 ≤ max (M - τ) 0 :=
        max_le_max_right 0 (sub_le_sub_right (min_le_right _ _) τ)
      change |max (min (φ x.snd) M - τ) 0 - max (min (φ y.snd) M - τ) 0| ≤ _
      rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma abs_max_sub_max_le (a τ₁ τ₂ : ℝ) :
    |max (a - τ₁) 0 - max (a - τ₂) 0| ≤ |τ₁ - τ₂| := by
  have hle := abs_le.mp (show |(a - τ₁) - (a - τ₂)| ≤ |τ₁ - τ₂| by
    rw [show (a - τ₁) - (a - τ₂) = -(τ₁ - τ₂) by ring, abs_neg])
  have h1 : max (a - τ₁) 0 ≤ max (a - τ₂) 0 + |τ₁ - τ₂| :=
    max_le (by linarith [le_max_left (a - τ₂) 0]) (add_nonneg (le_max_right _ _) (abs_nonneg _))
  have h2 : max (a - τ₂) 0 ≤ max (a - τ₁) 0 + |τ₁ - τ₂| :=
    max_le (by linarith [le_max_left (a - τ₁) 0]) (add_nonneg (le_max_right _ _) (abs_nonneg _))
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma integrable_comp_snd_of_compact {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Fintype ι] {N : ℕ} {α ρ : ℝ}
    {S : Set (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))} (hS : IsCompact S)
    {ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))} {φ : PiLp 1 (fun _ : ι ↦ ℝ) → ℝ}
    (hφ : Continuous φ) {Q : Measure (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))}
    (hQ : Q ∈ trimmingsWassersteinBall α S ξ ρ) :
    Integrable (fun x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ↦ φ x.snd) Q := by
  have hQ_prob := (mem_trimmingsWassersteinBall_iff.mp hQ).2.1
  have hcont := hφ.comp (continuous_withLp_snd_local (Z := Z) (ι := ι))
  obtain ⟨M, hM⟩ := (hS.image (continuous_abs.comp hcont)).bddAbove
  refine Integrable.of_bound hcont.measurable.aestronglyMeasurable M ?_
  filter_upwards [mem_ae_iff.mpr (mem_trimmingsWassersteinBall_iff.mp hQ).2.2.1] with x hx
  simpa [Real.norm_eq_abs] using hM ⟨x, hx, rfl⟩

private lemma rvExpectedShortfall_le_of_bound {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Fintype ι] {N : ℕ} {α ρ ε M : ℝ}
    {S : Set (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))} (hS : IsCompact S)
    {ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))} {φ : PiLp 1 (fun _ : ι ↦ ℝ) → ℝ}
    (hφ : Continuous φ) (hε0 : 0 < ε) (hε1 : ε < 1) (hM : ∀ x ∈ S, |φ x.snd| ≤ M)
    {Q : Measure (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))}
    (hQ : Q ∈ trimmingsWassersteinBall α S ξ ρ) :
    ProbabilityTheory.rvExpectedShortfall Q (1 - ε) (fun x ↦ φ x.snd) ≤ M := by
  have hQ_prob := (mem_trimmingsWassersteinBall_iff.mp hQ).2.1
  let X : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) → ℝ := fun x ↦ φ x.snd
  have hXm : Measurable X := (hφ.comp continuous_withLp_snd_local).measurable
  let _ : IsProbabilityMeasure (Q.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr hQ_prob
  have hP := (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mpr
    (integrable_comp_snd_of_compact hS hφ hQ)
  have hle := expectedShortfall_le_rockafellarUryasevObj hP ⟨sub_pos.mpr hε1, sub_lt_self 1 hε0⟩ M
  have hzero : ∫ x, max (X x - M) 0 ∂Q = 0 := by
    have hae : (fun x ↦ max (X x - M) 0) =ᵐ[Q] 0 := by
      filter_upwards [mem_ae_iff.mpr (mem_trimmingsWassersteinBall_iff.mp hQ).2.2.1] with x hx
      exact max_eq_right (sub_nonpos.mpr (abs_le.mp (hM x hx)).2)
    simp [integral_congr_ae hae]
  have hint_eq : ∫ y, max (y - M) 0 ∂(Q.map X) = ∫ x, max (X x - M) 0 ∂Q :=
    integral_map hXm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
  rw [ProbabilityTheory.rvExpectedShortfall_apply]
  rw [rockafellarUryasevObj_apply, hint_eq, hzero, mul_zero, add_zero] at hle; exact hle

private lemma convex_toWeakDualBCF_ball {Z ι : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [Fintype ι] {N : ℕ} {α ρ : ℝ}
    {S : Set (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))}
    {ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))} :
    Convex ℝ (toWeakDualBCF '' {Q : ProbabilityMeasure (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) |
      (Q : Measure _) ∈ trimmingsWassersteinBall α S ξ ρ}) := by
  rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  have hab_enn : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
    rw [← ENNReal.ofReal_add ha (sub_nonneg.mpr ha1), add_sub_cancel, ENNReal.ofReal_one]
  let Q := ProbabilityMeasure.convexComb hab_enn Q₁ Q₂
  have hQ_mem : (Q : Measure _) ∈ trimmingsWassersteinBall α S ξ ρ := by
    rw [ProbabilityMeasure.toMeasure_convexComb]
    exact convex_trimmingsWassersteinBall α S ξ ρ ⟨ha, ha1⟩ hQ₁ hQ₂
  refine ⟨Q, hQ_mem, DFunLike.ext _ _ fun f ↦ ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, toWeakDualBCF, StrongDual.toWeakDual_apply,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((f.integrable _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha1), smul_eq_mul, smul_eq_mul,
    show b = 1 - a by linarith]

private lemma cvar_minimax_and_attainment {Z ι : Type*} [MetricSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [Fintype ι] {N : ℕ} {α ρ ε : ℝ}
    {S : Set (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))} (hS_compact : IsCompact S)
    (hS_ne : S.Nonempty) (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))
    {φ : PiLp 1 (fun _ : ι ↦ ℝ) → ℝ} (hφ : Continuous φ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hball : (trimmingsWassersteinBall α S ξ ρ).Nonempty) :
    let G : ℝ → ℝ := fun τ ↦ τ + ε⁻¹ * sSup ((fun Q ↦ ∫ x, max (φ x.snd - τ) 0 ∂Q) ''
      trimmingsWassersteinBall α S ξ ρ)
    sSup ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - ε) (fun x ↦ φ x.snd)) ''
        trimmingsWassersteinBall α S ξ ρ) = sInf (Set.range G) ∧
      ∃ τStar : ℝ, IsLeast (Set.range G) (G τStar) := by
  intro G
  let Ξ := WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))
  let _ : PolishSpace Ξ := polishSpace_withLp_prod_piLp
  let ball := trimmingsWassersteinBall α S ξ ρ; let X : Ξ → ℝ := fun x ↦ φ x.snd
  have hXm : Measurable X := (hφ.comp continuous_withLp_snd_local).measurable
  obtain ⟨xM, _, hxM⟩ := hS_compact.exists_isMaxOn hS_ne
    (continuous_abs.comp (hφ.comp continuous_withLp_snd_local)).continuousOn
  let M : ℝ := max 1 |X xM|
  have hM_bound : ∀ x ∈ S, |φ x.snd| ≤ M := fun x hx ↦ (hxM hx).trans (le_max_right 1 |X xM|)
  have h1ε : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε1, sub_lt_self 1 hε0⟩
  let Kpm : Set (ProbabilityMeasure Ξ) := {Q | (Q : Measure Ξ) ∈ ball}
  let Y := toWeakDualBCF '' Kpm
  obtain ⟨Q₀, hQ₀⟩ := hball
  have hball_ne : ball.Nonempty := ⟨Q₀, hQ₀⟩
  have hKpm_ne : Kpm.Nonempty := ⟨⟨Q₀, (mem_trimmingsWassersteinBall_iff.mp hQ₀).2.1⟩, hQ₀⟩
  have hY_conv : Convex ℝ Y := convex_toWeakDualBCF_ball
  have hY_comp : IsCompact Y :=
    (isCompact_trimmingsWassersteinBall_probabilityMeasure α hS_compact ξ ρ).image
      continuous_toWeakDualBCF
  have hae_eq : ∀ Q ∈ ball, ∀ τ : ℝ, (fun x : Ξ ↦ (excessBCF (Z := Z) hφ M τ : Ξ → ℝ) x) =ᵐ[Q]
      fun x ↦ max (X x - τ) 0 := fun Q hQ τ ↦ by
    filter_upwards [mem_ae_iff.mpr (mem_trimmingsWassersteinBall_iff.mp hQ).2.2.1] with x hx
    change max (min (φ x.snd) M - τ) 0 = max (φ x.snd - τ) 0
    rw [min_eq_left (abs_le.mp (hM_bound x hx)).2]
  let L : ℝ → WeakDual ℝ (Ξ →ᵇ ℝ) → ℝ := fun τ w ↦ τ + ε⁻¹ * w (excessBCF hφ M τ)
  have hL_ru : ∀ Q ∈ Kpm, ∀ τ : ℝ, L τ (toWeakDualBCF Q) =
      rockafellarUryasevObj ((Q : Measure Ξ).map X) (1 - ε) τ := fun Q hQ τ ↦ by
    rw [rockafellarUryasevObj_apply,
      integral_map hXm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), sub_sub_cancel]
    exact congrArg (τ + ε⁻¹ * ·) (integral_congr_ae (hae_eq (Q : Measure Ξ) hQ τ))
  have hL_cont_τ : ∀ w ∈ Y, Continuous fun τ : ℝ ↦ L τ w := by
    rintro _ ⟨Q, _hQ, rfl⟩
    refine continuous_id.add (continuous_const.mul (Metric.continuous_iff.mpr fun τ₀ δ hδ ↦
      ⟨δ, hδ, fun τ hτ ↦ ?_⟩))
    have hf1 := (excessBCF (Z := Z) hφ M τ).integrable (Q : Measure Ξ)
    have hf2 := (excessBCF (Z := Z) hφ M τ₀).integrable (Q : Measure Ξ)
    calc dist (toWeakDualBCF Q (excessBCF hφ M τ)) (toWeakDualBCF Q (excessBCF hφ M τ₀))
        = |∫ x, ((excessBCF hφ M τ : Ξ → ℝ) x -
            (excessBCF hφ M τ₀ : Ξ → ℝ) x) ∂(Q : Measure Ξ)| := by
          change |∫ x, _ ∂_ - ∫ x, _ ∂_| = _; rw [← integral_sub hf1 hf2]
      _ ≤ ∫ x, |(excessBCF hφ M τ : Ξ → ℝ) x - (excessBCF hφ M τ₀ : Ξ → ℝ) x| ∂(Q : Measure Ξ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _x, |τ - τ₀| ∂(Q : Measure Ξ) := integral_mono (hf1.sub hf2).abs (integrable_const _)
          fun x ↦ abs_max_sub_max_le _ _ _
      _ < δ := by simpa [Real.dist_eq] using hτ
  have hL_conv_τ : ∀ w ∈ Y, ConvexOn ℝ Set.univ fun τ : ℝ ↦ L τ w := by
    rintro _ ⟨Q, hQ, rfl⟩
    let _ : IsProbabilityMeasure ((Q : Measure Ξ).map X) :=
      (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr Q.prop
    have hP := (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mpr
      (integrable_comp_snd_of_compact hS_compact hφ hQ)
    exact (convexOn_rockafellarUryasevObj hP h1ε).congr fun τ _ ↦ (hL_ru Q hQ τ).symm
  have hminimax : (⨆ w ∈ Y, ⨅ τ : ℝ, (L τ w : EReal)) = ⨅ τ : ℝ, ⨆ w ∈ Y, (L τ w : EReal) := by
    have h := Sion.minimax' (β := ERealᵒᵈ) (X := Y) (Y := (Set.univ : Set ℝ))
      (f := fun w τ ↦ OrderDual.toDual (L τ w : EReal)) (hKpm_ne.image _) hY_conv hY_comp
      (fun τ _ ↦ (continuous_coe_real_ereal.comp (continuous_const.add (continuous_const.mul
        (WeakDual.continuous_eval continuous_id _)))).upperSemicontinuous.upperSemicontinuousOn Y)
      (fun τ _ ↦ ((ConcaveOn.quasiconcaveOn ⟨hY_conv, fun w₁ _ w₂ _ a b _ _ hab ↦ by
        have hτ : τ = (a + b) * τ := by rw [hab, one_mul]
        change a * (τ + ε⁻¹ * w₁ _) + b * (τ + ε⁻¹ * w₂ _) ≤ τ + ε⁻¹ * (a • w₁ + b • w₂) _
        rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; linarith⟩).monotone_comp
          (g := Real.toEReal) EReal.coe_strictMono.monotone).dual)
      convex_univ
      (fun w hw ↦ (continuous_coe_real_ereal.comp
        (hL_cont_τ w hw)).lowerSemicontinuous.lowerSemicontinuousOn _)
      (fun w hw ↦ ((hL_conv_τ w hw).quasiconvexOn.monotone_comp
        (g := Real.toEReal) EReal.coe_strictMono.monotone).dual)
    simpa only [ofDual_iSup, ofDual_iInf, OrderDual.ofDual_toDual, iInf_univ] using
      congrArg OrderDual.ofDual h
  have hLHS : (⨆ w ∈ Y, ⨅ τ : ℝ, (L τ w : EReal)) =
      ((sSup ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - ε) X) '' ball) : ℝ) :
        EReal) := by
    rw [show Y = toWeakDualBCF '' Kpm from rfl, iSup_image]
    have hinner : ∀ Q ∈ Kpm, (⨅ τ : ℝ, (L τ (toWeakDualBCF Q) : EReal)) =
        ((ProbabilityTheory.rvExpectedShortfall (Q : Measure Ξ) (1 - ε) X : ℝ) : EReal) :=
        fun Q hQ ↦ by
      let _ : IsProbabilityMeasure ((Q : Measure Ξ).map X) :=
        (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr Q.prop
      have hP := (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mpr
        (integrable_comp_snd_of_compact hS_compact hφ hQ)
      have hleast := isLeast_range_rockafellarUryasevObj hP h1ε
      have hcongr : (⨅ τ : ℝ, (L τ (toWeakDualBCF Q) : EReal)) =
          ⨅ τ ∈ (Set.univ : Set ℝ),
            ((rockafellarUryasevObj ((Q : Measure Ξ).map X) (1 - ε) τ : ℝ) : EReal) := by
        rw [iInf_univ]; exact iInf_congr fun τ ↦ congrArg Real.toEReal (hL_ru Q hQ τ)
      have hbdd' : BddBelow
          (rockafellarUryasevObj ((Q : Measure Ξ).map X) (1 - ε) '' Set.univ) := by
        rw [Set.image_univ]; exact hleast.bddBelow
      rw [hcongr, iInf_coe_eq_coe_sInf Set.univ_nonempty hbdd',
        Set.image_univ, hleast.csInf_eq, ProbabilityTheory.rvExpectedShortfall_apply]
    rw [iSup_congr fun Q ↦ iSup_congr fun hQ ↦ hinner Q hQ,
      iSup_coe_eq_coe_sSup hKpm_ne ⟨M, by
        rintro _ ⟨Q, hQ, rfl⟩
        exact rvExpectedShortfall_le_of_bound hS_compact hφ hε0 hε1 hM_bound hQ⟩]
    exact congrArg Real.toEReal (congrArg sSup (Set.ext fun y ↦
      ⟨by rintro ⟨Q, hQ, rfl⟩; exact ⟨(Q : Measure Ξ), hQ, rfl⟩,
       by rintro ⟨Q, hQ, rfl⟩; exact ⟨⟨Q, (mem_trimmingsWassersteinBall_iff.mp hQ).2.1⟩, hQ, rfl⟩⟩))
  have hex_le : ∀ (τ : ℝ) (Q : Measure Ξ), Q ∈ ball → ∫ x, max (X x - τ) 0 ∂Q ≤ max (M - τ) 0 :=
      fun τ Q hQ ↦ by
    have _ := (mem_trimmingsWassersteinBall_iff.mp hQ).2.1
    rw [← integral_congr_ae (hae_eq Q hQ τ)]
    exact (integral_mono ((excessBCF hφ M τ).integrable Q) (integrable_const _) fun x ↦
      max_le_max_right 0 (sub_le_sub_right (min_le_right _ _) τ)).trans_eq (by simp)
  have hG_bdd : BddBelow (Set.range G) := by
    let Qpm0 : ProbabilityMeasure Ξ := ⟨Q₀, (mem_trimmingsWassersteinBall_iff.mp hQ₀).2.1⟩
    let _ : IsProbabilityMeasure (Q₀.map X) :=
      (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr Qpm0.prop
    have hP0 := (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mpr
      (integrable_comp_snd_of_compact hS_compact hφ hQ₀)
    refine ⟨ProbabilityTheory.expectedShortfall (Q₀.map X) (1 - ε), ?_⟩
    rintro _ ⟨τ, rfl⟩
    refine (expectedShortfall_le_rockafellarUryasevObj hP0 h1ε τ).trans ?_
    rw [rockafellarUryasevObj_apply, sub_sub_cancel,
      integral_map hXm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_csSup ⟨max (M - τ) 0, by rintro _ ⟨Q, hQ, rfl⟩; exact hex_le τ Q hQ⟩ ⟨Q₀, hQ₀, rfl⟩)
      (inv_nonneg.mpr hε0.le))
  have hinner_G : ∀ τ : ℝ, (⨆ w ∈ Y, (L τ w : EReal)) = (G τ : EReal) := fun τ ↦ by
    rw [show Y = toWeakDualBCF '' Kpm from rfl, iSup_image]
    have hK_bdd : BddAbove ((fun Q : ProbabilityMeasure Ξ ↦ L τ (toWeakDualBCF Q)) '' Kpm) :=
      ⟨τ + ε⁻¹ * max (M - τ) 0, by
        rintro _ ⟨Q, hQ, rfl⟩
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε0.le))
        change ∫ x, (excessBCF hφ M τ : Ξ → ℝ) x ∂(Q : Measure Ξ) ≤ _
        rw [integral_congr_ae (hae_eq _ hQ τ)]; exact hex_le τ _ hQ⟩
    rw [iSup_coe_eq_coe_sSup hKpm_ne hK_bdd]
    refine congrArg Real.toEReal (le_antisymm (csSup_le (hKpm_ne.image _) ?_) ?_)
    · rintro _ ⟨Q, hQ, rfl⟩
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε0.le))
      change ∫ x, (excessBCF hφ M τ : Ξ → ℝ) x ∂(Q : Measure Ξ) ≤ _
      rw [integral_congr_ae (hae_eq _ hQ τ)]
      exact le_csSup ⟨max (M - τ) 0, by rintro _ ⟨Q', hQ', rfl⟩; exact hex_le τ Q' hQ'⟩
        ⟨(Q : Measure Ξ), hQ, rfl⟩
    · dsimp only [G]; rw [add_comm τ, ← le_sub_iff_add_le]
      have hs : sSup ((fun Q ↦ ∫ x, max (X x - τ) 0 ∂Q) '' ball) ≤
          ε * (sSup ((fun Q : ProbabilityMeasure Ξ ↦ L τ (toWeakDualBCF Q)) '' Kpm) - τ) := by
        refine csSup_le (hball_ne.image _) fun _ ⟨Q, hQ, hEq⟩ ↦ ?_
        rw [← hEq]; dsimp only
        let Qpm : ProbabilityMeasure Ξ := ⟨Q, (mem_trimmingsWassersteinBall_iff.mp hQ).2.1⟩
        have hle := le_csSup hK_bdd ⟨Qpm, hQ, rfl⟩
        change τ + ε⁻¹ * ∫ x, (excessBCF hφ M τ : Ξ → ℝ) x ∂Q ≤ _ at hle
        rw [integral_congr_ae (hae_eq Q hQ τ)] at hle
        have hm := mul_le_mul_of_nonneg_left (by linarith : ε⁻¹ * ∫ x, max (X x - τ) 0 ∂Q ≤
          sSup ((fun Q : ProbabilityMeasure Ξ ↦ L τ (toWeakDualBCF Q)) '' Kpm) - τ) hε0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul] at hm
      have hm := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hε0.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul] at hm
  have hRHS : (⨅ τ : ℝ, ⨆ w ∈ Y, (L τ w : EReal)) = ((sInf (Set.range G) : ℝ) : EReal) := by
    have hcongr : (⨅ τ : ℝ, ⨆ w ∈ Y, (L τ w : EReal)) =
        ⨅ τ ∈ (Set.univ : Set ℝ), (G τ : EReal) := by
      rw [iInf_univ]; exact iInf_congr hinner_G
    have hG_bdd' : BddBelow (G '' Set.univ) := by rw [Set.image_univ]; exact hG_bdd
    rw [hcongr, iInf_coe_eq_coe_sInf Set.univ_nonempty hG_bdd', Set.image_univ]
  have hlsc_G : LowerSemicontinuousOn (fun τ : ℝ ↦ (G τ : EReal)) (Set.Icc (-M) M) := by
    have heq : (fun τ : ℝ ↦ (G τ : EReal)) = fun τ ↦ ⨆ w ∈ Y, (L τ w : EReal) :=
      funext fun τ ↦ (hinner_G τ).symm
    rw [heq]; exact (lowerSemicontinuous_iSup fun w ↦ lowerSemicontinuous_iSup fun hw ↦
      (continuous_coe_real_ereal.comp (hL_cont_τ w hw)).lowerSemicontinuous).lowerSemicontinuousOn _
  have hG_M : ∀ τ : ℝ, M ≤ τ → G M ≤ G τ := fun τ hτ ↦ by
    have hz : ∀ t : ℝ, M ≤ t → sSup ((fun Q ↦ ∫ x, max (X x - t) 0 ∂Q) '' ball) = 0 := fun t ht ↦
      le_antisymm (csSup_le (hball_ne.image _) fun _ ⟨Q, hQ, hEq⟩ ↦ hEq ▸
        (hex_le t Q hQ).trans (by simp [sub_nonpos.mpr ht]))
        ((integral_nonneg fun _ ↦ le_max_right _ _).trans
          (le_csSup ⟨max (M - t) 0, by rintro _ ⟨Q, hQ, rfl⟩; exact hex_le t Q hQ⟩ ⟨Q₀, hQ₀, rfl⟩))
    dsimp only [G]; rw [hz M le_rfl, hz τ hτ]; linarith
  have hG_negM : ∀ τ : ℝ, τ ≤ -M → G (-M) ≤ G τ := fun τ hτ ↦ by
    have heq_t : ∀ Q ∈ ball, ∫ x, max (X x - τ) 0 ∂Q = (∫ x, max (X x - (-M)) 0 ∂Q) + (-M - τ) :=
        fun Q hQ ↦ by
      have _ := (mem_trimmingsWassersteinBall_iff.mp hQ).2.1
      have hae : (fun x : Ξ ↦ max (X x - τ) 0) =ᵐ[Q] fun x ↦ max (X x - (-M)) 0 + (-M - τ) := by
        filter_upwards [mem_ae_iff.mpr (mem_trimmingsWassersteinBall_iff.mp hQ).2.2.1] with x hx
        have h1 := (abs_le.mp (hM_bound x hx)).1
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
      rw [integral_congr_ae hae,
        integral_add (((excessBCF hφ M (-M)).integrable Q).congr (hae_eq Q hQ (-M)))
          (integrable_const _)]; simp
    have hs_ge : sSup ((fun Q ↦ ∫ x, max (X x - (-M)) 0 ∂Q) '' ball) ≤
        sSup ((fun Q ↦ ∫ x, max (X x - τ) 0 ∂Q) '' ball) - (-M - τ) := by
      refine csSup_le (hball_ne.image _) fun _ ⟨Q, hQ, hEq⟩ ↦ ?_
      rw [← hEq]; dsimp only
      have hbdd_t : BddAbove ((fun Q' ↦ ∫ x, max (X x - τ) 0 ∂Q') '' ball) :=
        ⟨max (M - τ) 0, by rintro _ ⟨Q', hQ', rfl⟩; exact hex_le τ Q' hQ'⟩
      have hle := le_csSup hbdd_t ⟨Q, hQ, rfl⟩
      change ∫ x, max (X x - τ) 0 ∂Q ≤ _ at hle; linarith [heq_t Q hQ]
    have hε_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
    dsimp only [G]
    nlinarith [mul_le_mul_of_nonneg_left hs_ge (inv_nonneg.mpr hε0.le), show 0 ≤ -M - τ by linarith]
  have hIcc_ne : (Set.Icc (-M) M).Nonempty :=
    ⟨0, by linarith [le_max_left 1 |X xM|], by linarith [le_max_left 1 |X xM|]⟩
  obtain ⟨τStar, _, hτStar_min⟩ := hlsc_G.exists_isMinOn hIcc_ne isCompact_Icc
  refine ⟨EReal.coe_eq_coe_iff.mp (hLHS.symm.trans (hminimax.trans hRHS)), τStar, ⟨τStar, rfl⟩, ?_⟩
  rintro _ ⟨τ, rfl⟩
  have hmin_Icc : ∀ t ∈ Set.Icc (-M) M, G τStar ≤ G t := fun t ht ↦
    EReal.coe_le_coe_iff.mp (hτStar_min ht)
  rcases le_total τ (-M) with h1 | h1
  · exact (hmin_Icc (-M) ⟨le_rfl, by linarith [le_max_left 1 |X xM|]⟩).trans (hG_negM τ h1)
  · rcases le_total τ M with h2 | h2
    · exact hmin_Icc τ ⟨h1, h2⟩
    · exact (hmin_Icc M ⟨by linarith [le_max_left 1 |X xM|], le_rfl⟩).trans (hG_M τ h2)

/-- **Worst-case CVaR minimax exchange**: over a compact nonempty support `S` on a Polish metric
space `Z`, the worst-case Expected Shortfall at level `1 - ε` (`0 < ε < 1`) equals the infimum
over `τ` of `τ + ε⁻¹ * sSup_Q E_Q[(φ - τ)_+]`. -/
theorem sSup_rvExpectedShortfall_eq_sInf_cvar {Z ι : Type*} [MetricSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [Fintype ι] {N : ℕ} {α ρ ε : ℝ}
    {S : Set (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))} (hS_compact : IsCompact S)
    (hS_ne : S.Nonempty) (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))
    {φ : PiLp 1 (fun _ : ι ↦ ℝ) → ℝ} (hφ : Continuous φ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hball : (trimmingsWassersteinBall α S ξ ρ).Nonempty) :
    sSup ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - ε) (fun x ↦ φ x.snd)) ''
        trimmingsWassersteinBall α S ξ ρ) =
      sInf (Set.range fun τ : ℝ ↦
        τ + ε⁻¹ * sSup ((fun Q ↦ ∫ x, max (φ x.snd - τ) 0 ∂Q) ''
          trimmingsWassersteinBall α S ξ ρ)) :=
  (cvar_minimax_and_attainment hS_compact hS_ne ξ hφ hε0 hε1 hball).1

/-- **Conservative DRJCC implication from worst-case Expected Shortfall**:
if `ProbabilityTheory.rvExpectedShortfall Q (1 - ε) (fun x ↦ φ x.snd) ≤ 0` holds for every
`Q ∈ trimmingsWassersteinBall α S ξ ρ`, then `1 - ε ≤ Q.real {x | φ x.snd ≤ 0}` for every `Q` in
the ball. -/
theorem forall_measureReal_le_of_sSup_rvExpectedShortfall_le_zero {Z ι : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [Fintype ι] {N : ℕ} {α ρ ε : ℝ}
    {S : Set (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))} (hS_compact : IsCompact S)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) {φ : PiLp 1 (fun _ : ι ↦ ℝ) → ℝ}
    (hφ : Continuous φ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hle : ∀ Q ∈ trimmingsWassersteinBall α S ξ ρ,
      ProbabilityTheory.rvExpectedShortfall Q (1 - ε) (fun x ↦ φ x.snd) ≤ 0) :
    ∀ Q ∈ trimmingsWassersteinBall α S ξ ρ, 1 - ε ≤ Q.real {x | φ x.snd ≤ 0} := by
  intro Q hQ; have hQ_prob := (mem_trimmingsWassersteinBall_iff.mp hQ).2.1
  let X : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) → ℝ := fun x ↦ φ x.snd
  have hXm : Measurable X := (hφ.comp continuous_withLp_snd_local).measurable
  let _ : IsProbabilityMeasure (Q.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr hQ_prob
  have hP := (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mpr
    (integrable_comp_snd_of_compact hS_compact hφ hQ)
  have hvar_le : ProbabilityTheory.rvValueAtRisk Q (1 - ε) X ≤ 0 := by
    rw [ProbabilityTheory.rvValueAtRisk_apply]
    exact (ProbabilityTheory.valueAtRisk_le_expectedShortfall hP
      ⟨sub_pos.mpr hε1, sub_lt_self 1 hε0⟩).trans
        (by simpa [ProbabilityTheory.rvExpectedShortfall_apply] using hle Q hQ)
  exact mem_varLevelSet_iff.mp
    (by rw [varLevelSet_eq_Ici_rvValueAtRisk hXm.aemeasurable ⟨hε0, hε1⟩]; exact hvar_le)

private lemma isCompact_contextualBoxSupport {Z ι : Type*} [MetricSpace Z] [Finite ι]
    (zStar : Z) (l u : ι → ℝ) :
    IsCompact {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} := by
  let _ := Fintype.ofFinite ι
  let e := WithLp.homeomorphProd 1 Z (PiLp 1 (fun _ : ι ↦ ℝ))
  let e' := PiLp.homeomorph 1 (fun _ : ι ↦ ℝ)
  have heq : {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
        x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} =
      e.symm '' ({zStar} ×ˢ (e'.symm '' (Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)))) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_singleton_iff,
      Prod.exists]
    exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨x.fst, x.snd, ⟨hx1, ⟨WithLp.ofLp x.snd, hx2, e'.symm_apply_apply _⟩⟩,
        e.symm_apply_apply x⟩,
      fun ⟨_, ω, ⟨rfl, ⟨v, hv, hω⟩⟩, hx⟩ ↦ ⟨by rw [← hx]; rfl, by
        have h2 : (e.symm (zStar, ω)).snd = ω := congrArg Prod.snd (e.apply_symm_apply _)
        rw [← hx, show WithLp.ofLp (e.symm (zStar, ω)).snd = v from
          (congrArg e' (h2.trans hω.symm)).trans (e'.apply_symm_apply v)]; exact hv⟩⟩
  rw [heq]; exact (isCompact_singleton.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    e'.symm.continuous)).image e.symm.continuous

private lemma max_sub_zero_eq_option_sup' {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ) (τ : ℝ) (ω : PiLp 1 (fun _ : ι ↦ ℝ)) :
    max ((Finset.univ.sup' Finset.univ_nonempty fun k ↦
        dotProduct (a₁ k) (WithLp.ofLp ω) + a₂ k) - τ) 0 =
      Finset.univ.sup' Finset.univ_nonempty fun k' : Option κ ↦
        dotProduct (Option.elim k' 0 a₁) (WithLp.ofLp ω) +
          Option.elim k' 0 (fun k ↦ a₂ k - τ) := by
  refine le_antisymm (max_le (sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun k _ ↦ ?_)) ?_) ?_
  · have h1 := Finset.le_sup' (fun k' : Option κ ↦
        dotProduct (Option.elim k' 0 a₁) (WithLp.ofLp ω) + Option.elim k' 0 (fun k ↦ a₂ k - τ))
      (Finset.mem_univ (some k)); dsimp only [Option.elim_some] at h1; linarith
  · exact le_trans (by simp) (Finset.le_sup' (fun k' : Option κ ↦
      dotProduct (Option.elim k' 0 a₁) (WithLp.ofLp ω) + Option.elim k' 0 (fun k ↦ a₂ k - τ))
      (Finset.mem_univ none))
  · refine Finset.sup'_le _ _ fun k' _ ↦ ?_; cases k' with
    | none => simp
    | some k => dsimp only [Option.elim_some]; exact le_max_iff.mpr (Or.inl (by
      linarith [Finset.le_sup' (fun j ↦ dotProduct (a₁ j) (WithLp.ofLp ω) + a₂ j)
        (Finset.mem_univ k)]))

private lemma continuous_max_affine_piLp {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ) :
    Continuous (fun ω : PiLp 1 (fun _ : ι ↦ ℝ) ↦
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ dotProduct (a₁ k) (WithLp.ofLp ω) + a₂ k) :=
  continuous_finset_sup'_apply_local Finset.univ_nonempty fun _ _ ↦
    (continuous_finsetSum Finset.univ fun m _ ↦ continuous_const.mul
      ((continuous_apply m).comp continuous_piLp_ofLp_local)).add continuous_const

private lemma contextualBox_ball_nonempty {Z ι : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [MeasurableSingletonClass Z]
    [Fintype ι] {N : ℕ} (hN : 0 < N) {α ρ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (zStar : Z) (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))
    {l u : ι → ℝ} (hlu : ∀ m, l m ≤ u m)
    (hbudget : minTransportBudget α ξ {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} ≤ ρ) :
    (trimmingsWassersteinBall α {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
      ξ ρ).Nonempty := by
  obtain ⟨_, ⟨⟨Q, hQ, rfl⟩, _⟩, _⟩ :=
    exists_isGreatest_trimmingsWassersteinBall_and_isLeast_dual hN hα0 hα1 zStar ξ hlu
      (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 0) hbudget
  exact ⟨Q, hQ⟩

/-- **Combined minimax + finite-LP duality equality for worst-case CVaR** of piecewise-affine
losses over a contextual trimmings-based 1-Wasserstein ambiguity set. -/
theorem sSup_rvExpectedShortfall_max_affine_eq_sInf_dual {Z ι κ : Type*}
    [MetricSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [Fintype ι] [Fintype κ] [Nonempty κ] {N : ℕ} (hN : 0 < N)
    {α ρ ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) (zStar : Z)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) {l u : ι → ℝ} (hlu : ∀ m, l m ≤ u m)
    (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ)
    (hbudget : minTransportBudget α ξ {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} ≤ ρ) :
    sSup ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - ε) (fun x ↦
        Finset.univ.sup' Finset.univ_nonempty fun k ↦
          dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k)) ''
        trimmingsWassersteinBall α {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
          x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
          ξ ρ) =
      sInf (Set.range fun τ : ℝ ↦ τ + ε⁻¹ * sInf {val : ℝ | ∃ lam θ μ γ v,
        IsTrimmingsAffineDualFeasible zStar ξ l u (Option.elim · 0 a₁)
          (Option.elim · 0 fun k ↦ a₂ k - τ) lam θ μ γ v ∧
          val = trimmingsAffineDualObj N α ρ lam θ μ}) := by
  let S : Set (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) :=
    {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
  let φ : PiLp 1 (fun _ : ι ↦ ℝ) → ℝ := fun ω ↦
    Finset.univ.sup' Finset.univ_nonempty fun k ↦ dotProduct (a₁ k) (WithLp.ofLp ω) + a₂ k
  rw [sSup_rvExpectedShortfall_eq_sInf_cvar (isCompact_contextualBoxSupport zStar l u)
    ⟨WithLp.toLp 1 (zStar, WithLp.toLp 1 l), rfl, fun m _ ↦ ⟨le_rfl, hlu m⟩⟩ ξ
    (continuous_max_affine_piLp a₁ a₂) hε0 hε1
    (contextualBox_ball_nonempty hN hα0 hα1 zStar ξ hlu hbudget)]
  congr 1; ext y; simp only [Set.mem_range]; refine exists_congr fun τ ↦ ?_
  have hdual_eq := sSup_integral_max_affine_eq_sInf_dual hN hα0 hα1 zStar ξ hlu
    (Option.elim · 0 a₁) (Option.elim · 0 fun k ↦ a₂ k - τ) hbudget
  rw [show ((fun Q ↦ ∫ x, max (φ x.snd - τ) 0 ∂Q) '' trimmingsWassersteinBall α S ξ ρ) =
      ((fun Q ↦ ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun k' : Option κ ↦
        dotProduct (Option.elim k' 0 a₁) (WithLp.ofLp x.snd) +
          Option.elim k' 0 fun k ↦ a₂ k - τ) ∂Q) '' trimmingsWassersteinBall α S ξ ρ) from by
    ext v; refine exists_congr fun Q ↦ and_congr_right fun _ ↦ ?_
    simp_rw [φ, max_sub_zero_eq_option_sup'], hdual_eq]

/-- **Worst-case CVaR `≤ 0` finite-LP dual equivalence** for piecewise-affine losses over a
contextual trimmings-based 1-Wasserstein ambiguity set. -/
theorem sSup_rvExpectedShortfall_max_affine_le_zero_iff_sInf_dual {Z ι κ : Type*}
    [MetricSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [Fintype ι] [Fintype κ] [Nonempty κ] {N : ℕ} (hN : 0 < N)
    {α ρ ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) (zStar : Z)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) {l u : ι → ℝ} (hlu : ∀ m, l m ≤ u m)
    (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ)
    (hbudget : minTransportBudget α ξ {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} ≤ ρ) :
    sSup ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - ε) (fun x ↦
        Finset.univ.sup' Finset.univ_nonempty fun k ↦
          dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k)) ''
        trimmingsWassersteinBall α {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
          x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
          ξ ρ) ≤ 0 ↔
      sInf (Set.range fun τ : ℝ ↦ τ + ε⁻¹ * sInf {val : ℝ | ∃ lam θ μ γ v,
        IsTrimmingsAffineDualFeasible zStar ξ l u (Option.elim · 0 a₁)
          (Option.elim · 0 fun k ↦ a₂ k - τ) lam θ μ γ v ∧
          val = trimmingsAffineDualObj N α ρ lam θ μ}) ≤ 0 := by
  rw [sSup_rvExpectedShortfall_max_affine_eq_sInf_dual hN hα0 hα1 hε0 hε1 zStar ξ hlu a₁ a₂
    hbudget]

/-- **Existential witness characterization of the CVaR finite-LP dual threshold `≤ 0`**:
because both the inner dual LP and the outer `τ`-minimization attain their minima, the infimal
CVaR dual value is `≤ 0` if and only if there exists a feasible finite-LP tuple
`(τ, lam, θ, μ, γ, v)` with `τ + ε⁻¹ * trimmingsAffineDualObj N α ρ lam θ μ ≤ 0`. -/
theorem sInf_cvar_max_affine_dual_le_zero_iff_exists {Z ι κ : Type*}
    [MetricSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [Fintype ι] [Finite κ] [Nonempty κ] {N : ℕ} (hN : 0 < N)
    {α ρ ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) (zStar : Z)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) {l u : ι → ℝ} (hlu : ∀ m, l m ≤ u m)
    (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ)
    (hbudget : minTransportBudget α ξ {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} ≤ ρ) :
    sInf (Set.range fun τ : ℝ ↦ τ + ε⁻¹ * sInf {val : ℝ | ∃ lam θ μ γ v,
        IsTrimmingsAffineDualFeasible zStar ξ l u (Option.elim · 0 a₁)
          (Option.elim · 0 fun k ↦ a₂ k - τ) lam θ μ γ v ∧
          val = trimmingsAffineDualObj N α ρ lam θ μ}) ≤ 0 ↔
      ∃ (τ lam θ : ℝ) (μ : Fin N → ℝ) (γ v : Fin N → Option κ → ι → ℝ),
        IsTrimmingsAffineDualFeasible zStar ξ l u (Option.elim · 0 a₁)
          (Option.elim · 0 fun k ↦ a₂ k - τ) lam θ μ γ v ∧
          τ + ε⁻¹ * trimmingsAffineDualObj N α ρ lam θ μ ≤ 0 := by
  let _ := Fintype.ofFinite κ
  let S : Set (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) :=
    {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
  let ball := trimmingsWassersteinBall α S ξ ρ
  let φ : PiLp 1 (fun _ : ι ↦ ℝ) → ℝ := fun ω ↦
    Finset.univ.sup' Finset.univ_nonempty fun k ↦ dotProduct (a₁ k) (WithLp.ofLp ω) + a₂ k
  let V : ℝ → ℝ := fun τ ↦ sInf {val : ℝ | ∃ lam θ μ γ v,
    IsTrimmingsAffineDualFeasible zStar ξ l u (Option.elim · 0 a₁)
      (Option.elim · 0 fun k ↦ a₂ k - τ) lam θ μ γ v ∧
      val = trimmingsAffineDualObj N α ρ lam θ μ}
  have hV_eq : ∀ τ : ℝ, V τ = sSup ((fun Q ↦ ∫ x, max (φ x.snd - τ) 0 ∂Q) '' ball) := fun τ ↦
    (sSup_integral_max_affine_eq_sInf_dual hN hα0 hα1 zStar ξ hlu (Option.elim · 0 a₁)
      (Option.elim · 0 fun k ↦ a₂ k - τ) hbudget).symm.trans (congrArg sSup (by
        ext v; refine exists_congr fun Q ↦ and_congr_right fun _ ↦ ?_
        simp_rw [φ, max_sub_zero_eq_option_sup']))
  let G : ℝ → ℝ := fun τ ↦ τ + ε⁻¹ * V τ
  have hG_eq : G = fun τ ↦ τ + ε⁻¹ * sSup ((fun Q ↦ ∫ x, max (φ x.snd - τ) 0 ∂Q) '' ball) :=
    funext fun τ ↦ by simp only [G, hV_eq τ]
  obtain ⟨_, τStar, hLeast⟩ :=
    cvar_minimax_and_attainment (isCompact_contextualBoxSupport zStar l u)
      ⟨WithLp.toLp 1 (zStar, WithLp.toLp 1 l), rfl, fun m _ ↦ ⟨le_rfl, hlu m⟩⟩ ξ
      (continuous_max_affine_piLp a₁ a₂) hε0 hε1
      (contextualBox_ball_nonempty hN hα0 hα1 zStar ξ hlu hbudget)
  rw [← hG_eq] at hLeast
  constructor
  · intro hinf
    obtain ⟨_, _, hD_least⟩ := exists_isGreatest_trimmingsWassersteinBall_and_isLeast_dual hN
      hα0 hα1 zStar ξ hlu (Option.elim · 0 a₁) (Option.elim · 0 fun k ↦ a₂ k - τStar) hbudget
    obtain ⟨lam, θ, μ, γ, v, hfeas, hval⟩ := hD_least.1
    refine ⟨τStar, lam, θ, μ, γ, v, hfeas, ?_⟩
    rw [hval.symm.trans hD_least.csInf_eq.symm]; change G τStar ≤ 0
    exact hLeast.csInf_eq.symm.trans_le hinf
  · rintro ⟨τ, lam, θ, μ, γ, v, hfeas, hle⟩
    obtain ⟨_, _, hleast⟩ := exists_isGreatest_trimmingsWassersteinBall_and_isLeast_dual hN hα0 hα1
      zStar ξ hlu (Option.elim · 0 a₁) (Option.elim · 0 fun k ↦ a₂ k - τ) hbudget
    exact (csInf_le hLeast.bddBelow (⟨τ, rfl⟩ : G τ ∈ Set.range G)).trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (csInf_le hleast.bddBelow ⟨lam, θ, μ, γ, v, hfeas, rfl⟩)
        (inv_nonneg.mpr hε0.le))).trans hle)

/-- **Finite-LP CVaR certificate for distributionally robust joint chance constraints**:
if there exists a finite-LP feasible tuple `(τ, lam, θ, μ, γ, v)` satisfying
`τ + ε⁻¹ * trimmingsAffineDualObj N α ρ lam θ μ ≤ 0`, then every `Q` in the contextual
trimmings-based 1-Wasserstein ambiguity set satisfies the joint chance constraint
`1 - ε ≤ Q.real {x | ∀ k, dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k ≤ 0}`. -/
theorem forall_measureReal_max_affine_le_of_exists_dual_le_zero {Z ι κ : Type*}
    [MetricSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [Fintype ι] [Finite κ] [Nonempty κ] {N : ℕ} (hN : 0 < N)
    {α ρ ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) (zStar : Z)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) {l u : ι → ℝ} (hlu : ∀ m, l m ≤ u m)
    (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ)
    (hbudget : minTransportBudget α ξ {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} ≤ ρ)
    (hcert : ∃ (τ lam θ : ℝ) (μ : Fin N → ℝ) (γ v : Fin N → Option κ → ι → ℝ),
      IsTrimmingsAffineDualFeasible zStar ξ l u (Option.elim · 0 a₁)
        (Option.elim · 0 fun k ↦ a₂ k - τ) lam θ μ γ v ∧
        τ + ε⁻¹ * trimmingsAffineDualObj N α ρ lam θ μ ≤ 0) :
    ∀ Q ∈ trimmingsWassersteinBall α {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
        x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} ξ ρ,
      1 - ε ≤ Q.real {x | ∀ k, dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k ≤ 0} := by
  let _ := Fintype.ofFinite κ
  let S : Set (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) :=
    {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
  let φ : PiLp 1 (fun _ : ι ↦ ℝ) → ℝ := fun ω ↦
    Finset.univ.sup' Finset.univ_nonempty fun k ↦ dotProduct (a₁ k) (WithLp.ofLp ω) + a₂ k
  have hS_compact := isCompact_contextualBoxSupport zStar l u
  have hφ_cont := continuous_max_affine_piLp a₁ a₂
  have hsSup_le := (sSup_rvExpectedShortfall_max_affine_le_zero_iff_sInf_dual hN hα0 hα1 hε0 hε1
    zStar ξ hlu a₁ a₂ hbudget).mpr ((sInf_cvar_max_affine_dual_le_zero_iff_exists hN hα0 hα1 hε0 hε1
      zStar ξ hlu a₁ a₂ hbudget).mpr hcert)
  obtain ⟨xM, _, hxM⟩ := hS_compact.exists_isMaxOn
    ⟨WithLp.toLp 1 (zStar, WithLp.toLp 1 l), rfl, fun m _ ↦ ⟨le_rfl, hlu m⟩⟩
    (continuous_abs.comp (hφ_cont.comp continuous_withLp_snd_local)).continuousOn
  have hbdd : BddAbove ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - ε)
      (fun x ↦ φ x.snd)) '' trimmingsWassersteinBall α S ξ ρ) :=
    ⟨max 1 |φ xM.snd|, fun _ ⟨Q, hQ, hEq⟩ ↦ hEq ▸ rvExpectedShortfall_le_of_bound hS_compact
      hφ_cont hε0 hε1 (fun x hx ↦ (hxM hx).trans (le_max_right 1 _)) hQ⟩
  have hprob := forall_measureReal_le_of_sSup_rvExpectedShortfall_le_zero hS_compact ξ hφ_cont
    hε0 hε1 fun Q hQ ↦ (le_csSup hbdd ⟨Q, hQ, rfl⟩).trans hsSup_le
  intro Q hQ; convert hprob Q hQ using 2; ext x; simp [Finset.sup'_le_iff]

end TrimmingsCVaR

/-! ### 2. Non-vacuity and budget-sharpness witness on `Fin 2 → ℝ` -/

section Witnesses

/-- Non-vacuity and budget-sharpness witness for CVaR-certified DRJCC feasibility on
`ℝ × PiLp 1 (Fin 2 → ℝ)`: for `S = {0} × [0, 1]^2`, `N = 2`, `α = 1`, `ε = 1 / 2`,
`φ(ω) = max (ω 0 - 3 / 4) (ω 1 - 3 / 4)` can be strictly positive on `S` (`φ(1, 0) = 1 / 4 > 0`),
yet dual feasibility at `τ = -1 / 2`, `lam = 1`, `ρ = 1 / 4` certifies
`1 / 2 ≤ Q.real {x | ∀ k, ... ≤ 0}` for every `Q ∈ trimmingsWassersteinBall 1 S ξ (1 / 4)`,
whereas enlarging the budget to `ρ' = 1 / 2` admits a distribution violating the chance constraint
(`3 / 8 < 1 / 2`). -/
theorem trimmings_cvar_drjcc_fin2_witness :
    let zStar : ℝ := 0; let l : Fin 2 → ℝ := ![0, 0]; let u : Fin 2 → ℝ := ![1, 1]
    let ξ : Fin 2 → WithLp 1 (ℝ × PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
      fun _ ↦ WithLp.toLp 1 (0, WithLp.toLp 1 ![0, 0])
    let a₁ : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]; let a₂ : Fin 2 → ℝ := ![-3 / 4, -3 / 4]
    let S : Set (WithLp 1 (ℝ × PiLp 1 (fun _ : Fin 2 ↦ ℝ))) :=
      {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
    (∀ Q ∈ trimmingsWassersteinBall 1 S ξ (1 / 4),
        1 / 2 ≤ Q.real {x | ∀ k, dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k ≤ 0}) ∧
      (∃ x ∈ S, ∃ k, 0 < dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ∧
      (∃ Q₁ ∈ trimmingsWassersteinBall 1 S ξ (1 / 2),
        Q₁.real {x | ∀ k, dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k ≤ 0} < 1 / 2) := by
  intro zStar l u ξ a₁ a₂ S
  have hlu : ∀ m : Fin 2, l m ≤ u m := fun m ↦ by fin_cases m <;> norm_num [l, u]
  have hξ_mem : ∀ i : Fin 2, ξ i ∈ S := fun i ↦
    ⟨rfl, fun m _ ↦ by fin_cases m <;> norm_num [l, u, ξ]⟩
  have hbudget0 : minTransportBudget 1 ξ S = 0 := by
    rw [minTransportBudget_contextualBox_eq_formula (by norm_num) (by norm_num) le_rfl zStar ξ hlu,
      minTransportBudgetFormula_def]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Metric.infDist_zero_of_mem (hξ_mem ((Tuple.sort fun i ↦ Metric.infDist (ξ i) S) k)),
        mul_zero]
  have hcert : ∃ (τ lam θ : ℝ) (μ : Fin 2 → ℝ) (γ v : Fin 2 → Option (Fin 2) → Fin 2 → ℝ),
      IsTrimmingsAffineDualFeasible zStar ξ l u (Option.elim · 0 a₁)
        (Option.elim · 0 fun k ↦ a₂ k - τ) lam θ μ γ v ∧
        τ + (1 / 2 : ℝ)⁻¹ * trimmingsAffineDualObj 2 1 (1 / 4) lam θ μ ≤ 0 := by
    refine ⟨-1 / 2, 1, 0, 0, fun _ k ↦ -(Option.elim k 0 a₁), fun _ _ ↦ 0,
      ⟨by norm_num, fun _ ↦ le_rfl, fun i k ↦ ?_, fun _ _ ↦ by ext m; simp, fun _ k ↦ ?_⟩, ?_⟩
    · rw [setSupportFun_box hlu]; cases k with
      | none => simp [zStar, ξ, l, u]
      | some k' => fin_cases k' <;> norm_num [dotProduct, Fin.sum_univ_two, zStar, ξ, a₁, a₂, l, u]
    · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (by norm_num)]; intro m; cases k with
      | none => simp
      | some k' => fin_cases k' <;> fin_cases m <;> norm_num [a₁]
    · simp only [trimmingsAffineDualObj_apply, Pi.zero_apply, Finset.sum_const_zero, mul_zero,
        add_zero]; norm_num
  refine ⟨?_, ⟨WithLp.toLp 1 (0, WithLp.toLp 1 ![1, 0]),
      ⟨rfl, fun m _ ↦ by fin_cases m <;> norm_num [l, u]⟩, 0,
      by simp [dotProduct, a₁, a₂]; norm_num⟩, ?_⟩
  · have h := forall_measureReal_max_affine_le_of_exists_dual_le_zero (by norm_num) (by norm_num)
      le_rfl (by norm_num) (by norm_num) zStar ξ hlu a₁ a₂ (by rw [hbudget0]; norm_num) hcert
    exact fun Q hQ ↦ by linarith [h Q hQ]
  · let y₁ : Fin 2 → WithLp 1 (ℝ × PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
      ![WithLp.toLp 1 (0, WithLp.toLp 1 ![0, 0]), WithLp.toLp 1 (0, WithLp.toLp 1 ![4 / 5, 0])]
    let w₁ : Fin 2 → ℝ := ![3 / 8, 5 / 8]
    have hw₁ : IsWeightVec w₁ := ⟨fun i ↦ by fin_cases i <;> norm_num [w₁],
      by simp [Fin.sum_univ_two, w₁]; norm_num⟩
    have hb₁ : IsEmpiricalTrimmingWeights 1 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
      ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp⟩
    let Q₁ := finiteProbMeasure y₁ w₁
    have hQ₁_S : Q₁ Sᶜ = 0 := by
      rw [finiteProbMeasure_apply y₁ w₁ (measurableSet_contextualBoxSupport zStar l u).compl]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hm : y₁ i ∈ S := by
          fin_cases i <;> exact ⟨rfl, fun m _ ↦ by fin_cases m <;> norm_num [l, u, y₁]⟩
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm), mul_zero]
    let W₁ : Fin 2 → Fin 2 → ℝ := Matrix.of fun i j ↦
      if i = 0 then if j = 0 then 3 / 8 else 1 / 8 else if j = 0 then 0 else 1 / 2
    have hW₁ : IsDiscreteCoupling (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) w₁ W₁ :=
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W₁],
        fun i ↦ by fin_cases i <;> norm_num [W₁, Fin.sum_univ_two],
        fun j ↦ by fin_cases j <;> norm_num [W₁, w₁, Fin.sum_univ_two]⟩
    have hW_dist : TauCeti.wassersteinEDist 1 (finiteProbMeasure ξ (fun _ ↦ 1 / 2)) Q₁ ≤
        ENNReal.ofReal (1 / 2) := by
      refine (TauCeti.wassersteinEDist_le (isCoupling_discreteCouplingMeasure ξ y₁ hW₁) 1).trans ?_
      rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
      simp_rw [eNorm_eq_self,
        lintegral_discreteCouplingMeasure_of_measurable ξ y₁ W₁ measurable_edist,
        edist_dist, ← ENNReal.ofReal_mul (hW₁.nonneg _ _),
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (hW₁.nonneg _ _) dist_nonneg]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hW₁.nonneg _ _) dist_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      simp [Fin.sum_univ_two, dist_l1_prod_piLp, ξ, y₁, W₁]; norm_num
    refine ⟨Q₁, ⟨by norm_num, isProbabilityMeasure_finiteProbMeasure y₁ hw₁, hQ₁_S,
      finiteProbMeasure ξ (fun _ ↦ 1 / 2), ⟨fun _ ↦ 1 / 2, hb₁, rfl⟩, hW_dist⟩, ?_⟩
    have hE_meas : MeasurableSet {x : WithLp 1 (ℝ × PiLp 1 (fun _ : Fin 2 ↦ ℝ)) |
        ∀ k, dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k ≤ 0} := by
      rw [show {x : WithLp 1 (ℝ × PiLp 1 (fun _ : Fin 2 ↦ ℝ)) |
          ∀ k, dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k ≤ 0} =
          ⋂ k, {x | dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k ≤ 0} by ext; simp]
      exact MeasurableSet.iInter fun k ↦ measurableSet_le
        ((continuous_finsetSum Finset.univ fun m _ ↦ continuous_const.mul
          ((continuous_apply m).comp
            (continuous_piLp_ofLp_local.comp continuous_withLp_snd_local))).add
          continuous_const).measurable measurable_const
    rw [measureReal_def, finiteProbMeasure_apply y₁ w₁ hE_meas]
    have h0_mem : y₁ 0 ∈ {x : WithLp 1 (ℝ × PiLp 1 (fun _ : Fin 2 ↦ ℝ)) |
        ∀ k, dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k ≤ 0} := fun k ↦ by
      fin_cases k <;> norm_num [dotProduct, Fin.sum_univ_two, a₁, a₂, y₁]
    have h1_not : y₁ 1 ∉ {x : WithLp 1 (ℝ × PiLp 1 (fun _ : Fin 2 ↦ ℝ)) |
        ∀ k, dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k ≤ 0} := fun h ↦ by
      have h0 := h 0; norm_num [dotProduct, a₁, a₂, y₁] at h0
    simp only [Fin.sum_univ_two, Set.indicator_of_mem h0_mem,
      Set.indicator_of_notMem h1_not, Pi.one_apply, mul_one, mul_zero, add_zero, w₁]
    rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num

end Witnesses

end ChanceConstrained
