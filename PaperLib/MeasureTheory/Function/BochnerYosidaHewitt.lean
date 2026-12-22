module

public import PaperLib.Analysis.Normed.MStructure
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Yosida--Hewitt Decomposition on the Bidual of Bochner $L^1(\mu; E)$

For any measure space $(\Omega, \Sigma, \mu)$ and real normed space $E$, measurable indicator
multipliers $f \mapsto \mathbf{1}_B f$ define bounded $L$-projections on $L^1(\mu; E)$ whose
bitransposes are $L$-projections on the continuous bidual $L^1(\mu; E)^{**}$. Moreover, when
$(\Omega, \Sigma, \mu)$ is a finite measure space, $L^1(\mu; E)^{**}$ splits as an $\ell_1$-direct
sum of its countably additive ($\mu$-continuous) subspace and its singular (purely finitely
additive) subspace, generalizing the classical Yosida--Hewitt decomposition (Veselý, *Acta Math.
Univ. Comenian. (N.S.)* **66**(1) (1997), Section 5; Diestel--Uhl, *Vector Measures*, Chapter IV).

## Main declarations

* `MeasureTheory.bochnerL1Indicator`: indicator multiplier `f ↦ 1_B • f` on `Lp E 1 μ` and its
  $L$-projection property `MeasureTheory.isLProjection_bochnerL1Indicator`.
* `MeasureTheory.bochnerL1BidualMul`: bitranspose indicator $L$-projection on
  `StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))`, with `MeasureTheory.isLProjection_bochnerL1BidualMul`
  and `MeasureTheory.norm_bochnerL1BidualMul_union`.
* `MeasureTheory.bochnerL1BidualSingular`, `MeasureTheory.bochnerL1BidualCA`: complementary
  $L$-summands of singular and countably additive bidual functionals, with norm additivity
  `MeasureTheory.norm_add_of_bochnerL1BidualCA_of_singular` and
  `MeasureTheory.isCompl_bochnerL1BidualCA_singular`.
* `MeasureTheory.bochnerL1BidualCAProj`: contractive $L$-projection onto
  `bochnerL1BidualCA E μ` with `MeasureTheory.norm_bochnerL1BidualCAProj_le`,
  `MeasureTheory.bochnerL1BidualCAProj_eq_of_decomp`, and
  `MeasureTheory.isLProjection_bochnerL1BidualCAProj`.

## References

* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

universe u v

/-! ### Indicator Multipliers on Bochner $L^1$ and Their Bidual $L$-Projections -/

section IndicatorMultipliers

variable {Ω : Type u} (E : Type v) [m0 : MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup E]

private lemma lp_one_norm_eq_integral (f : Lp E 1 μ) : ‖f‖ = ∫ ω, ‖f ω‖ ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]

variable [NormedSpace ℝ E]

/-- Bounded indicator multiplication operator `f ↦ 1_B • f` on `Lp E 1 μ` (zero when `B` is not
measurable). -/
def bochnerL1Indicator (B : Set Ω) : Lp E 1 μ →L[ℝ] Lp E 1 μ := by
  classical
  exact if hB : MeasurableSet B then
    LinearMap.mkContinuous
      { toFun := fun f ↦
          (memLp_one_iff_integrable.mpr ((L1.integrable_coeFn f).indicator hB)).toLp
            (B.indicator f)
        map_add' := fun f g ↦ Lp.ext <| by
          filter_upwards [(memLp_one_iff_integrable.mpr
              ((L1.integrable_coeFn (f + g)).indicator hB)).coeFn_toLp,
            Lp.coeFn_add ((memLp_one_iff_integrable.mpr
                ((L1.integrable_coeFn f).indicator hB)).toLp (B.indicator f))
              ((memLp_one_iff_integrable.mpr
                ((L1.integrable_coeFn g).indicator hB)).toLp (B.indicator g)),
            (memLp_one_iff_integrable.mpr
              ((L1.integrable_coeFn f).indicator hB)).coeFn_toLp,
            (memLp_one_iff_integrable.mpr
              ((L1.integrable_coeFn g).indicator hB)).coeFn_toLp,
            Lp.coeFn_add f g] with ω hfg hadd hf hg hfg0
          rw [hfg, hadd, Pi.add_apply, hf, hg]
          by_cases hω : ω ∈ B
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem hω,
              hfg0, Pi.add_apply]
          · simp [hω]
        map_smul' := fun c f ↦ Lp.ext <| by
          filter_upwards [(memLp_one_iff_integrable.mpr
              ((L1.integrable_coeFn (c • f)).indicator hB)).coeFn_toLp,
            Lp.coeFn_smul c ((memLp_one_iff_integrable.mpr
              ((L1.integrable_coeFn f).indicator hB)).toLp (B.indicator f)),
            (memLp_one_iff_integrable.mpr
              ((L1.integrable_coeFn f).indicator hB)).coeFn_toLp,
            Lp.coeFn_smul c f] with ω hcf hsmul hf hcf0
          rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf]
          by_cases hω : ω ∈ B
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, hcf0, Pi.smul_apply]
          · simp [hω] }
      1 fun f ↦ by
        rw [one_mul, lp_one_norm_eq_integral E μ, lp_one_norm_eq_integral E μ]
        refine integral_mono_ae ((L1.integrable_coeFn _).norm)
          (L1.integrable_coeFn f).norm ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        filter_upwards [(memLp_one_iff_integrable.mpr
          ((L1.integrable_coeFn f).indicator hB)).coeFn_toLp] with ω hω
        rw [hω]; by_cases hωB : ω ∈ B <;> simp [hωB]
  else 0

private lemma bochnerL1Indicator_eq {B : Set Ω} (hB : MeasurableSet B) (f : Lp E 1 μ) :
    bochnerL1Indicator E μ B f =
      (memLp_one_iff_integrable.mpr ((L1.integrable_coeFn f).indicator hB)).toLp
        (B.indicator f) := by
  classical
  dsimp only [bochnerL1Indicator]
  rw [dite_eq_left hB]
  rfl

/-- `bochnerL1Indicator E μ B f` agrees `μ`-almost everywhere with `B.indicator f` when `B` is
measurable. -/
theorem bochnerL1Indicator_coeFn {B : Set Ω} (hB : MeasurableSet B) (f : Lp E 1 μ) :
    bochnerL1Indicator E μ B f =ᵐ[μ] B.indicator f := by
  rw [bochnerL1Indicator_eq E μ hB]
  exact MemLp.coeFn_toLp _

/-- Indicator multiplication by `∅` is `0`. -/
@[simp]
theorem bochnerL1Indicator_empty : bochnerL1Indicator E μ (∅ : Set Ω) = 0 := by
  ext f
  filter_upwards [bochnerL1Indicator_coeFn E μ MeasurableSet.empty f, Lp.coeFn_zero E 1 μ]
    with ω h1 h2
  change ((bochnerL1Indicator E μ ∅) f) ω = (0 : Lp E 1 μ) ω
  rw [h1, h2, Set.indicator_empty, Pi.zero_apply]

/-- Composition of indicator multipliers corresponds to set intersection. -/
theorem bochnerL1Indicator_mul {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    bochnerL1Indicator E μ A * bochnerL1Indicator E μ B = bochnerL1Indicator E μ (A ∩ B) := by
  ext f
  filter_upwards [bochnerL1Indicator_coeFn E μ hA (bochnerL1Indicator E μ B f),
    bochnerL1Indicator_coeFn E μ hB f,
    bochnerL1Indicator_coeFn E μ (hA.inter hB) f] with ω h1 h2 h3
  change (bochnerL1Indicator E μ A (bochnerL1Indicator E μ B f)) ω =
    (bochnerL1Indicator E μ (A ∩ B) f) ω
  rw [h1, h3]
  by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [hωA, hωB, h2]

/-- Complementary indicator multiplier identity `1 - M_B = M_{Bᶜ}`. -/
theorem bochnerL1Indicator_one_sub {B : Set Ω} (hB : MeasurableSet B) :
    1 - bochnerL1Indicator E μ B = bochnerL1Indicator E μ Bᶜ := by
  ext f
  filter_upwards [Lp.coeFn_sub f (bochnerL1Indicator E μ B f),
    bochnerL1Indicator_coeFn E μ hB f,
    bochnerL1Indicator_coeFn E μ hB.compl f] with ω hsub h1 h2
  change (f - bochnerL1Indicator E μ B f) ω = (bochnerL1Indicator E μ Bᶜ f) ω
  rw [hsub, Pi.sub_apply, h1, h2]
  by_cases hωB : ω ∈ B <;> simp [hωB]

/-- Disjoint union additivity of indicator multipliers on `Lp E 1 μ`. -/
theorem bochnerL1Indicator_disjoint_union {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) :
    bochnerL1Indicator E μ (A ∪ B) =
      bochnerL1Indicator E μ A + bochnerL1Indicator E μ B := by
  ext f
  filter_upwards [bochnerL1Indicator_coeFn E μ (hA.union hB) f,
    bochnerL1Indicator_coeFn E μ hA f, bochnerL1Indicator_coeFn E μ hB f,
    Lp.coeFn_add (bochnerL1Indicator E μ A f) (bochnerL1Indicator E μ B f)]
    with ω hU h1 h2 hadd
  change (bochnerL1Indicator E μ (A ∪ B) f) ω =
    (bochnerL1Indicator E μ A f + bochnerL1Indicator E μ B f) ω
  rw [hU, hadd, Pi.add_apply, h1, h2]
  by_cases hωA : ω ∈ A
  · have hωB : ω ∉ B := Set.disjoint_left.mp hAB hωA
    simp [hωA, hωB]
  · by_cases hωB : ω ∈ B <;> simp [hωA, hωB]

/-- Every measurable indicator multiplier `bochnerL1Indicator E μ B` is an $L$-projection on
`Lp E 1 μ`. -/
theorem isLProjection_bochnerL1Indicator {B : Set Ω} (hB : MeasurableSet B) :
    IsLprojection (Lp E 1 μ) (bochnerL1Indicator E μ B) := by
  refine
    ⟨by rw [IsIdempotentElem, bochnerL1Indicator_mul E μ hB hB, Set.inter_self], fun f ↦ ?_⟩
  rw [show ((1 - bochnerL1Indicator E μ B) • f : Lp E 1 μ) = bochnerL1Indicator E μ Bᶜ f by
    rw [bochnerL1Indicator_one_sub E μ hB]; rfl]
  change ‖f‖ = ‖bochnerL1Indicator E μ B f‖ + ‖bochnerL1Indicator E μ Bᶜ f‖
  rw [lp_one_norm_eq_integral E μ, lp_one_norm_eq_integral E μ, lp_one_norm_eq_integral E μ]
  have h1 : (∫ ω, ‖bochnerL1Indicator E μ B f ω‖ ∂μ) =
      ∫ ω, B.indicator (fun x ↦ ‖f x‖) ω ∂μ :=
    integral_congr_ae <| (bochnerL1Indicator_coeFn E μ hB f).mono fun ω hω ↦ by
      dsimp only; rw [hω]; by_cases hm : ω ∈ B <;> simp [hm]
  have h2 : (∫ ω, ‖bochnerL1Indicator E μ Bᶜ f ω‖ ∂μ) =
      ∫ ω, Bᶜ.indicator (fun x ↦ ‖f x‖) ω ∂μ :=
    integral_congr_ae <| (bochnerL1Indicator_coeFn E μ hB.compl f).mono fun ω hω ↦ by
      dsimp only; rw [hω]; by_cases hm : ω ∈ B <;> simp [hm]
  rw [h1, h2, ← integral_add ((L1.integrable_coeFn f).norm.indicator hB)
    ((L1.integrable_coeFn f).norm.indicator hB.compl)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hm : ω ∈ B <;> simp [hm]

/-- Bitranspose of `bochnerL1Indicator E μ B` on `StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))`. -/
def bochnerL1BidualMul (B : Set Ω) :
    StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) →L[ℝ]
      StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) :=
  ContinuousLinearMap.precomp ℝ
    (ContinuousLinearMap.precomp ℝ (bochnerL1Indicator E μ B))

/-- Evaluation of `bochnerL1BidualMul` on a bidual functional and dual element. -/
theorem bochnerL1BidualMul_apply (B : Set Ω)
    (Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) (ψ : StrongDual ℝ (Lp E 1 μ)) :
    bochnerL1BidualMul E μ B Φ ψ = Φ (ψ.comp (bochnerL1Indicator E μ B)) := by
  rw [bochnerL1BidualMul]; rfl

/-- Bitranspose indicator multiplication by `∅` is `0`. -/
@[simp]
theorem bochnerL1BidualMul_empty : bochnerL1BidualMul E μ (∅ : Set Ω) = 0 := by
  ext Φ ψ
  rw [bochnerL1BidualMul_apply, bochnerL1Indicator_empty]
  simp

/-- Composition of bitranspose indicator multipliers corresponds to set intersection. -/
theorem bochnerL1BidualMul_mul {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    bochnerL1BidualMul E μ A * bochnerL1BidualMul E μ B =
      bochnerL1BidualMul E μ (A ∩ B) := by
  ext Φ ψ
  simp only [mul_apply_eq_comp, bochnerL1BidualMul_apply]
  congr 1
  ext f
  simp only [ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp]
  exact congrArg ψ (DFunLike.congr_fun (bochnerL1Indicator_mul E μ hA hB) f)

/-- Complementary bitranspose indicator multiplier identity `1 - P_B = P_{Bᶜ}`. -/
theorem bochnerL1BidualMul_one_sub {B : Set Ω} (hB : MeasurableSet B) :
    1 - bochnerL1BidualMul E μ B = bochnerL1BidualMul E μ Bᶜ := by
  ext Φ ψ
  simp only [sub_apply, one_apply_eq_self, bochnerL1BidualMul_apply]
  rw [← map_sub]
  congr 1
  ext f
  have hsub := DFunLike.congr_fun (bochnerL1Indicator_one_sub E μ hB) f
  simp only [sub_apply, one_apply_eq_self] at hsub
  simp [ContinuousLinearMap.comp_apply, ← map_sub, hsub]

/-- Disjoint union additivity of bitranspose indicator multipliers. -/
theorem bochnerL1BidualMul_disjoint_union {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) :
    bochnerL1BidualMul E μ (A ∪ B) =
      bochnerL1BidualMul E μ A + bochnerL1BidualMul E μ B := by
  ext Φ ψ
  simp only [add_apply, bochnerL1BidualMul_apply]
  rw [← map_add]
  congr 1
  ext f
  have hadd := DFunLike.congr_fun (bochnerL1Indicator_disjoint_union E μ hA hB hAB) f
  simp only [add_apply] at hadd
  simp [ContinuousLinearMap.comp_apply, ← map_add, hadd]

/-- Every bitranspose indicator multiplier `bochnerL1BidualMul E μ B` is an $L$-projection on
`StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))`. -/
theorem isLProjection_bochnerL1BidualMul {B : Set Ω} (hB : MeasurableSet B) :
    IsLprojection (StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)))
      (bochnerL1BidualMul E μ B) :=
  (isLProjection_bochnerL1Indicator E μ hB).precomp.precomp

/-- Disjoint union norm additivity `‖P_{A ∪ B} Φ‖ = ‖P_A Φ‖ + ‖P_B Φ‖`. -/
theorem norm_bochnerL1BidualMul_union (Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)))
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    ‖bochnerL1BidualMul E μ (A ∪ B) Φ‖ =
      ‖bochnerL1BidualMul E μ A Φ‖ + ‖bochnerL1BidualMul E μ B Φ‖ := by
  have hL := isLProjection_bochnerL1BidualMul E μ hA
  have hdecomp := hL.Lnorm (bochnerL1BidualMul E μ (A ∪ B) Φ)
  have hp1 : bochnerL1BidualMul E μ A (bochnerL1BidualMul E μ (A ∪ B) Φ) =
      bochnerL1BidualMul E μ A Φ := by
    have hm : bochnerL1BidualMul E μ A * bochnerL1BidualMul E μ (A ∪ B) =
        bochnerL1BidualMul E μ A := by
      rw [bochnerL1BidualMul_mul E μ hA (hA.union hB), Set.inter_union_distrib_left,
        Set.inter_self, Set.union_eq_left.mpr Set.inter_subset_left]
    exact DFunLike.congr_fun hm Φ
  have hp2 : (1 - bochnerL1BidualMul E μ A) (bochnerL1BidualMul E μ (A ∪ B) Φ) =
      bochnerL1BidualMul E μ B Φ := by
    change bochnerL1BidualMul E μ (A ∪ B) Φ -
      bochnerL1BidualMul E μ A (bochnerL1BidualMul E μ (A ∪ B) Φ) = _
    rw [hp1, bochnerL1BidualMul_disjoint_union E μ hA hB hAB, add_apply, add_sub_cancel_left]
  change ‖bochnerL1BidualMul E μ (A ∪ B) Φ‖ =
    ‖bochnerL1BidualMul E μ A (bochnerL1BidualMul E μ (A ∪ B) Φ)‖ +
    ‖(1 - bochnerL1BidualMul E μ A) (bochnerL1BidualMul E μ (A ∪ B) Φ)‖ at hdecomp
  rwa [hp1, hp2] at hdecomp

end IndicatorMultipliers

/-! ### Yosida--Hewitt Decomposition on the Bidual of Bochner $L^1$ -/

section YosidaHewitt

variable {Ω : Type u} (E : Type v) [m0 : MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Singular (purely finitely additive) bidual functionals on `Lp E 1 μ` for a finite measure `μ`:
for every `ε > 0` there is a measurable set `B` with `μ B < ENNReal.ofReal ε` outside which the
restriction norm is `< ε`. -/
@[nolint unusedArguments]
def bochnerL1BidualSingular [IsFiniteMeasure μ] :
    Submodule ℝ (StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) where
  carrier := { Θ | ∀ ε > 0, ∃ B : Set Ω, MeasurableSet B ∧
    μ B < ENNReal.ofReal ε ∧ ‖bochnerL1BidualMul E μ Bᶜ Θ‖ < ε }
  zero_mem' ε hε :=
    ⟨∅, MeasurableSet.empty, by simpa using ENNReal.ofReal_pos.mpr hε, by simp [hε]⟩
  add_mem' {Θ₁ Θ₂} h₁ h₂ ε hε := by
    obtain ⟨B₁, hB₁, hμ₁, hn₁⟩ := h₁ (ε / 2) (half_pos hε)
    obtain ⟨B₂, hB₂, hμ₂, hn₂⟩ := h₂ (ε / 2) (half_pos hε)
    refine ⟨B₁ ∪ B₂, hB₁.union hB₂, (measure_union_le B₁ B₂).trans_lt ?_, ?_⟩
    · exact (ENNReal.add_lt_add hμ₁ hμ₂).trans_eq
        (by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves])
    · have hc1 : bochnerL1BidualMul E μ (B₁ ∪ B₂)ᶜ =
          bochnerL1BidualMul E μ B₂ᶜ * bochnerL1BidualMul E μ B₁ᶜ := by
        rw [Set.compl_union, Set.inter_comm,
          bochnerL1BidualMul_mul E μ hB₂.compl hB₁.compl]
      have hc2 : bochnerL1BidualMul E μ (B₁ ∪ B₂)ᶜ =
          bochnerL1BidualMul E μ B₁ᶜ * bochnerL1BidualMul E μ B₂ᶜ := by
        rw [Set.compl_union, bochnerL1BidualMul_mul E μ hB₁.compl hB₂.compl]
      have hb₁ : ‖bochnerL1BidualMul E μ (B₁ ∪ B₂)ᶜ Θ₁‖ < ε / 2 := by
        rw [hc1]; change ‖bochnerL1BidualMul E μ B₂ᶜ (bochnerL1BidualMul E μ B₁ᶜ Θ₁)‖ < ε / 2
        exact ((isLProjection_bochnerL1BidualMul E μ hB₂.compl).norm_smul_le _).trans_lt hn₁
      have hb₂ : ‖bochnerL1BidualMul E μ (B₁ ∪ B₂)ᶜ Θ₂‖ < ε / 2 := by
        rw [hc2]; change ‖bochnerL1BidualMul E μ B₁ᶜ (bochnerL1BidualMul E μ B₂ᶜ Θ₂)‖ < ε / 2
        exact ((isLProjection_bochnerL1BidualMul E μ hB₁.compl).norm_smul_le _).trans_lt hn₂
      rw [map_add]
      exact (norm_add_le _ _).trans_lt (by linarith)
  smul_mem' c {Θ} hΘ ε hε := by
    by_cases hc : c = 0
    · subst hc
      exact ⟨∅, MeasurableSet.empty, by simpa using ENNReal.ofReal_pos.mpr hε, by simp [hε]⟩
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨B, hB, hμB, hn⟩ := hΘ (min ε (ε / |c|)) (lt_min hε (div_pos hε hc_pos))
      refine ⟨B, hB, hμB.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)), ?_⟩
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      calc |c| * ‖bochnerL1BidualMul E μ Bᶜ Θ‖
          < |c| * (ε / |c|) := mul_lt_mul_of_pos_left (hn.trans_le (min_le_right _ _)) hc_pos
        _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-- Membership characterization for `bochnerL1BidualSingular`. -/
theorem mem_bochnerL1BidualSingular_iff [IsFiniteMeasure μ]
    {Θ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))} :
    Θ ∈ bochnerL1BidualSingular E μ ↔ ∀ ε > 0, ∃ B : Set Ω, MeasurableSet B ∧
      μ B < ENNReal.ofReal ε ∧ ‖bochnerL1BidualMul E μ Bᶜ Θ‖ < ε :=
  Iff.rfl

/-- Countably additive (uniformly `μ`-continuous) bidual functionals on `Lp E 1 μ` for a finite
measure `μ`: for every `ε > 0` there is `δ > 0` such that `μ B < ENNReal.ofReal δ` implies
`‖bochnerL1BidualMul E μ B Φ‖ < ε`. -/
@[nolint unusedArguments]
def bochnerL1BidualCA [IsFiniteMeasure μ] :
    Submodule ℝ (StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) where
  carrier := { Φ | ∀ ε > 0, ∃ δ > 0, ∀ {B : Set Ω}, MeasurableSet B →
    μ B < ENNReal.ofReal δ → ‖bochnerL1BidualMul E μ B Φ‖ < ε }
  zero_mem' ε hε := ⟨1, one_pos, fun _ _ ↦ by simpa using hε⟩
  add_mem' {Φ₁ Φ₂} h₁ h₂ ε hε := by
    obtain ⟨δ₁, hδ₁, hn₁⟩ := h₁ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hn₂⟩ := h₂ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {B} hB hμB ↦ ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans_lt <|
      add_lt_add (hn₁ hB (hμB.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
        (hn₂ hB (hμB.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))) |>.trans_eq
        (add_halves ε)
  smul_mem' c {Φ} hΦ ε hε := by
    by_cases hc : c = 0
    · subst hc; exact ⟨1, one_pos, fun _ _ ↦ by simpa using hε⟩
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨δ, hδ, hn⟩ := hΦ (ε / |c|) (div_pos hε hc_pos)
      refine ⟨δ, hδ, fun {B} hB hμB ↦ ?_⟩
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_left (hn hB hμB) hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')

variable [IsFiniteMeasure μ]

/-- Membership characterization for `bochnerL1BidualCA`. -/
theorem mem_bochnerL1BidualCA_iff {Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))} :
    Φ ∈ bochnerL1BidualCA E μ ↔ ∀ ε > 0, ∃ δ > 0, ∀ {B : Set Ω}, MeasurableSet B →
      μ B < ENNReal.ofReal δ → ‖bochnerL1BidualMul E μ B Φ‖ < ε :=
  Iff.rfl

/-- Countably additive and singular bidual functionals combine with `ℓ_1`-norm additivity
`‖Φca + Θ‖ = ‖Φca‖ + ‖Θ‖`. -/
theorem norm_add_of_bochnerL1BidualCA_of_singular
    {Φca Θ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))}
    (hΦca : Φca ∈ bochnerL1BidualCA E μ) (hΘ : Θ ∈ bochnerL1BidualSingular E μ) :
    ‖Φca + Θ‖ = ‖Φca‖ + ‖Θ‖ := by
  refine le_antisymm (norm_add_le _ _) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  set η : ℝ := ε / 5
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hΦδ⟩ := hΦca η hη
  obtain ⟨B, hB, hμB, hΘBc⟩ := hΘ (min δ η) (lt_min hδ hη)
  have hcaB : ‖bochnerL1BidualMul E μ B Φca‖ < η :=
    hΦδ hB (hμB.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hΘBc' : ‖bochnerL1BidualMul E μ Bᶜ Θ‖ < η := hΘBc.trans_le (min_le_right _ _)
  have hsplit (Ψ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) :
      ‖Ψ‖ = ‖bochnerL1BidualMul E μ B Ψ‖ + ‖bochnerL1BidualMul E μ Bᶜ Ψ‖ := by
    have hL := (isLProjection_bochnerL1BidualMul E μ hB).Lnorm Ψ
    have hp2 : (1 - bochnerL1BidualMul E μ B) • Ψ = bochnerL1BidualMul E μ Bᶜ Ψ := by
      change (1 - bochnerL1BidualMul E μ B) Ψ = _
      rw [bochnerL1BidualMul_one_sub E μ hB]
    rwa [hp2] at hL
  have hsum := hsplit (Φca + Θ)
  rw [map_add, map_add] at hsum
  have hca_tot := hsplit Φca
  have hΘ_tot := hsplit Θ
  have htri1 : ‖bochnerL1BidualMul E μ B Θ‖ ≤
      ‖bochnerL1BidualMul E μ B Φca + bochnerL1BidualMul E μ B Θ‖ +
        ‖bochnerL1BidualMul E μ B Φca‖ := by
    have h := norm_sub_le (bochnerL1BidualMul E μ B Φca + bochnerL1BidualMul E μ B Θ)
      (bochnerL1BidualMul E μ B Φca)
    rw [add_sub_cancel_left] at h; exact h
  have htri2 : ‖bochnerL1BidualMul E μ Bᶜ Φca‖ ≤
      ‖bochnerL1BidualMul E μ Bᶜ Φca + bochnerL1BidualMul E μ Bᶜ Θ‖ +
        ‖bochnerL1BidualMul E μ Bᶜ Θ‖ := by
    have h := norm_sub_le (bochnerL1BidualMul E μ Bᶜ Φca + bochnerL1BidualMul E μ Bᶜ Θ)
      (bochnerL1BidualMul E μ Bᶜ Θ)
    rw [add_sub_cancel_right] at h; exact h
  have h5 : 4 * η < ε := by simp [η]; linarith
  linarith

private lemma exists_ca_add_singular
    (Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) :
    ∃ Φca ∈ bochnerL1BidualCA E μ, Φ - Φca ∈ bochnerL1BidualSingular E μ := by
  let S : ℝ → Set ℝ := fun δ ↦
    { v | ∃ B : Set Ω, MeasurableSet B ∧ μ B < ENNReal.ofReal δ ∧
      v = ‖bochnerL1BidualMul E μ B Φ‖ }
  have hS_ne {δ : ℝ} (hδ : 0 < δ) : (S δ).Nonempty :=
    ⟨0, ∅, MeasurableSet.empty, by simpa using ENNReal.ofReal_pos.mpr hδ,
      by simp [bochnerL1BidualMul_empty]⟩
  have hS_bdd (δ : ℝ) : BddAbove (S δ) := ⟨‖Φ‖, by
    rintro _ ⟨B, hB, _, rfl⟩
    exact (isLProjection_bochnerL1BidualMul E μ hB).norm_smul_le Φ⟩
  let α : ℝ → ℝ := fun δ ↦ sSup (S δ)
  have hα_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ α δ :=
    Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hα_mono {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) : α δ₁ ≤ α δ₂ :=
    csSup_le_csSup (hS_bdd δ₂) (hS_ne hδ₁) fun _ ⟨B, hB, hμB, hr⟩ ↦
      ⟨B, hB, hμB.trans_le (ENNReal.ofReal_le_ofReal hle), hr⟩
  set L : ℝ := ⨅ m : ℕ, α ((1 / 2 : ℝ) ^ m)
  have hα_bddBelow : BddBelow (range fun m : ℕ ↦ α ((1 / 2 : ℝ) ^ m)) :=
    ⟨0, forall_mem_range.mpr fun m ↦ hα_nonneg (by positivity)⟩
  have hL_le (m : ℕ) : L ≤ α ((1 / 2 : ℝ) ^ m) := ciInf_le hα_bddBelow m
  have hex_m (k : ℕ) : ∃ m : ℕ, α ((1 / 2 : ℝ) ^ m) < L + (1 / 2 : ℝ) ^ (k + 3) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right L (by positivity))
  choose m_fn hm_fn using hex_m
  let r : ℕ → ℕ := Nat.rec (m_fn 0) fun k rk ↦ max (rk + 1) (m_fn (k + 1))
  have hr_strict : StrictMono r :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hr_ge_m (k : ℕ) : m_fn k ≤ r k := by
    cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
  have hα_rk (k : ℕ) : α ((1 / 2 : ℝ) ^ r k) < L + (1 / 2 : ℝ) ^ (k + 3) :=
    (hα_mono (by positivity)
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (hr_ge_m k))).trans_lt (hm_fn k)
  let δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (r k + 1)
  have hδ_pos (k : ℕ) : 0 < δ k := by positivity
  have hδ_anti : Antitone δ := fun j k hjk ↦
    pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.add_le_add_right (hr_strict.monotone hjk) 1)
  have hδ_le_pow (k : ℕ) : δ k ≤ (1 / 2 : ℝ) ^ (k + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.add_le_add_right (hr_strict.id_le k) 1)
  have hex_E (k : ℕ) : ∃ B : Set Ω, MeasurableSet B ∧
      μ B < ENNReal.ofReal (δ k) ∧ L - (1 / 2 : ℝ) ^ (k + 3) < ‖bochnerL1BidualMul E μ B Φ‖ := by
    have hlt : L - (1 / 2 : ℝ) ^ (k + 3) < α (δ k) :=
      (sub_lt_self L (by positivity)).trans_le (hL_le (r k + 1))
    obtain ⟨_, ⟨B, hB, hμB, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (hS_ne (hδ_pos k)) hlt
    exact ⟨B, hB, hμB, hv⟩
  choose Es hE hμE hvE using hex_E
  have hdiff_lt (k j : ℕ) (hkj : k ≤ j) {B : Set Ω} (hB : MeasurableSet B)
      (hμB : μ B < ENNReal.ofReal (δ k)) :
      ‖bochnerL1BidualMul E μ (B \ Es j) Φ‖ < (1 / 2 : ℝ) ^ (k + 2) := by
    have h2δ : δ k + δ j ≤ (1 / 2 : ℝ) ^ r k := by
      have hle := hδ_anti hkj
      have hpow : 2 * δ k = (1 / 2 : ℝ) ^ r k := by dsimp [δ]; ring
      linarith
    have hμU : μ (B ∪ Es j) < ENNReal.ofReal ((1 / 2 : ℝ) ^ r k) :=
      (measure_union_le B (Es j)).trans_lt <|
        (ENNReal.add_lt_add hμB (hμE j)).trans_le <| by
          rw [← ENNReal.ofReal_add (hδ_pos k).le (hδ_pos j).le]
          exact ENNReal.ofReal_le_ofReal h2δ
    have hvU : ‖bochnerL1BidualMul E μ (B ∪ Es j) Φ‖ ≤ α ((1 / 2 : ℝ) ^ r k) :=
      le_csSup (hS_bdd _) ⟨B ∪ Es j, hB.union (hE j), hμU, rfl⟩
    have hadd : ‖bochnerL1BidualMul E μ (B \ Es j) Φ‖ + ‖bochnerL1BidualMul E μ (Es j) Φ‖ =
        ‖bochnerL1BidualMul E μ (B ∪ Es j) Φ‖ := by
      simpa only [Set.sdiff_union_self] using (norm_bochnerL1BidualMul_union E μ Φ
        (hB.diff (hE j)) (hE j) disjoint_sdiff_left).symm
    have hpow_kj : (1 / 2 : ℝ) ^ (j + 3) ≤ (1 / 2 : ℝ) ^ (k + 3) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hkj 3)
    have h2pow : (1 / 2 : ℝ) ^ (k + 3) + (1 / 2 : ℝ) ^ (k + 3) = (1 / 2 : ℝ) ^ (k + 2) := by ring
    linarith [hα_rk k, hvE j]
  let Φn : ℕ → StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) :=
    fun n ↦ bochnerL1BidualMul E μ (Es n)ᶜ Φ
  have hΦn_diff {k n : ℕ} (hkn : k ≤ n) : ‖Φn n - Φn k‖ < (1 / 2 : ℝ) ^ (k + 1) := by
    have hop_eq : bochnerL1BidualMul E μ (Es n)ᶜ - bochnerL1BidualMul E μ (Es k)ᶜ =
        bochnerL1BidualMul E μ (Es k \ Es n) - bochnerL1BidualMul E μ (Es n \ Es k) := by
      have h1 : bochnerL1BidualMul E μ (Es n)ᶜ =
          bochnerL1BidualMul E μ (Es k \ Es n) +
            bochnerL1BidualMul E μ (Es k ∪ Es n)ᶜ := by
        rw [← bochnerL1BidualMul_disjoint_union E μ ((hE k).diff (hE n))
          ((hE k).union (hE n)).compl
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (Or.inl h1.1))]
        congr 1; ext ω; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]; tauto
      have h2 : bochnerL1BidualMul E μ (Es k)ᶜ =
          bochnerL1BidualMul E μ (Es n \ Es k) +
            bochnerL1BidualMul E μ (Es k ∪ Es n)ᶜ := by
        rw [← bochnerL1BidualMul_disjoint_union E μ ((hE n).diff (hE k))
          ((hE k).union (hE n)).compl
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (Or.inr h1.1))]
        congr 1; ext ω; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]; tauto
      rw [h1, h2, add_sub_add_right_eq_sub]
    have hsub : Φn n - Φn k =
        bochnerL1BidualMul E μ (Es k \ Es n) Φ - bochnerL1BidualMul E μ (Es n \ Es k) Φ :=
      DFunLike.congr_fun hop_eq Φ
    rw [hsub]
    have hb1 := hdiff_lt k n hkn (hE k) (hμE k)
    have hb2 :=
      hdiff_lt k k le_rfl (hE n) ((hμE n).trans_le (ENNReal.ofReal_le_ofReal (hδ_anti hkn)))
    have h2pow : (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) := by ring
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hcauchy : CauchySeq Φn := Metric.cauchySeq_iff'.mpr fun ε hε ↦ by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hΦn_diff hn).trans <|
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ K)).trans_lt hK
  obtain ⟨Φca, hΦca⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨Φca, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨δ K, hδ_pos K, fun {B} hB hμB ↦ ?_⟩
    have htendB : Tendsto (fun n ↦ ‖bochnerL1BidualMul E μ B (Φn n)‖) atTop
        (𝓝 ‖bochnerL1BidualMul E μ B Φca‖) :=
      (((bochnerL1BidualMul E μ B).continuous.tendsto Φca).comp hΦca).norm
    have hle : ‖bochnerL1BidualMul E μ B Φca‖ ≤ (1 / 2 : ℝ) ^ (K + 2) := by
      refine le_of_tendsto htendB (eventually_atTop.mpr ⟨K, fun n hKn ↦ ?_⟩)
      have hcomm : bochnerL1BidualMul E μ B (Φn n) =
          bochnerL1BidualMul E μ (B \ Es n) Φ := by
        change (bochnerL1BidualMul E μ B * bochnerL1BidualMul E μ (Es n)ᶜ) Φ = _
        rw [bochnerL1BidualMul_mul E μ hB (hE n).compl, Set.sdiff_eq]
      exact hcomm ▸ (hdiff_lt K n hKn hB hμB).le
    exact hle.trans_lt <|
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right K 2)).trans_lt hK
  · obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hΦca ε hε
    set n := max N₁ N₂
    refine ⟨Es n, hE n, (hμE n).trans_le <| ENNReal.ofReal_le_ofReal <| (hδ_le_pow n).trans <|
      (pow_le_pow_of_le_one (by positivity) (by norm_num)
        ((le_max_left N₁ N₂).trans (Nat.le_succ n))).trans hN₁.le, ?_⟩
    have hidem : bochnerL1BidualMul E μ (Es n)ᶜ (Φ - Φca) =
        bochnerL1BidualMul E μ (Es n)ᶜ (Φn n - Φca) := by
      rw [map_sub, map_sub]
      congr 1
      change bochnerL1BidualMul E μ (Es n)ᶜ Φ =
        (bochnerL1BidualMul E μ (Es n)ᶜ * bochnerL1BidualMul E μ (Es n)ᶜ) Φ
      rw [bochnerL1BidualMul_mul E μ (hE n).compl (hE n).compl, Set.inter_self]
    rw [hidem]
    have hdist : ‖Φn n - Φca‖ < ε := by
      have hd := hN₂ n (le_max_right N₁ N₂)
      rwa [dist_eq_norm] at hd
    exact ((isLProjection_bochnerL1BidualMul E μ (hE n).compl).norm_smul_le _).trans_lt hdist

/-- Complementary decomposition of `StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))` into countably
additive and singular bidual functionals. -/
theorem isCompl_bochnerL1BidualCA_singular :
    IsCompl (bochnerL1BidualCA E μ) (bochnerL1BidualSingular E μ) := by
  refine ⟨Submodule.disjoint_def.mpr fun Φ hca hsing ↦ ?_, codisjoint_iff.mpr ?_⟩
  · have h0 := norm_add_of_bochnerL1BidualCA_of_singular E μ hca
      ((bochnerL1BidualSingular E μ).neg_mem hsing)
    rw [add_neg_cancel, norm_zero, norm_neg] at h0
    exact norm_eq_zero.mp (by linarith [norm_nonneg Φ])
  · rw [eq_top_iff]; intro Φ _
    obtain ⟨Φca, hca, hsing⟩ := exists_ca_add_singular E μ Φ
    rw [show Φ = Φca + (Φ - Φca) by abel]
    exact Submodule.add_mem_sup hca hsing

/-- Contractive Yosida--Hewitt $L$-projection onto `bochnerL1BidualCA E μ`. -/
def bochnerL1BidualCAProj :
    StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) →L[ℝ]
      StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) :=
  ((bochnerL1BidualCA E μ).projection (bochnerL1BidualSingular E μ)
    (isCompl_bochnerL1BidualCA_singular E μ)).mkContinuous 1 fun Φ ↦ by
      set P_lin := (bochnerL1BidualCA E μ).projection (bochnerL1BidualSingular E μ)
        (isCompl_bochnerL1BidualCA_singular E μ)
      have hca : P_lin Φ ∈ bochnerL1BidualCA E μ := Submodule.projection_apply_mem _ Φ
      have hsing : Φ - P_lin Φ ∈ bochnerL1BidualSingular E μ :=
        (Submodule.projection_apply_eq_zero_iff
          (isCompl_bochnerL1BidualCA_singular E μ)).mp <| by
            rw [map_sub, Submodule.projection_apply_of_mem_left _ hca, sub_self]
      have hsum : P_lin Φ + (Φ - P_lin Φ) = Φ := by abel
      have hn := norm_add_of_bochnerL1BidualCA_of_singular E μ hca hsing
      rw [hsum] at hn
      rw [one_mul]
      linarith [norm_nonneg (Φ - P_lin Φ)]

/-- Every image `bochnerL1BidualCAProj E μ Φ` is countably additive. -/
theorem bochnerL1BidualCAProj_mem
    (Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) :
    bochnerL1BidualCAProj E μ Φ ∈ bochnerL1BidualCA E μ :=
  Submodule.projection_apply_mem (isCompl_bochnerL1BidualCA_singular E μ) Φ

/-- Every residual `Φ - bochnerL1BidualCAProj E μ Φ` is singular. -/
theorem sub_bochnerL1BidualCAProj_mem
    (Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) :
    Φ - bochnerL1BidualCAProj E μ Φ ∈ bochnerL1BidualSingular E μ := by
  refine (Submodule.projection_apply_eq_zero_iff
    (isCompl_bochnerL1BidualCA_singular E μ)).mp ?_
  change (bochnerL1BidualCA E μ).projection (bochnerL1BidualSingular E μ)
    (isCompl_bochnerL1BidualCA_singular E μ) (Φ - bochnerL1BidualCAProj E μ Φ) = 0
  rw [map_sub]
  have h1 : (bochnerL1BidualCA E μ).projection (bochnerL1BidualSingular E μ)
      (isCompl_bochnerL1BidualCA_singular E μ) (bochnerL1BidualCAProj E μ Φ) =
      bochnerL1BidualCAProj E μ Φ :=
    Submodule.projection_apply_of_mem_left _ (bochnerL1BidualCAProj_mem E μ Φ)
  change bochnerL1BidualCAProj E μ Φ - _ = 0
  rw [h1, sub_self]

/-- `bochnerL1BidualCAProj E μ` has operator norm at most `1`. -/
theorem norm_bochnerL1BidualCAProj_le
    (Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) :
    ‖bochnerL1BidualCAProj E μ Φ‖ ≤ ‖Φ‖ := by
  have hca := bochnerL1BidualCAProj_mem E μ Φ
  have hsing := sub_bochnerL1BidualCAProj_mem E μ Φ
  have hsum : bochnerL1BidualCAProj E μ Φ + (Φ - bochnerL1BidualCAProj E μ Φ) = Φ := by abel
  have hn := norm_add_of_bochnerL1BidualCA_of_singular E μ hca hsing
  rw [hsum] at hn
  linarith [norm_nonneg (Φ - bochnerL1BidualCAProj E μ Φ)]

/-- Uniqueness of the countably additive part in the Yosida--Hewitt decomposition. -/
theorem bochnerL1BidualCAProj_eq_of_decomp
    {Φ Φca : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))}
    (hca : Φca ∈ bochnerL1BidualCA E μ) (hsing : Φ - Φca ∈ bochnerL1BidualSingular E μ) :
    bochnerL1BidualCAProj E μ Φ = Φca := by
  change (bochnerL1BidualCA E μ).projection (bochnerL1BidualSingular E μ)
      (isCompl_bochnerL1BidualCA_singular E μ) Φ = Φca
  rw [show Φ = Φca + (Φ - Φca) by abel, map_add,
    Submodule.projection_apply_of_mem_left _ hca,
    (Submodule.projection_apply_eq_zero_iff (isCompl_bochnerL1BidualCA_singular E μ)).mpr hsing,
    add_zero]

/-- `bochnerL1BidualCAProj E μ` is an $L$-projection on
`StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))`. -/
theorem isLProjection_bochnerL1BidualCAProj :
    IsLprojection (StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)))
      (bochnerL1BidualCAProj E μ) := by
  refine ⟨ContinuousLinearMap.ext fun Φ ↦ ?_, fun Φ ↦ ?_⟩
  · change bochnerL1BidualCAProj E μ (bochnerL1BidualCAProj E μ Φ) =
      bochnerL1BidualCAProj E μ Φ
    exact bochnerL1BidualCAProj_eq_of_decomp E μ (bochnerL1BidualCAProj_mem E μ Φ)
      (by rw [sub_self]; exact zero_mem _)
  · change ‖Φ‖ = ‖bochnerL1BidualCAProj E μ Φ‖ + ‖Φ - bochnerL1BidualCAProj E μ Φ‖
    have hsum : bochnerL1BidualCAProj E μ Φ + (Φ - bochnerL1BidualCAProj E μ Φ) = Φ := by abel
    have hn := norm_add_of_bochnerL1BidualCA_of_singular E μ
      (bochnerL1BidualCAProj_mem E μ Φ) (sub_bochnerL1BidualCAProj_mem E μ Φ)
    rwa [hsum] at hn

/-- `bochnerL1BidualCA E μ` is a closed subspace of `StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))`. -/
theorem isClosed_bochnerL1BidualCA :
    IsClosed (bochnerL1BidualCA E μ : Set (StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)))) := by
  have h : (bochnerL1BidualCA E μ : Set (StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)))) =
      {Φ | bochnerL1BidualCAProj E μ Φ = Φ} := by
    ext Φ
    change Φ ∈ bochnerL1BidualCA E μ ↔ bochnerL1BidualCAProj E μ Φ = Φ
    refine ⟨fun hΦ ↦ bochnerL1BidualCAProj_eq_of_decomp E μ hΦ
      (by rw [sub_self]; exact zero_mem _), fun hΦ ↦ ?_⟩
    rw [← hΦ]
    exact bochnerL1BidualCAProj_mem E μ Φ
  rw [h]
  exact isClosed_eq (bochnerL1BidualCAProj E μ).continuous continuous_id

/-- `bochnerL1BidualSingular E μ` is a closed subspace of
`StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))`. -/
theorem isClosed_bochnerL1BidualSingular :
    IsClosed (bochnerL1BidualSingular E μ : Set (StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)))) := by
  have h : (bochnerL1BidualSingular E μ : Set (StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)))) =
      {Θ | bochnerL1BidualCAProj E μ Θ = 0} := by
    ext Θ
    change Θ ∈ bochnerL1BidualSingular E μ ↔ bochnerL1BidualCAProj E μ Θ = 0
    refine ⟨fun hΘ ↦ bochnerL1BidualCAProj_eq_of_decomp E μ (zero_mem _)
      (by rw [sub_zero]; exact hΘ), fun hΘ ↦ ?_⟩
    have hsub := sub_bochnerL1BidualCAProj_mem E μ Θ
    rwa [hΘ, sub_zero] at hsub
  rw [h]
  exact isClosed_eq (bochnerL1BidualCAProj E μ).continuous continuous_const

end YosidaHewitt

end MeasureTheory
