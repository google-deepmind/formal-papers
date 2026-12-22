module

public import PaperLib.Analysis.BooleanFunction.CorrelatedSources.Basic
public import PaperLib.InformationTheory.FisherInformation.Score.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Open Divergence and Fisher Information Conjectures on Correlated Boolean Sources

Canonical open-conjecture predicates `InformationTheory.CorrelatedBooleanDivergenceConjecture` and
`InformationTheory.AmariKobayashiConjecture` for $\rho$-correlated uniform Boolean sources, exact
Fisher information formulas
(`InformationTheory.hasScoreAt_and_toReal_fisherInfo_realOutputJointFamily`,
`InformationTheory.toReal_fisherInfo_realOutputJointFamily_of_unbiased`,
`InformationTheory.toReal_fisherInfo_realOutputJointFamily_of_isLevelK`), unconditional
verifications for all homogeneous level-$k$ Boolean pairs and all dimensions $n \le 1$, and
non-vacuous benchmark witnesses on concrete hypercubes.

## Main declarations

- Open conjectures: `InformationTheory.CorrelatedBooleanDivergenceConjecture`,
  `InformationTheory.correlatedBooleanDivergenceConjecture_iff_forall_fintype`,
  `InformationTheory.AmariKobayashiConjecture`,
  `InformationTheory.amariKobayashiConjecture_iff_forall_fintype`.
- Fisher information & level-$k$ theorems:
  `InformationTheory.hasScoreAt_and_toReal_fisherInfo_realOutputJointFamily`,
  `InformationTheory.toReal_fisherInfo_realOutputJointFamily_of_unbiased`,
  `InformationTheory.toReal_fisherInfo_realOutputJointFamily_of_isLevelK`,
  `InformationTheory.correlatedBooleanDivergenceConjecture_of_isLevelK`,
  `InformationTheory.amariKobayashiConjecture_of_isLevelK`.
- Low-dimensional & benchmark theorems:
  `BooleanFunction.correlatedBooleanDivergenceConjecture_of_le_one`,
  `BooleanFunction.amariKobayashiConjecture_of_le_one`, `BooleanFunction.dictator_benchmark`,
  `BooleanFunction.walshChar_benchmark`, `BooleanFunction.fin_two_parity_fisherInfo_gt_dictator`,
  `BooleanFunction.nonParityLevelTwo_benchmark`,
  `BooleanFunction.half_one_add_mem_unitInterval`.

## References

* Jun Chen, Shun Watanabe, Lei Yu, *On The Most Discriminative Boolean Functions for Correlated
  Sources*, arXiv:2607.28162 (2026) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators BooleanFunction ENNReal Topology

/-! ### Open Divergence and Fisher Information Conjectures on Correlated Sources -/

namespace InformationTheory

open BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_eq_one_or_neg_one)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-- Helper membership proof that $(1 + \rho^k)/2 \in [0, 1]$ for $\rho \in [-1, 1]$. -/
public lemma half_one_add_pow_mem_unitInterval {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    (1 + ρ ^ k) / 2 ∈ unitInterval := by
  obtain ⟨h1, h2⟩ := abs_le.mp (show |ρ ^ k| ≤ 1 by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr hρ))
  exact ⟨by linarith, by linarith⟩

private lemma realOutputJointMeasure_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (f g : Ω[ι₂] → ℝ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    realOutputJointMeasure (fun x : Ω[ι₁] ↦ f (x ∘ e.symm))
      (fun y : Ω[ι₁] ↦ g (y ∘ e.symm)) ρ hρ = realOutputJointMeasure f g ρ hρ := by
  let eΩ : Ω[ι₁] ≃ Ω[ι₂] := ⟨(· ∘ e.symm), (· ∘ e), fun _ ↦ funext fun _ ↦ by simp,
    fun _ ↦ funext fun _ ↦ by simp⟩
  have hkern : ∀ x y : Ω[ι₁], noiseKernel ρ (eΩ x) (eΩ y) = noiseKernel ρ x y := fun x y ↦ by
    rw [noiseKernel_def, noiseKernel_def]; exact Fintype.prod_equiv e.symm _ _ fun _ ↦ by simp [eΩ]
  have hmap : (correlatedSourceMeasure ι₁ ρ hρ).map (Prod.map eΩ eΩ) =
      correlatedSourceMeasure ι₂ ρ hρ := by
    rw [correlatedSourceMeasure_def, correlatedSourceMeasure_def,
      PMF.toMeasure_map (Prod.map eΩ eΩ) _ (measurable_of_finite _)]
    congr 1; ext ⟨x₂, y₂⟩; rw [PMF.map_apply, tsum_eq_single (eΩ.symm x₂, eΩ.symm y₂)]
    · rw [ite_eq_left (by simp), correlatedSourcePMF_apply, correlatedSourcePMF_apply,
        Fintype.card_congr e, ← hkern (eΩ.symm x₂) (eΩ.symm y₂)]; simp
    · intro ⟨x₁, y₁⟩ hne; refine ite_eq_right fun h ↦ absurd ?_ hne
      ext i <;> [exact congrFun (eΩ.eq_symm_apply.mpr (congrArg Prod.fst h.symm)) i;
        exact congrFun (eΩ.eq_symm_apply.mpr (congrArg Prod.snd h.symm)) i]
  rw [realOutputJointMeasure_def, realOutputJointMeasure_def, ← hmap,
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  rfl

private lemma realOutputJointFamily_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (f g : Ω[ι₂] → ℝ) : realOutputJointFamily (fun x : Ω[ι₁] ↦ f (x ∘ e.symm))
      (fun y : Ω[ι₁] ↦ g (y ∘ e.symm)) = realOutputJointFamily f g := by
  ext1 r; exact realOutputJointMeasure_comp_equiv e f g (clampCorr r) (clampCorr_mem_Icc r)

private lemma isBoolValued_comp_equiv {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → ℝ) :
    IsBoolValued (fun x : Ω[ι₁] ↦ f (x ∘ e.symm)) ↔ IsBoolValued f :=
  ⟨fun h y ↦ by simpa [Function.comp_def] using h (y ∘ e), fun h x ↦ h (x ∘ e.symm)⟩

/-- **Correlated Boolean Divergence Conjecture**: for all $n \in \mathbb{N}$, all
$\rho_0, \rho_1 \in (-1, 1)$, and all Boolean-valued ($\pm 1$) functions
$f, g : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$,
$D_{\mathrm{KL}}(P_{\rho_0}^{(f, g)} \,\|\, P_{\rho_1}^{(f, g)}) \le
\sup_{1 \le k \le n} D_{\mathrm{bin}}\!\left(\frac{1 + \rho_0^k}{2} \,\middle\|\,
\frac{1 + \rho_1^k}{2}\right)$. -/
@[expose] public def CorrelatedBooleanDivergenceConjecture : Prop :=
  ∀ (n : ℕ) (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (f g : Ω[Fin n] → ℝ), IsBoolValued f → IsBoolValued g →
      klDiv (realOutputJointMeasure f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀))
        (realOutputJointMeasure f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁)) ≤
      sSup ((fun k : ℕ ↦ binaryKL
        ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₀) k⟩
        ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₁) k⟩) ''
        Set.Icc 1 n)

/-- Definitional unfolding of `InformationTheory.CorrelatedBooleanDivergenceConjecture`. -/
public lemma correlatedBooleanDivergenceConjecture_def : CorrelatedBooleanDivergenceConjecture =
    (∀ (n : ℕ) (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
      (f g : Ω[Fin n] → ℝ), IsBoolValued f → IsBoolValued g →
        klDiv (realOutputJointMeasure f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀))
          (realOutputJointMeasure f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁)) ≤
        sSup ((fun k : ℕ ↦ binaryKL
          ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₀) k⟩
          ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₁) k⟩) ''
          Set.Icc 1 n)) := rfl

/-- Characterization of `InformationTheory.CorrelatedBooleanDivergenceConjecture`. -/
public lemma correlatedBooleanDivergenceConjecture_iff :
    CorrelatedBooleanDivergenceConjecture ↔
      ∀ (n : ℕ) (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
        (f g : Ω[Fin n] → ℝ), IsBoolValued f → IsBoolValued g →
          klDiv (realOutputJointMeasure f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀))
            (realOutputJointMeasure f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁)) ≤
          sSup ((fun k : ℕ ↦ binaryKL
            ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₀) k⟩
            ⟨(1 + ρ₁ ^ k) / 2,
              half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₁) k⟩) ''
            Set.Icc 1 n) := Iff.rfl

/-- Equivalence between `InformationTheory.CorrelatedBooleanDivergenceConjecture` over
`Fin n → Bool` and over all finite coordinate types `ι : Type u`. -/
public theorem correlatedBooleanDivergenceConjecture_iff_forall_fintype.{u} :
    CorrelatedBooleanDivergenceConjecture ↔
      ∀ {ι : Type u} [Fintype ι] (ρ₀ ρ₁ : ℝ)
        (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
        (f g : Ω[ι] → ℝ), IsBoolValued f → IsBoolValued g →
          klDiv (realOutputJointMeasure f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀))
            (realOutputJointMeasure f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁)) ≤
          sSup ((fun k : ℕ ↦ binaryKL
            ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₀) k⟩
            ⟨(1 + ρ₁ ^ k) / 2,
              half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₁) k⟩) ''
            Set.Icc 1 (Fintype.card ι)) := by
  refine ⟨fun h {ι} _ ρ₀ ρ₁ hρ₀ hρ₁ f g hf hg ↦ ?_, fun hall n ρ₀ ρ₁ hρ₀ hρ₁ f g hf hg ↦ ?_⟩
  · let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hb := h (Fintype.card ι) ρ₀ ρ₁ hρ₀ hρ₁ (fun x ↦ f (x ∘ e.symm))
      (fun y ↦ g (y ∘ e.symm)) ((isBoolValued_comp_equiv e f).mpr hf)
      ((isBoolValued_comp_equiv e g).mpr hg)
    rwa [realOutputJointMeasure_comp_equiv e f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀),
      realOutputJointMeasure_comp_equiv e f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁)] at hb
  · let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    have hb := hall ρ₀ ρ₁ hρ₀ hρ₁ (fun x ↦ f (x ∘ e.symm)) (fun y ↦ g (y ∘ e.symm))
      ((isBoolValued_comp_equiv e f).mpr hf) ((isBoolValued_comp_equiv e g).mpr hg)
    rw [realOutputJointMeasure_comp_equiv e f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀),
      realOutputJointMeasure_comp_equiv e f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁),
      Fintype.card_ulift, Fintype.card_fin] at hb
    exact hb

private lemma correlatedSourcePMF_fin_zero_eq (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    correlatedSourcePMF (Fin 0) ρ₀ hρ₀ = correlatedSourcePMF (Fin 0) ρ₁ hρ₁ := by
  ext p; rw [correlatedSourcePMF_apply, correlatedSourcePMF_apply, noiseKernel_def, noiseKernel_def]
  simp

/-- Unconditional verification of `InformationTheory.CorrelatedBooleanDivergenceConjecture` at
dimension $n = 0$. -/
public theorem correlatedBooleanDivergenceConjecture_zero
    (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (f g : Ω[Fin 0] → ℝ) :
    klDiv (realOutputJointMeasure f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀))
      (realOutputJointMeasure f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁)) ≤
    sSup ((fun k : ℕ ↦ binaryKL
      ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₀) k⟩
      ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₁) k⟩) ''
      Set.Icc 1 0) := by
  rw [realOutputJointMeasure_def, realOutputJointMeasure_def, correlatedSourceMeasure_def,
    correlatedSourceMeasure_def, correlatedSourcePMF_fin_zero_eq ρ₀ ρ₁
      (Set.Ioo_subset_Icc_self hρ₀) (Set.Ioo_subset_Icc_self hρ₁), klDiv_self]
  exact bot_le

private lemma klFun_convex_comb_bound (α x₁ x₂ p₁ p₂ q₁ q₀ : ℝ)
    (hx₁ : x₁ ∈ Set.Ici (0 : ℝ)) (hx₂ : x₂ ∈ Set.Ici (0 : ℝ))
    (hα0 : 0 ≤ α) (hα1 : 0 ≤ 1 - α) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hq₁_pos : 0 < q₁) (hq₁_eq : q₁ = α * p₁ + (1 - α) * p₂)
    (hcomb_eq : α * (p₁ * x₁) + (1 - α) * (p₂ * x₂) = q₀) :
    q₁ * klFun (q₀ / q₁) ≤ α * (p₁ * klFun x₁) + (1 - α) * (p₂ * klFun x₂) := by
  let w₁ : ℝ := α * p₁ / q₁; let w₂ : ℝ := (1 - α) * p₂ / q₁
  have hwsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; rw [← add_div, ← hq₁_eq, div_self hq₁_pos.ne']
  have hcomb : w₁ * x₁ + w₂ * x₂ = q₀ / q₁ := by
    dsimp [w₁, w₂]; field_simp [hq₁_pos.ne']; linarith [hcomb_eq]
  have hcvx := convexOn_klFun.2 hx₁ hx₂ (div_nonneg (mul_nonneg hα0 hp₁) hq₁_pos.le)
    (div_nonneg (mul_nonneg hα1 hp₂) hq₁_pos.le) hwsum
  simp only [smul_eq_mul] at hcvx; rw [hcomb] at hcvx
  have hmul := mul_le_mul_of_nonneg_left hcvx hq₁_pos.le
  have hlhs : q₁ * (w₁ * klFun x₁ + w₂ * klFun x₂) =
      α * (p₁ * klFun x₁) + (1 - α) * (p₂ * klFun x₂) := by
    dsimp [w₁, w₂]; field_simp [hq₁_pos.ne']
  linarith

private lemma binaryKL_convex_symm_le {u₀ u₁ c : ℝ}
    (hu₀ : u₀ ∈ Set.Ioo (-1 : ℝ) 1) (hu₁ : u₁ ∈ Set.Ioo (-1 : ℝ) 1) (hc : |c| ≤ 1)
    (hp₀ : (1 + u₀) / 2 ∈ unitInterval) (hp₁ : (1 + u₁) / 2 ∈ unitInterval)
    (hq₀ : (1 + u₀ * c) / 2 ∈ unitInterval) (hq₁ : (1 + u₁ * c) / 2 ∈ unitInterval) :
    binaryKL ⟨(1 + u₀ * c) / 2, hq₀⟩ ⟨(1 + u₁ * c) / 2, hq₁⟩ ≤
      binaryKL ⟨(1 + u₀) / 2, hp₀⟩ ⟨(1 + u₁) / 2, hp₁⟩ := by
  have hu₀c_abs : |u₀ * c| < 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hc (abs_nonneg u₀)).trans_lt
      (by simpa using abs_lt.mpr hu₀)
  have hu₁c_abs : |u₁ * c| < 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hc (abs_nonneg u₁)).trans_lt
      (by simpa using abs_lt.mpr hu₁)
  obtain ⟨hu₀c1, hu₀c2⟩ := abs_lt.mp hu₀c_abs
  obtain ⟨hu₁c1, hu₁c2⟩ := abs_lt.mp hu₁c_abs
  set p₀ : ℝ := (1 + u₀) / 2; set p₁ : ℝ := (1 + u₁) / 2
  set q₀ : ℝ := (1 + u₀ * c) / 2; set q₁ : ℝ := (1 + u₁ * c) / 2
  have hp₁_pos : 0 < p₁ := by dsimp [p₁]; linarith [hu₁.1]
  have hp₁_lt : p₁ < 1 := by dsimp [p₁]; linarith [hu₁.2]
  have hq₁_pos : 0 < q₁ := by dsimp [q₁]; linarith
  have hq₁_lt : q₁ < 1 := by dsimp [q₁]; linarith
  rw [binaryKL_of_pos_of_lt_one ⟨q₀, hq₀⟩ hq₁_pos hq₁_lt,
    binaryKL_of_pos_of_lt_one ⟨p₀, hp₀⟩ hp₁_pos hp₁_lt]
  refine ENNReal.ofReal_le_ofReal ?_
  let α : ℝ := (1 + c) / 2; obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  have hα0 : 0 ≤ α := by dsimp [α]; linarith
  have hα1 : 0 ≤ 1 - α := by dsimp [α]; linarith
  set x₁ : ℝ := p₀ / p₁; set x₂ : ℝ := (1 - p₀) / (1 - p₁)
  have hx₁ : x₁ ∈ Set.Ici (0 : ℝ) := div_nonneg (by dsimp [p₀]; linarith [hu₀.1]) hp₁_pos.le
  have hx₂ : x₂ ∈ Set.Ici (0 : ℝ) :=
    div_nonneg (by dsimp [p₀]; linarith [hu₀.2]) (sub_nonneg.mpr hp₁_lt.le)
  have h1mp₁_pos : 0 < 1 - p₁ := sub_pos.mpr hp₁_lt
  have h1mq₁_pos : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt
  have hc1 := klFun_convex_comb_bound α x₁ x₂ p₁ (1 - p₁) q₁ q₀ hx₁ hx₂ hα0 hα1 hp₁_pos.le
    h1mp₁_pos.le hq₁_pos (by dsimp [q₁, p₁, α]; ring)
    (by dsimp [x₁, x₂, q₀, p₀, α]; field_simp [hp₁_pos.ne', h1mp₁_pos.ne']; ring)
  have hc2 := klFun_convex_comb_bound α x₂ x₁ (1 - p₁) p₁ (1 - q₁) (1 - q₀) hx₂ hx₁ hα0 hα1
    h1mp₁_pos.le hp₁_pos.le h1mq₁_pos (by dsimp [q₁, p₁, α]; ring)
    (by dsimp [x₁, x₂, q₀, p₀, α]; field_simp [hp₁_pos.ne', h1mp₁_pos.ne']; ring)
  have hkl : ∀ a b : ℝ, b ≠ 0 → b * klFun (a / b) = a * Real.log (a / b) + b - a :=
    fun a b hb ↦ by rw [klFun_apply]; field_simp [hb]
  have hqs : q₁ * klFun (q₀ / q₁) + (1 - q₁) * klFun ((1 - q₀) / (1 - q₁)) =
      q₀ * Real.log (q₀ / q₁) + (1 - q₀) * Real.log ((1 - q₀) / (1 - q₁)) := by
    rw [hkl q₀ q₁ hq₁_pos.ne', hkl (1 - q₀) (1 - q₁) h1mq₁_pos.ne']; ring
  have hps : p₁ * klFun x₁ + (1 - p₁) * klFun x₂ =
      p₀ * Real.log (p₀ / p₁) + (1 - p₀) * Real.log ((1 - p₀) / (1 - p₁)) := by
    dsimp [x₁, x₂]; rw [hkl p₀ p₁ hp₁_pos.ne', hkl (1 - p₀) (1 - p₁) h1mp₁_pos.ne']; ring
  linarith

/-- Unconditional verification of `InformationTheory.CorrelatedBooleanDivergenceConjecture` for
every pair of level-$k$ Boolean-valued functions ($1 \le k \le |\iota|$). -/
public theorem correlatedBooleanDivergenceConjecture_of_isLevelK
    {ι : Type*} [Fintype ι] {k : ℕ} (hk : k ∈ Set.Icc 1 (Fintype.card ι))
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
    {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hfk : IsLevelK k f) (hgk : IsLevelK k g) :
    klDiv (realOutputJointMeasure f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀))
      (realOutputJointMeasure f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁)) ≤
    sSup ((fun j : ℕ ↦ binaryKL
      ⟨(1 + ρ₀ ^ j) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₀) j⟩
      ⟨(1 + ρ₁ ^ j) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₁) j⟩) ''
      Set.Icc 1 (Fintype.card ι)) := by
  have hk_pos : 0 < k := Nat.succ_le_iff.mp hk.1
  rw [klDiv_realOutputJointMeasure_eq_of_isLevelK hk_pos hf hg hfk hgk ρ₀ ρ₁
    (Set.Ioo_subset_Icc_self hρ₀) (Set.Ioo_subset_Icc_self hρ₁)]
  have hpow₀ : ρ₀ ^ k ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ₀) (abs_lt.mpr hρ₀) hk_pos.ne')
  have hpow₁ : ρ₁ ^ k ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ₁) (abs_lt.mpr hρ₁) hk_pos.ne')
  have hinner : |cubeInner f g| ≤ 1 := by
    have hcs := abs_cubeInner_le f g
    rwa [cubeInner_self_of_isBoolValued hf, cubeInner_self_of_isBoolValued hg,
      Real.sqrt_one, mul_one] at hcs
  exact (binaryKL_convex_symm_le hpow₀ hpow₁ hinner
    (half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₀) k)
    (half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₁) k) _ _).trans
    (le_sSup ⟨k, hk, rfl⟩)

/-- **Amari–Kobayashi Conjecture**: for all $n \in \mathbb{N}$, all $\rho \in (-1, 1)$, and all
Boolean-valued ($\pm 1$) functions $f, g : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$,
$I_{P^{(f, g)}}(\rho) \le \sup_{1 \le k \le n} \frac{k^2 \rho^{2(k - 1)}}{1 - \rho^{2k}}$. -/
@[expose] public def AmariKobayashiConjecture : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), ρ ∈ Set.Ioo (-1 : ℝ) 1 → ∀ (f g : Ω[Fin n] → ℝ),
    IsBoolValued f → IsBoolValued g → (fisherInfo (realOutputJointFamily f g) ρ).toReal ≤
      sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) '' Set.Icc 1 n)

/-- Definitional unfolding of `InformationTheory.AmariKobayashiConjecture`. -/
public lemma amariKobayashiConjecture_def : AmariKobayashiConjecture =
    (∀ (n : ℕ) (ρ : ℝ), ρ ∈ Set.Ioo (-1 : ℝ) 1 → ∀ (f g : Ω[Fin n] → ℝ),
      IsBoolValued f → IsBoolValued g → (fisherInfo (realOutputJointFamily f g) ρ).toReal ≤
        sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
          Set.Icc 1 n)) := rfl

/-- Characterization of `InformationTheory.AmariKobayashiConjecture`. -/
public lemma amariKobayashiConjecture_iff : AmariKobayashiConjecture ↔
    ∀ (n : ℕ) (ρ : ℝ), ρ ∈ Set.Ioo (-1 : ℝ) 1 → ∀ (f g : Ω[Fin n] → ℝ),
      IsBoolValued f → IsBoolValued g → (fisherInfo (realOutputJointFamily f g) ρ).toReal ≤
        sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
          Set.Icc 1 n) := Iff.rfl

/-- Equivalence between `InformationTheory.AmariKobayashiConjecture` over `Fin n → Bool` and over
all finite coordinate types `ι : Type u`. -/
public theorem amariKobayashiConjecture_iff_forall_fintype.{u} :
    AmariKobayashiConjecture ↔
      ∀ {ι : Type u} [Fintype ι] (ρ : ℝ), ρ ∈ Set.Ioo (-1 : ℝ) 1 → ∀ (f g : Ω[ι] → ℝ),
        IsBoolValued f → IsBoolValued g → (fisherInfo (realOutputJointFamily f g) ρ).toReal ≤
          sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
            Set.Icc 1 (Fintype.card ι)) := by
  refine ⟨fun h {ι} _ ρ hρ f g hf hg ↦ ?_, fun hall n ρ hρ f g hf hg ↦ ?_⟩
  · let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hb := h (Fintype.card ι) ρ hρ (fun x ↦ f (x ∘ e.symm)) (fun y ↦ g (y ∘ e.symm))
      ((isBoolValued_comp_equiv e f).mpr hf) ((isBoolValued_comp_equiv e g).mpr hg)
    rwa [realOutputJointFamily_comp_equiv e f g] at hb
  · let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    have hb := hall ρ hρ (fun x ↦ f (x ∘ e.symm)) (fun y ↦ g (y ∘ e.symm))
      ((isBoolValued_comp_equiv e f).mpr hf) ((isBoolValued_comp_equiv e g).mpr hg)
    rw [realOutputJointFamily_comp_equiv e f g, Fintype.card_ulift, Fintype.card_fin] at hb
    exact hb

private lemma realOutputJointFamily_fin_zero_const (f g : Ω[Fin 0] → ℝ) (r : ℝ) :
    realOutputJointFamily f g r = realOutputJointFamily f g 0 := by
  rw [realOutputJointFamily_def, realOutputJointFamily_def, realOutputJointMeasure_def,
    realOutputJointMeasure_def, correlatedSourceMeasure_def, correlatedSourceMeasure_def,
    correlatedSourcePMF_fin_zero_eq (clampCorr r) (clampCorr 0)
      (clampCorr_mem_Icc r) (clampCorr_mem_Icc 0)]

/-- Unconditional verification of `InformationTheory.AmariKobayashiConjecture` at dimension
$n = 0$. -/
public theorem amariKobayashiConjecture_zero (ρ : ℝ) (f g : Ω[Fin 0] → ℝ) :
    (fisherInfo (realOutputJointFamily f g) ρ).toReal ≤
      sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
        Set.Icc 1 0) := by
  rw [show realOutputJointFamily f g = fun _ ↦ realOutputJointFamily f g 0 from
    funext (realOutputJointFamily_fin_zero_const f g), fisherInfo_const, ENNReal.toReal_zero,
    show ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
      Set.Icc 1 0) = ∅ by simp, Real.sSup_empty]

private def fourCornerMeasure : Measure (ℝ × ℝ) :=
  Measure.dirac (1, 1) + Measure.dirac (1, -1) + Measure.dirac (-1, 1) + Measure.dirac (-1, -1)

private instance instIsFiniteMeasureFourCorner : IsFiniteMeasure fourCornerMeasure := by
  dsimp [fourCornerMeasure]; infer_instance

private lemma fourCornerMeasure_singleton (u v : Bool) : fourCornerMeasure {(σ u, σ v)} = 1 := by
  cases u <;> cases v <;> simp [fourCornerMeasure, boolSign_false, boolSign_true] <;> norm_num

private lemma integral_fourCornerMeasure (F : ℝ × ℝ → ℝ) :
    ∫ q, F q ∂fourCornerMeasure = ∑ u : Bool, ∑ v : Bool, F (σ u, σ v) := by
  have hi : ∀ q : ℝ × ℝ, Integrable F (Measure.dirac q) := fun _ ↦ integrable_dirac (by simp)
  dsimp [fourCornerMeasure]
  rw [integral_add_measure (((hi _).add_measure (hi _)).add_measure (hi _)) (hi _),
    integral_add_measure ((hi _).add_measure (hi _)) (hi _), integral_add_measure (hi _) (hi _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_singleton, boolSign_false, boolSign_true]; ring

private lemma realOutputJointFamily_ac_fourCorner {ι : Type*} [Fintype ι]
    {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g) (r : ℝ) :
    realOutputJointFamily f g r ≪ fourCornerMeasure := by
  rw [realOutputJointFamily_def, realOutputJointMeasure_eq_four_dirac hf hg]
  have hda : ∀ q : ℝ × ℝ, (q = (1, 1) ∨ q = (1, -1) ∨ q = (-1, 1) ∨ q = (-1, -1)) →
      Measure.dirac q ≪ fourCornerMeasure := fun q hq ↦
    Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ by
      have hle : Measure.dirac q s ≤ fourCornerMeasure s := by
        simp only [fourCornerMeasure, add_apply]; rcases hq with rfl | rfl | rfl | rfl
        · exact (le_self_add.trans le_self_add).trans le_self_add
        · exact (le_add_self.trans le_self_add).trans le_self_add
        · exact le_add_self.trans le_self_add
        · exact le_add_self
      exact le_antisymm (hle.trans hνs.le) bot_le
  exact (((((hda _ (Or.inl rfl)).smul_left _).add_left
    ((hda _ (Or.inr (Or.inl rfl))).smul_left _)).add_left
    ((hda _ (Or.inr (Or.inr (Or.inl rfl)))).smul_left _)).add_left
    ((hda _ (Or.inr (Or.inr (Or.inr rfl)))).smul_left _))

private lemma toReal_rnDeriv_realOutputJointFamily_fourCorner {ι : Type*} [Fintype ι]
    (f g : Ω[ι] → ℝ) (r : ℝ) (u v : Bool) :
    ((realOutputJointFamily f g r).rnDeriv fourCornerMeasure (σ u, σ v)).toReal =
      (realOutputJointFamily f g r).real {(σ u, σ v)} := by
  rw [Measure.rnDeriv_eq_measure_singleton_div
    (by rw [fourCornerMeasure_singleton u v]; exact one_ne_zero)
    (by rw [fourCornerMeasure_singleton u v]; exact ENNReal.one_ne_top),
    fourCornerMeasure_singleton u v, div_one, Measure.real]

private lemma cornerWeight_eq_zero_or_pos_and_hasDerivAt {ι : Type*} [Fintype ι]
    {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (u v : Bool) :
    (∀ r : ℝ, (realOutputJointFamily f g r).real {(σ u, σ v)} = 0) ∨
      (0 < (realOutputJointFamily f g ρ).real {(σ u, σ v)} ∧
        HasDerivAt (fun r : ℝ ↦ (realOutputJointFamily f g r).real {(σ u, σ v)})
          (σ u * σ v * (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty),
            (S.card : ℝ) * ρ ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S) / 4) ρ) := by
  by_cases hex : ∃ p : Ω[ι] × Ω[ι], f p.1 = σ u ∧ g p.2 = σ v
  · right; obtain ⟨p₀, hp₀1, hp₀2⟩ := hex
    have hpos : 0 < (realOutputJointFamily f g ρ).real {(σ u, σ v)} := by
      rw [realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hρ),
        realOutputJointMeasure_real_singleton]
      refine Finset.sum_pos' (fun p _ ↦ by
        split_ifs
        · exact mul_nonneg (by positivity)
            (noiseKernel_nonneg (abs_le.mpr (Set.Ioo_subset_Icc_self hρ)) p.1 p.2)
        · exact le_rfl) ⟨p₀, Finset.mem_univ p₀, ?_⟩
      rw [ite_eq_left ⟨hp₀1, hp₀2⟩,
        ← correlatedSourceMeasure_real_singleton ι ρ (Set.Ioo_subset_Icc_self hρ) p₀,
        correlatedSourceMeasure_def, Measure.real,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ENNReal.toReal_pos_iff]
      exact ⟨correlatedSourcePMF_pos_of_mem_Ioo ι hρ p₀,
        lt_top_iff_ne_top.mpr (PMF.apply_ne_top _ p₀)⟩
    let wpoly : ℝ → ℝ := fun r ↦ (if u then marginalNeg f else marginalPos f) *
      (if v then marginalNeg g else marginalPos g) +
      σ u * σ v * ((∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty),
        r ^ S.card * fourierCoeff f S * fourierCoeff g S) / 4)
    have hev : (fun r : ℝ ↦ (realOutputJointFamily f g r).real {(σ u, σ v)}) =ᶠ[𝓝 ρ] wpoly := by
      filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with r hr
      rw [realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hr),
        realOutputJointMeasure_real_singleton_boolSign hf hg r (Set.Ioo_subset_Icc_self hr) u v,
        crossCorrCoeff_eq_sum]
    refine ⟨hpos, HasDerivAt.congr_of_eventuallyEq ?_ hev⟩
    have hsd : HasDerivAt (fun r : ℝ ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty),
        r ^ S.card * fourierCoeff f S * fourierCoeff g S)
        (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty),
          (S.card : ℝ) * ρ ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S) ρ :=
      HasDerivAt.fun_sum fun S _ ↦ by
        simpa [mul_assoc] using
          ((hasDerivAt_pow S.card ρ).mul_const (fourierCoeff f S)).mul_const (fourierCoeff g S)
    exact ((hasDerivAt_const ρ ((if u then marginalNeg f else marginalPos f) *
      (if v then marginalNeg g else marginalPos g))).add
      ((hsd.div_const 4).const_mul (σ u * σ v))).congr_deriv (by ring)
  · left; intro r; rw [realOutputJointFamily_def, realOutputJointMeasure_real_singleton]
    exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun h ↦ hex ⟨p, h⟩

private lemma corner_dqmRemainderSq_tendsto (w : ℝ → ℝ) (ρ uVal : ℝ)
    (hcase : (∀ r : ℝ, w r = 0) ∨ (0 < w ρ ∧ HasDerivAt w (uVal * w ρ) ρ)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 * (√(w (ρ + h)) - √(w ρ) - (h / 2) * uVal * √(w ρ)) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  rcases hcase with hzero | ⟨hpos, hderiv⟩
  · simp_rw [show ∀ h : ℝ, h⁻¹ ^ 2 * (√(w (ρ + h)) - √(w ρ) - (h / 2) * uVal * √(w ρ)) ^ 2 = 0
      from fun h ↦ by simp [hzero (ρ + h), hzero ρ]]; exact tendsto_const_nhds
  · have hsd : HasDerivAt (fun r : ℝ ↦ √(w r)) ((uVal / 2) * √(w ρ)) ρ := by
      have hs := hderiv.sqrt hpos.ne'
      rwa [show (uVal * w ρ) / (2 * √(w ρ)) = (uVal / 2) * √(w ρ) by
        field_simp [(Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]] at hs
    have hsub : Tendsto (fun h : ℝ ↦
        h⁻¹ • (√(w (ρ + h)) - √(w ρ)) - (uVal / 2) * √(w ρ)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [sub_self] using hsd.tendsto_slope_zero.sub
        (tendsto_const_nhds (x := (uVal / 2) * √(w ρ)))
    have hlim1 : Tendsto (fun h : ℝ ↦
        h⁻¹ * (√(w (ρ + h)) - √(w ρ) - (h / 2) * uVal * √(w ρ))) (𝓝[≠] 0) (𝓝 0) := by
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : h ≠ 0 := hh; rw [smul_eq_mul]; field_simp [hh0]
    have hlim2 := hlim1.pow 2; rw [zero_pow two_ne_zero] at hlim2
    exact hlim2.congr' (Eventually.of_forall fun h ↦ by ring)

private def cornerStepFun (uVal : Bool → Bool → ℝ) : ℝ × ℝ → ℝ := fun q ↦
  if q.1 < 0 then (if q.2 < 0 then uVal true true else uVal true false)
  else (if q.2 < 0 then uVal false true else uVal false false)

private lemma measurable_cornerStepFun (uVal : Bool → Bool → ℝ) :
    Measurable (cornerStepFun uVal) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    (Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      measurable_const measurable_const)
    (Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      measurable_const measurable_const)

/-- General score and Fisher information identity for `BooleanFunction.realOutputJointFamily` on
$(-1, 1)$ for Boolean-valued ($\pm 1$) functions. -/
public theorem hasScoreAt_and_toReal_fisherInfo_realOutputJointFamily
    {ι : Type*} [Fintype ι] {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ u : Lp ℝ 2 (realOutputJointFamily f g ρ), HasScoreAt (realOutputJointFamily f g) ρ u ∧
      (fisherInfo (realOutputJointFamily f g) ρ).toReal = ∑ a : Bool, ∑ b : Bool,
        if 0 < (realOutputJointFamily f g ρ).real {(σ a, σ b)} then
          (σ a * σ b * (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty),
            (S.card : ℝ) * ρ ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S) / 4) ^ 2 /
            (realOutputJointFamily f g ρ).real {(σ a, σ b)}
        else 0 := by
  let cDeriv : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty),
    (S.card : ℝ) * ρ ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S
  let uVal : Bool → Bool → ℝ := fun a b ↦
    if 0 < (realOutputJointFamily f g ρ).real {(σ a, σ b)} then
      (σ a * σ b * cDeriv / 4) / (realOutputJointFamily f g ρ).real {(σ a, σ b)} else 0
  have hu_memLp : MemLp (cornerStepFun uVal) 2 (realOutputJointFamily f g ρ) :=
    MemLp.of_bound (measurable_cornerStepFun uVal).aestronglyMeasurable
      (|uVal true true| + |uVal true false| + |uVal false true| + |uVal false false|)
      (ae_of_all _ fun q ↦ by
        dsimp [cornerStepFun]; split_ifs <;> linarith [abs_nonneg (uVal true true),
          abs_nonneg (uVal true false), abs_nonneg (uVal false true),
        abs_nonneg (uVal false false)])
  let uLp : Lp ℝ 2 (realOutputJointFamily f g ρ) := hu_memLp.toLp (cornerStepFun uVal)
  have hu_corner : ∀ a b : Bool, (realOutputJointFamily f g ρ).real {(σ a, σ b)} ≠ 0 →
      uLp (σ a, σ b) = uVal a b := fun a b hne ↦ by
    have heq : uLp (σ a, σ b) = cornerStepFun uVal (σ a, σ b) := by
      by_contra h; simp [Measure.real, measure_mono_null (Set.singleton_subset_iff.mpr h)
        hu_memLp.coeFn_toLp] at hne
    rw [heq]; rcases a <;> rcases b <;> simp only [boolSign_false, boolSign_true] <;>
      dsimp only [cornerStepFun] <;> split_ifs <;> first | rfl | (exfalso; linarith)
  have hscore : HasScoreAt (realOutputJointFamily f g) ρ uLp := by
    refine ⟨instIsProbabilityMeasureRealOutputJointFamily f g ρ,
      Eventually.of_forall fun h ↦ instIsProbabilityMeasureRealOutputJointFamily f g (ρ + h), ?_⟩
    have hrem : ∀ h : ℝ, h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (realOutputJointFamily f g ρ)
        (realOutputJointFamily f g (ρ + h)) h uLp = ∑ a : Bool, ∑ b : Bool, h⁻¹ ^ 2 *
          (√((realOutputJointFamily f g (ρ + h)).real {(σ a, σ b)}) -
          √((realOutputJointFamily f g ρ).real {(σ a, σ b)}) -
          (h / 2) * uVal a b * √((realOutputJointFamily f g ρ).real {(σ a, σ b)})) ^ 2 := fun h ↦ by
      rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac
        (realOutputJointFamily_ac_fourCorner hf hg ρ)
        (realOutputJointFamily_ac_fourCorner hf hg (ρ + h)) h uLp,
        integral_fourCornerMeasure, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [toReal_rnDeriv_realOutputJointFamily_fourCorner,
        toReal_rnDeriv_realOutputJointFamily_fourCorner]
      by_cases h0 : (realOutputJointFamily f g ρ).real {(σ a, σ b)} = 0
      · simp [h0]
      · rw [hu_corner a b h0]
    simp_rw [hrem]
    have hcl : ∀ a b : Bool, Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 *
        (√((realOutputJointFamily f g (ρ + h)).real {(σ a, σ b)}) -
          √((realOutputJointFamily f g ρ).real {(σ a, σ b)}) -
          (h / 2) * uVal a b * √((realOutputJointFamily f g ρ).real {(σ a, σ b)})) ^ 2)
        (𝓝[≠] 0) (𝓝 0) := fun a b ↦ corner_dqmRemainderSq_tendsto
      (fun r : ℝ ↦ (realOutputJointFamily f g r).real {(σ a, σ b)}) ρ (uVal a b) (by
        rcases cornerWeight_eq_zero_or_pos_and_hasDerivAt hf hg hρ a b with hz | ⟨hp, hd⟩
        · exact Or.inl hz
        · refine Or.inr ⟨hp, ?_⟩
          have hm : uVal a b * (realOutputJointFamily f g ρ).real {(σ a, σ b)} =
              σ a * σ b * cDeriv / 4 := by
            dsimp [uVal]; rw [ite_eq_left hp]; exact div_mul_cancel₀ _ hp.ne'
          rwa [hm])
    simp only [Fintype.sum_bool]; simpa only [add_zero] using
      ((hcl true true).add (hcl true false)).add ((hcl false true).add (hcl false false))
  refine ⟨uLp, hscore, ?_⟩; rw [hscore.toReal_fisherInfo_eq_integral_sq]
  have hfam := realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hρ)
  have hint : (∫ x, uLp x ^ 2 ∂(realOutputJointFamily f g ρ)) = ∑ a : Bool, ∑ b : Bool,
      (realOutputJointFamily f g ρ).real {(σ a, σ b)} * uLp (σ a, σ b) ^ 2 := by
    have hm : ∀ μ ν : Measure (ℝ × ℝ), μ = ν → ∫ x, uLp x ^ 2 ∂μ = ∫ x, uLp x ^ 2 ∂ν :=
      fun _ _ h ↦ h ▸ rfl
    rw [hm _ _ hfam,
      integral_realOutputJointMeasure_of_boolValued hf hg ρ (Set.Ioo_subset_Icc_self hρ) _]
    simp_rw [hfam]
  rw [hint]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hp : 0 < (realOutputJointFamily f g ρ).real {(σ a, σ b)}
  · rw [ite_eq_left hp, hu_corner a b hp.ne']; dsimp [uVal]; rw [ite_eq_left hp]
    field_simp [hp.ne']; dsimp [cDeriv]
  · rw [ite_eq_right hp, le_antisymm (not_lt.mp hp) measureReal_nonneg, zero_mul]

/-- Exact Fisher information formula for unbiased Boolean-valued functions $f, g$ when
$|\langle f, T_\rho g \rangle| < 1$. -/
public theorem toReal_fisherInfo_realOutputJointFamily_of_unbiased
    {ι : Type*} [Fintype ι] {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hcorr : |cubeInner f (noiseOp ρ g)| < 1) :
    (fisherInfo (realOutputJointFamily f g) ρ).toReal =
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty),
        (S.card : ℝ) * ρ ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S) ^ 2 /
        (1 - cubeInner f (noiseOp ρ g) ^ 2) := by
  obtain ⟨_, _, hfi⟩ := hasScoreAt_and_toReal_fisherInfo_realOutputJointFamily hf hg hρ
  rw [hfi]
  have hcorner : ∀ a b : Bool, (realOutputJointFamily f g ρ).real {(σ a, σ b)} =
      (1 + σ a * σ b * cubeInner f (noiseOp ρ g)) / 4 := fun a b ↦ by
    rw [realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hρ),
      realOutputJointMeasure_real_singleton_of_unbiased hf hg hf0 hg0 ρ
        (Set.Ioo_subset_Icc_self hρ) a b]
  have hpos : ∀ a b : Bool, 0 < (realOutputJointFamily f g ρ).real {(σ a, σ b)} := fun a b ↦ by
    rw [hcorner a b]; obtain ⟨hc1, hc2⟩ := abs_lt.mp hcorr
    rcases boolSign_eq_one_or_neg_one a with ha | ha <;>
      rcases boolSign_eq_one_or_neg_one b with hb | hb <;> rw [ha, hb] <;> linarith
  simp_rw [ite_eq_left (hpos _ _), hcorner, Fintype.sum_bool, boolSign_false, boolSign_true,
    mul_one, mul_neg, neg_mul, one_mul, ← sub_eq_add_neg]
  generalize cubeInner f (noiseOp ρ g) = c at hcorr ⊢
  generalize (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty),
    (S.card : ℝ) * ρ ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S) = d
  obtain ⟨hc1, hc2⟩ := abs_lt.mp hcorr
  have hp1 : 0 < 1 + c := by linarith
  have hm1 : 0 < 1 - c := by linarith
  have h1c2 : 1 - c ^ 2 ≠ 0 := by nlinarith
  field_simp [hp1.ne', hm1.ne', h1c2]; ring

/-- Exact Fisher information formula for level-$k$ Boolean-valued functions ($k > 0$) on
$(-1, 1)$. -/
public theorem toReal_fisherInfo_realOutputJointFamily_of_isLevelK
    {ι : Type*} [Fintype ι] {k : ℕ} (hk : 0 < k)
    {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hfk : IsLevelK k f) (hgk : IsLevelK k g) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (fisherInfo (realOutputJointFamily f g) ρ).toReal =
      (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) * cubeInner f g ^ 2 /
        (1 - ρ ^ (2 * k) * cubeInner f g ^ 2) := by
  classical
  have hinner : |cubeInner f g| ≤ 1 := by
    have hcs := abs_cubeInner_le f g
    rwa [cubeInner_self_of_isBoolValued hf, cubeInner_self_of_isBoolValued hg,
      Real.sqrt_one, mul_one] at hcs
  have hpow : |ρ ^ k| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ) (abs_lt.mpr hρ) hk.ne'
  have hcorr : |cubeInner f (noiseOp ρ g)| < 1 := by
    rw [hgk.noiseOp_eq_of_pos hk ρ, cubeInner_smul_right, abs_mul]
    exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)).trans_lt (by simpa using hpow)
  rw [toReal_fisherInfo_realOutputJointFamily_of_unbiased hf hg
    (hfk.fourierCoeff_empty_of_pos hk) (hgk.fourierCoeff_empty_of_pos hk) hρ hcorr]
  have hsum : (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty),
      (S.card : ℝ) * ρ ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S) =
      (k : ℝ) * ρ ^ (k - 1) * cubeInner f g := by
    have ht : ∀ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty),
        (S.card : ℝ) * ρ ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S =
          (k : ℝ) * ρ ^ (k - 1) * (fourierCoeff f S * fourierCoeff g S) := fun S _ ↦ by
      by_cases hS : S.card = k <;> [rw [hS]; rw [hfk S hS]] <;> ring
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, plancherel,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι)),
      hfk.fourierCoeff_empty_of_pos hk, zero_mul, zero_add]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext S; simp [Finset.ne_empty_iff_nonempty]
  rw [hsum, hgk.noiseOp_eq_of_pos hk ρ, cubeInner_smul_right,
    show ((k : ℝ) * ρ ^ (k - 1) * cubeInner f g) ^ 2 =
      (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) * cubeInner f g ^ 2 by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (k - 1) 2],
    show (ρ ^ k * cubeInner f g) ^ 2 = ρ ^ (2 * k) * cubeInner f g ^ 2 by
      rw [mul_pow, ← pow_mul, mul_comm k 2]]

/-- Unconditional verification of `InformationTheory.AmariKobayashiConjecture` for every pair of
level-$k$ Boolean-valued functions ($1 \le k \le |\iota|$). -/
public theorem amariKobayashiConjecture_of_isLevelK
    {ι : Type*} [Fintype ι] {k : ℕ} (hk : k ∈ Set.Icc 1 (Fintype.card ι))
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {f g : Ω[ι] → ℝ} (hf : IsBoolValued f)
    (hg : IsBoolValued g) (hfk : IsLevelK k f) (hgk : IsLevelK k g) :
    (fisherInfo (realOutputJointFamily f g) ρ).toReal ≤
      sSup ((fun j : ℕ ↦ (j : ℝ) ^ 2 * ρ ^ (2 * (j - 1)) / (1 - ρ ^ (2 * j))) ''
        Set.Icc 1 (Fintype.card ι)) := by
  have hk_pos : 0 < k := Nat.succ_le_iff.mp hk.1
  rw [toReal_fisherInfo_realOutputJointFamily_of_isLevelK hk_pos hf hg hfk hgk hρ]
  have hinner_sq : cubeInner f g ^ 2 ≤ 1 := by
    have hcs := abs_cubeInner_le f g
    rw [cubeInner_self_of_isBoolValued hf, cubeInner_self_of_isBoolValued hg,
      Real.sqrt_one, mul_one, abs_le] at hcs
    nlinarith [hcs.1, hcs.2]
  have hpow_lt : ρ ^ (2 * k) < 1 := (abs_lt.mp (by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ) (abs_lt.mpr hρ) (by omega))).2
  have hden1 : 0 < 1 - ρ ^ (2 * k) * cubeInner f g ^ 2 :=
    sub_pos.mpr ((mul_le_of_le_one_right (by rw [pow_mul]; positivity) hinner_sq).trans_lt hpow_lt)
  have hden2 : 0 < 1 - ρ ^ (2 * k) := sub_pos.mpr hpow_lt
  have hnum_nn : 0 ≤ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) := by rw [pow_mul]; positivity
  have hfrac_le : (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) * cubeInner f g ^ 2 /
      (1 - ρ ^ (2 * k) * cubeInner f g ^ 2) ≤
      (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k)) := by
    rw [div_le_div_iff₀ hden1 hden2]
    have hcore : cubeInner f g ^ 2 * (1 - ρ ^ (2 * k)) ≤
        1 - ρ ^ (2 * k) * cubeInner f g ^ 2 := by linarith
    calc (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) * cubeInner f g ^ 2 * (1 - ρ ^ (2 * k))
        = ((k : ℝ) ^ 2 * ρ ^ (2 * (k - 1))) * (cubeInner f g ^ 2 * (1 - ρ ^ (2 * k))) := by ring
      _ ≤ ((k : ℝ) ^ 2 * ρ ^ (2 * (k - 1))) * (1 - ρ ^ (2 * k) * cubeInner f g ^ 2) :=
          mul_le_mul_of_nonneg_left hcore hnum_nn
      _ = (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) * (1 - ρ ^ (2 * k) * cubeInner f g ^ 2) := by ring
  exact hfrac_le.trans (le_csSup ((Set.finite_Icc 1 (Fintype.card ι)).image _).bddAbove
    ⟨k, hk, rfl⟩)

end InformationTheory

/-! ### Non-Vacuous Benchmark Witnesses on Concrete Hypercubes -/

namespace BooleanFunction

section Benchmarks

open InformationTheory
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-- Helper membership proof that $(1 + \rho)/2 \in [0, 1]$ for $\rho \in [-1, 1]$. -/
public lemma half_one_add_mem_unitInterval {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (1 + ρ) / 2 ∈ unitInterval := by simpa using half_one_add_pow_mem_unitInterval hρ 1

private lemma sum_correlatedSourcePMF_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (x : Ω[ι]) :
    (@Finset.univ Ω[ι] Pi.instFintype).sum (fun y ↦ correlatedSourcePMF ι ρ hρ (x, y)) =
      ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  simp_rw [correlatedSourcePMF_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (s := @Finset.univ Ω[ι] Pi.instFintype) fun y _ ↦
      mul_nonneg (by positivity) (noiseKernel_nonneg (abs_le.mpr hρ) x y),
    ← Finset.mul_sum, BooleanFunction.sum_noiseKernel_right', mul_one]

private lemma sum_correlatedSourcePMF_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (y : Ω[ι]) :
    (@Finset.univ Ω[ι] Pi.instFintype).sum (fun x ↦ correlatedSourcePMF ι ρ hρ (x, y)) =
      ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  simp_rw [correlatedSourcePMF_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (s := @Finset.univ Ω[ι] Pi.instFintype) fun x _ ↦
      mul_nonneg (by positivity) (noiseKernel_nonneg (abs_le.mpr hρ) x y),
    ← Finset.mul_sum, BooleanFunction.sum_noiseKernel_left', mul_one]

private lemma realOutputJointFamily_const_of_isConst {ι : Type*} [Fintype ι]
    {f g : Ω[ι] → ℝ} (hconst : (∃ c : ℝ, f = fun _ ↦ c) ∨ (∃ d : ℝ, g = fun _ ↦ d))
    (r : ℝ) : realOutputJointFamily f g r = realOutputJointFamily f g 0 := by
  classical
  ext s hs
  rw [realOutputJointFamily_def, realOutputJointFamily_def, realOutputJointMeasure_def,
    realOutputJointMeasure_def, Measure.map_apply (measurable_of_finite _) hs,
    Measure.map_apply (measurable_of_finite _) hs, correlatedSourceMeasure_def,
    correlatedSourceMeasure_def, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
  have hsub : ∀ ρ (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1),
      (∑ p : Ω[ι] × Ω[ι], (Prod.map f g ⁻¹' s).indicator (correlatedSourcePMF ι ρ hρ) p) =
        ∑ x : Ω[ι], ∑ y : Ω[ι], if (f x, g y) ∈ s then correlatedSourcePMF ι ρ hρ (x, y) else 0 :=
    fun ρ hρ ↦ by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Set.indicator_apply, Set.mem_preimage, Prod.map_apply]
  rw [hsub (clampCorr r) (clampCorr_mem_Icc r), hsub (clampCorr 0) (clampCorr_mem_Icc 0)]
  rcases hconst with ⟨c, rfl⟩ | ⟨d, rfl⟩
  · rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : (c, g y) ∈ s
    · simp only [hy, ↓reduceIte,
        sum_correlatedSourcePMF_snd (clampCorr r) (clampCorr_mem_Icc r) y,
        sum_correlatedSourcePMF_snd (clampCorr 0) (clampCorr_mem_Icc 0) y]
    · simp [hy]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : (f x, d) ∈ s
    · simp only [hx, ↓reduceIte,
        sum_correlatedSourcePMF_fst (clampCorr r) (clampCorr_mem_Icc r) x,
        sum_correlatedSourcePMF_fst (clampCorr 0) (clampCorr_mem_Icc 0) x]
    · simp [hx]

private lemma fin_one_const_or_isLevelK {f : Ω[Fin 1] → ℝ} (hf : IsBoolValued f) :
    (∃ c : ℝ, f = fun _ ↦ c) ∨ IsLevelK 1 f := by
  have hdeg : HasFourierDegreeLE 1 f := fun S hS ↦
    absurd ((Finset.card_le_univ S).trans_eq (Fintype.card_fin 1)) (not_le_of_gt hS)
  rcases isSignedDictatorOrConst_iff.mp
      (isBoolValued_and_hasFourierDegreeLE_one_iff.mp ⟨hf, hdeg⟩) with
    rfl | rfl | ⟨i, hi⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨-1, rfl⟩
  · exact Or.inr (isBoolValued_and_isLevelK_one_iff.mpr (isSignedDictator_iff.mpr ⟨i, hi⟩)).2

/-- Unconditional verification of `InformationTheory.CorrelatedBooleanDivergenceConjecture` for
all $n \le 1$. -/
public theorem correlatedBooleanDivergenceConjecture_of_le_one {n : ℕ} (hn : n ≤ 1) (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (f g : Ω[Fin n] → ℝ) (hf : IsBoolValued f) (hg : IsBoolValued g) :
    klDiv (realOutputJointMeasure f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀))
      (realOutputJointMeasure f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁)) ≤
    sSup ((fun k : ℕ ↦ binaryKL
      ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₀) k⟩
      ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₁) k⟩) ''
      Set.Icc 1 n) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact correlatedBooleanDivergenceConjecture_zero ρ₀ ρ₁ hρ₀ hρ₁ f g
  · have hcc : (∃ c : ℝ, f = fun _ ↦ c) ∨ (∃ d : ℝ, g = fun _ ↦ d) →
        klDiv (realOutputJointMeasure f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀))
          (realOutputJointMeasure f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁)) ≤
        sSup ((fun k : ℕ ↦ binaryKL
          ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₀) k⟩
          ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₁) k⟩) ''
          Set.Icc 1 1) := fun hc ↦ by
      have h0 := realOutputJointFamily_const_of_isConst hc ρ₀
      have h1 := realOutputJointFamily_const_of_isConst hc ρ₁
      rw [realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hρ₀)] at h0
      rw [realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hρ₁)] at h1
      rw [h0, ← h1, klDiv_self]; exact bot_le
    rcases fin_one_const_or_isLevelK hf with hc | hf1
    · exact hcc (Or.inl hc)
    · rcases fin_one_const_or_isLevelK hg with hd | hg1
      · exact hcc (Or.inr hd)
      · simpa using correlatedBooleanDivergenceConjecture_of_isLevelK (ι := Fin 1)
          (k := 1) ⟨le_rfl, le_rfl⟩ hρ₀ hρ₁ hf hg hf1 hg1

/-- Unconditional verification of `InformationTheory.AmariKobayashiConjecture` for all $n \le 1$. -/
public theorem amariKobayashiConjecture_of_le_one {n : ℕ} (hn : n ≤ 1) (ρ : ℝ)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (f g : Ω[Fin n] → ℝ) (hf : IsBoolValued f)
    (hg : IsBoolValued g) : (fisherInfo (realOutputJointFamily f g) ρ).toReal ≤
      sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
        Set.Icc 1 n) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact amariKobayashiConjecture_zero ρ f g
  · have hcc : (∃ c : ℝ, f = fun _ ↦ c) ∨ (∃ d : ℝ, g = fun _ ↦ d) →
        (fisherInfo (realOutputJointFamily f g) ρ).toReal ≤
          sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
            Set.Icc 1 1) := fun hc ↦ by
      have hfam : realOutputJointFamily f g = fun _ ↦ realOutputJointFamily f g 0 :=
        funext (realOutputJointFamily_const_of_isConst hc)
      rw [hfam, fisherInfo_const, ENNReal.toReal_zero]
      have hsq : ρ ^ 2 < 1 := (abs_lt.mp (by
        rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ) (abs_lt.mpr hρ) two_ne_zero)).2
      exact (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (1 - ρ ^ 2)).trans
        (le_csSup ((Set.finite_Icc 1 1).image _).bddAbove ⟨1, ⟨le_rfl, le_rfl⟩, by simp⟩)
    rcases fin_one_const_or_isLevelK hf with hc | hf1
    · exact hcc (Or.inl hc)
    · rcases fin_one_const_or_isLevelK hg with hd | hg1
      · exact hcc (Or.inr hd)
      · simpa using amariKobayashiConjecture_of_isLevelK (ι := Fin 1)
          (k := 1) ⟨le_rfl, le_rfl⟩ hρ hf hg hf1 hg1

/-- Exact divergence and Fisher information attainment on the coordinate dictator
$d(x) = \sigma(x_0)$ on $\mathrm{Fin}\,(n + 1) \to \mathrm{Bool}$. -/
public theorem dictator_benchmark (n : ℕ) (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    let d : Ω[Fin (n + 1)] → ℝ := fun x ↦ σ (x 0)
    IsBoolValued d ∧ IsLevelK 1 d ∧
      klDiv (realOutputJointMeasure d d ρ₀ (Set.Ioo_subset_Icc_self hρ₀))
        (realOutputJointMeasure d d ρ₁ (Set.Ioo_subset_Icc_self hρ₁)) =
        binaryKL ⟨(1 + ρ₀) / 2, half_one_add_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₀)⟩
          ⟨(1 + ρ₁) / 2, half_one_add_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₁)⟩ ∧
      (fisherInfo (realOutputJointFamily d d) ρ₀).toReal = 1 / (1 - ρ₀ ^ 2) := by
  intro d
  have hd : IsBoolValued (fun x : Ω[Fin (n + 1)] ↦ σ (x 0)) ∧
      IsLevelK 1 (fun x : Ω[Fin (n + 1)] ↦ σ (x 0)) :=
    isBoolValued_and_isLevelK_one_iff.mpr (isSignedDictator_iff.mpr ⟨(0 : Fin (n + 1)), Or.inl rfl⟩)
  refine ⟨hd.1, hd.2, ?_, ?_⟩
  · rw [klDiv_realOutputJointMeasure_eq_of_isLevelK Nat.one_pos hd.1 hd.1 hd.2 hd.2 ρ₀ ρ₁
      (Set.Ioo_subset_Icc_self hρ₀) (Set.Ioo_subset_Icc_self hρ₁)]
    congr 1 <;> apply Subtype.ext <;> simp [cubeInner_self_of_isBoolValued hd.1]
  · rw [toReal_fisherInfo_realOutputJointFamily_of_isLevelK Nat.one_pos hd.1 hd.1 hd.2 hd.2 hρ₀,
      cubeInner_self_of_isBoolValued hd.1]; simp

/-- Exact divergence and Fisher information attainment on any nonempty Walsh character $\chi_S$. -/
public theorem walshChar_benchmark {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    klDiv (realOutputJointMeasure (walshChar S) (walshChar S) ρ₀ (Set.Ioo_subset_Icc_self hρ₀))
      (realOutputJointMeasure (walshChar S) (walshChar S) ρ₁ (Set.Ioo_subset_Icc_self hρ₁)) =
      binaryKL ⟨(1 + ρ₀ ^ S.card) / 2,
          half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₀) S.card⟩
        ⟨(1 + ρ₁ ^ S.card) / 2,
          half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₁) S.card⟩ ∧
    (fisherInfo (realOutputJointFamily (walshChar S) (walshChar S)) ρ₀).toReal =
      (S.card : ℝ) ^ 2 * ρ₀ ^ (2 * (S.card - 1)) / (1 - ρ₀ ^ (2 * S.card)) := by
  have hb := walshChar_eq_one_or_neg_one S; have hl := isLevelK_walshChar S
  refine ⟨?_, ?_⟩
  · rw [klDiv_realOutputJointMeasure_eq_of_isLevelK hS.card_pos hb hb hl hl ρ₀ ρ₁
      (Set.Ioo_subset_Icc_self hρ₀) (Set.Ioo_subset_Icc_self hρ₁)]
    congr 1 <;> apply Subtype.ext <;> simp [cubeInner_self_of_isBoolValued hb]
  · rw [toReal_fisherInfo_realOutputJointFamily_of_isLevelK hS.card_pos hb hb hl hl hρ₀,
      cubeInner_self_of_isBoolValued hb]; simp

/-- On $\mathrm{Fin}\,2$, full parity $\chi_{\mathrm{univ}}$ ($k = 2$) strictly exceeds dictator
($k = 1$) Fisher information at $\rho = 3/4$. -/
public theorem fin_two_parity_fisherInfo_gt_dictator :
    let p : Ω[Fin 2] → ℝ := walshChar Finset.univ
    let d : Ω[Fin 2] → ℝ := fun x ↦ σ (x 0)
    (fisherInfo (realOutputJointFamily d d) (3 / 4 : ℝ)).toReal <
      (fisherInfo (realOutputJointFamily p p) (3 / 4 : ℝ)).toReal := by
  intro p d; have hρ : (3 / 4 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  obtain ⟨_, _, _, hd⟩ := dictator_benchmark 1 (3 / 4 : ℝ) (3 / 4 : ℝ) hρ hρ
  obtain ⟨_, hp⟩ := walshChar_benchmark (n := 2) (S := Finset.univ)
    ⟨0, Finset.mem_univ 0⟩ (3 / 4 : ℝ) (3 / 4 : ℝ) hρ hρ
  have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := Finset.card_fin 2
  rw [hd]; rw [hcard] at hp; rw [hp]; norm_num

/-- Non-character level-$2$ benchmark on $\mathrm{Fin}\,4$: `BooleanFunction.nonParityLevelTwo`. -/
public theorem nonParityLevelTwo_benchmark (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    klDiv (realOutputJointMeasure nonParityLevelTwo nonParityLevelTwo ρ₀
        (Set.Ioo_subset_Icc_self hρ₀))
      (realOutputJointMeasure nonParityLevelTwo nonParityLevelTwo ρ₁
        (Set.Ioo_subset_Icc_self hρ₁)) =
      binaryKL ⟨(1 + ρ₀ ^ 2) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₀) 2⟩
        ⟨(1 + ρ₁ ^ 2) / 2, half_one_add_pow_mem_unitInterval (Set.Ioo_subset_Icc_self hρ₁) 2⟩ ∧
    (fisherInfo (realOutputJointFamily nonParityLevelTwo nonParityLevelTwo) ρ₀).toReal =
      4 * ρ₀ ^ 2 / (1 - ρ₀ ^ 4) ∧
    (fisherInfo (realOutputJointFamily nonParityLevelTwo nonParityLevelTwo) ρ₀).toReal ≤
      sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ₀ ^ (2 * (k - 1)) / (1 - ρ₀ ^ (2 * k))) ''
        Set.Icc 1 4) := by
  have hi : cubeInner nonParityLevelTwo nonParityLevelTwo = 1 :=
    cubeInner_self_of_isBoolValued isBoolValued_nonParityLevelTwo
  refine ⟨?_, ?_, ?_⟩
  · rw [klDiv_realOutputJointMeasure_eq_of_isLevelK (by decide : 0 < 2)
      isBoolValued_nonParityLevelTwo isBoolValued_nonParityLevelTwo
      isLevelK_two_nonParityLevelTwo isLevelK_two_nonParityLevelTwo
      ρ₀ ρ₁ (Set.Ioo_subset_Icc_self hρ₀) (Set.Ioo_subset_Icc_self hρ₁)]
    congr 1 <;> apply Subtype.ext <;> simp [hi]
  · rw [toReal_fisherInfo_realOutputJointFamily_of_isLevelK (by decide : 0 < 2)
      isBoolValued_nonParityLevelTwo isBoolValued_nonParityLevelTwo
      isLevelK_two_nonParityLevelTwo isLevelK_two_nonParityLevelTwo hρ₀, hi]; norm_num
  · simpa using amariKobayashiConjecture_of_isLevelK (ι := Fin 4) (k := 2)
      (by decide : 2 ∈ Set.Icc 1 4) hρ₀
      isBoolValued_nonParityLevelTwo isBoolValued_nonParityLevelTwo
      isLevelK_two_nonParityLevelTwo isLevelK_two_nonParityLevelTwo

end Benchmarks

end BooleanFunction
