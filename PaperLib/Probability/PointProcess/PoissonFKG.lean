module

public import PaperLib.Probability.Independence.PositiveAssociation
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Order.UpperLower.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# The Harris–FKG Correlation Inequality for Poisson Point Processes

This module proves the Harris–FKG positive-association inequality (Last and Penrose, *Lectures on
the Poisson Process*, Cambridge University Press, 2017; Janson 1984) for general $\sigma$-finite
Poisson point processes on arbitrary measurable spaces `(X, 𝒳)` under standard Lean axioms.

## Main declarations
- `ProbabilityTheory.covariance_poissonLaw_nonneg_of_monotone`, `isAssociated_id_poissonLaw`,
  `isAssociated_of_isPoissonRandomMeasure`, `isPosAssociated_comp_of_isPoissonRandomMeasure`,
  `exists_strict_fkg_poissonLaw_witness`, `exists_non_monotone_neg_corr_poissonLaw_witness`.

## References

* Chiranjib Mukherjee, Konstantin Recke, *Coarse embeddability, $L^1$-compression and
  Percolations on General Graphs*, arXiv:2406.04222 (2024) (source licensed under CC BY 4.0).
-/

public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory
section Helpers
private lemma finitePoissonLawOf_eq_poissonLaw_aux {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : μ.finitePoissonLawOf = μ.poissonLaw := by
  have hfin : TauCeti.Probability.IsPoissonRandomMeasure μ.finitePoissonLawOf id μ :=
    TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      fun _ hf ↦ μ.laplaceFunctional_finitePoissonLawOf hf
  simpa only [Measure.map_id] using hfin.map_eq_poissonLaw

private lemma zero_le_measure {X : Type*} [MeasurableSpace X] (ξ : Measure X) :
    (0 : Measure X) ≤ ξ := Measure.le_iff'.mpr fun _ ↦ by simp

private lemma integrable_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hfm : Measurable f) {M : ℝ} (hfb : ∀ ω, |f ω| ≤ M) :
    Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable M
  (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hfb ω)

private lemma memLp_two_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hfm : Measurable f) {M : ℝ} (hfb : ∀ ω, |f ω| ≤ M) :
    MemLp f 2 P := MemLp.of_bound hfm.aestronglyMeasurable M
  (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hfb ω)

private lemma cov_prod_ge_neg_add {α β : Type*} [MeasurableSpace α] [Preorder α]
    [MeasurableSpace β] [Preorder β] {P₁ : Measure α} {P₂ : Measure β}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {M A B : ℝ}
    (hP₁ : ∀ u v : α → ℝ, Measurable u → Measurable v → Monotone u → Monotone v →
      (∀ x, |u x| ≤ M) → (∀ x, |v x| ≤ M) → -A ≤ cov[u, v; P₁])
    (hP₂ : ∀ u v : β → ℝ, Measurable u → Measurable v → Monotone u → Monotone v →
      (∀ y, |u y| ≤ M) → (∀ y, |v y| ≤ M) → -B ≤ cov[u, v; P₂])
    {U V : α × β → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hU : Monotone U) (hV : Monotone V) (hUb : ∀ z, |U z| ≤ M) (hVb : ∀ z, |V z| ≤ M) :
    -(A + B) ≤ cov[U, V; P₁.prod P₂] := by
  have hU2 := memLp_two_of_bdd (P := P₁.prod P₂) hUm hUb
  have hV2 := memLp_two_of_bdd (P := P₁.prod P₂) hVm hVb
  have hsec_int : ∀ {W : α × β → ℝ}, Measurable W → (∀ z, |W z| ≤ M) →
      ∀ x : α, Integrable (fun y ↦ W (x, y)) P₂ := fun hWm hWb x ↦
    integrable_of_bdd (hWm.comp (measurable_const.prodMk measurable_id)) fun y ↦ hWb (x, y)
  have hsec_bdd : ∀ {W : α × β → ℝ}, Measurable W → (∀ z, |W z| ≤ M) →
      ∀ x : α, |∫ y, W (x, y) ∂P₂| ≤ M := fun hWm hWb x ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono (hsec_int hWm hWb x).norm
      (integrable_const M) fun y ↦ by simpa [Real.norm_eq_abs] using hWb (x, y)).trans_eq (by simp))
  rw [covariance_prod_eq_add hU2 hV2]
  have hterm₁ : -B ≤ ∫ x, cov[fun y ↦ U (x, y), fun y ↦ V (x, y); P₂] ∂P₁ := by
    simpa using integral_mono (integrable_const (-B)) (integrable_covariance_prod_right hU2 hV2)
      fun x ↦ hP₂ _ _ (hUm.comp (measurable_const.prodMk measurable_id))
        (hVm.comp (measurable_const.prodMk measurable_id)) (fun _ _ hy ↦ hU ⟨le_rfl, hy⟩)
        (fun _ _ hy ↦ hV ⟨le_rfl, hy⟩) (fun y ↦ hUb (x, y)) (fun y ↦ hVb (x, y))
  have hterm₂ : -A ≤ cov[fun x ↦ ∫ y, U (x, y) ∂P₂, fun x ↦ ∫ y, V (x, y) ∂P₂; P₁] :=
    hP₁ _ _ (hUm.stronglyMeasurable.integral_prod_right' (ν := P₂)).measurable
      (hVm.stronglyMeasurable.integral_prod_right' (ν := P₂)).measurable
      (fun x₁ x₂ hx ↦ integral_mono (hsec_int hUm hUb x₁) (hsec_int hUm hUb x₂)
        fun _ ↦ hU ⟨hx, le_rfl⟩)
      (fun x₁ x₂ hx ↦ integral_mono (hsec_int hVm hVb x₁) (hsec_int hVm hVb x₂)
        fun _ ↦ hV ⟨hx, le_rfl⟩) (hsec_bdd hUm hUb) (hsec_bdd hVm hVb)
  linarith

private lemma cov_pi_ge_neg_sum {α : Type*} [MeasurableSpace α] [Preorder α] :
    ∀ {k : ℕ} (P : Fin k → Measure α) [∀ i, IsProbabilityMeasure (P i)] {M : ℝ} (A : Fin k → ℝ),
      (∀ i u v, Measurable u → Measurable v → Monotone u → Monotone v →
        (∀ x, |u x| ≤ M) → (∀ x, |v x| ≤ M) → -A i ≤ cov[u, v; P i]) →
      ∀ {U V : (Fin k → α) → ℝ}, Measurable U → Measurable V → Monotone U → Monotone V →
        (∀ x, |U x| ≤ M) → (∀ x, |V x| ≤ M) → -(∑ i : Fin k, A i) ≤ cov[U, V; Measure.pi P]
  | 0, P, _, _, A, _, U, V, _, _, _, _, _, _ => by
      rw [show U = fun _ ↦ U default from funext fun x ↦ congrArg U (Subsingleton.elim x default),
        covariance_const_left]; simp
  | k + 1, P, hPprob, M, A, hP, U, V, hUm, hVm, hU, hV, hUb, hVb => by
      have hP0 : IsProbabilityMeasure (P 0) := hPprob 0
      have htail : ∀ j : Fin k, IsProbabilityMeasure (Fin.tail P j) := fun j ↦ hPprob j.succ
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) 0).symm
      have he_mp : MeasurePreserving e ((P 0).prod (Measure.pi (Fin.tail P))) (Measure.pi P) :=
        (measurePreserving_piFinSuccAbove P 0).symm
      have he_mono : Monotone e := fun p q hpq i ↦
        Fin.cases (by simpa [e, MeasurableEquiv.piFinSuccAbove] using hpq.1)
          (fun j ↦ by simpa [e, MeasurableEquiv.piFinSuccAbove] using hpq.2 j) i
      rw [← he_mp.map_eq, covariance_map hUm.aestronglyMeasurable hVm.aestronglyMeasurable
        e.measurable.aemeasurable, Fin.sum_univ_succ]
      exact cov_prod_ge_neg_add (hP 0) (fun u v hum hvm hu hv hub hvb ↦
          cov_pi_ge_neg_sum (Fin.tail P) (fun j ↦ A j.succ) (fun j ↦ hP j.succ)
            hum hvm hu hv hub hvb)
        (hUm.comp e.measurable) (hVm.comp e.measurable) (hU.comp he_mono) (hV.comp he_mono)
        (fun z ↦ hUb (e z)) (fun z ↦ hVb (e z))

section MeasureSpaceHelpers
variable {X : Type*} [MeasurableSpace X]
private lemma poissonLaw_real_univ_mem_eq (ν : Measure X) [IsFiniteMeasure ν]
    {E : Set ℝ≥0∞} (hE : MeasurableSet E) :
    (ν.poissonLaw).real {ξ : Measure X | ξ Set.univ ∈ E} =
      (poissonMeasure (ν Set.univ).toNNReal).real ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' E) := by
  have hmap_eq : ν.poissonLaw.map (fun ξ : Measure X ↦ ξ Set.univ) =
      (poissonMeasure (ν Set.univ).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞) :=
    ((TauCeti.Probability.isPoissonRandomMeasure_poissonLaw ν).hasLaw MeasurableSet.univ
      (measure_lt_top ν Set.univ)).map_eq
  have hmap : ν.poissonLaw {ξ : Measure X | ξ Set.univ ∈ E} =
      poissonMeasure (ν Set.univ).toNNReal ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' E) := by
    rw [show {ξ : Measure X | ξ Set.univ ∈ E} = (fun ξ : Measure X ↦ ξ Set.univ) ⁻¹' E from rfl,
      ← Measure.map_apply (Measure.measurable_coe MeasurableSet.univ) hE, hmap_eq,
      Measure.map_apply (measurable_of_countable _) hE]
  rw [measureReal_def, hmap, ← measureReal_def]

private lemma poissonLaw_real_univ_ne_zero_le (ν : Measure X) [IsFiniteMeasure ν] :
    (ν.poissonLaw).real {ξ : Measure X | ξ Set.univ ≠ 0} ≤ (ν Set.univ).toReal := by
  let Z : Set (Measure X) := {ξ : Measure X | ξ Set.univ = 0}
  have hZ_meas : MeasurableSet Z :=
    measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
  have hreal_zero : (ν.poissonLaw).real Z = Real.exp (-(ν Set.univ).toReal) := by
    rw [show Z = {ξ : Measure X | ξ Set.univ ∈ ({(0 : ℝ≥0∞)} : Set ℝ≥0∞)} from rfl,
      poissonLaw_real_univ_mem_eq ν (measurableSet_singleton _),
      show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)} = {0} by ext n; simp,
      TauCeti.Probability.poissonMeasure_real_singleton_zero]; rfl
  have hsum : (ν.poissonLaw).real Z + (ν.poissonLaw).real Zᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hZ_meas.compl, Set.union_compl_self, probReal_univ]
  change (ν.poissonLaw).real Zᶜ ≤ _; linarith [Real.add_one_le_exp (-(ν Set.univ).toReal)]

private lemma cov_poissonLaw_ge_neg_sq (ν : Measure X) [IsFiniteMeasure ν] {M : ℝ} (hM : 0 ≤ M)
    {u v : Measure X → ℝ} (hum : Measurable u) (hvm : Measurable v)
    (hu : Monotone u) (hv : Monotone v) (hub : ∀ ξ, |u ξ| ≤ M) (hvb : ∀ ξ, |v ξ| ≤ M) :
    -(4 * M ^ 2 * (ν Set.univ).toReal ^ 2) ≤ cov[u, v; ν.poissonLaw] := by
  let u₀ : Measure X → ℝ := fun ξ ↦ u ξ - u 0; let v₀ : Measure X → ℝ := fun ξ ↦ v ξ - v 0
  have hu₀_nn : ∀ ξ, 0 ≤ u₀ ξ := fun ξ ↦ sub_nonneg.mpr (hu (zero_le_measure ξ))
  have hv₀_nn : ∀ ξ, 0 ≤ v₀ ξ := fun ξ ↦ sub_nonneg.mpr (hv (zero_le_measure ξ))
  have hu₀2 : MemLp u₀ 2 ν.poissonLaw := (memLp_two_of_bdd hum hub).sub (memLp_const (u 0))
  have hv₀2 : MemLp v₀ 2 ν.poissonLaw := (memLp_two_of_bdd hvm hvb).sub (memLp_const (v 0))
  have hcov_eq : cov[u, v; ν.poissonLaw] = cov[u₀, v₀; ν.poissonLaw] := by
    rw [show u = fun ξ ↦ u₀ ξ + u 0 from funext fun ξ ↦ (sub_add_cancel (u ξ) (u 0)).symm,
      show v = fun ξ ↦ v₀ ξ + v 0 from funext fun ξ ↦ (sub_add_cancel (v ξ) (v 0)).symm,
      covariance_add_const_left (hu₀2.integrable one_le_two),
      covariance_add_const_right (hv₀2.integrable one_le_two)]
  let S : Set (Measure X) := {ξ : Measure X | ξ Set.univ ≠ 0}
  have hS_meas : MeasurableSet S :=
    (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const).compl
  have hint_le : ∀ {w : Measure X → ℝ}, Integrable w ν.poissonLaw →
      (∀ ξ, w ξ ≤ 2 * M) → w 0 = 0 → ∫ ξ, w ξ ∂ν.poissonLaw ≤ 2 * M * (ν Set.univ).toReal := by
    intro w hw_int hw_bdd hw0
    have hmono : ∫ ξ, w ξ ∂ν.poissonLaw ≤ ∫ ξ, S.indicator (fun _ ↦ 2 * M) ξ ∂ν.poissonLaw := by
      refine integral_mono hw_int ((integrable_const (2 * M)).indicator hS_meas) fun ξ ↦ ?_
      by_cases hξ : ξ ∈ S
      · simp [hξ, hw_bdd ξ]
      · simp [S, Measure.measure_univ_eq_zero.mp (not_not.mp hξ), hw0]
    rw [integral_indicator_const _ hS_meas, smul_eq_mul] at hmono
    linarith [mul_le_mul_of_nonneg_right (poissonLaw_real_univ_ne_zero_le ν)
      (show 0 ≤ 2 * M by linarith)]
  have hu₀_le := hint_le (hu₀2.integrable one_le_two)
    (fun ξ ↦ by linarith [(le_abs_self _).trans (hub ξ), (neg_le_abs _).trans (hub 0)]) (sub_self _)
  have hv₀_le := hint_le (hv₀2.integrable one_le_two)
    (fun ξ ↦ by linarith [(le_abs_self _).trans (hvb ξ), (neg_le_abs _).trans (hvb 0)]) (sub_self _)
  have hmul_le : (∫ ξ, u₀ ξ ∂ν.poissonLaw) * (∫ ξ, v₀ ξ ∂ν.poissonLaw) ≤
      4 * M ^ 2 * (ν Set.univ).toReal ^ 2 :=
    (mul_le_mul hu₀_le hv₀_le (integral_nonneg hv₀_nn)
      (mul_nonneg (by linarith) ENNReal.toReal_nonneg)).trans_eq (by ring)
  have hprod_nn : 0 ≤ ∫ ξ, u₀ ξ * v₀ ξ ∂ν.poissonLaw :=
    integral_nonneg fun ξ ↦ mul_nonneg (hu₀_nn ξ) (hv₀_nn ξ)
  rw [hcov_eq, covariance_eq_sub hu₀2 hv₀2]; dsimp only [Pi.mul_apply]; linarith

private lemma cov_poissonLaw_nonneg_of_isFiniteMeasure_of_bdd (μ : Measure X) [IsFiniteMeasure μ]
    {M : ℝ} {F G : Measure X → ℝ} (hFm : Measurable F) (hGm : Measurable G)
    (hF : Monotone F) (hG : Monotone G) (hFb : ∀ ξ, |F ξ| ≤ M) (hGb : ∀ ξ, |G ξ| ≤ M) :
    0 ≤ cov[F, G; μ.poissonLaw] := by
  have hM : 0 ≤ M := (abs_nonneg (F 0)).trans (hFb 0)
  have hstep : ∀ m : ℕ, 1 ≤ m →
      -(4 * M ^ 2 * (μ Set.univ).toReal ^ 2 / (m : ℝ)) ≤ cov[F, G; μ.poissonLaw] := fun m hm ↦ by
    have hm_ne : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
    let μm : Measure X := (m : ℝ≥0∞)⁻¹ • μ
    have hμm_fin : IsFiniteMeasure μm := ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hm_ne))
        (measure_lt_top μ Set.univ)⟩
    let Qm : Measure (Fin m → Measure X) := Measure.pi fun _ : Fin m ↦ μm.poissonLaw
    have h_indep : iIndepFun (fun (i : (Finset.univ : Finset (Fin m)))
        (ξ : Fin m → Measure X) ↦ ξ i.val) Qm :=
      (iIndepFun_pi fun _ : Fin m ↦ measurable_id.aemeasurable).precomp Subtype.val_injective
    have h_coord : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        TauCeti.Probability.IsPoissonRandomMeasure Qm (fun ξ : Fin m → Measure X ↦ ξ i) μm :=
      fun i _ ↦ (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw μm).of_identDistrib
        (measurable_pi_apply i)
        ⟨measurable_id.aemeasurable, (measurable_pi_apply i).aemeasurable, by
          simpa using (measurePreserving_eval (fun _ : Fin m ↦ μm.poissonLaw) i).map_eq.symm⟩
    have hsum_meas : Measurable (fun ξ : Fin m → Measure X ↦ ∑ i : Fin m, ξ i) := by
      simpa [funext fun ξ : Fin m → Measure X ↦ (Measure.sum_fintype ξ).symm] using
        (Measure.measurable_sum (ι := Fin m) (X := X))
    have hsum_μm : (∑ _ : Fin m, μm) = μ := by
      ext s
      simp [μm, smul_apply, ← mul_assoc, ENNReal.mul_inv_cancel hm_ne (ENNReal.natCast_ne_top m)]
    have hmap_eq : Qm.map (fun ξ : Fin m → Measure X ↦ ∑ i : Fin m, ξ i) = μ.poissonLaw := by
      have hsum_prm : TauCeti.Probability.IsPoissonRandomMeasure Qm
          (fun ξ : Fin m → Measure X ↦ ∑ i : Fin m, ξ i) μ :=
        hsum_μm ▸ TauCeti.Probability.isPoissonRandomMeasure_finsetSum h_coord h_indep
      exact hsum_prm.map_eq_poissonLaw
    rw [← hmap_eq, covariance_map hFm.aestronglyMeasurable hGm.aestronglyMeasurable
      hsum_meas.aemeasurable]
    have hcov_pi := cov_pi_ge_neg_sum (fun _ : Fin m ↦ μm.poissonLaw)
      (fun _ : Fin m ↦ 4 * M ^ 2 * (μm Set.univ).toReal ^ 2)
      (fun _ _ _ hum hvm hu hv hub hvb ↦ cov_poissonLaw_ge_neg_sq μm hM hum hvm hu hv hub hvb)
      (hFm.comp hsum_meas) (hGm.comp hsum_meas)
      (fun _ _ hξ ↦ hF (Finset.sum_le_sum fun i _ ↦ hξ i))
      (fun _ _ hξ ↦ hG (Finset.sum_le_sum fun i _ ↦ hξ i)) (fun _ ↦ hFb _) (fun _ ↦ hGb _)
    have hm_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
    have hsum_A : (∑ _ : Fin m, 4 * M ^ 2 * (μm Set.univ).toReal ^ 2) =
        4 * M ^ 2 * (μ Set.univ).toReal ^ 2 / (m : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_apply,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
      field_simp [hm_real]
    dsimp only [Qm]; linarith
  have ht0 : Tendsto (fun k : ℕ ↦ (4 * M ^ 2 * (μ Set.univ).toReal ^ 2 : ℝ) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact le_of_tendsto (by simpa only [neg_zero] using ht0.neg)
    (Filter.Eventually.of_forall fun k ↦ hstep (k + 1) (Nat.le_add_left 1 k))

private def natSpliceMeasure (n : ℕ) (x : Fin n → Measure X) (y : ℕ → Measure X) :
    ℕ → Measure X := fun k ↦ if hk : k < n then x ⟨k, hk⟩ else y (k - n)

private lemma measurable_natSpliceMeasure (n : ℕ) :
    Measurable fun z : (Fin n → Measure X) × (ℕ → Measure X) ↦ natSpliceMeasure n z.1 z.2 := by
  rw [measurable_pi_iff]; intro k; by_cases hk : k < n
  · have hm : Measurable fun z : (Fin n → Measure X) × (ℕ → Measure X) ↦ z.1 ⟨k, hk⟩ :=
      (measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_fst
    simpa only [natSpliceMeasure, hk, ↓reduceDIte] using hm
  · have hm : Measurable fun z : (Fin n → Measure X) × (ℕ → Measure X) ↦ z.2 (k - n) :=
      (measurable_pi_apply (k - n)).comp measurable_snd
    simpa only [natSpliceMeasure, hk, ↓reduceDIte] using hm

private lemma natSpliceMeasure_mono (n : ℕ) {x x' : Fin n → Measure X} (hxx' : x ≤ x')
    (y : ℕ → Measure X) : natSpliceMeasure n x y ≤ natSpliceMeasure n x' y := fun k ↦ by
  by_cases hk : k < n <;> simp [natSpliceMeasure, hk, hxx' _]

private lemma sum_measure_mono {ω ω' : ℕ → Measure X} (hω : ω ≤ ω') :
    Measure.sum ω ≤ Measure.sum ω' := Measure.le_iff.mpr fun s hs ↦ by
  simp only [Measure.sum_apply _ hs]; exact tsum_le_tsum fun k ↦ hω k s

private lemma integrable_natSplice_slice (q : ℕ → Measure (Measure X))
    [∀ n, IsProbabilityMeasure (q n)] (n : ℕ) {h : (ℕ → Measure X) → ℝ} (hh : Measurable h)
    {M : ℝ} (hhb : ∀ ω, |h ω| ≤ M) (x : Fin n → Measure X) :
    Integrable (fun y ↦ h (natSpliceMeasure n x y)) (Measure.infinitePi (fun m ↦ q (n + m))) :=
  integrable_of_bdd (hh.comp ((measurable_natSpliceMeasure n).comp
    (measurable_const.prodMk measurable_id))) fun _ ↦ hhb _

private lemma abs_integral_natSplice_le (q : ℕ → Measure (Measure X))
    [∀ n, IsProbabilityMeasure (q n)] (n : ℕ) {h : (ℕ → Measure X) → ℝ} (hh : Measurable h)
    {M : ℝ} (hhb : ∀ ω, |h ω| ≤ M) (x : Fin n → Measure X) :
    |∫ y, h (natSpliceMeasure n x y) ∂Measure.infinitePi (fun m : ℕ ↦ q (n + m))| ≤ M := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_natSplice_slice q n hh hhb x).norm (integrable_const M)
    fun _ ↦ by simpa [Real.norm_eq_abs] using hhb _).trans_eq (by simp))

private lemma condExp_natPrefix_infinitePi_ae_eq (q : ℕ → Measure (Measure X))
    [∀ n, IsProbabilityMeasure (q n)] (n : ℕ) {f : (ℕ → Measure X) → ℝ} (hf : Measurable f)
    {M : ℝ} (hf_bdd : ∀ ω, |f ω| ≤ M) :
    (Measure.infinitePi q)[f |
      MeasurableSpace.comap (fun ω : ℕ → Measure X ↦ fun i : Fin n ↦ ω i) MeasurableSpace.pi] =ᵐ[
        Measure.infinitePi q]
      fun ω ↦ ∫ y, f (natSpliceMeasure n (fun i : Fin n ↦ ω i) y)
        ∂Measure.infinitePi (fun m : ℕ ↦ q (n + m)) := by
  let πn : (ℕ → Measure X) → (Fin n → Measure X) := fun ω i ↦ ω i
  let τn : (ℕ → Measure X) → (ℕ → Measure X) := fun ω m ↦ ω (n + m)
  have hπn : Measurable πn := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  let μTail := Measure.infinitePi (fun m ↦ q (n + m))
  let μHead := Measure.infinitePi (fun i : Fin n ↦ q i)
  let gHead : (Fin n → Measure X) → ℝ := fun x ↦ ∫ y, f (natSpliceMeasure n x y) ∂μTail
  have hgHead_sm : StronglyMeasurable gHead :=
    (hf.comp (measurable_natSpliceMeasure n)).stronglyMeasurable.integral_prod_right' (ν := μTail)
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap πn MeasurableSpace.pi]
      (fun ω ↦ gHead (πn ω)) := hgHead_sm.comp_measurable (Measurable.of_comap_le le_rfl)
  have hg_int : Integrable (fun ω ↦ gHead (πn ω)) (Measure.infinitePi q) :=
    integrable_of_bdd (hg_meas.mono hπn.comap_le).measurable fun ω ↦
      abs_integral_natSplice_le q n hf hf_bdd (πn ω)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hπn.comap_le (integrable_of_bdd hf hf_bdd)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
  obtain ⟨S, hS, rfl⟩ := hs
  have hsplice_id : ∀ ω : ℕ → Measure X, natSpliceMeasure n (πn ω) (τn ω) = ω := fun ω ↦ by
    ext k s_set; by_cases hk : k < n
    · simp [natSpliceMeasure, πn, hk]
    · simp [natSpliceMeasure, τn, hk, Nat.add_sub_of_le (le_of_not_gt hk)]
  have hpair_meas : Measurable (fun ω : ℕ → Measure X ↦ (πn ω, τn ω)) :=
    hπn.prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (n + m))
  have hdisj : Disjoint (Set.range (fun i : Fin n ↦ (i : ℕ))) (Set.range (fun m : ℕ ↦ n + m)) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨m, hm⟩
    exact (lt_of_lt_of_le i.isLt (Nat.le_add_right n m)).ne hm.symm
  have hmap_pair : (Measure.infinitePi q).map (fun ω ↦ (πn ω, τn ω)) = μHead.prod μTail := by
    dsimp only [μHead, μTail, πn, τn]
    rw [TauCeti.Probability.infinitePi_map_pair_comp q (add_right_injective n) hdisj,
      Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]
  have hmap_head : (Measure.infinitePi q).map πn = μHead :=
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
  have hF_int : Integrable (fun z : (Fin n → Measure X) × (ℕ → Measure X) ↦
      f (natSpliceMeasure n z.1 z.2)) (μHead.prod μTail) :=
    integrable_of_bdd (hf.comp (measurable_natSpliceMeasure n)) fun _ ↦ hf_bdd _
  calc
    ∫ ω in πn ⁻¹' S, gHead (πn ω) ∂Measure.infinitePi q = ∫ x in S, gHead x ∂μHead := by
      rw [← hmap_head, setIntegral_map hS (by rw [hmap_head]; exact hgHead_sm.aestronglyMeasurable)
        hπn.aemeasurable]
    _ = ∫ x in S, ∫ y in Set.univ, f (natSpliceMeasure n x y) ∂μTail ∂μHead := by
      simp only [gHead, Measure.restrict_univ]
    _ = ∫ z in S ×ˢ Set.univ, f (natSpliceMeasure n z.1 z.2) ∂(μHead.prod μTail) :=
      (setIntegral_prod _ hF_int.integrableOn).symm
    _ = ∫ ω in πn ⁻¹' S, f ω ∂Measure.infinitePi q := by
      rw [← hmap_pair, setIntegral_map (hS.prod MeasurableSet.univ)
        (by rw [hmap_pair]; exact hF_int.aestronglyMeasurable) hpair_meas.aemeasurable,
        show (fun ω ↦ (πn ω, τn ω)) ⁻¹' (S ×ˢ Set.univ) = πn ⁻¹' S by ext; simp]
      exact setIntegral_congr_fun (hπn hS) fun ω _ ↦ by dsimp only; rw [hsplice_id ω]

private lemma cov_poissonLaw_nonneg_of_bdd (Λ : Measure X) [SigmaFinite Λ] {M : ℝ}
    {F G : Measure X → ℝ} (hFm : Measurable F) (hGm : Measurable G)
    (hF : Monotone F) (hG : Monotone G) (hFb : ∀ ξ, |F ξ| ≤ M) (hGb : ∀ ξ, |G ξ| ≤ M) :
    0 ≤ cov[F, G; Λ.poissonLaw] := by
  have hM : 0 ≤ M := (abs_nonneg (F 0)).trans (hFb 0)
  let q := fun n ↦ (Λ.poissonPiece n).finitePoissonLawOf; let Q := Measure.infinitePi q
  let f : (ℕ → Measure X) → ℝ := fun ω ↦ F (Measure.sum ω)
  let g : (ℕ → Measure X) → ℝ := fun ω ↦ G (Measure.sum ω)
  have hf_meas : Measurable f := hFm.comp Measure.measurable_sum
  have hg_meas : Measurable g := hGm.comp Measure.measurable_sum
  have hf_bdd : ∀ ω, |f ω| ≤ M := fun ω ↦ hFb _; have hg_bdd : ∀ ω, |g ω| ≤ M := fun ω ↦ hGb _
  have hf2 := memLp_two_of_bdd (P := Q) hf_meas hf_bdd
  have hg2 := memLp_two_of_bdd (P := Q) hg_meas hg_bdd
  rw [Λ.poissonLaw_def, covariance_map hFm.aestronglyMeasurable hGm.aestronglyMeasurable
    Measure.measurable_sum.aemeasurable]
  change 0 ≤ cov[f, g; Q]; rw [covariance_eq_sub hf2 hg2]; dsimp only [Pi.mul_apply]
  let πn : ∀ n : ℕ, (ℕ → Measure X) → (Fin n → Measure X) := fun n ω i ↦ ω i
  let ℱ : Filtration ℕ MeasurableSpace.pi :=
    { seq := fun n ↦ MeasurableSpace.comap (πn n) MeasurableSpace.pi
      mono' := fun m n hmn ↦ by
        change MeasurableSpace.comap (πn m) MeasurableSpace.pi ≤
          MeasurableSpace.comap (πn n) MeasurableSpace.pi
        rw [show πn m = (fun (x : Fin n → Measure X) (i : Fin m) ↦
          x ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) ∘ πn n from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (Measurable.of_eval fun _ ↦ measurable_pi_apply _).comap_le
      le' := fun n ↦ (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ)).comap_le }
  have hsup_eq : (⨆ n, ℱ n) = MeasurableSpace.pi :=
    le_antisymm (iSup_le fun n ↦ ℱ.le n) (iSup_le fun k ↦ by
      rw [show (fun ω : ℕ → Measure X ↦ ω k) =
        (fun x : Fin (k + 1) → Measure X ↦ x ⟨k, Nat.lt_succ_self k⟩) ∘ πn (k + 1) from rfl,
        ← MeasurableSpace.comap_comp]
      exact (MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le).trans
        (le_iSup (fun n ↦ ℱ n) (k + 1)))
  have hftend := (hf2.integrable one_le_two).tendsto_ae_condExp (ℱ := ℱ)
    (by rw [hsup_eq]; exact hf_meas.stronglyMeasurable)
  have hgtend := (hg2.integrable one_le_two).tendsto_ae_condExp (ℱ := ℱ)
    (by rw [hsup_eq]; exact hg_meas.stronglyMeasurable)
  let Fn : ∀ n : ℕ, (Fin n → Measure X) → ℝ :=
    fun n x ↦ ∫ y, f (natSpliceMeasure n x y) ∂Measure.infinitePi (fun m ↦ q (n + m))
  let Gn : ∀ n : ℕ, (Fin n → Measure X) → ℝ :=
    fun n x ↦ ∫ y, g (natSpliceMeasure n x y) ∂Measure.infinitePi (fun m ↦ q (n + m))
  have hFn_ae : ∀ n, Q[f | ℱ n] =ᵐ[Q] fun ω ↦ Fn n (πn n ω) :=
    fun n ↦ condExp_natPrefix_infinitePi_ae_eq q n hf_meas hf_bdd
  have hGn_ae : ∀ n, Q[g | ℱ n] =ᵐ[Q] fun ω ↦ Gn n (πn n ω) :=
    fun n ↦ condExp_natPrefix_infinitePi_ae_eq q n hg_meas hg_bdd
  have hHn_meas : ∀ (n : ℕ) {h : (ℕ → Measure X) → ℝ}, Measurable h →
      Measurable (fun x : Fin n → Measure X ↦
        ∫ y, h (natSpliceMeasure n x y) ∂Measure.infinitePi (fun m ↦ q (n + m))) := fun n {_} hh ↦
    ((hh.comp (measurable_natSpliceMeasure n)).stronglyMeasurable.integral_prod_right'
      (ν := Measure.infinitePi (fun m ↦ q (n + m)))).measurable
  have hstep : ∀ n : ℕ,
      (∫ ω, f ω ∂Q) * (∫ ω, g ω ∂Q) ≤ ∫ ω, Fn n (πn n ω) * Gn n (πn n ω) ∂Q := fun n ↦ by
    have hπ_meas : Measurable (πn n) := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
    have hmap_head : Q.map (πn n) = Measure.pi (fun i : Fin n ↦ q i) := by
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
    have hFn_m := hHn_meas n hf_meas; have hGn_m := hHn_meas n hg_meas
    have hFn2 := memLp_two_of_bdd (P := Measure.pi (fun i : Fin n ↦ q i)) hFn_m
      (abs_integral_natSplice_le q n hf_meas hf_bdd)
    have hGn2 := memLp_two_of_bdd (P := Measure.pi (fun i : Fin n ↦ q i)) hGn_m
      (abs_integral_natSplice_le q n hg_meas hg_bdd)
    rw [← integral_condExp (ℱ.le n) (f := f), ← integral_condExp (ℱ.le n) (f := g),
      integral_congr_ae (hFn_ae n), integral_congr_ae (hGn_ae n),
      ← integral_map hπ_meas.aemeasurable (by rw [hmap_head]; exact hFn_m.aestronglyMeasurable),
      ← integral_map hπ_meas.aemeasurable (by rw [hmap_head]; exact hGn_m.aestronglyMeasurable),
      show (∫ ω, Fn n (πn n ω) * Gn n (πn n ω) ∂Q) = ∫ x, Fn n x * Gn n x ∂Q.map (πn n) from
        (integral_map hπ_meas.aemeasurable
          (by rw [hmap_head]; exact (hFn_m.mul hGn_m).aestronglyMeasurable)).symm, hmap_head]
    have hcov := cov_pi_ge_neg_sum (fun i : Fin n ↦ q i) (fun _ ↦ 0)
      (fun i _ _ hum hvm hu hv hub hvb ↦ by
        dsimp [q]; rw [neg_zero, finitePoissonLawOf_eq_poissonLaw_aux (Λ.poissonPiece i)]
        exact cov_poissonLaw_nonneg_of_isFiniteMeasure_of_bdd (Λ.poissonPiece i)
          hum hvm hu hv hub hvb) hFn_m hGn_m
      (fun x x' hxx' ↦ integral_mono (integrable_natSplice_slice q n hf_meas hf_bdd x)
        (integrable_natSplice_slice q n hf_meas hf_bdd x')
        fun y ↦ hF (sum_measure_mono (natSpliceMeasure_mono n hxx' y)))
      (fun x x' hxx' ↦ integral_mono (integrable_natSplice_slice q n hg_meas hg_bdd x)
        (integrable_natSplice_slice q n hg_meas hg_bdd x')
        fun y ↦ hG (sum_measure_mono (natSpliceMeasure_mono n hxx' y)))
      (abs_integral_natSplice_le q n hf_meas hf_bdd) (abs_integral_natSplice_le q n hg_meas hg_bdd)
    rw [Finset.sum_const_zero, neg_zero, covariance_eq_sub hFn2 hGn2] at hcov
    dsimp only [Pi.mul_apply] at hcov; linarith
  have hprod_tend : ∀ᵐ ω ∂Q,
      Tendsto (fun n ↦ Fn n (πn n ω) * Gn n (πn n ω)) atTop (𝓝 (f ω * g ω)) := by
    filter_upwards [ae_all_iff.mpr hFn_ae, ae_all_iff.mpr hGn_ae, hftend, hgtend] with
      ω hFω hGω hft hgt
    exact (hft.congr hFω).mul (hgt.congr hGω)
  have hint_tend : Tendsto (fun n ↦ ∫ ω, Fn n (πn n ω) * Gn n (πn n ω) ∂Q)
      atTop (𝓝 (∫ ω, f ω * g ω ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
      (fun n ↦ (((hHn_meas n hf_meas).comp
        (Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ))).mul
        ((hHn_meas n hg_meas).comp
          (Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)))).aestronglyMeasurable)
      (integrable_const (M ^ 2)) (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_) hprod_tend
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_integral_natSplice_le q n hf_meas hf_bdd (πn n ω))
      (abs_integral_natSplice_le q n hg_meas hg_bdd (πn n ω)) (abs_nonneg _) hM).trans_eq
      (sq M).symm
  linarith [ge_of_tendsto hint_tend (Filter.Eventually.of_forall hstep)]
end MeasureSpaceHelpers

private def clampReal (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

private lemma mono_ind {α : Type*} [Preorder α] {A : Set α} (hA : IsUpperSet A) :
    Monotone (A.indicator (1 : α → ℝ)) := fun x y hxy ↦ by
  by_cases hx : x ∈ A
  · simp [hx, hA hxy hx]
  · by_cases hy : y ∈ A <;> simp [hx, hy]

private lemma anti_ind {α : Type*} [Preorder α] {A : Set α} (hA : IsLowerSet A) :
    Antitone (A.indicator (1 : α → ℝ)) := fun x y hxy ↦ by
  by_cases hy : y ∈ A
  · simp [hy, hA hxy hy]
  · by_cases hx : x ∈ A <;> simp [hx, hy]

private lemma memLp_ind {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {A : Set α} (hmA : MeasurableSet A) : MemLp (A.indicator (1 : α → ℝ)) 2 μ :=
  (memLp_const (1 : ℝ)).indicator hmA.nullMeasurableSet

private lemma ind_mul_int {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    ∫ x, A.indicator (1 : α → ℝ) x * B.indicator (1 : α → ℝ) x ∂μ = μ.real (A ∩ B) := by
  rw [← Pi.mul_def, ← Set.inter_indicator_one, integral_indicator_one (hmA.inter hmB)]
end Helpers

section PoissonLawFKG
variable {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ]

/-- **Harris–FKG inequality** (covariance form for `Λ.poissonLaw`): measurable monotone functionals
`F, G : Measure X → ℝ` in `L^2(Λ.poissonLaw)` satisfy `0 ≤ cov[F, G; Λ.poissonLaw]`. -/
theorem covariance_poissonLaw_nonneg_of_monotone {F G : Measure X → ℝ} (hF : Monotone F)
    (hG : Monotone G) (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : MemLp F 2 Λ.poissonLaw) (hG2 : MemLp G 2 Λ.poissonLaw) :
    0 ≤ cov[F, G; Λ.poissonLaw] := by
  have hc_cont : ∀ n, Continuous (clampReal n) :=
    fun _ ↦ continuous_const.max (continuous_const.min continuous_id)
  have hc_mono : ∀ n, Monotone (clampReal n) :=
    fun _ ↦ monotone_const.max (monotone_const.min monotone_id)
  have hc_nat : ∀ (n : ℕ) (x : ℝ), |clampReal n x| ≤ n := fun n _ ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have hc_abs : ∀ (n : ℕ) (x : ℝ), |clampReal n x| ≤ |x| := fun _ x ↦ abs_le.mpr
    ⟨(le_min (by linarith [abs_nonneg x]) (neg_abs_le x)).trans (le_max_right _ _),
      max_le (by linarith [abs_nonneg x]) ((min_le_right _ x).trans (le_abs_self x))⟩
  have hc_tend : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ clampReal n x) atTop (𝓝 x) := fun x ↦
    tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |x|) fun n hn ↦ by
      have h_abs : |x| ≤ (n : ℝ) := (Nat.le_ceil |x|).trans (by exact_mod_cast hn)
      rw [clampReal, min_eq_right ((le_abs_self x).trans h_abs),
        max_eq_right (by linarith [neg_abs_le x])]
  have hclamp2 : ∀ {H : Measure X → ℝ}, MemLp H 2 Λ.poissonLaw →
      ∀ n : ℕ, MemLp (fun ξ ↦ clampReal n (H ξ)) 2 Λ.poissonLaw := fun {H} hH n ↦
    hH.mono ((hc_cont n).comp_aestronglyMeasurable hH.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hc_abs n (H ξ))
  have hint_clamp : ∀ {H : Measure X → ℝ}, Integrable H Λ.poissonLaw →
      Tendsto (fun n : ℕ ↦ ∫ ξ, clampReal n (H ξ) ∂Λ.poissonLaw)
        atTop (𝓝 (∫ ξ, H ξ ∂Λ.poissonLaw)) := fun {H} hH ↦
    tendsto_integral_of_dominated_convergence (fun ξ ↦ |H ξ|)
      (fun n ↦ (hc_cont n).comp_aestronglyMeasurable hH.aestronglyMeasurable) hH.norm
      (fun n ↦ Filter.Eventually.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hc_abs n (H ξ))
      (Filter.Eventually.of_forall fun ξ ↦ hc_tend (H ξ))
  have hFG_t : Tendsto (fun n : ℕ ↦ ∫ ξ, clampReal n (F ξ) * clampReal n (G ξ) ∂Λ.poissonLaw)
      atTop (𝓝 (∫ ξ, F ξ * G ξ ∂Λ.poissonLaw)) :=
    tendsto_integral_of_dominated_convergence (fun ξ ↦ |F ξ| * |G ξ|)
      (fun n ↦ (hclamp2 hF2 n).aestronglyMeasurable.mul (hclamp2 hG2 n).aestronglyMeasurable)
      (hF2.norm.integrable_mul hG2.norm)
      (fun n ↦ Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hc_abs n (F ξ)) (hc_abs n (G ξ)) (abs_nonneg _) (abs_nonneg _))
      (Filter.Eventually.of_forall fun ξ ↦ (hc_tend (F ξ)).mul (hc_tend (G ξ)))
  have hcov_t : Tendsto
      (fun n : ℕ ↦ cov[fun ξ ↦ clampReal n (F ξ), fun ξ ↦ clampReal n (G ξ); Λ.poissonLaw])
      atTop (𝓝 cov[F, G; Λ.poissonLaw]) := by
    rw [covariance_eq_sub hF2 hG2]
    exact (hFG_t.sub ((hint_clamp (hF2.integrable one_le_two)).mul
      (hint_clamp (hG2.integrable one_le_two)))).congr fun n ↦
      (covariance_eq_sub (hclamp2 hF2 n) (hclamp2 hG2 n)).symm
  exact ge_of_tendsto hcov_t (Filter.Eventually.of_forall fun n ↦
    cov_poissonLaw_nonneg_of_bdd Λ ((hc_cont n).measurable.comp hFm)
      ((hc_cont n).measurable.comp hGm) ((hc_mono n).comp hF) ((hc_mono n).comp hG)
      (fun ξ ↦ hc_nat n (F ξ)) (fun ξ ↦ hc_nat n (G ξ)))

/-- **Harris–FKG inequality** (product-expectation form for `Λ.poissonLaw`). -/
theorem integral_mul_ge_poissonLaw_of_monotone {F G : Measure X → ℝ} (hF : Monotone F)
    (hG : Monotone G) (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : MemLp F 2 Λ.poissonLaw) (hG2 : MemLp G 2 Λ.poissonLaw) :
    (∫ ξ, F ξ ∂Λ.poissonLaw) * (∫ ξ, G ξ ∂Λ.poissonLaw) ≤ ∫ ξ, F ξ * G ξ ∂Λ.poissonLaw := by
  have h := covariance_poissonLaw_nonneg_of_monotone Λ hF hG hFm hGm hF2 hG2
  rw [covariance_eq_sub hF2 hG2] at h; dsimp only [Pi.mul_apply] at h; linarith

/-- Antitone product-expectation Harris–FKG inequality for `Λ.poissonLaw`. -/
theorem integral_mul_ge_poissonLaw_of_antitone {F G : Measure X → ℝ} (hF : Antitone F)
    (hG : Antitone G) (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : MemLp F 2 Λ.poissonLaw) (hG2 : MemLp G 2 Λ.poissonLaw) :
    (∫ ξ, F ξ ∂Λ.poissonLaw) * (∫ ξ, G ξ ∂Λ.poissonLaw) ≤ ∫ ξ, F ξ * G ξ ∂Λ.poissonLaw := by
  simpa only [Pi.neg_apply, integral_neg, neg_mul_neg] using
    integral_mul_ge_poissonLaw_of_monotone Λ hF.neg hG.neg hFm.neg hGm.neg hF2.neg hG2.neg

/-- Mixed monotone–antitone product-expectation inequality for `Λ.poissonLaw`. -/
theorem integral_mul_le_poissonLaw_of_monotone_of_antitone {F G : Measure X → ℝ}
    (hF : Monotone F) (hG : Antitone G) (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : MemLp F 2 Λ.poissonLaw) (hG2 : MemLp G 2 Λ.poissonLaw) :
    ∫ ξ, F ξ * G ξ ∂Λ.poissonLaw ≤ (∫ ξ, F ξ ∂Λ.poissonLaw) * (∫ ξ, G ξ ∂Λ.poissonLaw) := by
  have h := integral_mul_ge_poissonLaw_of_monotone Λ hF hG.neg hFm hGm.neg hF2 hG2.neg
  simp only [mul_neg, integral_neg] at h; linarith

/-- The identity map `id : Measure X → Measure X` is positively associated under `Λ.poissonLaw`. -/
theorem isAssociated_id_poissonLaw : IsAssociated (id : Measure X → Measure X) Λ.poissonLaw :=
  isAssociated_iff.mpr fun _ _ hF hG hFm hGm hF2 hG2 ↦
    covariance_poissonLaw_nonneg_of_monotone Λ hF hG hFm hGm hF2 hG2

/-- **Harris–FKG event inequality** (`ℝ`-valued) for increasing events under `Λ.poissonLaw`. -/
theorem poissonLaw_real_mul_le_inter_of_isUpperSet {A B : Set (Measure X)} (hA : IsUpperSet A)
    (hB : IsUpperSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (Λ.poissonLaw).real A * (Λ.poissonLaw).real B ≤ (Λ.poissonLaw).real (A ∩ B) := by
  have h := integral_mul_ge_poissonLaw_of_monotone Λ (mono_ind hA) (mono_ind hB)
    (measurable_one.indicator hmA) (measurable_one.indicator hmB) (memLp_ind hmA) (memLp_ind hmB)
  rwa [integral_indicator_one hmA, integral_indicator_one hmB, ind_mul_int hmA hmB] at h

/-- **Harris–FKG event inequality** (`ℝ≥0∞`-valued) for increasing events under `Λ.poissonLaw`. -/
theorem poissonLaw_mul_le_inter_of_isUpperSet {A B : Set (Measure X)} (hA : IsUpperSet A)
    (hB : IsUpperSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    Λ.poissonLaw A * Λ.poissonLaw B ≤ Λ.poissonLaw (A ∩ B) := by
  simpa [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal] using ENNReal.ofReal_le_ofReal
    (poissonLaw_real_mul_le_inter_of_isUpperSet Λ hA hB hmA hmB)

/-- Decreasing (`IsLowerSet`) event Harris–FKG inequality (`ℝ`-valued) under `Λ.poissonLaw`. -/
theorem poissonLaw_real_mul_le_inter_of_isLowerSet {A B : Set (Measure X)} (hA : IsLowerSet A)
    (hB : IsLowerSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (Λ.poissonLaw).real A * (Λ.poissonLaw).real B ≤ (Λ.poissonLaw).real (A ∩ B) := by
  have h := integral_mul_ge_poissonLaw_of_antitone Λ (anti_ind hA) (anti_ind hB)
    (measurable_one.indicator hmA) (measurable_one.indicator hmB) (memLp_ind hmA) (memLp_ind hmB)
  rwa [integral_indicator_one hmA, integral_indicator_one hmB, ind_mul_int hmA hmB] at h

/-- Decreasing (`IsLowerSet`) event Harris–FKG inequality (`ℝ≥0∞`-valued) under `Λ.poissonLaw`. -/
theorem poissonLaw_mul_le_inter_of_isLowerSet {A B : Set (Measure X)} (hA : IsLowerSet A)
    (hB : IsLowerSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    Λ.poissonLaw A * Λ.poissonLaw B ≤ Λ.poissonLaw (A ∩ B) := by
  simpa [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal] using ENNReal.ofReal_le_ofReal
    (poissonLaw_real_mul_le_inter_of_isLowerSet Λ hA hB hmA hmB)

/-- Mixed increasing–decreasing event inequality (`ℝ`-valued) under `Λ.poissonLaw`. -/
theorem poissonLaw_real_inter_le_mul_of_isUpperSet_of_isLowerSet {A B : Set (Measure X)}
    (hA : IsUpperSet A) (hB : IsLowerSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (Λ.poissonLaw).real (A ∩ B) ≤ (Λ.poissonLaw).real A * (Λ.poissonLaw).real B := by
  have h := integral_mul_le_poissonLaw_of_monotone_of_antitone Λ (mono_ind hA) (anti_ind hB)
    (measurable_one.indicator hmA) (measurable_one.indicator hmB) (memLp_ind hmA) (memLp_ind hmB)
  rwa [integral_indicator_one hmA, integral_indicator_one hmB, ind_mul_int hmA hmB] at h

/-- Mixed increasing–decreasing event inequality (`ℝ≥0∞`-valued) under `Λ.poissonLaw`. -/
theorem poissonLaw_inter_le_mul_of_isUpperSet_of_isLowerSet {A B : Set (Measure X)}
    (hA : IsUpperSet A) (hB : IsLowerSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    Λ.poissonLaw (A ∩ B) ≤ Λ.poissonLaw A * Λ.poissonLaw B := by
  simpa [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal] using ENNReal.ofReal_le_ofReal
    (poissonLaw_real_inter_le_mul_of_isUpperSet_of_isLowerSet Λ hA hB hmA hmB)
end PoissonLawFKG

section PoissonRandomMeasureTransport
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
private lemma prm_real_preimage_eq (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {s : Set (Measure X)} (hs : MeasurableSet s) : P.real (N ⁻¹' s) = (Λ.poissonLaw).real s := by
  rw [← map_measureReal_apply hN.measurable hs, hN.map_eq_poissonLaw]

/-- Every `IsPoissonRandomMeasure P N Λ` with $\sigma$-finite intensity `Λ` is associated. -/
theorem isAssociated_of_isPoissonRandomMeasure
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) : IsAssociated N P := by
  rw [isAssociated_map_iff hN.measurable.aemeasurable, hN.map_eq_poissonLaw]
  exact isAssociated_id_poissonLaw Λ

/-- **Harris–FKG inequality** (covariance form) for any `IsPoissonRandomMeasure P N Λ`. -/
theorem covariance_nonneg_of_isPoissonRandomMeasure_of_monotone
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {F G : Measure X → ℝ}
    (hF : Monotone F) (hG : Monotone G) (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : MemLp (fun ω ↦ F (N ω)) 2 P) (hG2 : MemLp (fun ω ↦ G (N ω)) 2 P) :
    0 ≤ cov[fun ω ↦ F (N ω), fun ω ↦ G (N ω); P] :=
  (isAssociated_of_isPoissonRandomMeasure hN).covariance_comp_nonneg hF hG hFm hGm hF2 hG2

/-- **Harris–FKG inequality** (product-expectation form) for any `IsPoissonRandomMeasure P N Λ`. -/
theorem integral_mul_ge_of_isPoissonRandomMeasure_of_monotone
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {F G : Measure X → ℝ}
    (hF : Monotone F) (hG : Monotone G) (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : MemLp (fun ω ↦ F (N ω)) 2 P) (hG2 : MemLp (fun ω ↦ G (N ω)) 2 P) :
    (∫ ω, F (N ω) ∂P) * (∫ ω, G (N ω) ∂P) ≤ ∫ ω, F (N ω) * G (N ω) ∂P := by
  have hprob : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have h := covariance_nonneg_of_isPoissonRandomMeasure_of_monotone hN hF hG hFm hGm hF2 hG2
  rw [covariance_eq_sub hF2 hG2] at h; dsimp only [Pi.mul_apply] at h; linarith

/-- Antitone product-expectation Harris–FKG inequality for any `IsPoissonRandomMeasure P N Λ`. -/
theorem integral_mul_ge_of_isPoissonRandomMeasure_of_antitone
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {F G : Measure X → ℝ}
    (hF : Antitone F) (hG : Antitone G) (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : MemLp (fun ω ↦ F (N ω)) 2 P) (hG2 : MemLp (fun ω ↦ G (N ω)) 2 P) :
    (∫ ω, F (N ω) ∂P) * (∫ ω, G (N ω) ∂P) ≤ ∫ ω, F (N ω) * G (N ω) ∂P := by
  simpa only [integral_neg, neg_mul_neg] using
    integral_mul_ge_of_isPoissonRandomMeasure_of_monotone hN hF.neg hG.neg hFm.neg hGm.neg
      hF2.neg hG2.neg

/-- Mixed monotone–antitone product-expectation inequality for `IsPoissonRandomMeasure P N Λ`. -/
theorem integral_mul_le_of_isPoissonRandomMeasure_monotone_antitone
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {F G : Measure X → ℝ}
    (hF : Monotone F) (hG : Antitone G) (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : MemLp (fun ω ↦ F (N ω)) 2 P) (hG2 : MemLp (fun ω ↦ G (N ω)) 2 P) :
    ∫ ω, F (N ω) * G (N ω) ∂P ≤ (∫ ω, F (N ω) ∂P) * (∫ ω, G (N ω) ∂P) := by
  have h := integral_mul_ge_of_isPoissonRandomMeasure_of_monotone hN hF hG.neg hFm hGm.neg hF2
    hG2.neg
  simp only [mul_neg, integral_neg] at h; linarith

/-- Composing any family of measurable monotone functionals `Φ : ι → Measure X → ℝ` with a Poisson
random measure `IsPoissonRandomMeasure P N Λ` yields `IsPosAssociated (fun i ω ↦ Φ i (N ω)) P`. -/
theorem isPosAssociated_comp_of_isPoissonRandomMeasure {ι : Type*}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    (Φ : ι → Measure X → ℝ) (hΦ_mono : ∀ i, Monotone (Φ i)) (hΦ_meas : ∀ i, Measurable (Φ i)) :
    IsPosAssociated (fun i ω ↦ Φ i (N ω)) P :=
  isPosAssociated_iff.mpr fun _ τ _ _ hf hg hfm hgm hf2 hg2 ↦
    covariance_nonneg_of_isPoissonRandomMeasure_of_monotone hN
      (hf.comp fun _ _ hξ j ↦ hΦ_mono (τ j) hξ) (hg.comp fun _ _ hξ j ↦ hΦ_mono (τ j) hξ)
      (hfm.comp (measurable_pi_iff.mpr fun j ↦ hΦ_meas (τ j)))
      (hgm.comp (measurable_pi_iff.mpr fun j ↦ hΦ_meas (τ j))) hf2 hg2

/-- Increasing (`IsUpperSet`) event inequality (`ℝ`-valued) for `IsPoissonRandomMeasure`. -/
theorem measureReal_mul_le_inter_of_isPoissonRandomMeasure_isUpperSet
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {A B : Set (Measure X)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    P.real (N ⁻¹' A) * P.real (N ⁻¹' B) ≤ P.real (N ⁻¹' (A ∩ B)) := by
  rw [prm_real_preimage_eq hN hmA, prm_real_preimage_eq hN hmB,
    prm_real_preimage_eq hN (hmA.inter hmB)]
  exact poissonLaw_real_mul_le_inter_of_isUpperSet Λ hA hB hmA hmB

/-- Increasing (`IsUpperSet`) event inequality (`ℝ≥0∞`-valued) for `IsPoissonRandomMeasure`. -/
theorem measure_mul_le_inter_of_isPoissonRandomMeasure_isUpperSet
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {A B : Set (Measure X)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    P (N ⁻¹' A) * P (N ⁻¹' B) ≤ P (N ⁻¹' (A ∩ B)) := by
  have hprob : IsProbabilityMeasure P := hN.isProbabilityMeasure
  simpa [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal] using ENNReal.ofReal_le_ofReal
    (measureReal_mul_le_inter_of_isPoissonRandomMeasure_isUpperSet hN hA hB hmA hmB)

/-- Decreasing (`IsLowerSet`) event inequality (`ℝ`-valued) for `IsPoissonRandomMeasure`. -/
theorem measureReal_mul_le_inter_of_isPoissonRandomMeasure_isLowerSet
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {A B : Set (Measure X)}
    (hA : IsLowerSet A) (hB : IsLowerSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    P.real (N ⁻¹' A) * P.real (N ⁻¹' B) ≤ P.real (N ⁻¹' (A ∩ B)) := by
  rw [prm_real_preimage_eq hN hmA, prm_real_preimage_eq hN hmB,
    prm_real_preimage_eq hN (hmA.inter hmB)]
  exact poissonLaw_real_mul_le_inter_of_isLowerSet Λ hA hB hmA hmB

/-- Mixed increasing–decreasing event inequality (`ℝ`-valued) for `IsPoissonRandomMeasure`. -/
theorem measureReal_inter_le_mul_of_isPoissonRandomMeasure_upper_lower
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {A B : Set (Measure X)}
    (hA : IsUpperSet A) (hB : IsLowerSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    P.real (N ⁻¹' (A ∩ B)) ≤ P.real (N ⁻¹' A) * P.real (N ⁻¹' B) := by
  rw [prm_real_preimage_eq hN hmA, prm_real_preimage_eq hN hmB,
    prm_real_preimage_eq hN (hmA.inter hmB)]
  exact poissonLaw_real_inter_le_mul_of_isUpperSet_of_isLowerSet Λ hA hB hmA hmB
end PoissonRandomMeasureTransport

section Witnesses
private noncomputable def unitIntervalIntensity : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma unitIntervalIntensity_univ : unitIntervalIntensity Set.univ = 1 := by
  simp [unitIntervalIntensity, Real.volume_Icc]

private instance instIsFiniteMeasureUnitIntervalIntensity :
    IsFiniteMeasure unitIntervalIntensity := ⟨by simp [unitIntervalIntensity_univ]⟩

private lemma measurableSet_univ_ge (c : ℝ≥0∞) : MeasurableSet {ξ : Measure ℝ | c ≤ ξ Set.univ} :=
  measurableSet_le measurable_const (Measure.measurable_coe MeasurableSet.univ)

private lemma unitIntervalIntensity_void :
    (unitIntervalIntensity.poissonLaw).real {ξ : Measure ℝ | ξ Set.univ = 0} = Real.exp (-1) := by
  rw [show {ξ : Measure ℝ | ξ Set.univ = 0} =
      {ξ : Measure ℝ | ξ Set.univ ∈ ({(0 : ℝ≥0∞)} : Set ℝ≥0∞)} from rfl,
    poissonLaw_real_univ_mem_eq unitIntervalIntensity (measurableSet_singleton _),
    unitIntervalIntensity_univ, ENNReal.toNNReal_one,
    show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)} = {0} by ext n; simp]
  simpa using TauCeti.Probability.poissonMeasure_real_singleton_zero 1

private lemma unitIntervalIntensity_ge_one :
    (unitIntervalIntensity.poissonLaw).real {ξ : Measure ℝ | 1 ≤ ξ Set.univ} =
      1 - Real.exp (-1) := by
  have hsum :
      (poissonMeasure 1).real ({0} : Set ℕ) + (poissonMeasure 1).real ({0} : Set ℕ)ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right (measurableSet_singleton _).compl,
      Set.union_compl_self, probReal_univ]
  have h0 : (poissonMeasure 1).real ({0} : Set ℕ) = Real.exp (-1) := by
    simpa using TauCeti.Probability.poissonMeasure_real_singleton_zero 1
  rw [show {ξ : Measure ℝ | 1 ≤ ξ Set.univ} = {ξ : Measure ℝ | ξ Set.univ ∈ Set.Ici 1} from rfl,
    poissonLaw_real_univ_mem_eq unitIntervalIntensity measurableSet_Ici,
    unitIntervalIntensity_univ, ENNReal.toNNReal_one,
    show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' Set.Ici 1 = ({0} : Set ℕ)ᶜ by
      ext n; simp [Nat.one_le_iff_ne_zero]]; linarith

/-- Non-degenerate witness on `ℝ` (diffuse unit-rate Lebesgue intensity on `[0, 1]`) exhibiting two
nontrivial measurable increasing events with strict positive correlation under `Λ.poissonLaw`. -/
theorem exists_strict_fkg_poissonLaw_witness :
    ∃ (Λ : Measure ℝ) (_ : SigmaFinite Λ) (A B : Set (Measure ℝ)),
      IsUpperSet A ∧ IsUpperSet B ∧ MeasurableSet A ∧ MeasurableSet B ∧
      0 < (Λ.poissonLaw).real A ∧ (Λ.poissonLaw).real A < 1 ∧
      0 < (Λ.poissonLaw).real B ∧ (Λ.poissonLaw).real B < 1 ∧
      (Λ.poissonLaw).real A * (Λ.poissonLaw).real B < (Λ.poissonLaw).real (A ∩ B) := by
  let A : Set (Measure ℝ) := {ξ | 1 ≤ ξ Set.univ}; let B : Set (Measure ℝ) := {ξ | 2 ≤ ξ Set.univ}
  have hPA : (unitIntervalIntensity.poissonLaw).real A = 1 - Real.exp (-1) :=
    unitIntervalIntensity_ge_one
  have hPA_pos : 0 < (unitIntervalIntensity.poissonLaw).real A := by
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hPA_lt : (unitIntervalIntensity.poissonLaw).real A < 1 := by linarith [Real.exp_pos (-1)]
  have hPB_pos : 0 < (unitIntervalIntensity.poissonLaw).real B := by
    rw [show B = {ξ : Measure ℝ | ξ Set.univ ∈ Set.Ici (2 : ℝ≥0∞)} from rfl,
      poissonLaw_real_univ_mem_eq unitIntervalIntensity measurableSet_Ici,
      unitIntervalIntensity_univ, ENNReal.toNNReal_one]
    exact (ENNReal.toReal_pos ((TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff 1 2).mpr
      (Or.inl one_ne_zero)) (measure_ne_top _ _)).trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr (by norm_num)))
  have hBA : B ⊆ A := fun _ h2 ↦ le_trans (show (1 : ℝ≥0∞) ≤ 2 by norm_num) h2
  refine ⟨unitIntervalIntensity, inferInstance, A, B, fun _ _ hξ h1 ↦ h1.trans (hξ Set.univ),
    fun _ _ hξ h2 ↦ h2.trans (hξ Set.univ), measurableSet_univ_ge 1, measurableSet_univ_ge 2,
    hPA_pos, hPA_lt, hPB_pos, (measureReal_mono hBA).trans_lt hPA_lt, ?_⟩
  rw [Set.inter_eq_right.mpr hBA]
  exact (mul_lt_mul_of_pos_right hPA_lt hPB_pos).trans_eq (one_mul _)

/-- Sharpness witness on `ℝ` (diffuse unit-rate Lebesgue intensity on `[0, 1]`) showing that
dropping monotonicity of the second functional reverses the Harris–FKG inequality strictly. -/
theorem exists_non_monotone_neg_corr_poissonLaw_witness :
    ∃ (Λ : Measure ℝ) (_ : SigmaFinite Λ) (F G : Measure ℝ → ℝ),
      Measurable F ∧ Measurable G ∧ Monotone F ∧ ¬ Monotone G ∧
      MemLp F 2 Λ.poissonLaw ∧ MemLp G 2 Λ.poissonLaw ∧ cov[F, G; Λ.poissonLaw] < 0 ∧
      ∫ ξ, F ξ * G ξ ∂Λ.poissonLaw < (∫ ξ, F ξ ∂Λ.poissonLaw) * (∫ ξ, G ξ ∂Λ.poissonLaw) := by
  let A : Set (Measure ℝ) := {ξ | 1 ≤ ξ Set.univ}; let C : Set (Measure ℝ) := {ξ | ξ Set.univ = 0}
  have hA_meas : MeasurableSet A := measurableSet_univ_ge 1
  have hC_meas : MeasurableSet C :=
    measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
  let F : Measure ℝ → ℝ := A.indicator 1; let G : Measure ℝ → ℝ := C.indicator 1
  have hG_not_mono : ¬ Monotone G := fun hmono ↦ by
    have hle := hmono (zero_le_measure (Measure.dirac (0 : ℝ)))
    have hG0 : G 0 = 1 := by simp [G, C]
    have hGd : G (Measure.dirac 0) = 0 := by simp [G, C]
    linarith
  have hF2 : MemLp F 2 unitIntervalIntensity.poissonLaw := memLp_ind hA_meas
  have hG2 : MemLp G 2 unitIntervalIntensity.poissonLaw := memLp_ind hC_meas
  have hAC_empty : A ∩ C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ξ ⟨h1, h0⟩ ↦ by
    change 1 ≤ ξ Set.univ at h1; rw [show ξ Set.univ = 0 from h0] at h1; norm_num at h1
  have hintFG : ∫ ξ, F ξ * G ξ ∂unitIntervalIntensity.poissonLaw = 0 := by
    rw [ind_mul_int hA_meas hC_meas, hAC_empty, measureReal_empty]
  have hprod_pos : 0 < (∫ ξ, F ξ ∂unitIntervalIntensity.poissonLaw) *
      (∫ ξ, G ξ ∂unitIntervalIntensity.poissonLaw) := by
    rw [integral_indicator_one hA_meas, integral_indicator_one hC_meas,
      unitIntervalIntensity_ge_one, unitIntervalIntensity_void]
    exact mul_pos (by linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)])
      (Real.exp_pos (-1))
  have hcov_neg : cov[F, G; unitIntervalIntensity.poissonLaw] < 0 := by
    rw [covariance_eq_sub hF2 hG2]; dsimp only [Pi.mul_apply]; linarith
  exact ⟨unitIntervalIntensity, inferInstance, F, G, measurable_one.indicator hA_meas,
    measurable_one.indicator hC_meas, mono_ind fun _ _ hξ h1 ↦ h1.trans (hξ Set.univ),
    hG_not_mono, hF2, hG2, hcov_neg, by linarith⟩
end Witnesses
end ProbabilityTheory
