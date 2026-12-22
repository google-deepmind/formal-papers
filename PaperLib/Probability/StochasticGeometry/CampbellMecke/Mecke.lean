module

public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Sampling.Mecke

/-!
# Forward and Converse Slivnyak–Mecke Characterization

This module establishes the forward and converse Slivnyak–Mecke insertion characterization for
Poisson random measures with sigma-finite intensity `Λ`, bridging finite Poisson laws via infinite
product decompositions and solving the Laplace-functional integral equation for the converse.

## Main declarations

- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_mecke`: forward Slivnyak–Mecke insertion
  identity for Poisson random measures with sigma-finite intensity.
- `TauCeti.Probability.isPoissonRandomMeasure_of_lintegral_mecke`: converse Slivnyak–Mecke theorem
  recovering the Poisson Laplace functional from the insertion identity.
- `TauCeti.Probability.isPoissonRandomMeasure_iff_lintegral_mecke`: full equivalence characterizing
  Poisson random measures via Mecke's insertion identity.

## References

* Howard H. Yang, Ahmed Arafa, Tony Q. S. Quek, H. Vincent Poor, *Spatiotemporal Analysis for
  Age of Information in Random Access Networks under Last-Come First-Serve with Replacement
  Protocol*, arXiv:2109.08825 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Forward and converse Slivnyak–Mecke characterization -/

namespace TauCeti.Probability

section Mecke

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

private lemma lintegral_mecke_finitePoissonLaw (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q]
    {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ξ, ∫⁻ y, g (y, ξ) ∂ξ ∂finitePoissonLaw r Q =
      (r : ℝ≥0∞) * ∫⁻ y, ∫⁻ ξ, g (y, ξ + Measure.dirac y) ∂finitePoissonLaw r Q ∂Q := by
  let Ψ : Measure X → ℝ≥0∞ := fun ξ ↦
    {ξ : Measure X | ξ univ < ∞}.indicator (fun ξ ↦ ∫⁻ y, g (y, ξ) ∂ξ) ξ
  have hΨ : Measurable Ψ := by
    simpa only [Ψ, Measure.restrict_univ] using
      Measure.measurable_indicator_lt_top_setLIntegral MeasurableSet.univ hg
  have hae : (fun ξ : Measure X ↦ ∫⁻ y, g (y, ξ) ∂ξ) =ᵐ[finitePoissonLaw r Q] Ψ := by
    filter_upwards [ae_isFiniteMeasure_finitePoissonLaw r Q] with ξ _
    simp [Ψ, measure_lt_top ξ univ]
  rw [lintegral_congr_ae hae, lintegral_finitePoissonLaw r Q hΨ]
  have hpref (n : ℕ) : (Measure.infinitePi fun _ : ℕ ↦ Q).map
      (fun x : ℕ → X ↦ fun i : Fin n ↦ x i) = Measure.pi (fun _ : Fin n ↦ Q) := by
    simpa only [ProbabilityMeasure.coe_mk] using
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const ⟨Q, inferInstance⟩ n
  have hstep (n : ℕ) :
      (∫⁻ x : ℕ → X, Ψ (∑ i ∈ Finset.range n, Measure.dirac (x i))
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) =
      ∫⁻ z : Fin n → X, ∫⁻ y, g (y, ∑ i, Measure.dirac (z i))
        ∂(∑ i, Measure.dirac (z i)) ∂Measure.pi (fun _ : Fin n ↦ Q) := by
    let F : (Fin n → X) → ℝ≥0∞ := fun z ↦
      ∫⁻ y, g (y, ∑ i, Measure.dirac (z i)) ∂(∑ i, Measure.dirac (z i))
    have hF : Measurable F := by
      dsimp [F]
      simp_rw [lintegral_finsetSum_dirac (f := fun y ↦ g (y, _)) _ _
        (hg.comp (measurable_id.prodMk measurable_const))]
      exact Finset.measurable_sum _ fun i _ ↦ hg.comp (by fun_prop)
    have hpt (x : ℕ → X) :
        Ψ (∑ i ∈ Finset.range n, Measure.dirac (x i)) = F (fun i : Fin n ↦ x i) := by
      simp [Ψ, F, (Fin.sum_univ_eq_sum_range _ n).symm]
    simp_rw [hpt]
    rw [← hpref n, lintegral_map hF (by fun_prop)]
  simp_rw [hstep]
  rw [Q.lintegral_finsetSum_dirac_poissonMeasure_pi r hg]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  have hg_y : Measurable fun ξ : Measure X ↦ g (y, ξ + Measure.dirac y) :=
    hg.comp (measurable_const.prodMk (measurable_id.add measurable_const))
  rw [lintegral_finitePoissonLaw r Q hg_y]
  refine lintegral_congr fun n ↦ ?_
  let G : (Fin n → X) → ℝ≥0∞ := fun z ↦
    g (y, Measure.dirac y + ∑ i : Fin n, Measure.dirac (z i))
  have hG : Measurable G := hg.comp (by fun_prop)
  rw [← hpref n, lintegral_map hG (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  dsimp [G]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (x i)) n, add_comm (Measure.dirac y)]

private lemma lintegral_mecke_finitePoissonLawOf (μ : Measure X) [IsFiniteMeasure μ]
    {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ξ, ∫⁻ y, g (y, ξ) ∂ξ ∂μ.finitePoissonLawOf =
      ∫⁻ y, ∫⁻ ξ, g (y, ξ + Measure.dirac y) ∂μ.finitePoissonLawOf ∂μ := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [Measure.finitePoissonLawOf_zero, lintegral_zero_measure]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hset : MeasurableSet {ξ : Measure X | ξ univ = 0} :=
      measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
    have hae : ∀ᵐ ξ ∂Measure.dirac (0 : Measure X), ξ univ = 0 := by
      rw [ae_iff]
      change (Measure.dirac (0 : Measure X)) {ξ | ξ univ = 0}ᶜ = 0
      rw [Measure.dirac_apply' _ hset.compl]
      simp
    filter_upwards [hae] with ξ hξ
    rw [Measure.measure_univ_eq_zero.mp hξ, lintegral_zero_measure]
    rfl
  · let : NeZero μ := ⟨hμ⟩
    rw [Measure.finitePoissonLawOf_def, lintegral_mecke_finitePoissonLaw _ _ hg,
      ← smul_eq_mul, ← lintegral_smul_measure, smul_smul,
      ENNReal.coe_toNNReal (measure_ne_top μ univ),
      ENNReal.mul_inv_cancel (NeZero.ne (μ univ)) (measure_ne_top μ univ), one_smul]

private lemma sum_eq_add_domRestrict_compl (ξ : ℕ → Measure X) (k : ℕ) :
    Measure.sum ξ = ξ k + Measure.sum (({k}ᶜ : Set ℕ).domRestrict ξ) := by
  ext s hs
  rw [Measure.sum_apply _ hs, add_apply, Measure.sum_apply _ hs, tsum_eq_add_tsum_ite k]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := ({k}ᶜ : Set ℕ))
    (fun n hn ↦ by by_contra hnk; exact hn (by simp [show n = k by simpa using hnk]))]
  exact tsum_congr fun j ↦ by simp [show (j : ℕ) ≠ k from j.property, Set.domRestrict]

private def lintegralTruncParam {α : Type*} (Λ : Measure X) [SigmaFinite Λ]
    (h : α × X × Measure X → ℝ≥0∞) (p : α × Measure X) : ℝ≥0∞ :=
  ∑' n, {q : α × Measure X | q.2 (disjointed (spanningSets Λ) n) < ∞}.indicator
    (fun q ↦ ∫⁻ y in disjointed (spanningSets Λ) n, h (q.1, y, q.2) ∂q.2) p

private lemma measurable_lintegralTruncParam {α : Type*} [MeasurableSpace α] (Λ : Measure X)
    [SigmaFinite Λ] {h : α × X × Measure X → ℝ≥0∞} (hh : Measurable h) :
    Measurable (lintegralTruncParam Λ h) :=
  Measurable.tsum fun n ↦ Measure.measurable_indicator_lt_top_setLIntegral_param
    (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n) hh

private lemma lintegralTruncParam_eq_of_lt_top {α : Type*} (Λ : Measure X)
    [SigmaFinite Λ] (h : α × X × Measure X → ℝ≥0∞) (a : α) (μ : Measure X)
    (hfin : ∀ n, μ (disjointed (spanningSets Λ) n) < ∞) :
    lintegralTruncParam Λ h (a, μ) = ∫⁻ y, h (a, y, μ) ∂μ := by
  have hterm (n : ℕ) :
      {q : α × Measure X | q.2 (disjointed (spanningSets Λ) n) < ∞}.indicator
        (fun q ↦ ∫⁻ y in disjointed (spanningSets Λ) n, h (q.1, y, q.2) ∂q.2) (a, μ) =
        ∫⁻ y in disjointed (spanningSets Λ) n, h (a, y, μ) ∂μ := by simp [hfin n]
  dsimp [lintegralTruncParam]
  simp_rw [hterm]
  rw [← lintegral_sum_measure,
    ← Measure.restrict_iUnion (disjoint_disjointed _)
      (MeasurableSet.disjointed (measurableSet_spanningSets Λ)),
    iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]

private lemma ae_disjointed_spanningSets_lt_top [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, ∀ n, N ω (disjointed (spanningSets Λ) n) < ∞ :=
  ae_all_iff.mpr fun n ↦ h.ae_lt_top (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n)
    ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top Λ n))

private lemma lintegral_mecke_poissonLaw (Λ : Measure X) [SigmaFinite Λ]
    {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ν, ∫⁻ x, g (x, ν) ∂ν ∂Λ.poissonLaw =
      ∫⁻ x, ∫⁻ ν, g (x, ν + Measure.dirac x) ∂Λ.poissonLaw ∂Λ := by
  let M : ℕ → Measure (Measure X) := fun k ↦ (Λ.poissonPiece k).finitePoissonLawOf
  let P_pi : Measure (ℕ → Measure X) := Measure.infinitePi M
  let Ψ : Measure X → ℝ≥0∞ := fun ν ↦ lintegralTruncParam Λ (fun q : Unit × X × Measure X ↦
    g (q.2.1, q.2.2)) ((), ν)
  have hΨ : Measurable Ψ := (measurable_lintegralTruncParam Λ (hg.comp measurable_snd)).comp
    ((measurable_const (a := ())).prodMk measurable_id)
  have hae_law := ae_disjointed_spanningSets_lt_top (isPoissonRandomMeasure_poissonLaw Λ)
  have hlhs_eq : ∫⁻ ν, ∫⁻ x, g (x, ν) ∂ν ∂Λ.poissonLaw = ∫⁻ ν, Ψ ν ∂Λ.poissonLaw :=
    lintegral_congr_ae (hae_law.mono fun ν hν ↦
      (lintegralTruncParam_eq_of_lt_top Λ (fun q : Unit × X × Measure X ↦ g (q.2.1, q.2.2))
        () ν hν).symm)
  rw [hlhs_eq, Measure.lintegral_poissonLaw Λ hΨ]
  let rest (k : ℕ) (ξ : ℕ → Measure X) : Measure X :=
    Measure.sum (({k}ᶜ : Set ℕ).domRestrict ξ)
  have hrest_meas (k : ℕ) : Measurable (rest k) :=
    Measure.measurable_sum.comp (Set.measurable_restrict ({k}ᶜ : Set ℕ))
  let Φ : Measure X × Measure X → ℝ≥0∞ := fun p ↦
    {μ : Measure X | μ univ < ∞}.indicator (fun μ ↦ ∫⁻ x, g (x, μ + p.2) ∂μ) p.1
  have hΦ_meas : Measurable Φ := by
    have h := Measure.measurable_indicator_lt_top_setLIntegral_param (α := Measure X)
      MeasurableSet.univ (g := fun q : Measure X × X × Measure X ↦ g (q.2.1, q.2.2 + q.1))
      (hg.comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).add measurable_fst)))
    convert h.comp measurable_swap using 1
    ext ⟨μ, η⟩
    simp only [Φ, Function.comp_apply, Prod.swap_prod_mk, Measure.restrict_univ]
    rfl
  have hae_coord : ∀ᵐ ξ ∂P_pi, ∀ k, IsFiniteMeasure (ξ k) := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hset : MeasurableSet {μ : Measure X | IsFiniteMeasure μ} := by
      simpa only [isFiniteMeasure_iff] using
        measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const
    have hM_fin : ∀ᵐ μ ∂M k, IsFiniteMeasure μ := by
      dsimp [M]; rw [Measure.finitePoissonLawOf_def]
      exact ae_isFiniteMeasure_finitePoissonLaw _ _
    exact (ae_map_iff (measurable_pi_apply k).aemeasurable hset).mp
      ((Measure.infinitePi_map_eval M k).symm ▸ hM_fin)
  have hae_sum_D : ∀ᵐ ξ ∂P_pi, ∀ n, (Measure.sum ξ) (disjointed (spanningSets Λ) n) < ∞ := by
    have hset : MeasurableSet {ν : Measure X | ∀ n, ν (disjointed (spanningSets Λ) n) < ∞} := by
      have heq : {ν : Measure X | ∀ n, ν (disjointed (spanningSets Λ) n) < ∞} =
          ⋂ n, {ν | ν (disjointed (spanningSets Λ) n) < ∞} := by ext; simp
      rw [heq]
      exact MeasurableSet.iInter fun n ↦ measurableSet_lt
        (Measure.measurable_coe (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n))
        measurable_const
    rw [Measure.poissonLaw_def] at hae_law
    exact (ae_map_iff Measure.measurable_sum.aemeasurable hset).mp hae_law
  have hae_pi : (fun ξ : ℕ → Measure X ↦ Ψ (Measure.sum ξ)) =ᵐ[P_pi]
      fun ξ ↦ ∑' k, Φ (ξ k, rest k ξ) := by
    filter_upwards [hae_sum_D, hae_coord] with ξ hξD hξfin
    dsimp only [Ψ]
    rw [lintegralTruncParam_eq_of_lt_top Λ _ () (Measure.sum ξ) hξD, lintegral_sum_measure]
    refine tsum_congr fun k ↦ ?_
    let := hξfin k
    simp only [Φ, mem_ofPred_eq, measure_lt_top (ξ k) univ, indicator_of_mem]
    congr 1 with x
    rw [← sum_eq_add_domRestrict_compl ξ k]
  change ∫⁻ ξ, Ψ (Measure.sum ξ) ∂P_pi = _
  rw [lintegral_congr_ae hae_pi,
    lintegral_tsum (f := fun (k : ℕ) (ξ : ℕ → Measure X) ↦ Φ (ξ k, rest k ξ)) fun k ↦
      (hΦ_meas.comp ((measurable_pi_apply k).prodMk (hrest_meas k))).aemeasurable]
  have hpiece (k : ℕ) :
      ∫⁻ ξ, Φ (ξ k, rest k ξ) ∂P_pi =
        ∫⁻ x, ∫⁻ ν, g (x, ν + Measure.dirac x) ∂Λ.poissonLaw ∂Λ.poissonPiece k := by
    have hind : IndepFun (fun ξ : ℕ → Measure X ↦ ξ k) (rest k) P_pi := by
      have hdom := indepFun_domRestrict_infinitePi M (S := ({k} : Set ℕ)) (T := ({k}ᶜ : Set ℕ))
        disjoint_compl_right
      have h1 : Measurable fun y : ↥({k} : Set ℕ) → Measure X ↦ y ⟨k, rfl⟩ :=
        measurable_pi_apply _
      exact hdom.comp h1 Measure.measurable_sum
    have hpair : P_pi.map (fun ξ : ℕ → Measure X ↦ (ξ k, rest k ξ)) =
        (M k).prod (P_pi.map (rest k)) := by
      rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable
        (hrest_meas k).aemeasurable, Measure.infinitePi_map_eval]
    rw [← lintegral_map hΦ_meas ((measurable_pi_apply k).prodMk (hrest_meas k)), hpair,
      lintegral_prod_symm _ hΦ_meas.aemeasurable]
    have dinner (η : Measure X) :
        ∫⁻ μ, Φ (μ, η) ∂M k =
          ∫⁻ x, ∫⁻ μ, g (x, μ + Measure.dirac x + η) ∂M k ∂Λ.poissonPiece k := by
      have hM_fin : ∀ᵐ μ ∂M k, IsFiniteMeasure μ := by
        dsimp [M]; rw [Measure.finitePoissonLawOf_def]
        exact ae_isFiniteMeasure_finitePoissonLaw _ _
      have haeM : (fun μ ↦ Φ (μ, η)) =ᵐ[M k] fun μ ↦ ∫⁻ x, g (x, μ + η) ∂μ :=
        hM_fin.mono fun μ _ ↦ by simp [Φ, measure_lt_top μ univ]
      rw [lintegral_congr_ae haeM]
      exact lintegral_mecke_finitePoissonLawOf (Λ.poissonPiece k)
        (hg.comp (measurable_fst.prodMk (measurable_snd.add measurable_const)))
    simp_rw [dinner]
    have hswap_m : Measurable fun q : Measure X × X ↦
        ∫⁻ μ, g (q.2, μ + Measure.dirac q.2 + q.1) ∂M k :=
      Measurable.lintegral_prod_right'
        (hg.comp ((measurable_snd.comp measurable_fst).prodMk
          (((measurable_snd.add (Measure.measurable_dirac.comp
            (measurable_snd.comp measurable_fst)))).add (measurable_fst.comp measurable_fst))))
    rw [lintegral_lintegral_swap (f := fun η x ↦
      ∫⁻ μ, g (x, μ + Measure.dirac x + η) ∂M k) hswap_m.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    let H : Measure X × Measure X → ℝ≥0∞ := fun p ↦ g (x, (p.1 + p.2) + Measure.dirac x)
    have hH : Measurable H :=
      hg.comp (measurable_const.prodMk (Measure.measurable_add_measure.add measurable_const))
    have hinner (η : Measure X) :
        (∫⁻ μ, g (x, μ + Measure.dirac x + η) ∂M k) = ∫⁻ μ, H (μ, η) ∂M k :=
      lintegral_congr fun μ ↦ by dsimp [H]; rw [add_right_comm]
    simp_rw [hinner]
    rw [← lintegral_prod_symm _ hH.aemeasurable, ← hpair,
      lintegral_map hH ((measurable_pi_apply k).prodMk (hrest_meas k)),
      Measure.lintegral_poissonLaw Λ (g := fun ν ↦ g (x, ν + Measure.dirac x))
        (hg.comp (measurable_const.prodMk (measurable_id.add measurable_const)))]
    exact lintegral_congr fun ξ ↦ by dsimp [H]; rw [← sum_eq_add_domRestrict_compl ξ k]
  simp_rw [hpiece]
  rw [← lintegral_sum_measure, Measure.sum_poissonPiece]

/-- **Forward Slivnyak–Mecke theorem.** For any Poisson random measure `N` with sigma-finite
intensity `Λ` and any jointly measurable `g : X × Measure X → ℝ≥0∞`, integrating `g (x, N ω)`
against `N ω` and `P` equals integrating `g (x, N ω + Measure.dirac x)` against `P` and `Λ`. -/
theorem IsPoissonRandomMeasure.lintegral_mecke [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P =
      ∫⁻ x, ∫⁻ ω, g (x, N ω + Measure.dirac x) ∂P ∂Λ := by
  let Ψ : Measure X → ℝ≥0∞ := fun ν ↦ lintegralTruncParam Λ (fun q : Unit × X × Measure X ↦
    g (q.2.1, q.2.2)) ((), ν)
  have hΨ : Measurable Ψ := (measurable_lintegralTruncParam Λ (hg.comp measurable_snd)).comp
    ((measurable_const (a := ())).prodMk measurable_id)
  have haeP : (fun ω ↦ ∫⁻ x, g (x, N ω) ∂N ω) =ᵐ[P] fun ω ↦ Ψ (N ω) :=
    (ae_disjointed_spanningSets_lt_top h).mono fun ω hω ↦
      (lintegralTruncParam_eq_of_lt_top Λ
        (fun q : Unit × X × Measure X ↦ g (q.2.1, q.2.2)) () (N ω) hω).symm
  have haeL : (fun ν : Measure X ↦ ∫⁻ x, g (x, ν) ∂ν) =ᵐ[Λ.poissonLaw] Ψ :=
    (ae_disjointed_spanningSets_lt_top (isPoissonRandomMeasure_poissonLaw Λ)).mono fun ν hν ↦
      (lintegralTruncParam_eq_of_lt_top Λ
        (fun q : Unit × X × Measure X ↦ g (q.2.1, q.2.2)) () ν hν).symm
  rw [lintegral_congr_ae haeP, ← lintegral_map hΨ h.measurable, h.map_eq_poissonLaw,
    ← lintegral_congr_ae haeL, lintegral_mecke_poissonLaw Λ hg]
  refine lintegral_congr fun x ↦ ?_
  have hg_x : Measurable fun ν : Measure X ↦ g (x, ν + Measure.dirac x) :=
    hg.comp (measurable_const.prodMk (measurable_id.add measurable_const))
  rw [← h.map_eq_poissonLaw, lintegral_map hg_x h.measurable]

private lemma expNeg_ofReal_mul {t : ℝ} (ht : 0 ≤ t) {a : ℝ≥0∞} (ha : a ≠ ∞) :
    (ENNReal.expNeg (ENNReal.ofReal t * a) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-t * a.toReal)) := by
  have ha_eq : a = (a.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal ha).symm
  have ht_eq : ENNReal.ofReal t = (Real.toNNReal t : ℝ≥0∞) := rfl
  rw [ha_eq, ht_eq, ← ENNReal.coe_mul, ENNReal.expNeg_coe]
  simp only [ENNReal.coe_toReal, NNReal.coe_mul, Real.coe_toNNReal t ht, neg_mul]
  rfl

private lemma intervalIntegral_mul_exp_neg (a s : ℝ) :
    ∫ t in (0 : ℝ)..s, a * Real.exp (-t * a) = 1 - Real.exp (-s * a) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t * a)) (a * Real.exp (-t * a)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ -t * a) (-a) t := by
      simpa using (hasDerivAt_id t).neg.mul_const a
    convert h1.exp.const_sub 1 using 1
    ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 s)

private lemma setLIntegral_Ioc_mul_expNeg (a : ℝ≥0∞) (ha : a ≠ ∞) {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ t in Ioc (0 : ℝ) s, a * (ENNReal.expNeg (ENNReal.ofReal t * a) : ℝ≥0∞) ∂volume) =
      ENNReal.ofReal (1 - Real.exp (-s * a.toReal)) := by
  have hcongr : EqOn (fun t : ℝ ↦ a * (ENNReal.expNeg (ENNReal.ofReal t * a) : ℝ≥0∞))
      (fun t : ℝ ↦ ENNReal.ofReal (a.toReal * Real.exp (-t * a.toReal))) (Ioc 0 s) := by
    intro t ht
    dsimp only
    rw [expNeg_ofReal_mul ht.1.le ha, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ha]
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)),
    ← intervalIntegral.integral_of_le hs, intervalIntegral_mul_exp_neg]

private lemma ode_exp_solution_of_integral_eq {φ h : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hh_cont : Continuous h)
    (hint_eq : ∀ {s : ℝ}, 0 ≤ s → 1 - φ s = ∫ t in (0 : ℝ)..s, h t * φ t) :
    φ 1 = Real.exp (-(∫ t in (0 : ℝ)..1, h t)) := by
  let ψ : ℝ → ℝ := fun s ↦ 1 - ∫ t in (0 : ℝ)..s, h t * φ t
  let K : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, h t
  let F : ℝ → ℝ := fun s ↦ ψ s * Real.exp (K s)
  have hF_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt F 0 (Ici 0) s := by
    intro s hs
    have hψs : ψ s = φ s := by dsimp [ψ]; linarith [hint_eq hs]
    have hdψ : HasDerivAt ψ (-(h s * φ s)) s := by
      simpa using ((hh_cont.mul hφ_cont).integral_hasStrictDerivAt 0 s).hasDerivAt.const_sub 1
    have hdK : HasDerivAt K (h s) s := (hh_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
    convert (hdψ.mul hdK.exp).hasDerivWithinAt using 1
    rw [hψs]; ring
  have hF_eq : F 1 = F 0 :=
    Convex.is_const_of_fderivWithin_eq_zero (convex_Ici 0)
      (fun x hx ↦ (hF_deriv x hx).hasFDerivWithinAt.differentiableWithinAt)
      (fun x hx ↦ by
        simpa using (hF_deriv x hx).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Ici 0) x hx))
      (by simp : (1 : ℝ) ∈ Ici 0) (by simp : (0 : ℝ) ∈ Ici 0)
  have hψ1 : ψ 1 = φ 1 := by dsimp [ψ]; linarith [hint_eq (by norm_num : (0 : ℝ) ≤ 1)]
  have hF0 : F 0 = 1 := by simp [F, ψ, K]
  rw [hF0] at hF_eq; dsimp [F] at hF_eq; rw [hψ1] at hF_eq
  calc φ 1 = (φ 1 * Real.exp (K 1)) * Real.exp (-K 1) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (-K 1) := by rw [hF_eq, one_mul]

private lemma laplaceFunctional_bounded_of_mecke [IsProbabilityMeasure P] [SigmaFinite Λ]
    (hN : Measurable N)
    (hMecke : ∀ g : X × Measure X → ℝ≥0∞, Measurable g →
      ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, g (x, N ω + Measure.dirac x) ∂P ∂Λ)
    {B : Set X} (hB : MeasurableSet B) (hB_lt : Λ B < ∞)
    {u : X → ℝ≥0} (hu : Measurable u) (hsupp : ∀ x ∉ B, u x = 0)
    {C : ℝ≥0} (hbdd : ∀ x, u x ≤ C) :
    P.laplaceFunctional N (fun x ↦ (u x : ℝ≥0∞)) =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (u x : ℝ≥0∞) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) := by
  have hu_enn : Measurable fun x ↦ (u x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hu
  have hNB_eq : ∫⁻ ω, N ω B ∂P = Λ B := by
    simpa [lintegral_indicator_one hB] using
      hMecke (fun p ↦ B.indicator 1 p.1) ((measurable_one.indicator hB).comp measurable_fst)
  have hNB_ae : ∀ᵐ ω ∂P, N ω B < ∞ :=
    MeasureTheory.ae_lt_top ((Measure.measurable_coe hB).comp hN) (hNB_eq ▸ hB_lt.ne)
  let I : Measure X → ℝ≥0∞ := fun μ ↦ ∫⁻ x, (u x : ℝ≥0∞) ∂μ
  have hI_meas : Measurable I := Measure.measurable_lintegral hu_enn
  have hI_ae : ∀ᵐ ω ∂P, I (N ω) < ∞ := hNB_ae.mono fun ω hω ↦ by
    have hle : I (N ω) ≤ (C : ℝ≥0∞) * N ω B := by
      calc I (N ω) ≤ ∫⁻ x, B.indicator (fun _ ↦ (C : ℝ≥0∞)) x ∂N ω := lintegral_mono fun x ↦ by
            by_cases hx : x ∈ B
            · simpa [hx] using ENNReal.coe_le_coe.mpr (hbdd x)
            · simp [hx, hsupp x hx]
        _ = (C : ℝ≥0∞) * N ω B := lintegral_indicator_const hB _
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hω)
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, Real.exp (-max s 0 * (I (N ω)).toReal) ∂P
  let h : ℝ → ℝ := fun t ↦ ∫ x, (u x : ℝ) * Real.exp (-max t 0 * (u x : ℝ)) ∂Λ
  have hexp_le_one (s : ℝ) (y : ℝ) (hy : 0 ≤ y) : Real.exp (-max s 0 * y) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right s 0)) hy)
  have hint_exp (s : ℝ) : Integrable (fun ω ↦ Real.exp (-max s 0 * (I (N ω)).toReal)) P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · have hm := hI_meas.comp hN; exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hexp_le_one s _ ENNReal.toReal_nonneg
  have hφ_cont : Continuous φ :=
    continuous_of_dominated (fun s ↦ (hint_exp s).1)
      (fun s ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact hexp_le_one s _ ENNReal.toReal_nonneg)
      (integrable_const 1) (ae_of_all _ fun _ ↦ by fun_prop)
  have hh_dom : Integrable (B.indicator fun _ : X ↦ (C : ℝ)) Λ :=
    (integrableOn_const (C := (C : ℝ)) hB_lt.ne (by simp)).integrable_indicator hB
  have hh_le_dom (t : ℝ) (x : X) :
      ‖(u x : ℝ) * Real.exp (-max t 0 * (u x : ℝ))‖ ≤ B.indicator (fun _ ↦ (C : ℝ)) x := by
    rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))]
    by_cases hx : x ∈ B
    · simp only [hx, indicator_of_mem]
      exact (mul_le_of_le_one_right (NNReal.coe_nonneg _)
        (hexp_le_one t _ (NNReal.coe_nonneg _))).trans (hbdd x)
    · simp [hx, hsupp x hx]
  have hh_int_all (t : ℝ) :
      Integrable (fun x ↦ (u x : ℝ) * Real.exp (-max t 0 * (u x : ℝ))) Λ := by
    refine hh_dom.mono' ?_ (ae_of_all _ (hh_le_dom t))
    exact ((NNReal.continuous_coe.measurable.comp hu).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp hu)))).aestronglyMeasurable
  have hh_cont : Continuous h :=
    continuous_of_dominated (fun t ↦ (hh_int_all t).1) (fun t ↦ ae_of_all _ (hh_le_dom t))
      hh_dom (ae_of_all _ fun _ ↦ by fun_prop)
  have hφ_ofReal {s : ℝ} (hs : 0 ≤ s) :
      ENNReal.ofReal (φ s) =
        P.laplaceFunctional N (fun x ↦ ENNReal.ofReal s * (u x : ℝ≥0∞)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint_exp s) (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      Measure.laplaceFunctional_def]
    refine lintegral_congr_ae (hI_ae.mono fun ω hω ↦ ?_)
    dsimp only
    rw [lintegral_const_mul (ENNReal.ofReal s) hu_enn, max_eq_left hs]
    exact (expNeg_ofReal_mul hs hω.ne).symm
  have hh_ofReal {t : ℝ} (ht : 0 ≤ t) :
      ENNReal.ofReal (h t) =
        ∫⁻ x, (u x : ℝ≥0∞) * (ENNReal.expNeg (ENNReal.ofReal t * (u x : ℝ≥0∞)) : ℝ≥0∞) ∂Λ := by
    rw [ofReal_integral_eq_lintegral_ofReal (hh_int_all t)
      (ae_of_all _ fun _ ↦ mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))]
    refine lintegral_congr fun x ↦ ?_
    rw [max_eq_left ht, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      expNeg_ofReal_mul ht ENNReal.coe_ne_top, ENNReal.coe_toReal]
  have hφ_nonneg (s : ℝ) : 0 ≤ φ s := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hh_nonneg (t : ℝ) : 0 ≤ h t :=
    integral_nonneg fun _ ↦ mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)
  have hφ_le_one (s : ℝ) : φ s ≤ 1 := by
    calc φ s ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
          integral_mono (hint_exp s) (integrable_const 1) fun _ ↦
            hexp_le_one s _ ENNReal.toReal_nonneg
      _ = 1 := by simp
  have hint_eq {s : ℝ} (hs : 0 ≤ s) : 1 - φ s = ∫ t in (0 : ℝ)..s, h t * φ t := by
    have h_ofR : ENNReal.ofReal (∫ t in (0 : ℝ)..s, h t * φ t) = ENNReal.ofReal (1 - φ s) := by
      rw [intervalIntegral.integral_of_le hs,
        ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ h x * φ x)
          ((hh_cont.mul hφ_cont).integrableOn_Ioc)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦
            mul_nonneg (hh_nonneg t) (hφ_nonneg t))]
      have hcongr_t : EqOn (fun t : ℝ ↦ ENNReal.ofReal (h t * φ t))
          (fun t : ℝ ↦ ∫⁻ ω, I (N ω) *
            (ENNReal.expNeg (ENNReal.ofReal t * I (N ω)) : ℝ≥0∞) ∂P) (Ioc 0 s) := by
        intro t ht
        dsimp only
        have ht0 : 0 ≤ t := ht.1.le
        rw [ENNReal.ofReal_mul (hh_nonneg t), hh_ofReal ht0, hφ_ofReal ht0]
        let gt : X × Measure X → ℝ≥0∞ := fun p ↦
          (u p.1 : ℝ≥0∞) * (ENNReal.expNeg (ENNReal.ofReal t * I p.2) : ℝ≥0∞)
        have hgt : Measurable gt :=
          (hu_enn.comp measurable_fst).mul (measurable_coe_nnreal_ennreal.comp
            (ENNReal.measurable_expNeg.comp (measurable_const.mul (hI_meas.comp measurable_snd))))
        have hm := hMecke gt hgt
        have hrhs : (∫⁻ x, ∫⁻ ω, gt (x, N ω + Measure.dirac x) ∂P ∂Λ) =
            (∫⁻ x, (u x : ℝ≥0∞) *
              (ENNReal.expNeg (ENNReal.ofReal t * (u x : ℝ≥0∞)) : ℝ≥0∞) ∂Λ) *
              P.laplaceFunctional N (fun x ↦ ENNReal.ofReal t * (u x : ℝ≥0∞)) := by
          have hadd (x : X) (ω : Ω) : I (N ω + Measure.dirac x) = I (N ω) + (u x : ℝ≥0∞) := by
            dsimp [I]
            rw [lintegral_add_measure, lintegral_dirac' x hu_enn]
          have hfac (x : X) (ω : Ω) :
              gt (x, N ω + Measure.dirac x) =
                ((u x : ℝ≥0∞) * (ENNReal.expNeg (ENNReal.ofReal t * (u x : ℝ≥0∞)) : ℝ≥0∞)) *
                  (ENNReal.expNeg (ENNReal.ofReal t * I (N ω)) : ℝ≥0∞) := by
            dsimp [gt]; rw [hadd, mul_add, ENNReal.expNeg_add, ENNReal.coe_mul]; ring
          simp_rw [hfac]
          have hm_ω : Measurable fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal t * I (N ω)) : ℝ≥0∞) :=
            measurable_coe_nnreal_ennreal.comp
              (ENNReal.measurable_expNeg.comp (measurable_const.mul (hI_meas.comp hN)))
          simp_rw [lintegral_const_mul _ hm_ω]
          rw [lintegral_mul_const _ (by fun_prop)]
          congr 1
          rw [Measure.laplaceFunctional_def]
          refine lintegral_congr fun ω ↦ ?_
          dsimp only [I]
          rw [lintegral_const_mul (ENNReal.ofReal t) hu_enn]
        have hlhs : (∫⁻ ω, ∫⁻ x, gt (x, N ω) ∂N ω ∂P) =
            ∫⁻ ω, I (N ω) * (ENNReal.expNeg (ENNReal.ofReal t * I (N ω)) : ℝ≥0∞) ∂P :=
          lintegral_congr fun ω ↦ by dsimp only [gt, I]; exact lintegral_mul_const _ hu_enn
        rw [← hrhs, ← hm, hlhs]
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr_t,
        lintegral_lintegral_swap (by
          have hm := hI_meas.comp hN; exact Measurable.aemeasurable (by fun_prop))]
      have hae_ftc : (fun ω ↦ ∫⁻ t in Ioc (0 : ℝ) s, I (N ω) *
          (ENNReal.expNeg (ENNReal.ofReal t * I (N ω)) : ℝ≥0∞) ∂volume) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal (1 - Real.exp (-max s 0 * (I (N ω)).toReal)) :=
        hI_ae.mono fun ω hω ↦ by rw [max_eq_left hs]; exact setLIntegral_Ioc_mul_expNeg _ hω.ne hs
      have hsub_int : Integrable (fun a ↦ 1 - Real.exp (-max s 0 * (I (N a)).toReal)) P :=
        (integrable_const 1).sub (hint_exp s)
      rw [lintegral_congr_ae hae_ftc,
        ← ofReal_integral_eq_lintegral_ofReal hsub_int
          (ae_of_all _ fun ω ↦ sub_nonneg.mpr (hexp_le_one s _ ENNReal.toReal_nonneg)),
        integral_sub (integrable_const 1) (hint_exp s)]
      simp [φ]
    exact ((ENNReal.ofReal_eq_ofReal_iff
      (intervalIntegral.integral_nonneg hs fun t _ ↦ mul_nonneg (hh_nonneg t) (hφ_nonneg t))
      (sub_nonneg.mpr (hφ_le_one s))).mp h_ofR).symm
  let K : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, h t
  have hφ1 : φ 1 = Real.exp (-K 1) := ode_exp_solution_of_integral_eq hφ_cont hh_cont hint_eq
  have hK1_ofReal : ENNReal.ofReal (K 1) =
      ∫⁻ x, 1 - (ENNReal.expNeg (u x : ℝ≥0∞) : ℝ≥0∞) ∂Λ := by
    dsimp [K]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ofReal_integral_eq_lintegral_ofReal (hh_cont.integrableOn_Ioc)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ hh_nonneg t),
      setLIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ hh_ofReal ht.1.le),
      lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
    refine lintegral_congr fun x ↦ ?_
    rw [setLIntegral_Ioc_mul_expNeg (u x : ℝ≥0∞) ENNReal.coe_ne_top (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [ENNReal.coe_toReal, neg_one_mul, ENNReal.expNeg_coe]
    rw [ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
    simp [ENNReal.ofReal]
  have hK1_nonneg : 0 ≤ K 1 :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ hh_nonneg t
  have hlap1 : P.laplaceFunctional N (fun x ↦ (u x : ℝ≥0∞)) = ENNReal.ofReal (φ 1) := by
    simpa using (hφ_ofReal (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hlap1, hφ1, ← hK1_ofReal]
  have hK_nn : ENNReal.ofReal (K 1) = (Real.toNNReal (K 1) : ℝ≥0∞) := rfl
  rw [hK_nn, ENNReal.expNeg_coe]
  simp [ENNReal.ofReal, Real.coe_toNNReal (K 1) hK1_nonneg]

/-- **Converse Slivnyak–Mecke theorem.** If a measurable random measure `N` on a probability space
satisfies Mecke's insertion identity with respect to a sigma-finite measure `Λ`, then `N` is a
Poisson random measure with intensity `Λ`. -/
theorem isPoissonRandomMeasure_of_lintegral_mecke [IsProbabilityMeasure P] [SigmaFinite Λ]
    (hN : Measurable N)
    (hMecke : ∀ g : X × Measure X → ℝ≥0∞, Measurable g →
      ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, g (x, N ω + Measure.dirac x) ∂P ∂Λ) :
    IsPoissonRandomMeasure P N Λ := by
  refine isPoissonRandomMeasure_of_laplaceFunctional hN fun f hf ↦ ?_
  let u (n : ℕ) : X → ℝ≥0 :=
    (spanningSets Λ n).indicator fun x ↦ (min (f x) (n : ℝ≥0∞)).toNNReal
  let fn (n : ℕ) : X → ℝ≥0∞ := fun x ↦ (u n x : ℝ≥0∞)
  have hfn_eq (n : ℕ) (x : X) :
      fn n x = (spanningSets Λ n).indicator (fun x ↦ min (f x) (n : ℝ≥0∞)) x := by
    by_cases hx : x ∈ spanningSets Λ n
    · dsimp [fn, u]
      rw [indicator_of_mem hx, indicator_of_mem hx, ENNReal.coe_toNNReal
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))]
    · simp [fn, u, hx]
  have hu_meas (n : ℕ) : Measurable (u n) :=
    ((hf.min measurable_const).ennreal_toNNReal).indicator (measurableSet_spanningSets Λ n)
  have hfn_meas (n : ℕ) : Measurable (fn n) := measurable_coe_nnreal_ennreal.comp (hu_meas n)
  have hfn_mono : Monotone fn := by
    intro m n hmn x
    simp only [hfn_eq]
    by_cases hx : x ∈ spanningSets Λ m
    · simp only [hx, monotone_spanningSets Λ hmn hx, indicator_of_mem]
      exact min_le_min_left (f x) (Nat.cast_le.mpr hmn)
    · simp [hx]
  have hfn_iSup (x : X) : (⨆ n, fn n x) = f x := by
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · rw [hfn_eq]; exact (indicator_le_self _ _ x).trans (min_le_left _ _)
    · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (iUnion_spanningSets Λ ▸ mem_univ x)
      by_cases hfx : f x < ∞
      · obtain ⟨k, hk⟩ := exists_nat_ge (f x).toReal
        let m := max n₀ k
        have hxm : x ∈ spanningSets Λ m := monotone_spanningSets Λ (le_max_left n₀ k) hn₀
        have hle : f x ≤ (m : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hfx.ne]
          exact (ENNReal.ofReal_le_ofReal hk).trans
            (by simpa using (Nat.cast_le.mpr (le_max_right n₀ k) : (k : ℝ≥0∞) ≤ m))
        exact le_iSup_of_le m (by simp [hfn_eq, hxm, min_eq_left hle])
      · have htop : f x = ∞ := top_unique (not_lt.mp hfx)
        rw [htop, top_le_iff, iSup_eq_top]
        intro b hb
        obtain ⟨k, hk⟩ := exists_nat_gt b.toReal
        let m := max n₀ k
        refine ⟨m, ?_⟩
        rw [hfn_eq, indicator_of_mem (monotone_spanningSets Λ (le_max_left n₀ k) hn₀),
          htop, min_top_left]
        have hk_pos : (0 : ℝ) < k := lt_of_le_of_lt ENNReal.toReal_nonneg hk
        calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
          _ < ENNReal.ofReal (k : ℝ) := (ENNReal.ofReal_lt_ofReal_iff hk_pos).mpr hk
          _ ≤ (m : ℝ≥0∞) := by rw [ENNReal.ofReal_natCast]; exact Nat.cast_le.mpr (le_max_right _ _)
  have hstep (n : ℕ) : P.laplaceFunctional N (fn n) =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (fn n x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) := by
    refine laplaceFunctional_bounded_of_mecke hN hMecke
      (measurableSet_spanningSets Λ n) (measure_spanningSets_lt_top Λ n) (hu_meas n)
      (fun x hx ↦ by simp [u, hx]) (C := n) fun x ↦ ?_
    by_cases hx : x ∈ spanningSets Λ n
    · simp only [u, hx, indicator_of_mem]
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)), ENNReal.coe_natCast]
      exact min_le_right _ _
    · simp [u, hx]
  have hl := Measure.tendsto_laplaceFunctional_iSup (P := P) hN hfn_meas hfn_mono
  simp_rw [hfn_iSup, hstep] at hl
  refine tendsto_nhds_unique hl ?_
  apply ENNReal.continuous_coe.continuousAt.tendsto.comp
  apply ENNReal.continuous_expNeg.continuousAt.tendsto.comp
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ ?_)
    (ae_of_all _ fun x _ _ hmn ↦ ENNReal.monotone_one_sub_expNeg (hfn_mono hmn x))
    (ae_of_all _ fun x ↦ ?_)
  · have hm := hfn_meas n; fun_prop
  · rw [← hfn_iSup x]
    exact (ENNReal.continuous_sub_left (by simp)).continuousAt.tendsto.comp
      ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
        (tendsto_atTop_iSup fun _ _ hmn ↦ hfn_mono hmn x))

/-- **Slivnyak–Mecke characterization of Poisson random measures.** On a probability space with a
sigma-finite intensity `Λ`, a measurable random measure `N` is Poisson with intensity `Λ` if and
only if it satisfies Mecke's insertion identity for all nonnegative jointly measurable functions. -/
theorem isPoissonRandomMeasure_iff_lintegral_mecke [IsProbabilityMeasure P] [SigmaFinite Λ]
    (hN : Measurable N) :
    IsPoissonRandomMeasure P N Λ ↔
      ∀ g : X × Measure X → ℝ≥0∞, Measurable g →
        ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P =
          ∫⁻ x, ∫⁻ ω, g (x, N ω + Measure.dirac x) ∂P ∂Λ :=
  ⟨fun h _ hg ↦ h.lintegral_mecke hg, isPoissonRandomMeasure_of_lintegral_mecke hN⟩

end Mecke

end TauCeti.Probability
