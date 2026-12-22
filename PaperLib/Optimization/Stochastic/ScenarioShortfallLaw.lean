module

public import PaperLib.Optimization.Stochastic.ScenarioShortfall
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Beta.Cdf
public import TauCeti.Probability.Distributions.Binomial.Tail

import PaperLib.Optimization.ChanceConstrained.ConvexScenarioMeasurability
import PaperLib.Optimization.Stochastic.ScenarioApproach.ExactFeasibility
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Moments.Determinacy

/-!
# Exact Beta Distribution Law for Empirical Shortfall Scenario Optimization

Complete proof, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of the
Ramponi–Campi (2018, *European Journal of Operational Research* 267(3), 1003–1013, Theorem 3.1)
exact Beta distribution theorem for scenario-based empirical Conditional Value-at-Risk (Expected
Shortfall) optimization:

1. **Local equality and two-way subset consistency**: if a subset `I` of samples contains all
   entries strictly dominating the remaining samples at `xStar` (with at least `m` dominating
   samples), continuity and convexity imply that `empiricalCVaR m` agrees locally on `I` and the
   full sample, so unique minimizers on `I` and on the full sample coincide.
2. **Almost-sure strict separation at rank `h = m + d`**: combining `HasNoSimultaneousSampleTie`
   on `(d + 2)`-tuples with subset consistency and Fubini–Tonelli against atomlessness of
   `P.map (f x)` shows that for every `M > m + d`, `P^M`-almost surely the `(m + d + 1)`-th
   largest sampled objective value at the empirical CVaR minimizer is strictly smaller than the
   `(m + d)`-th largest value.
3. **Exchangeability, moment identity, and Hausdorff determinacy**: the top-`(m + d)` index set
   is permutation-equivariant and has cardinality `m + d` almost surely, yielding
   `∫ (1 - shortfallProb)^k dP^N = N.choose (m + d) / (N + k).choose (m + d)` for all `k : ℕ`,
   which uniquely determines the law `betaMeasure (m + d) (N + 1 - m - d)`.
4. **Main theorem and tail certificates**:
   `PaperLib.ChanceConstrained.ramponi_campi_shortfallProb_hasLaw_beta` together with the
   cumulative Beta CDF, Euler Gamma integral, and binomial upper-tail sum corollaries.

## Main declarations

- `PaperLib.ChanceConstrained.ramponi_campi_shortfallProb_hasLaw_beta`,
- `PaperLib.ChanceConstrained.ramponi_campi_prob_shortfallProb_le_eq_cdf`,
- `PaperLib.ChanceConstrained.ramponi_campi_prob_shortfallProb_le_eq_integral`,
- `PaperLib.ChanceConstrained.ramponi_campi_prob_shortfallProb_le_eq_binomial_tail`.

## References

* Sribalaji C. Anand, André M. H. Teixeira, *Risk-averse controller design against data
  injection attacks on actuators for uncertain control systems*, arXiv:2203.00055 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open PaperLib.Optimization
  (subSample subSample_def subSample_apply subSample_univ measurable_subSample)
open scoped Topology

namespace PaperLib.ChanceConstrained

open _root_.ChanceConstrained

/-! ### 1. Order-statistic counting, local equality, and subset consistency -/

section SubsetConsistency

private lemma card_filter_ge_decSort_ge {M : ℕ} (v : Fin M → ℝ) (r : Fin M) :
    (r : ℕ) + 1 ≤ (Finset.univ.filter fun i : Fin M ↦ TauCeti.decSort v r ≤ v i).card := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort v
  let F : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ k.val < r.val + 1
  have hF_card : F.card = r.val + 1 := by
    have hbij : F = (Finset.univ : Finset (Fin (r.val + 1))).map
        (Fin.castLEOrderEmb (Nat.succ_le_of_lt r.isLt)).toEmbedding := by
      ext k
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        RelEmbedding.coe_toEmbedding, Fin.castLEOrderEmb_apply]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsub : F.image σ ⊆ Finset.univ.filter fun i : Fin M ↦ TauCeti.decSort v r ≤ v i := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hkr : k ≤ r := Fin.le_def.mpr (Nat.lt_succ_iff.mp hk.2)
    have hanti := TauCeti.decSort_antitone v hkr
    rwa [congrFun hσ k] at hanti
  calc
    (r : ℕ) + 1 = (F.image σ).card := by rw [Finset.card_image_of_injective _ σ.injective, hF_card]
    _ ≤ (Finset.univ.filter fun i : Fin M ↦ TauCeti.decSort v r ≤ v i).card :=
      Finset.card_le_card hsub

private lemma le_decSort_of_card_filter_ge {M : ℕ} (v : Fin M → ℝ) (r : Fin M) {c : ℝ}
    (hc : (r : ℕ) + 1 ≤ (Finset.univ.filter fun i : Fin M ↦ c ≤ v i).card) :
    c ≤ TauCeti.decSort v r := by
  by_contra hlt
  push Not at hlt
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort v
  let F : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ k.val < r.val
  have hF_card : F.card = r.val := by
    have hbij : F = (Finset.univ : Finset (Fin r.val)).map
        (Fin.castLEOrderEmb r.isLt.le).toEmbedding := by
      ext k
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        RelEmbedding.coe_toEmbedding, Fin.castLEOrderEmb_apply]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsub : (Finset.univ.filter fun i : Fin M ↦ c ≤ v i) ⊆ F.image σ := by
    intro i hi
    rw [Finset.mem_filter] at hi
    refine Finset.mem_image.mpr ⟨σ.symm i, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    have hrk : r ≤ σ.symm i := Fin.le_def.mpr (Nat.le_of_not_lt hge)
    have hanti := TauCeti.decSort_antitone v hrk
    rw [congrFun hσ (σ.symm i), Function.comp_apply, Equiv.apply_symm_apply] at hanti
    linarith [hi.2]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.injective, hF_card] at hcard
  omega

private lemma card_filter_ge_decSort_eq_of_lt {M : ℕ} (v : Fin M → ℝ) {h : ℕ} (hh1 : 1 ≤ h)
    (hhM : h < M)
    (hlt : TauCeti.decSort v ⟨h, hhM⟩ < TauCeti.decSort v ⟨h - 1, by omega⟩) :
    (Finset.univ.filter fun i : Fin M ↦ TauCeti.decSort v ⟨h - 1, by omega⟩ ≤ v i).card = h := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort v
  let F : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ k.val < h
  have hF_card : F.card = h := by
    have hbij : F = (Finset.univ : Finset (Fin h)).map
        (Fin.castLEOrderEmb hhM.le).toEmbedding := by
      ext k
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        RelEmbedding.coe_toEmbedding, Fin.castLEOrderEmb_apply]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have heq : (Finset.univ.filter fun i : Fin M ↦ TauCeti.decSort v ⟨h - 1, by omega⟩ ≤ v i) =
      F.image σ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, F]
    constructor
    · intro hle
      refine ⟨σ.symm i, ?_, by simp⟩
      by_contra hge
      have hhk : (⟨h, hhM⟩ : Fin M) ≤ σ.symm i := Fin.le_def.mpr (Nat.le_of_not_lt hge)
      have hanti := TauCeti.decSort_antitone v hhk
      rw [congrFun hσ (σ.symm i), Function.comp_apply, Equiv.apply_symm_apply] at hanti
      linarith
    · rintro ⟨k, hk, rfl⟩
      have hkh : k ≤ ⟨h - 1, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
      have hanti := TauCeti.decSort_antitone v hkh
      rwa [congrFun hσ k] at hanti
  rw [heq, Finset.card_image_of_injective _ σ.injective, hF_card]

private lemma exists_subset_sum_ge_of_sep {M m : ℕ} {I J : Finset (Fin M)}
    (hJI : J ⊆ I) (hJm : m ≤ J.card) (v : Fin M → ℝ)
    (hsep : ∀ i ∈ J, ∀ j ∉ I, v j < v i) :
    ∀ n : ℕ, ∀ S : Finset (Fin M), S.card = m → (S \ I).card = n →
      ∃ T : Finset (Fin M), T ⊆ I ∧ T.card = m ∧ ∑ i ∈ S, v i ≤ ∑ i ∈ T, v i := by
  intro n
  induction n with
  | zero =>
    intro S hSm h0
    have hSI : S ⊆ I := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    exact ⟨S, hSI, hSm, le_rfl⟩
  | succ n ih =>
    intro S hSm hcard
    have hne : (S \ I).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
    have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
    have hjJ : j ∉ J := fun h ↦ hjI (hJI h)
    have hnotSub : ¬ J ⊆ S := by
      intro hsub
      have hsub' : J ⊆ S.erase j := fun k hk ↦
        Finset.mem_erase.mpr ⟨fun hkj ↦ hjJ (hkj ▸ hk), hsub hk⟩
      have hc := Finset.card_le_card hsub'
      rw [Finset.card_erase_of_mem hjS, hSm] at hc
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨j, hjS⟩
      omega
    obtain ⟨i, hiJ, hiS⟩ := Finset.not_subset.mp hnotSub
    have hiI : i ∈ I := hJI hiJ
    have hij : i ≠ j := fun h ↦ hjJ (h ▸ hiJ)
    let S₁ : Finset (Fin M) := insert i (S.erase j)
    have hi_not_erase : i ∉ S.erase j := fun h ↦ hiS (Finset.mem_of_mem_erase h)
    have hS₁_card : S₁.card = m := by
      rw [Finset.card_insert_of_notMem hi_not_erase, Finset.card_erase_of_mem hjS, hSm]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨j, hjS⟩
      omega
    have hS₁_sdiff : S₁ \ I = (S \ I).erase j := by
      ext k
      simp only [S₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hkj, hkS⟩, hkI⟩
        · exact absurd hiI hkI
        · exact ⟨hkj, hkS, hkI⟩
      · rintro ⟨hkj, hkS, hkI⟩
        exact ⟨Or.inr ⟨hkj, hkS⟩, hkI⟩
    have hS₁_sdiff_card : (S₁ \ I).card = n := by
      rw [hS₁_sdiff, Finset.card_erase_of_mem hj, hcard]
      omega
    have hsum_lt : ∑ k ∈ S, v k ≤ ∑ k ∈ S₁, v k := by
      have h1 : ∑ k ∈ S, v k = v j + ∑ k ∈ S.erase j, v k :=
        (Finset.add_sum_erase S v hjS).symm
      have h2 : ∑ k ∈ S₁, v k = v i + ∑ k ∈ S.erase j, v k :=
        Finset.sum_insert hi_not_erase
      linarith [hsep i hiJ j hjI]
    obtain ⟨T, hTI, hTm, hsumT⟩ := ih S₁ hS₁_card hS₁_sdiff_card
    exact ⟨T, hTI, hTm, hsum_lt.trans hsumT⟩

private lemma empiricalCVaR_eq_subSample_of_sep {M m k : ℕ} {I J : Finset (Fin M)}
    (hI : I.card = k) (hJI : J ⊆ I) (hJm : m ≤ J.card) (v : Fin M → ℝ)
    (hsep : ∀ i ∈ J, ∀ j ∉ I, v j < v i) :
    empiricalCVaR m v = empiricalCVaR m (subSample I hI v) := by
  have hmI : m ≤ k := hI ▸ hJm.trans (Finset.card_le_card hJI)
  have hmM : m ≤ M :=
    (hJm.trans (Finset.card_le_card hJI)).trans
      ((Finset.card_le_univ I).trans_eq (Fintype.card_fin M))
  rw [empiricalCVaR_eq_sup'_powersetCard hmM v,
    empiricalCVaR_eq_sup'_powersetCard hmI (subSample I hI v)]
  have hneM : ((Finset.univ : Finset (Fin M)).powersetCard m).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hmM)
  have hneI : ((Finset.univ : Finset (Fin k)).powersetCard m).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hmI)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hneM _ fun S hS ↦ ?_
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨T, hTI, hTm, hsumT⟩ :=
      exists_subset_sum_ge_of_sep hJI hJm v hsep (S \ I).card S hS.2 rfl
    let e := I.orderEmbOfFin hI
    let T' : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ e r ∈ T
    have hmap : T'.map e.toEmbedding = T := by
      ext i
      simp only [T', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro hiT
        have hiI : i ∈ I := hTI hiT
        have hmem_range : i ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin I hI]; exact hiI
        obtain ⟨r, rfl⟩ := hmem_range
        exact ⟨r, hiT, rfl⟩
    have hT'_mem : T' ∈ (Finset.univ : Finset (Fin k)).powersetCard m := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [← Finset.card_map e.toEmbedding, hmap, hTm]
    have hsum_eq : ∑ i ∈ T, v i = ∑ r ∈ T', subSample I hI v r := by
      rw [← hmap, Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [subSample_apply]; rfl
    calc
      (1 / (m : ℝ)) * ∑ i ∈ S, v i ≤ (1 / (m : ℝ)) * ∑ i ∈ T, v i :=
        mul_le_mul_of_nonneg_left hsumT (by positivity)
      _ = (1 / (m : ℝ)) * ∑ r ∈ T', subSample I hI v r := by rw [hsum_eq]
      _ ≤ _ := Finset.le_sup' (fun S' ↦ (1 / (m : ℝ)) * ∑ r ∈ S', subSample I hI v r) hT'_mem
  · refine Finset.sup'_le hneI _ fun S' hS' ↦ ?_
    rw [Finset.mem_powersetCard] at hS'
    let e := I.orderEmbOfFin hI
    let S : Finset (Fin M) := S'.map e.toEmbedding
    have hS_mem : S ∈ (Finset.univ : Finset (Fin M)).powersetCard m := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS'.2]⟩
    have hsum_eq : ∑ r ∈ S', subSample I hI v r = ∑ i ∈ S, v i := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [subSample_apply]; rfl
    rw [hsum_eq]
    exact Finset.le_sup' (fun S ↦ (1 / (m : ℝ)) * ∑ i ∈ S, v i) hS_mem

private lemma exists_ball_empiricalCVaR_eq_subSample {X Ξ : Type*} [PseudoMetricSpace X]
    {Xset : Set X} {f : X → Ξ → ℝ} (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset)
    {M m k : ℕ} {I J : Finset (Fin M)} (hI : I.card = k) (hJI : J ⊆ I) (hJm : m ≤ J.card)
    (D : Fin M → Ξ) {xStar : X} (hx : xStar ∈ Xset)
    (hsep : ∀ i ∈ J, ∀ j ∉ I, f xStar (D j) < f xStar (D i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Xset, dist x xStar < δ →
      empiricalCVaR m (fun i ↦ f x (D i)) =
        empiricalCVaR m (fun r ↦ f x (subSample I hI D r)) := by
  let Pset : Finset (Fin M × Fin M) := J ×ˢ (Finset.univ \ I)
  have hpair : ∀ p ∈ Pset, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Xset, dist x xStar < δ →
      f x (D p.2) < f x (D p.1) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_sdiff] at hp
    have hcont : ContinuousWithinAt (fun x ↦ f x (D p.1) - f x (D p.2)) Xset xStar :=
      ((hf_cont (D p.1) xStar hx).sub (hf_cont (D p.2) xStar hx))
    have hpos : 0 < f xStar (D p.1) - f xStar (D p.2) :=
      sub_pos.mpr (hsep p.1 hp.1 p.2 hp.2.2)
    have hmet := Metric.continuousWithinAt_iff.mp hcont (f xStar (D p.1) - f xStar (D p.2)) hpos
    obtain ⟨δ, hδpos, hδ⟩ := hmet
    refine ⟨δ, hδpos, fun x hxMem hxDist ↦ ?_⟩
    have hdist := hδ hxMem hxDist
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  classical
  choose δf hδf using hpair
  rcases Pset.eq_empty_or_nonempty with hPempty | hPne
  · refine ⟨1, zero_lt_one, fun x _ _ ↦ ?_⟩
    refine empiricalCVaR_eq_subSample_of_sep hI hJI hJm (fun i ↦ f x (D i)) fun i hi j hj ↦ ?_
    have hmem : (i, j) ∈ Pset :=
      Finset.mem_product.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
    rw [hPempty] at hmem
    exact absurd hmem (Finset.notMem_empty _)
  · let δ : ℝ := Pset.inf' hPne (fun p ↦ if hp : p ∈ Pset then δf p hp else 1)
    have hδpos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      split_ifs
      exact (hδf p hp).1
    refine ⟨δ, hδpos, fun x hxMem hxDist ↦ ?_⟩
    refine empiricalCVaR_eq_subSample_of_sep hI hJI hJm (fun i ↦ f x (D i)) fun i hi j hj ↦ ?_
    have hp : (i, j) ∈ Pset :=
      Finset.mem_product.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hle : δ ≤ δf (i, j) hp := by
      have h := Finset.inf'_le (fun p ↦ if hp : p ∈ Pset then δf p hp else 1) hp
      simpa [hp] using h
    exact (hδf (i, j) hp).2 x hxMem (hxDist.trans_le hle)

private lemma convexOn_globalMin_of_localMin {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Xset : Set X} (hX : Convex ℝ Xset) {F : X → ℝ} (hF : ConvexOn ℝ Xset F)
    {xStar : X} (hx : xStar ∈ Xset) {δ : ℝ} (hδ : 0 < δ)
    (hloc : ∀ x ∈ Xset, dist x xStar < δ → F xStar ≤ F x) :
    ∀ y ∈ Xset, F xStar ≤ F y := by
  intro y hy
  by_cases hyx : y = xStar
  · subst hyx; exact le_rfl
  · have hdpos : 0 < dist y xStar := dist_pos.mpr hyx
    let t : ℝ := min 1 (δ / (2 * dist y xStar))
    have htpos : 0 < t := lt_min zero_lt_one (by positivity)
    have htle1 : t ≤ 1 := min_le_left _ _
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr htle1
    let z : X := (1 - t) • xStar + t • y
    have hzX : z ∈ Xset := hX hx hy h1mt htpos.le (by ring)
    have hzdist : dist z xStar < δ := by
      have hsub : z - xStar = t • (y - xStar) := by
        dsimp [z]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg htpos.le, ← dist_eq_norm]
      have htle2 : t ≤ δ / (2 * dist y xStar) := min_le_right _ _
      have hmul : t * dist y xStar ≤ (δ / (2 * dist y xStar)) * dist y xStar :=
        mul_le_mul_of_nonneg_right htle2 hdpos.le
      have hsimp : (δ / (2 * dist y xStar)) * dist y xStar = δ / 2 := by
        field_simp [hdpos.ne']
      linarith
    have hFz : F xStar ≤ F z := hloc z hzX hzdist
    have hconv : F z ≤ (1 - t) * F xStar + t * F y := by
      simpa only [smul_eq_mul] using hF.2 hx hy h1mt htpos.le (by ring)
    nlinarith

private lemma eq_of_sep_uniqueMin_full_and_sub {X Ξ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Xset : Set X} (hX_convex : Convex ℝ Xset) {f : X → Ξ → ℝ}
    (hf_convex : ∀ ξ, ConvexOn ℝ Xset (fun x ↦ f x ξ))
    (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset)
    {M m k : ℕ} {I J : Finset (Fin M)} (hI : I.card = k) (hJI : J ⊆ I) (hJm : m ≤ J.card)
    (D : Fin M → Ξ) {xStar yStar : X}
    (hxFull : IsEmpiricalCVaRUniqueMinimizer Xset f m D xStar)
    (hySub : IsEmpiricalCVaRUniqueMinimizer Xset f m (subSample I hI D) yStar)
    (hsep : ∀ i ∈ J, ∀ j ∉ I, f xStar (D j) < f xStar (D i)) :
    xStar = yStar := by
  have hmI : m ≤ k := hI ▸ hJm.trans (Finset.card_le_card hJI)
  obtain ⟨δ, hδ, heq⟩ :=
    exists_ball_empiricalCVaR_eq_subSample hf_cont hI hJI hJm D hxFull.mem_domain hsep
  have hloc : ∀ x ∈ Xset, dist x xStar < δ →
      empiricalCVaR m (fun r ↦ f xStar (subSample I hI D r)) ≤
        empiricalCVaR m (fun r ↦ f x (subSample I hI D r)) := by
    intro x hxMem hxDist
    rw [← heq xStar hxFull.mem_domain (by simpa using hδ), ← heq x hxMem hxDist]
    exact hxFull.cost_le hxMem
  have hglob := convexOn_globalMin_of_localMin hX_convex
    (empiricalCVaR_convexOn hX_convex hf_convex hmI (subSample I hI D)) hxFull.mem_domain hδ hloc
  by_contra hne
  exact ((isEmpiricalCVaRUniqueMinimizer_iff.mp hySub).2 xStar hxFull.mem_domain hne).not_ge
    (hglob yStar hySub.mem_domain)

private lemma eq_of_sep_uniqueMin_sub_and_full {X Ξ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Xset : Set X} (hX_convex : Convex ℝ Xset) {f : X → Ξ → ℝ}
    (hf_convex : ∀ ξ, ConvexOn ℝ Xset (fun x ↦ f x ξ))
    (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset)
    {M m k : ℕ} {I J : Finset (Fin M)} (hI : I.card = k) (hJI : J ⊆ I) (hJm : m ≤ J.card)
    (D : Fin M → Ξ) {xStar yStar : X}
    (hxSub : IsEmpiricalCVaRUniqueMinimizer Xset f m (subSample I hI D) xStar)
    (hyFull : IsEmpiricalCVaRUniqueMinimizer Xset f m D yStar)
    (hsep : ∀ i ∈ J, ∀ j ∉ I, f xStar (D j) < f xStar (D i)) :
    yStar = xStar := by
  have hmM : m ≤ M :=
    (hJm.trans (Finset.card_le_card hJI)).trans
      ((Finset.card_le_univ I).trans_eq (Fintype.card_fin M))
  obtain ⟨δ, hδ, heq⟩ :=
    exists_ball_empiricalCVaR_eq_subSample hf_cont hI hJI hJm D hxSub.mem_domain hsep
  have hloc : ∀ x ∈ Xset, dist x xStar < δ →
      empiricalCVaR m (fun i ↦ f xStar (D i)) ≤ empiricalCVaR m (fun i ↦ f x (D i)) := by
    intro x hxMem hxDist
    rw [heq xStar hxSub.mem_domain (by simpa using hδ), heq x hxMem hxDist]
    exact hxSub.cost_le hxMem
  have hglob := convexOn_globalMin_of_localMin hX_convex
    (empiricalCVaR_convexOn hX_convex hf_convex hmM D) hxSub.mem_domain hδ hloc
  by_contra hne
  exact ((isEmpiricalCVaRUniqueMinimizer_iff.mp hyFull).2 xStar hxSub.mem_domain
    (Ne.symm hne)).not_ge (hglob yStar hyFull.mem_domain)

end SubsetConsistency

/-! ### 2. Product-measure projections and almost-sure strict separation at rank `m + d` -/

section StrictSeparation

private lemma measurePreserving_perm {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ ω ∘ σ)
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin M ↦ P)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin M ↦ P) σ).symm

private lemma measurePreserving_castLE {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {k M : ℕ} (hk : k ≤ M) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ fun j : Fin k ↦ ω (Fin.castLE hk j))
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin k ↦ P)) :=
  (measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin k ⊕ Fin (M - k) ↦ P))).comp (measurePreserving_piCongrLeft
      (fun _ : Fin M ↦ P) (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk)))).symm

private lemma measurePreserving_comp_injective {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {k M : ℕ} (f : Fin k → Fin M) (hf : Function.Injective f) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ ω ∘ f)
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin k ↦ P)) := by
  have hk : k ≤ M := by simpa using Fintype.card_le_of_injective f hf
  let I : Finset (Fin M) := Finset.univ.image f
  have hI : I.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let Ic : Finset (Fin M) := Finset.univ \ I
  have hIc : Ic.card = M - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
      Fintype.card_fin, hI]
  let σFun : Fin M → Fin M := fun m ↦
    if hm : m.val < k then f ⟨m.val, hm⟩ else Ic.orderEmbOfFin hIc ⟨m.val - k, by omega⟩
  have hσInj : Function.Injective σFun := fun a b hab ↦ by
    dsimp only [σFun] at hab; split_ifs at hab with ha hb hb
    · ext; simpa using congrArg Fin.val (hf hab)
    · exfalso; have h1 : f ⟨a.val, ha⟩ ∈ I := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [hab] at h1; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc _)).2 h1
    · exfalso; have h2 : f ⟨b.val, hb⟩ ∈ I := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [← hab] at h2; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc _)).2 h2
    · have hval : a.val - k = b.val - k := congrArg Fin.val ((Ic.orderEmbOfFin hIc).injective hab)
      have _ha' := Nat.le_of_not_lt ha; have _hb' := Nat.le_of_not_lt hb; ext; omega
  let σ := Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσInj, rfl⟩)
  rw [show (fun ω : Fin M → Ξ ↦ ω ∘ f) =
      (fun η : Fin M → Ξ ↦ fun j : Fin k ↦ η (Fin.castLE hk j)) ∘ (fun ω ↦ ω ∘ σ) by
    funext ω j; dsimp [σ, σFun]; simp [j.isLt]]
  exact (measurePreserving_castLE hk).comp (measurePreserving_perm σ)

private lemma measurePreserving_subSample {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {M k : ℕ} (I : Finset (Fin M)) (hI : I.card = k) :
    MeasurePreserving (subSample (Ξ := Ξ) I hI)
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin k ↦ P)) :=
  measurePreserving_comp_injective (I.orderEmbOfFin hI) (I.orderEmbOfFin hI).injective

private lemma ae_ne_of_subSample_disjoint {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ξ]
    (P : Measure Ξ) [IsProbabilityMeasure P] {Xset : Set X} (hX_convex : Convex ℝ Xset)
    (hX_closed : IsClosed Xset) {f : X → Ξ → ℝ}
    (hf_convex : ∀ ξ, ConvexOn ℝ Xset (fun x ↦ f x ξ))
    (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset)
    (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    (hf_noAtoms : ∀ x ∈ Xset, NullSingletonClass (P.map (f x)))
    {M m : ℕ} (J : Finset (Fin M)) (hJm : m ≤ J.card) {j₁ j₂ : Fin M}
    (hj₂ : j₂ ∉ J) (hne : j₁ ≠ j₂) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin M ↦ P),
      ¬ (empiricalCVaRSolution Xset f m (subSample J rfl D) ∈ Xset ∧
        f (empiricalCVaRSolution Xset f m (subSample J rfl D)) (D j₂) =
          f (empiricalCVaRSolution Xset f m (subSample J rfl D)) (D j₁)) := by
  let Ic : Finset (Fin M) := Finset.univ.erase j₂
  have hIc : Ic.card = M - 1 := by simp [Ic]
  have hM1 : (M - 1) + 1 = M := Nat.sub_add_cancel (Nat.succ_le_of_lt j₂.pos)
  let σFun : Fin (M - 1) ⊕ Fin 1 → Fin M := Sum.elim (Ic.orderEmbOfFin hIc) (fun _ ↦ j₂)
  have hσInj : Function.Injective σFun := by
    rintro (r₁ | r₁) (r₂ | r₂) h
    · exact congrArg Sum.inl ((Ic.orderEmbOfFin hIc).injective h)
    · exfalso
      have hmem := Finset.orderEmbOfFin_mem Ic hIc r₁
      change Ic.orderEmbOfFin hIc r₁ = j₂ at h
      rw [h] at hmem
      exact (Finset.mem_erase.mp hmem).1 rfl
    · exfalso
      have hmem := Finset.orderEmbOfFin_mem Ic hIc r₂
      change j₂ = Ic.orderEmbOfFin hIc r₂ at h
      rw [← h] at hmem
      exact (Finset.mem_erase.mp hmem).1 rfl
    · exact congrArg Sum.inr (Subsingleton.elim r₁ r₂)
  let σ := Equiv.ofBijective σFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσInj, by simp [hM1]⟩)
  let Φ₁ := ((MeasurableEquiv.piCongrLeft (fun _ : Fin M ↦ Ξ) σ).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (M - 1) ⊕ Fin 1 ↦ Ξ))
  let Φ : (Fin M → Ξ) ≃ᵐ (Fin (M - 1) → Ξ) × Ξ :=
    Φ₁.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Ξ)))
  have hΦ : MeasurePreserving Φ (Measure.pi fun _ : Fin M ↦ P)
      ((Measure.pi fun _ : Fin (M - 1) ↦ P).prod P) := by
    have h1 : MeasurePreserving Φ₁ (Measure.pi fun _ : Fin M ↦ P)
        ((Measure.pi fun _ : Fin (M - 1) ↦ P).prod (Measure.pi fun _ : Fin 1 ↦ P)) :=
      (measurePreserving_sumPiEquivProdPi (fun _ : Fin (M - 1) ⊕ Fin 1 ↦ P)).comp
        (measurePreserving_piCongrLeft (fun _ : Fin M ↦ P) σ).symm
    have h2 : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Ξ))
        (Measure.pi fun _ : Fin 1 ↦ P) P :=
      measurePreserving_eval (fun _ : Fin 1 ↦ P) default
    exact ((MeasurePreserving.id _).prod h2).comp h1
  have hJIc : ∀ r : Fin J.card, J.orderEmbOfFin rfl r ∈ Ic := fun r ↦ by
    have hmem := Finset.orderEmbOfFin_mem J rfl r
    exact Finset.mem_erase.mpr ⟨fun heq ↦ hj₂ (heq ▸ hmem), Finset.mem_univ _⟩
  have hmem_range : ∀ i ∈ Ic, ∃ r : Fin (M - 1), Ic.orderEmbOfFin hIc r = i := fun i hi ↦ by
    have : i ∈ Set.range (Ic.orderEmbOfFin hIc) := by
      rw [Finset.range_orderEmbOfFin Ic hIc]; exact hi
    exact this
  choose idxJ hidxJ using fun r : Fin J.card ↦ hmem_range _ (hJIc r)
  obtain ⟨idx₁, hidx₁⟩ := hmem_range j₁ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  let sol' : (Fin (M - 1) → Ξ) → X := fun ω' ↦
    empiricalCVaRSolution Xset f m (fun r : Fin J.card ↦ ω' (idxJ r))
  have hsol'_meas : Measurable sol' :=
    (measurable_empiricalCVaRSolution hX_convex hX_closed hf_convex hf_cont hf_meas hJm).comp
      (Measurable.of_eval fun r ↦ measurable_pi_apply (idxJ r))
  have hjoint : Measurable (Function.uncurry (gRestr Xset f)) :=
    measurable_uncurry_on_closed hX_closed hf_cont hf_meas
  let E : Set ((Fin (M - 1) → Ξ) × Ξ) :=
    {p | sol' p.1 ∈ Xset ∧ gRestr Xset f (sol' p.1) p.2 = gRestr Xset f (sol' p.1) (p.1 idx₁)}
  have hE_meas : MeasurableSet E := by
    have hm1 : MeasurableSet {p : (Fin (M - 1) → Ξ) × Ξ | sol' p.1 ∈ Xset} :=
      hX_closed.measurableSet.preimage (hsol'_meas.comp measurable_fst)
    have hm2 : MeasurableSet {p : (Fin (M - 1) → Ξ) × Ξ |
        gRestr Xset f (sol' p.1) p.2 = gRestr Xset f (sol' p.1) (p.1 idx₁)} :=
      measurableSet_eq_fun
        (hjoint.comp ((hsol'_meas.comp measurable_fst).prodMk measurable_snd))
        (hjoint.comp ((hsol'_meas.comp measurable_fst).prodMk
          ((measurable_pi_apply idx₁).comp measurable_fst)))
    exact hm1.inter hm2
  have hpre : {D : Fin M → Ξ | empiricalCVaRSolution Xset f m (subSample J rfl D) ∈ Xset ∧
      f (empiricalCVaRSolution Xset f m (subSample J rfl D)) (D j₂) =
        f (empiricalCVaRSolution Xset f m (subSample J rfl D)) (D j₁)} = Φ ⁻¹' E := by
    ext D
    have hΦ1 : (Φ D).1 = subSample Ic hIc D := by
      funext r; rfl
    have hΦ2 : (Φ D).2 = D j₂ := rfl
    have hsubJ : (fun r : Fin J.card ↦ (Φ D).1 (idxJ r)) = subSample J rfl D := by
      funext r; rw [hΦ1, subSample_apply, subSample_apply, hidxJ r]
    have hD1 : (Φ D).1 idx₁ = D j₁ := by
      rw [hΦ1, subSample_apply, hidx₁]
    simp only [mem_ofPred_eq, mem_preimage, E, sol', hsubJ, hΦ2, hD1]
    exact and_congr_right fun hx ↦ by
      rw [gRestr_eq_of_mem hx, gRestr_eq_of_mem hx]
  have hmeas0 : (Measure.pi fun _ : Fin M ↦ P) (Φ ⁻¹' E) = 0 := by
    rw [hΦ.measure_preimage hE_meas.nullMeasurableSet, Measure.prod_apply hE_meas]
    have hfib : ∀ ω' : Fin (M - 1) → Ξ, P (Prod.mk ω' ⁻¹' E) = 0 := fun ω' ↦ by
      by_cases hx : sol' ω' ∈ Xset
      · have hset : Prod.mk ω' ⁻¹' E = (f (sol' ω')) ⁻¹' {f (sol' ω') (ω' idx₁)} := by
          ext ξ
          simp only [mem_preimage, E, mem_ofPred_eq, hx, true_and, mem_singleton_iff,
            gRestr_eq_of_mem hx]
        rw [hset, ← Measure.map_apply (hf_meas (sol' ω') hx) (measurableSet_singleton _)]
        exact @measure_singleton _ _ (P.map (f (sol' ω'))) (hf_noAtoms (sol' ω') hx) _
      · have hset : Prod.mk ω' ⁻¹' E = ∅ := by
          ext ξ; simp [E, hx]
        rw [hset, measure_empty]
    simp [hfib]
  rw [ae_iff]
  simpa [not_not, hpre] using hmeas0

private lemma ae_lt_shortfallThreshold_succ {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ξ]
    (P : Measure Ξ) [IsProbabilityMeasure P] {Xset : Set X} (hX_convex : Convex ℝ Xset)
    (hX_closed : IsClosed Xset) {f : X → Ξ → ℝ}
    (hf_convex : ∀ ξ, ConvexOn ℝ Xset (fun x ↦ f x ξ))
    (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset)
    (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    (hf_noAtoms : ∀ x ∈ Xset, NullSingletonClass (P.map (f x)))
    {M m d : ℕ} (hm1 : 1 ≤ m) (hM : m + d < M)
    (huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(Measure.pi fun _ : Fin k ↦ P),
      ∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m D' x)
    (htie : HasNoSimultaneousSampleTie P Xset f d) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin M ↦ P),
      shortfallThreshold f ⟨m + d, hM⟩ D (empiricalCVaRSolution Xset f m D) <
        shortfallThreshold f ⟨m + d - 1, by omega⟩ D (empiricalCVaRSolution Xset f m D) := by
  let μM := Measure.pi fun _ : Fin M ↦ P
  have hae_uniq_sub : ∀ᵐ D ∂μM, ∀ (J : Finset (Fin M)), m ≤ J.card →
      ∃ y, IsEmpiricalCVaRUniqueMinimizer Xset f m (subSample J rfl D) y := by
    rw [ae_all_iff]; intro J
    by_cases hJm : m ≤ J.card
    · exact ((measurePreserving_subSample (P := P) J rfl).quasiMeasurePreserving.ae
        (huniq J.card hJm)).mono fun _ h _ ↦ h
    · exact ae_of_all _ fun _ h ↦ absurd h hJm
  have hae_notie : ∀ᵐ D ∂μM, ∀ (S : Finset (Fin M)) (hS : S.card = d + 2),
      ¬ ∃ x ∈ Xset, ∃ l : ℝ, ∀ r : Fin (d + 2), f x (subSample S hS D r) = l := by
    rw [ae_all_iff]; intro S
    by_cases hS : S.card = d + 2
    · exact ((measurePreserving_subSample (P := P) S hS).quasiMeasurePreserving.ae
        (hasNoSimultaneousSampleTie_iff.mp htie)).mono fun _ h _ ↦ h
    · exact ae_of_all _ fun _ h ↦ absurd h hS
  have hae_case2 : ∀ᵐ D ∂μM, ∀ (J : Finset (Fin M)), m ≤ J.card → ∀ (j₁ j₂ : Fin M),
      j₁ ∉ J → j₂ ∉ J → j₁ ≠ j₂ →
        ¬ (empiricalCVaRSolution Xset f m (subSample J rfl D) ∈ Xset ∧
          f (empiricalCVaRSolution Xset f m (subSample J rfl D)) (D j₂) =
            f (empiricalCVaRSolution Xset f m (subSample J rfl D)) (D j₁)) := by
    rw [ae_all_iff]; intro J
    by_cases hJm : m ≤ J.card
    · refine (ae_all_iff.mpr fun j₁ ↦ ae_all_iff.mpr fun j₂ ↦ ?_).mono fun D hD _ j₁ j₂ ↦
        hD j₁ j₂
      by_cases hj : j₁ ∉ J ∧ j₂ ∉ J ∧ j₁ ≠ j₂
      · exact (ae_ne_of_subSample_disjoint P hX_convex hX_closed hf_convex hf_cont hf_meas
          hf_noAtoms J hJm hj.2.1 hj.2.2).mono fun _ h _ _ _ ↦ h
      · exact ae_of_all _ fun _ h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hj
    · exact ae_of_all _ fun _ h ↦ absurd h hJm
  filter_upwards [huniq M (by omega), hae_uniq_sub, hae_notie, hae_case2] with
    D hD_uniq hD_sub hD_notie hD_case2
  let xStar := empiricalCVaRSolution Xset f m D
  have hxStar : IsEmpiricalCVaRUniqueMinimizer Xset f m D xStar :=
    empiricalCVaRSolution_spec hD_uniq
  by_contra hnotlt
  push Not at hnotlt
  have hanti1 : shortfallThreshold f ⟨m + d, hM⟩ D xStar ≤
      shortfallThreshold f ⟨m + d - 1, by omega⟩ D xStar := by
    rw [shortfallThreshold_apply, shortfallThreshold_apply]
    exact TauCeti.decSort_antitone (fun i ↦ f xStar (D i)) (Fin.le_def.mpr (by dsimp; omega))
  have heq_h : shortfallThreshold f ⟨m + d, hM⟩ D xStar =
      shortfallThreshold f ⟨m + d - 1, by omega⟩ D xStar := le_antisymm hanti1 hnotlt
  have hanti2 : shortfallThreshold f ⟨m + d, hM⟩ D xStar ≤
      shortfallThreshold f ⟨m - 1, by omega⟩ D xStar := by
    rw [shortfallThreshold_apply, shortfallThreshold_apply]
    exact TauCeti.decSort_antitone (fun i ↦ f xStar (D i)) (Fin.le_def.mpr (by dsimp; omega))
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i : Fin M ↦ f xStar (D i))
  rcases eq_or_lt_of_le hanti2 with heq_m | hlt_m
  · let idx : Fin (d + 2) → Fin M := fun r ↦ ⟨m - 1 + r.val, by omega⟩
    have hidx_inj : Function.Injective (fun r : Fin (d + 2) ↦ σ (idx r)) := fun a b hab ↦ by
      have := congrArg Fin.val (σ.injective hab)
      dsimp [idx] at this; ext; omega
    let S : Finset (Fin M) := Finset.univ.image (fun r : Fin (d + 2) ↦ σ (idx r))
    have hS : S.card = d + 2 := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
    refine hD_notie S hS
      ⟨xStar, hxStar.mem_domain, shortfallThreshold f ⟨m + d, hM⟩ D xStar, fun r ↦ ?_⟩
    have hmem : S.orderEmbOfFin hS r ∈ S := Finset.orderEmbOfFin_mem S hS r
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
    rw [subSample_apply, ← ht]
    have h1 : TauCeti.decSort (fun i ↦ f xStar (D i)) ⟨m + d, hM⟩ ≤
        TauCeti.decSort (fun i ↦ f xStar (D i)) (idx t) :=
      TauCeti.decSort_antitone _ (Fin.le_def.mpr (by dsimp [idx]; omega))
    have h2 : TauCeti.decSort (fun i ↦ f xStar (D i)) (idx t) ≤
        TauCeti.decSort (fun i ↦ f xStar (D i)) ⟨m - 1, by omega⟩ :=
      TauCeti.decSort_antitone _ (Fin.le_def.mpr (by dsimp [idx]; omega))
    rw [congrFun hσ (idx t), Function.comp_apply] at h1 h2
    simp only [shortfallThreshold_apply] at heq_m ⊢
    linarith
  · let c : ℝ := shortfallThreshold f ⟨m - 1, by omega⟩ D xStar
    let J : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ c ≤ f xStar (D i)
    have hJm : m ≤ J.card := by
      have hc := card_filter_ge_decSort_ge (fun i ↦ f xStar (D i)) ⟨m - 1, by omega⟩
      have hsub : (m - 1) + 1 = m := by omega
      simpa [J, c, shortfallThreshold_apply, hsub] using hc
    let j₁ : Fin M := σ ⟨m + d - 1, by omega⟩
    let j₂ : Fin M := σ ⟨m + d, hM⟩
    have hjne : j₁ ≠ j₂ := fun h ↦ by
      have := congrArg Fin.val (σ.injective h); dsimp at this; omega
    have hv1 : f xStar (D j₁) = shortfallThreshold f ⟨m + d - 1, by omega⟩ D xStar := by
      rw [shortfallThreshold_apply]; exact (congrFun hσ ⟨m + d - 1, by omega⟩).symm
    have hv2 : f xStar (D j₂) = shortfallThreshold f ⟨m + d, hM⟩ D xStar := by
      rw [shortfallThreshold_apply]; exact (congrFun hσ ⟨m + d, hM⟩).symm
    have hj₁ : j₁ ∉ J := by
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      linarith [hv1, heq_h, hlt_m]
    have hj₂ : j₂ ∉ J := by
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      linarith [hv2, hlt_m]
    obtain ⟨yStar, hyStar⟩ := hD_sub J hJm
    have hsep : ∀ i ∈ J, ∀ j ∉ J, f xStar (D j) < f xStar (D i) := fun i hi j hj ↦ by
      have hi' : c ≤ f xStar (D i) := (Finset.mem_filter.mp hi).2
      have hj' : f xStar (D j) < c := by
        simpa [J] using hj
      linarith
    have hxy : xStar = yStar := eq_of_sep_uniqueMin_full_and_sub hX_convex hf_convex hf_cont
      rfl Finset.Subset.rfl hJm D hxStar hyStar hsep
    have hsolJ : empiricalCVaRSolution Xset f m (subSample J rfl D) = xStar := by
      rw [empiricalCVaRSolution_eq_of_isEmpiricalCVaRUniqueMinimizer hyStar, hxy]
    refine hD_case2 J hJm j₁ j₂ hj₁ hj₂ hjne ⟨?_, ?_⟩
    · rw [hsolJ]; exact hxStar.mem_domain
    · rw [hsolJ, hv1, hv2, heq_h]

end StrictSeparation

/-! ### 3. Top-`h` symmetry, Tonelli moment identity, and Beta law -/

section MainTheorem

private noncomputable def topIndices {X Ξ : Type*} (f : X → Ξ → ℝ) {M : ℕ} (h : ℕ)
    (hh1 : 1 ≤ h) (hhM : h ≤ M) (D : Fin M → Ξ) (x : X) : Finset (Fin M) :=
  Finset.univ.filter fun i : Fin M ↦ shortfallThreshold f ⟨h - 1, by omega⟩ D x ≤ f x (D i)

private lemma mem_topIndices_comp_perm_iff {X Ξ : Type*} (f : X → Ξ → ℝ) {M : ℕ} (h : ℕ)
    (hh1 : 1 ≤ h) (hhM : h ≤ M) (D : Fin M → Ξ) (σ : Equiv.Perm (Fin M)) (x : X) (i : Fin M) :
    i ∈ topIndices f h hh1 hhM (D ∘ σ) x ↔ σ i ∈ topIndices f h hh1 hhM D x := by
  simp only [topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    shortfallThreshold_comp_perm, Function.comp_apply]

private lemma measurable_shortfallThreshold_gRestr {X Ξ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ξ] {Xset : Set X} (hX_closed : IsClosed Xset) {f : X → Ξ → ℝ}
    (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset) (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    {M : ℕ} (r : Fin M) {sol : (Fin M → Ξ) → X} (hsol : Measurable sol) :
    Measurable (fun D : Fin M → Ξ ↦ shortfallThreshold (gRestr Xset f) r D (sol D)) := by
  have hjoint : Measurable (Function.uncurry (gRestr Xset f)) :=
    measurable_uncurry_on_closed hX_closed hf_cont hf_meas
  have hvec : Measurable (fun D : Fin M → Ξ ↦ fun i : Fin M ↦ gRestr Xset f (sol D) (D i)) :=
    Measurable.of_eval fun i ↦ hjoint.comp (hsol.prodMk (measurable_pi_apply i))
  have heq : (fun D : Fin M → Ξ ↦ shortfallThreshold (gRestr Xset f) r D (sol D)) =
      fun D ↦ TauCeti.orderStatistic (Fin.rev r) (fun i : Fin M ↦ gRestr Xset f (sol D) (D i)) := by
    funext D
    rw [shortfallThreshold_apply, TauCeti.decSort_def, TauCeti.incSort_def,
      Function.comp_apply, Function.comp_apply, TauCeti.orderStatistic_def]
  rw [heq]
  exact (TauCeti.measurable_orderStatistic (Fin.rev r)).comp hvec

private lemma measurable_topIndices_gRestr {X Ξ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ξ] {Xset : Set X} (hX_closed : IsClosed Xset) {f : X → Ξ → ℝ}
    (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset) (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    {M h : ℕ} (hh1 : 1 ≤ h) (hhM : h ≤ M) {sol : (Fin M → Ξ) → X} (hsol : Measurable sol) :
    Measurable (fun D : Fin M → Ξ ↦ topIndices (gRestr Xset f) h hh1 hhM D (sol D)) := by
  have hjoint : Measurable (Function.uncurry (gRestr Xset f)) :=
    measurable_uncurry_on_closed hX_closed hf_cont hf_meas
  have htau := measurable_shortfallThreshold_gRestr hX_closed hf_cont hf_meas ⟨h - 1, by omega⟩ hsol
  refine measurable_to_countable' fun S ↦ ?_
  have hset : (fun D : Fin M → Ξ ↦ topIndices (gRestr Xset f) h hh1 hhM D (sol D)) ⁻¹' {S} =
      (⋂ i ∈ S, {D : Fin M → Ξ |
          shortfallThreshold (gRestr Xset f) ⟨h - 1, by omega⟩ D (sol D) ≤
            gRestr Xset f (sol D) (D i)}) ∩
      (⋂ i ∈ Finset.univ \ S, {D : Fin M → Ξ |
          ¬ (shortfallThreshold (gRestr Xset f) ⟨h - 1, by omega⟩ D (sol D) ≤
            gRestr Xset f (sol D) (D i))}) := by
    ext D
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      Finset.ext_iff, topIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    exact ⟨fun hD ↦ ⟨fun i hi ↦ (hD i).mpr hi, fun i hi hle ↦ hi ((hD i).mp hle)⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨fun hle ↦ by by_contra hi; exact h2 i hi hle, fun hi ↦ h1 i hi⟩⟩
  rw [hset]
  refine (MeasurableSet.biInter S.countable_toSet fun i _ ↦ ?_).inter
    (MeasurableSet.biInter (Finset.univ \ S).countable_toSet fun i _ ↦ ?_)
  · exact measurableSet_le htau (hjoint.comp (hsol.prodMk (measurable_pi_apply i)))
  · exact (measurableSet_le htau (hjoint.comp (hsol.prodMk (measurable_pi_apply i)))).compl

private lemma prob_topIndices_subset_prefix {X Ξ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {Xset : Set X} (hX_closed : IsClosed Xset) {f : X → Ξ → ℝ}
    (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset) (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    {N m h k : ℕ} (hh1 : 1 ≤ h) (hhN : h ≤ N) (hk : 1 ≤ k)
    (hsol_meas : Measurable (fun D : Fin (N + k) → Ξ ↦ empiricalCVaRSolution Xset f m D))
    (hae_card : ∀ᵐ ω ∂Measure.pi (fun _ : Fin (N + k) ↦ P),
      (topIndices (gRestr Xset f) h hh1 (by omega) ω (empiricalCVaRSolution Xset f m ω)).card = h) :
    let I₀ := Finset.univ.map (Fin.castAddOrderEmb k : Fin N ↪o Fin (N + k)).toEmbedding
    (Measure.pi fun _ : Fin (N + k) ↦ P).real
        {ω : Fin (N + k) → Ξ |
          topIndices (gRestr Xset f) h hh1 (by omega) ω (empiricalCVaRSolution Xset f m ω) ⊆ I₀} =
      (N.choose h : ℝ) / ((N + k).choose h : ℝ) := by
  intro I₀
  let M := N + k
  let μM := Measure.pi (fun _ : Fin M ↦ P)
  let topMap : (Fin M → Ξ) → Finset (Fin M) :=
    fun ω ↦ topIndices (gRestr Xset f) h hh1 (by omega) ω (empiricalCVaRSolution Xset f m ω)
  have hMeasS : Measurable topMap :=
    measurable_topIndices_gRestr hX_closed hf_cont hf_meas hh1 (by omega) hsol_meas
  have heq_prob : ∀ (J₁ J₂ : Finset (Fin M)), J₁.card = h → J₂.card = h →
      μM.real {ω | topMap ω = J₁} = μM.real {ω | topMap ω = J₂} :=
    fun J₁ J₂ hJ₁ hJ₂ ↦ by
      let eJ : J₂ ≃ J₁ := (Fintype.equivFinOfCardEq (by simpa using hJ₂)).trans
        (Fintype.equivFinOfCardEq (by simpa using hJ₁)).symm
      let σ : Equiv.Perm (Fin M) := Equiv.extendSubtype eJ
      have hσ_mem : ∀ i : Fin M, σ i ∈ J₁ ↔ i ∈ J₂ := fun i ↦ by
        refine ⟨fun hσi ↦ ?_, fun hi ↦ ?_⟩
        · have hi₀ := (eJ.symm ⟨σ i, hσi⟩).property
          have hσ_eq : σ (eJ.symm ⟨σ i, hσi⟩).val = σ i := by
            rw [Equiv.extendSubtype_apply_of_mem eJ _ hi₀]
            exact congrArg Subtype.val (eJ.apply_symm_apply ⟨σ i, hσi⟩)
          exact σ.injective hσ_eq ▸ hi₀
        · rw [Equiv.extendSubtype_apply_of_mem eJ i hi]; exact (eJ ⟨i, hi⟩).property
      have hpre : {ω : Fin M → Ξ | topMap ω = J₁} =
          (fun ω ↦ ω ∘ σ) ⁻¹' {ω : Fin M → Ξ | topMap ω = J₂} := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, Finset.ext_iff, topMap,
          empiricalCVaRSolution_comp_perm, mem_topIndices_comp_perm_iff]
        exact ⟨fun h i ↦ (h (σ i)).trans (hσ_mem i), fun h i ↦ by
          have := (h (σ.symm i)).trans (hσ_mem (σ.symm i)).symm; simpa using this⟩
      rw [hpre]
      exact (measurePreserving_perm (P := P) σ).measureReal_preimage
        ((measurableSet_singleton J₂).preimage hMeasS).nullMeasurableSet
  have hI₀_card : I₀.card = N := by simp [I₀]
  let J₀ : Finset (Fin M) := (I₀.powersetCard h).toList[0]'(by
    rw [List.length_pos_iff_ne_nil, ne_eq, Finset.toList_eq_nil, Finset.powersetCard_eq_empty]
    omega)
  have hJ₀ : J₀.card = h :=
    (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.getElem_mem _))).2
  let p₀ : ℝ := μM.real {ω | topMap ω = J₀}
  have hsum_univ : μM.real {ω | (topMap ω).card = h} = (M.choose h : ℝ) * p₀ := by
    rw [show {ω : Fin M → Ξ | (topMap ω).card = h} =
        ⋃ J ∈ (Finset.univ : Finset (Fin M)).powersetCard h, {ω : Fin M → Ξ | topMap ω = J} by
          ext ω; simp,
      measureReal_biUnion_finset]
    · rw [Finset.sum_congr rfl fun J hJ ↦ heq_prob J J₀ (Finset.mem_powersetCard.mp hJ).2 hJ₀]
      simp [p₀]
    · intro _ _ _ _ hne; exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    · intro J _; exact (measurableSet_singleton J).preimage hMeasS
  have huniv_one : μM.real {ω | (topMap ω).card = h} = 1 := by
    have hm : MeasurableSet {ω : Fin M → Ξ | (topMap ω).card = h} :=
      (measurableSet_singleton h).preimage
        ((measurable_of_countable (Finset.card : Finset (Fin M) → ℕ)).comp hMeasS)
    rw [ae_iff] at hae_card
    have h1 : μM {ω : Fin M → Ξ | (topMap ω).card = h} = 1 := by
      rw [← prob_compl_eq_zero_iff hm]; simpa [Set.compl_def, ne_eq] using hae_card
    simp [Measure.real, h1]
  have hsum_sub : μM.real {ω | topMap ω ⊆ I₀} = (N.choose h : ℝ) * p₀ := by
    rw [measureReal_congr (hae_card.mono fun ω hω ↦
        show (ω ∈ {ω | topMap ω ⊆ I₀}) ↔ (ω ∈ {ω | topMap ω ⊆ I₀ ∧ (topMap ω).card = h}) from
          ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩),
      show {ω : Fin M → Ξ | topMap ω ⊆ I₀ ∧ (topMap ω).card = h} =
        ⋃ J ∈ I₀.powersetCard h, {ω : Fin M → Ξ | topMap ω = J} by
        ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard, exists_prop]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, heq⟩ ↦ heq ▸ h⟩,
      measureReal_biUnion_finset]
    · rw [Finset.sum_congr rfl fun J hJ ↦ heq_prob J J₀ (Finset.mem_powersetCard.mp hJ).2 hJ₀]
      simp [hI₀_card, p₀]
    · intro _ _ _ _ hne; exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    · intro J _; exact (measurableSet_singleton J).preimage hMeasS
  have hp₀ : p₀ = 1 / (M.choose h : ℝ) := eq_div_of_mul_eq
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (hhN.trans (Nat.le_add_right N k))).ne')
    (by linarith [hsum_univ, huniv_one])
  rw [hsum_sub, hp₀]; ring

private lemma measurable_shortfallProb_gRestr {X Ξ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {Xset : Set X} (hX_closed : IsClosed Xset) {f : X → Ξ → ℝ}
    (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset) (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    {N : ℕ} (r : Fin N) {sol : (Fin N → Ξ) → X} (hsol : Measurable sol) :
    Measurable (fun D : Fin N → Ξ ↦ shortfallProb P (gRestr Xset f) r D (sol D)) := by
  have hjoint : Measurable (Function.uncurry (gRestr Xset f)) :=
    measurable_uncurry_on_closed hX_closed hf_cont hf_meas
  have htau := measurable_shortfallThreshold_gRestr hX_closed hf_cont hf_meas r hsol
  let A : Set ((Fin N → Ξ) × Ξ) :=
    {p | shortfallThreshold (gRestr Xset f) r p.1 (sol p.1) ≤ gRestr Xset f (sol p.1) p.2}
  have hA : MeasurableSet A :=
    measurableSet_le (htau.comp measurable_fst)
      (hjoint.comp ((hsol.comp measurable_fst).prodMk measurable_snd))
  have hfn : (fun D : Fin N → Ξ ↦ shortfallProb P (gRestr Xset f) r D (sol D)) =
      fun D ↦ (P (Prod.mk D ⁻¹' A)).toReal := by
    funext D
    rw [shortfallProb_apply, Measure.real]
    rfl
  rw [hfn]
  exact (measurable_measure_prodMk_left_finite hA).ennreal_toReal

private lemma measureReal_split_forall_lt_threshold {X Ξ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {Xset : Set X} (hX_closed : IsClosed Xset) {f : X → Ξ → ℝ}
    (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset) (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    {N h k : ℕ} (hh1 : 1 ≤ h) (hhN : h ≤ N)
    {solN : (Fin N → Ξ) → X} (hsolN : Measurable solN) :
    let M := N + k
    let I₀ := Finset.univ.map (Fin.castAddOrderEmb k : Fin N ↪o Fin M).toEmbedding
    have hI₀ : I₀.card = N := by simp [I₀]
    (Measure.pi fun _ : Fin M ↦ P).real
        {ω : Fin M → Ξ | ∀ j ∉ I₀,
          gRestr Xset f (solN (subSample I₀ hI₀ ω)) (ω j) <
            shortfallThreshold (gRestr Xset f) ⟨h - 1, by omega⟩
              (subSample I₀ hI₀ ω) (solN (subSample I₀ hI₀ ω))} =
      ∫ D, (1 - shortfallProb P (gRestr Xset f) ⟨h - 1, by omega⟩ D (solN D)) ^ k
        ∂Measure.pi (fun _ : Fin N ↦ P) := by
  intro M I₀ hI₀
  let Ic : Finset (Fin M) := Finset.univ \ I₀
  have hIc : Ic.card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_univ,
      Fintype.card_fin, hI₀]; omega
  let σFun : Fin N ⊕ Fin k → Fin M := Sum.elim (I₀.orderEmbOfFin hI₀) (Ic.orderEmbOfFin hIc)
  have hσInj : Function.Injective σFun := by
    rintro (r₁ | r₁) (r₂ | r₂) h
    · exact congrArg Sum.inl ((I₀.orderEmbOfFin hI₀).injective h)
    · exfalso
      have h1 := Finset.orderEmbOfFin_mem I₀ hI₀ r₁
      change I₀.orderEmbOfFin hI₀ r₁ = Ic.orderEmbOfFin hIc r₂ at h
      rw [h] at h1
      exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc r₂)).2 h1
    · exfalso
      have h2 := Finset.orderEmbOfFin_mem I₀ hI₀ r₂
      change Ic.orderEmbOfFin hIc r₁ = I₀.orderEmbOfFin hI₀ r₂ at h
      rw [← h] at h2
      exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc r₁)).2 h2
    · exact congrArg Sum.inr ((Ic.orderEmbOfFin hIc).injective h)
  let σ := Equiv.ofBijective σFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσInj, by simp [M]⟩)
  let Φ := ((MeasurableEquiv.piCongrLeft (fun _ : Fin M ↦ Ξ) σ).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin k ↦ Ξ))
  have hΦ : MeasurePreserving Φ (Measure.pi fun _ : Fin M ↦ P)
      ((Measure.pi fun _ : Fin N ↦ P).prod (Measure.pi fun _ : Fin k ↦ P)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin N ⊕ Fin k ↦ P)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin M ↦ P) σ).symm
  have hjoint : Measurable (Function.uncurry (gRestr Xset f)) :=
    measurable_uncurry_on_closed hX_closed hf_cont hf_meas
  have htau :=
    measurable_shortfallThreshold_gRestr hX_closed hf_cont hf_meas ⟨h - 1, by omega⟩ hsolN
  let E : Set ((Fin N → Ξ) × (Fin k → Ξ)) :=
    {p | ∀ r : Fin k, gRestr Xset f (solN p.1) (p.2 r) <
      shortfallThreshold (gRestr Xset f) ⟨h - 1, by omega⟩ p.1 (solN p.1)}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ r : Fin k, {p : (Fin N → Ξ) × (Fin k → Ξ) |
        gRestr Xset f (solN p.1) (p.2 r) <
          shortfallThreshold (gRestr Xset f) ⟨h - 1, by omega⟩ p.1 (solN p.1)} by ext p; simp [E]]
    exact MeasurableSet.iInter fun r ↦ measurableSet_lt
      (hjoint.comp ((hsolN.comp measurable_fst).prodMk
        ((measurable_pi_apply r).comp measurable_snd)))
      (htau.comp measurable_fst)
  have hpre : {ω : Fin M → Ξ | ∀ j ∉ I₀,
      gRestr Xset f (solN (subSample I₀ hI₀ ω)) (ω j) <
        shortfallThreshold (gRestr Xset f) ⟨h - 1, by omega⟩
          (subSample I₀ hI₀ ω) (solN (subSample I₀ hI₀ ω))} = Φ ⁻¹' E := by
    ext ω
    have hΦ1 : (Φ ω).1 = subSample I₀ hI₀ ω := rfl
    have hΦ2 : ∀ r : Fin k, (Φ ω).2 r = ω (Ic.orderEmbOfFin hIc r) := fun _ ↦ rfl
    simp only [mem_ofPred_eq, mem_preimage, E, hΦ1]
    constructor
    · intro hω r
      rw [hΦ2 r]
      exact hω _ (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc r)).2
    · intro hω j hj
      have hjIc : j ∈ Set.range (Ic.orderEmbOfFin hIc) := by
        rw [Finset.range_orderEmbOfFin Ic hIc]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      obtain ⟨r, rfl⟩ := hjIc
      simpa [hΦ2 r] using hω r
  rw [hpre, hΦ.measureReal_preimage hE_meas.nullMeasurableSet, Measure.real,
    Measure.prod_apply hE_meas]
  let gfn : (Fin N → Ξ) → ℝ :=
    fun D ↦ (1 - shortfallProb P (gRestr Xset f) ⟨h - 1, by omega⟩ D (solN D)) ^ k
  have hg_meas : Measurable gfn :=
    (measurable_const.sub (measurable_shortfallProb_gRestr P hX_closed hf_cont hf_meas
      ⟨h - 1, by omega⟩ hsolN)).pow_const k
  have hg_eq : ∀ D : Fin N → Ξ,
      ENNReal.ofReal (gfn D) = Measure.pi (fun _ : Fin k ↦ P) (Prod.mk D ⁻¹' E) := fun D ↦ by
    let F : Set Ξ := {ξ : Ξ | gRestr Xset f (solN D) ξ <
      shortfallThreshold (gRestr Xset f) ⟨h - 1, by omega⟩ D (solN D)}
    have hF_meas : MeasurableSet F :=
      measurableSet_lt (hjoint.comp (measurable_const.prodMk measurable_id)) measurable_const
    have hFc : Fᶜ = {ξ : Ξ | shortfallThreshold (gRestr Xset f) ⟨h - 1, by omega⟩ D (solN D) ≤
        gRestr Xset f (solN D) ξ} := by ext ξ; simp [F]
    have h1sub : 1 - shortfallProb P (gRestr Xset f) ⟨h - 1, by omega⟩ D (solN D) = P.real F := by
      rw [shortfallProb_apply, ← hFc, measureReal_compl hF_meas, probReal_univ]; ring
    rw [show Prod.mk D ⁻¹' E = Set.univ.pi (fun _ : Fin k ↦ F) by ext ω₂; simp [E, F],
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [gfn]
    rw [h1sub, ENNReal.ofReal_pow measureReal_nonneg, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top P F)]
  have hint := integral_eq_lintegral_of_nonneg_ae (μ := Measure.pi fun _ : Fin N ↦ P)
    (ae_of_all _ fun D ↦ pow_nonneg
      (by linarith [shortfallProb_le_one P (gRestr Xset f) ⟨h - 1, by omega⟩ D (solN D)]) k)
    hg_meas.aestronglyMeasurable
  rw [lintegral_congr fun D ↦ (hg_eq D).symm, ← hint]

private lemma integral_one_sub_pow_betaMeasure {h N : ℕ} (hh : 1 ≤ h) (hhN : h ≤ N) (k : ℕ) :
    ∫ t, (1 - t) ^ k ∂ProbabilityTheory.betaMeasure h (N - h + 1 : ℕ) =
      (N.choose h : ℝ) / ((N + k).choose h : ℝ) := by
  have ha : (0 : ℝ) < h := by exact_mod_cast hh
  have ha0 : (0 : ℝ) < (h : ℝ) + 0 := by simpa using ha
  have hb : (0 : ℝ) < (N - h + 1 : ℕ) := by positivity
  have hk : (0 : ℝ) < ((N - h + 1 : ℕ) : ℝ) + (k : ℝ) := by positivity
  rw [show (∫ t, (1 - t) ^ k ∂ProbabilityTheory.betaMeasure h (N - h + 1 : ℕ)) =
      ProbabilityTheory.beta (h + 0) (((N - h + 1 : ℕ) : ℝ) + k) /
        ProbabilityTheory.beta h (N - h + 1 : ℕ) by
    rw [← TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure ha hb ha0 hk]
    congr with t; rw [Real.rpow_zero, one_mul, Real.rpow_natCast]]
  have h2 : ((N - h + 1 : ℕ) : ℝ) + (k : ℝ) = ((N - h + k : ℕ) : ℝ) + 1 := by push_cast; ring
  have h3 : (h : ℝ) + (((N - h + k : ℕ) : ℝ) + 1) = ((N + k : ℕ) : ℝ) + 1 := by
    have hc : ((h + (N - h + k) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) := by
      exact_mod_cast (show h + (N - h + k) = N + k by omega)
    push_cast at hc ⊢; linarith
  have h4 : ((N - h + 1 : ℕ) : ℝ) = ((N - h : ℕ) : ℝ) + 1 := by push_cast; ring
  have h5 : (h : ℝ) + (((N - h : ℕ) : ℝ) + 1) = (N : ℝ) + 1 := by
    have hc : ((h + (N - h) : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.add_sub_of_le hhN
    push_cast at hc ⊢; linarith
  rw [add_zero, h2, ProbabilityTheory.beta, ProbabilityTheory.beta, h3, h4, h5,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hc1 : (N.choose h : ℝ) * (h.factorial : ℝ) * ((N - h).factorial : ℝ) =
      (N.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hhN
  have hc2 : ((N + k).choose h : ℝ) * (h.factorial : ℝ) * ((N - h + k).factorial : ℝ) =
      ((N + k).factorial : ℝ) := by
    rw [← (show N + k - h = N - h + k by omega)]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hhN.trans (Nat.le_add_right N k))
  rw [← hc1, ← hc2]
  field_simp [(Real.Gamma_pos_of_pos ha).ne',
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : (h.factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((N - h).factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((N - h + k).factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : (N.factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((N + k).factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (hhN.trans (Nat.le_add_right N k))).ne' :
      ((N + k).choose h : ℝ) ≠ 0)]

private lemma integrable_one_sub_pow_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hIcc : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (k : ℕ) : Integrable (fun t : ℝ ↦ (1 - t) ^ k) μ := by
  refine Integrable.of_bound ((continuous_const.sub continuous_id).pow k).aestronglyMeasurable 1 ?_
  filter_upwards [hIcc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k)]
  exact pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1])

private lemma measure_eq_betaMeasure_of_integral_one_sub_pow_eq
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hIcc : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)
    {h N : ℕ} (hh : 1 ≤ h) (hhN : h ≤ N)
    (hmom : ∀ k : ℕ, ∫ t, (1 - t) ^ k ∂μ = (N.choose h : ℝ) / ((N + k).choose h : ℝ)) :
    μ = ProbabilityTheory.betaMeasure h (N - h + 1 : ℕ) := by
  let ν := ProbabilityTheory.betaMeasure h (N - h + 1 : ℕ)
  have ha : (0 : ℝ) < h := by exact_mod_cast hh
  have hb : (0 : ℝ) < (N - h + 1 : ℕ) := by positivity
  have hνProb : IsProbabilityMeasure ν := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hνIcc : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1 := TauCeti.Probability.ae_mem_Icc_betaMeasure _ _
  have hpow : ∀ n : ℕ, ∫ t, t ^ n ∂μ = ∫ t, t ^ n ∂ν := fun n ↦ by
    have hexp : ∀ t : ℝ, t ^ n =
        ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * (1 - t) ^ k := fun t ↦ by
      have hbin := add_pow (-(1 - t)) (1 : ℝ) n
      rw [show -(1 - t) + (1 : ℝ) = t by ring] at hbin; rw [hbin]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    simp_rw [hexp]
    suffices hlin : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
        (∀ᵐ t ∂m, t ∈ Icc (0 : ℝ) 1) → ∀ s : Finset ℕ,
          Integrable (fun t ↦ ∑ k ∈ s, ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * (1 - t) ^ k) m ∧
          ∫ t, ∑ k ∈ s, ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * (1 - t) ^ k ∂m =
            ∑ k ∈ s, ∫ t, ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * (1 - t) ^ k ∂m by
      rw [(hlin μ hIcc _).2, (hlin ν hνIcc _).2]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_const_mul, integral_const_mul, hmom k,
          integral_one_sub_pow_betaMeasure hh hhN k]
    intro m _ hmIcc s
    have hint_k : ∀ k : ℕ,
        Integrable (fun t : ℝ ↦ ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * (1 - t) ^ k) m :=
      fun k ↦ (integrable_one_sub_pow_of_ae_mem_Icc hmIcc k).const_mul _
    induction s using Finset.induction_on with
    | empty => exact ⟨integrable_zero _ _ _, by simp⟩
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_k a).add ih.1, by rw [integral_add (hint_k a) ih.1, ih.2]⟩
  have hμExp : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
    rw [show integrableExpSet id μ = Set.univ by
      ext t; simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_ofPred_eq, id_eq]
      exact integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable hIcc]
    simp
  have hνExp : (0 : ℝ) ∈ interior (integrableExpSet id ν) := by
    rw [TauCeti.Probability.integrableExpSet_id_betaMeasure ha hb, interior_univ]
    exact Set.mem_univ _
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq hμExp hνExp hpow

/-- **Ramponi–Campi Exact Beta Law for Empirical Shortfall Scenario Optimization**
(Ramponi and Campi, 2018, *European Journal of Operational Research* 267(3), 1003–1013,
Theorem 3.1), proved under standard Lean axioms: let `X` be a finite-dimensional real normed
vector space, `Xset ⊆ X` a closed convex domain, `(Ξ, P)` a probability space, and
`f : X → Ξ → ℝ` convex and continuous on `Xset` in `x`, measurable with atomless pushforward
`P.map (f x)` for every `x ∈ Xset`, satisfying `HasNoSimultaneousSampleTie P Xset f d` on
`(d + 2)`-tuples, and admitting almost surely a unique empirical CVaR minimizer on every sample
of size `k ≥ m` (`1 ≤ m`, `m + d ≤ N`). Then under `P^N`, the out-of-sample Probability of
Shortfall `shortfallProb P f ⟨m + d - 1, _⟩ D (empiricalCVaRSolution Xset f m D)` has exact law
`betaMeasure (m + d) (N + 1 - m - d)`. -/
theorem ramponi_campi_shortfallProb_hasLaw_beta
    {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {Xset : Set X} (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset)
    {f : X → Ξ → ℝ}
    (hf_convex : ∀ ξ : Ξ, ConvexOn ℝ Xset (fun x ↦ f x ξ))
    (hf_cont : ∀ ξ : Ξ, ContinuousOn (fun x ↦ f x ξ) Xset)
    (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    (hf_noAtoms : ∀ x ∈ Xset, NullSingletonClass (P.map (f x)))
    {N m d : ℕ} (hm1 : 1 ≤ m) (hN : m + d ≤ N)
    (huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(Measure.pi fun _ : Fin k ↦ P),
      ∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m D' x)
    (htie : HasNoSimultaneousSampleTie P Xset f d) :
    HasLaw
      (fun D : Fin N → Ξ ↦
        shortfallProb P f ⟨m + d - 1, by omega⟩ D (empiricalCVaRSolution Xset f m D))
      (betaMeasure ((m + d : ℕ) : ℝ) ((N + 1 - m - d : ℕ) : ℝ))
      (Measure.pi fun _ : Fin N ↦ P) := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let h : ℕ := m + d
  have hh1 : 1 ≤ h := by omega
  have hhN : h ≤ N := hN
  let μN := Measure.pi (fun _ : Fin N ↦ P)
  let solN : (Fin N → Ξ) → X := empiricalCVaRSolution Xset f m
  have hsolN_meas : Measurable solN :=
    measurable_empiricalCVaRSolution hX_convex hX_closed hf_convex hf_cont hf_meas (by omega)
  let v : (Fin N → Ξ) → ℝ :=
    fun D ↦ shortfallProb P f ⟨h - 1, by omega⟩ D (solN D)
  let vRestr : (Fin N → Ξ) → ℝ :=
    fun D ↦ shortfallProb P (gRestr Xset f) ⟨h - 1, by omega⟩ D (solN D)
  have hvRestr_meas : Measurable vRestr :=
    measurable_shortfallProb_gRestr P hX_closed hf_cont hf_meas ⟨h - 1, by omega⟩ hsolN_meas
  have hveq : v =ᵐ[μN] vRestr := by
    filter_upwards [huniq N (by omega)] with D hD
    have hx : solN D ∈ Xset := (empiricalCVaRSolution_spec hD).mem_domain
    simp only [v, vRestr, shortfallProb_apply, shortfallThreshold_apply, gRestr_eq_of_mem hx]
  have hv_aemeas : AEMeasurable v μN := hvRestr_meas.aemeasurable.congr hveq.symm
  refine ⟨hv_aemeas, ?_⟩
  rw [Measure.map_congr hveq]
  have hparam : ((N + 1 - m - d : ℕ) : ℝ) = ((N - h + 1 : ℕ) : ℝ) := by
    congr 1; omega
  rw [hparam]
  have hμProb : IsProbabilityMeasure (μN.map vRestr) :=
    (Measure.isProbabilityMeasure_map_iff hvRestr_meas.aemeasurable).mpr inferInstance
  have hμIcc : ∀ᵐ t ∂(μN.map vRestr), t ∈ Icc (0 : ℝ) 1 :=
    (MeasureTheory.ae_map_iff (f := vRestr) hvRestr_meas.aemeasurable measurableSet_Icc).mpr
      (ae_of_all _ fun D ↦ ⟨shortfallProb_nonneg P _ _ _ _, shortfallProb_le_one P _ _ _ _⟩)
  refine measure_eq_betaMeasure_of_integral_one_sub_pow_eq hμIcc hh1 hhN fun k ↦ ?_
  change ∫ t, (fun x : ℝ ↦ (1 - x) ^ k) t ∂(μN.map vRestr) = _
  rw [MeasureTheory.integral_map hvRestr_meas.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, add_zero]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hhN).ne')).symm
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    let M := N + k
    let μM := Measure.pi (fun _ : Fin M ↦ P)
    let I₀ := Finset.univ.map (Fin.castAddOrderEmb k : Fin N ↪o Fin M).toEmbedding
    have hI₀ : I₀.card = N := by simp [I₀]
    have hton := measureReal_split_forall_lt_threshold P hX_closed hf_cont hf_meas hh1 hhN
      (k := k) hsolN_meas
    rw [← hton]
    have hsolM_meas : Measurable (fun D : Fin M → Ξ ↦ empiricalCVaRSolution Xset f m D) :=
      measurable_empiricalCVaRSolution hX_convex hX_closed hf_convex hf_cont hf_meas (by omega)
    have hae_sep := ae_lt_shortfallThreshold_succ P hX_convex hX_closed hf_convex hf_cont hf_meas
      hf_noAtoms hm1 (by omega : m + d < M) huniq htie
    have hae_card : ∀ᵐ ω ∂μM,
        (topIndices (gRestr Xset f) h hh1 (by omega) ω
          (empiricalCVaRSolution Xset f m ω)).card = h := by
      filter_upwards [huniq M (by omega), hae_sep] with ω hω hsep
      have hx : empiricalCVaRSolution Xset f m ω ∈ Xset :=
        (empiricalCVaRSolution_spec hω).mem_domain
      have htop_eq : topIndices (gRestr Xset f) h hh1 (by omega) ω
            (empiricalCVaRSolution Xset f m ω) =
          Finset.univ.filter fun i : Fin M ↦
            TauCeti.decSort (fun j ↦ f (empiricalCVaRSolution Xset f m ω) (ω j)) ⟨h - 1, by omega⟩ ≤
              f (empiricalCVaRSolution Xset f m ω) (ω i) := by
        ext i; simp [topIndices, shortfallThreshold_apply, gRestr_eq_of_mem hx]
      rw [htop_eq]
      rw [shortfallThreshold_apply, shortfallThreshold_apply] at hsep
      exact card_filter_ge_decSort_eq_of_lt _ hh1 (by omega) hsep
    have hae_equiv :
        {ω : Fin M → Ξ | ∀ j ∉ I₀,
          gRestr Xset f (solN (subSample I₀ hI₀ ω)) (ω j) <
            shortfallThreshold (gRestr Xset f) ⟨h - 1, by omega⟩
              (subSample I₀ hI₀ ω) (solN (subSample I₀ hI₀ ω))} =ᵐ[μM]
        {ω : Fin M → Ξ |
          topIndices (gRestr Xset f) h hh1 (by omega) ω
            (empiricalCVaRSolution Xset f m ω) ⊆ I₀} := by
      filter_upwards [huniq M (by omega),
        (measurePreserving_subSample (P := P) I₀ hI₀).quasiMeasurePreserving.ae
          (huniq N (by omega))] with ω hωM hωN
      let xM := empiricalCVaRSolution Xset f m ω
      let xN := solN (subSample I₀ hI₀ ω)
      have hxM : IsEmpiricalCVaRUniqueMinimizer Xset f m ω xM :=
        empiricalCVaRSolution_spec hωM
      have hxN : IsEmpiricalCVaRUniqueMinimizer Xset f m (subSample I₀ hI₀ ω) xN :=
        empiricalCVaRSolution_spec hωN
      have hmem_iff : (∀ j ∉ I₀, gRestr Xset f xN (ω j) <
            shortfallThreshold (gRestr Xset f) ⟨h - 1, by omega⟩ (subSample I₀ hI₀ ω) xN) ↔
          topIndices (gRestr Xset f) h hh1 (by omega) ω xM ⊆ I₀ := by
        have htop_f : topIndices (gRestr Xset f) h hh1 (by omega) ω xM =
            Finset.univ.filter fun i : Fin M ↦
              TauCeti.decSort (fun t ↦ f xM (ω t)) ⟨h - 1, by omega⟩ ≤ f xM (ω i) := by
          ext i; simp [topIndices, shortfallThreshold_apply, gRestr_eq_of_mem hxM.mem_domain]
        have hlt_f : (∀ j ∉ I₀, gRestr Xset f xN (ω j) <
              shortfallThreshold (gRestr Xset f) ⟨h - 1, by omega⟩ (subSample I₀ hI₀ ω) xN) ↔
            ∀ j ∉ I₀, f xN (ω j) <
              TauCeti.decSort (fun r ↦ f xN (subSample I₀ hI₀ ω r)) ⟨h - 1, by omega⟩ := by
          simp [shortfallThreshold_apply, gRestr_eq_of_mem hxN.mem_domain]
        rw [hlt_f, htop_f]
        constructor
        · intro hlt
          let cN : ℝ := TauCeti.decSort (fun r ↦ f xN (subSample I₀ hI₀ ω r)) ⟨m - 1, by omega⟩
          have hcN_ge : TauCeti.decSort (fun r ↦ f xN (subSample I₀ hI₀ ω r)) ⟨h - 1, by omega⟩ ≤
              cN :=
            TauCeti.decSort_antitone _ (Fin.le_def.mpr (by dsimp; omega))
          let Jsub : Finset (Fin N) :=
            Finset.univ.filter fun r : Fin N ↦ cN ≤ f xN (subSample I₀ hI₀ ω r)
          have hJsub_card : m ≤ Jsub.card := by
            have hc := card_filter_ge_decSort_ge (fun r ↦ f xN (subSample I₀ hI₀ ω r))
              ⟨m - 1, by omega⟩
            simpa [Jsub, cN, show (m - 1) + 1 = m by omega] using hc
          let J : Finset (Fin M) := Jsub.map (I₀.orderEmbOfFin hI₀).toEmbedding
          have hJI : J ⊆ I₀ := fun i hi ↦ by
            obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi
            exact Finset.orderEmbOfFin_mem I₀ hI₀ r
          have hJm : m ≤ J.card := by rw [Finset.card_map]; exact hJsub_card
          have hsep_N : ∀ i ∈ J, ∀ j ∉ I₀, f xN (ω j) < f xN (ω i) := fun i hi j hj ↦ by
            obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
            have hr' : cN ≤ f xN (ω ((I₀.orderEmbOfFin hI₀).toEmbedding r)) := by
              simpa [Jsub, subSample_apply] using (Finset.mem_filter.mp hr).2
            linarith [hlt j hj, hcN_ge]
          have hxy : xM = xN := eq_of_sep_uniqueMin_sub_and_full hX_convex hf_convex hf_cont
            hI₀ hJI hJm ω hxN hxM hsep_N
          have htau_le :
              TauCeti.decSort (fun r ↦ f xN (subSample I₀ hI₀ ω r)) ⟨h - 1, by omega⟩ ≤
                TauCeti.decSort (fun i ↦ f xN (ω i)) ⟨h - 1, by omega⟩ := by
            refine le_decSort_of_card_filter_ge (fun i ↦ f xN (ω i)) ⟨h - 1, by omega⟩ ?_
            let Fsub : Finset (Fin N) := Finset.univ.filter fun r : Fin N ↦
              TauCeti.decSort (fun t ↦ f xN (subSample I₀ hI₀ ω t)) ⟨h - 1, by omega⟩ ≤
                f xN (subSample I₀ hI₀ ω r)
            have hFsub : (h - 1) + 1 ≤ Fsub.card :=
              card_filter_ge_decSort_ge (fun t ↦ f xN (subSample I₀ hI₀ ω t)) ⟨h - 1, by omega⟩
            have hmap_sub : Fsub.map (I₀.orderEmbOfFin hI₀).toEmbedding ⊆
                Finset.univ.filter fun i : Fin M ↦
                  TauCeti.decSort (fun t ↦ f xN (subSample I₀ hI₀ ω t)) ⟨h - 1, by omega⟩ ≤
                    f xN (ω i) := by
              intro i hi
              obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
              rw [Finset.mem_filter] at hr ⊢
              exact ⟨Finset.mem_univ _, by simpa [subSample_apply] using hr.2⟩
            exact hFsub.trans ((Finset.card_map _).symm.le.trans (Finset.card_le_card hmap_sub))
          intro j hj
          by_contra hjI₀
          have hj' : TauCeti.decSort (fun i ↦ f xN (ω i)) ⟨h - 1, by omega⟩ ≤ f xN (ω j) := by
            rw [← hxy]
            exact (Finset.mem_filter.mp hj).2
          linarith [hlt j hjI₀, htau_le]
        · intro hsub
          have hlt_M : ∀ j ∉ I₀,
              f xM (ω j) < TauCeti.decSort (fun i ↦ f xM (ω i)) ⟨h - 1, by omega⟩ := by
            intro j hj
            by_contra hge
            push Not at hge
            exact hj (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩))
          let cM : ℝ := TauCeti.decSort (fun i ↦ f xM (ω i)) ⟨m - 1, by omega⟩
          have hcM_ge : TauCeti.decSort (fun i ↦ f xM (ω i)) ⟨h - 1, by omega⟩ ≤ cM :=
            TauCeti.decSort_antitone _ (Fin.le_def.mpr (by dsimp; omega))
          let J : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ cM ≤ f xM (ω i)
          have hJI : J ⊆ I₀ := fun i hi ↦ by
            by_contra hiI₀
            linarith [(Finset.mem_filter.mp hi).2, hlt_M i hiI₀, hcM_ge]
          have hJm : m ≤ J.card := by
            have hc := card_filter_ge_decSort_ge (fun i ↦ f xM (ω i)) ⟨m - 1, by omega⟩
            simpa [J, cM, show (m - 1) + 1 = m by omega] using hc
          have hsep_M : ∀ i ∈ J, ∀ j ∉ I₀, f xM (ω j) < f xM (ω i) := fun i hi j hj ↦ by
            linarith [(Finset.mem_filter.mp hi).2, hlt_M j hj, hcM_ge]
          have hxy : xM = xN := eq_of_sep_uniqueMin_full_and_sub hX_convex hf_convex hf_cont
            hI₀ hJI hJm ω hxM hxN hsep_M
          have htau_ge :
              TauCeti.decSort (fun i ↦ f xM (ω i)) ⟨h - 1, by omega⟩ ≤
                TauCeti.decSort (fun r ↦ f xM (subSample I₀ hI₀ ω r)) ⟨h - 1, by omega⟩ := by
            refine le_decSort_of_card_filter_ge (fun r ↦ f xM (subSample I₀ hI₀ ω r))
              ⟨h - 1, by omega⟩ ?_
            let FM : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦
              TauCeti.decSort (fun t ↦ f xM (ω t)) ⟨h - 1, by omega⟩ ≤ f xM (ω i)
            have hFM_card : (h - 1) + 1 ≤ FM.card :=
              card_filter_ge_decSort_ge (fun t ↦ f xM (ω t)) ⟨h - 1, by omega⟩
            let FN : Finset (Fin N) := Finset.univ.filter fun r : Fin N ↦
              TauCeti.decSort (fun t ↦ f xM (ω t)) ⟨h - 1, by omega⟩ ≤
                f xM (subSample I₀ hI₀ ω r)
            have hmap_eq : FN.map (I₀.orderEmbOfFin hI₀).toEmbedding = FM := by
              ext i
              simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding]
              constructor
              · rintro ⟨r, hr, rfl⟩
                have hr' := (Finset.mem_filter.mp hr).2
                rw [subSample_apply] at hr'
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
              · intro hi
                have hiI₀ : i ∈ Set.range (I₀.orderEmbOfFin hI₀) := by
                  rw [Finset.range_orderEmbOfFin I₀ hI₀]; exact hsub hi
                obtain ⟨r, rfl⟩ := hiI₀
                refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩, rfl⟩
                rw [subSample_apply]
                exact (Finset.mem_filter.mp hi).2
            have hFN_card : FN.card = FM.card := by
              rw [← Finset.card_map (I₀.orderEmbOfFin hI₀).toEmbedding, hmap_eq]
            change (h - 1) + 1 ≤ FN.card
            omega
          intro j hj
          rw [← hxy]
          linarith [hlt_M j hj, htau_ge]
      exact hmem_iff
    rw [measureReal_congr hae_equiv]
    exact prob_topIndices_subset_prefix P hX_closed hf_cont hf_meas hh1 hhN hk hsolM_meas hae_card

/-- **Ramponi–Campi Beta CDF Certificate**: under the hypotheses of
`ramponi_campi_shortfallProb_hasLaw_beta`, for every `ε : ℝ`, the `P^N`-probability that the
out-of-sample Probability of Shortfall at the `(m + d)`-th order statistic is at most `ε` equals
`cdf (betaMeasure (m + d) (N + 1 - m - d)) ε`. -/
theorem ramponi_campi_prob_shortfallProb_le_eq_cdf
    {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {Xset : Set X} (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset)
    {f : X → Ξ → ℝ}
    (hf_convex : ∀ ξ : Ξ, ConvexOn ℝ Xset (fun x ↦ f x ξ))
    (hf_cont : ∀ ξ : Ξ, ContinuousOn (fun x ↦ f x ξ) Xset)
    (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    (hf_noAtoms : ∀ x ∈ Xset, NullSingletonClass (P.map (f x)))
    {N m d : ℕ} (hm1 : 1 ≤ m) (hN : m + d ≤ N)
    (huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(Measure.pi fun _ : Fin k ↦ P),
      ∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m D' x)
    (htie : HasNoSimultaneousSampleTie P Xset f d)
    (ε : ℝ) :
    (Measure.pi fun _ : Fin N ↦ P).real
      { D : Fin N → Ξ |
        shortfallProb P f ⟨m + d - 1, by omega⟩ D
          (empiricalCVaRSolution Xset f m D) ≤ ε } =
      cdf (betaMeasure ((m + d : ℕ) : ℝ) ((N + 1 - m - d : ℕ) : ℝ)) ε := by
  have hlaw := ramponi_campi_shortfallProb_hasLaw_beta P hX_convex hX_closed hf_convex
    hf_cont hf_meas hf_noAtoms hm1 hN huniq htie
  have ha : (0 : ℝ) < ((m + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : (0 : ℝ) < ((N + 1 - m - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have _ : IsProbabilityMeasure (betaMeasure ((m + d : ℕ) : ℝ)
      ((N + 1 - m - d : ℕ) : ℝ)) := isProbabilityMeasureBeta ha hb
  rw [cdf_eq_real]
  exact hlaw.measureReal_eq (p := fun u : ℝ ↦ u ≤ ε) measurableSet_Iic

/-- **Ramponi–Campi Gamma-Integral Certificate**: under the hypotheses of
`ramponi_campi_shortfallProb_hasLaw_beta`, for every `ε ∈ [0, 1]`, the `P^N`-probability that
`shortfallProb ≤ ε` equals the Euler Gamma integral of the `Beta(m + d, N + 1 - m - d)` density on
`[0, ε]`. -/
theorem ramponi_campi_prob_shortfallProb_le_eq_integral
    {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {Xset : Set X} (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset)
    {f : X → Ξ → ℝ}
    (hf_convex : ∀ ξ : Ξ, ConvexOn ℝ Xset (fun x ↦ f x ξ))
    (hf_cont : ∀ ξ : Ξ, ContinuousOn (fun x ↦ f x ξ) Xset)
    (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    (hf_noAtoms : ∀ x ∈ Xset, NullSingletonClass (P.map (f x)))
    {N m d : ℕ} (hm1 : 1 ≤ m) (hN : m + d ≤ N)
    (huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(Measure.pi fun _ : Fin k ↦ P),
      ∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m D' x)
    (htie : HasNoSimultaneousSampleTie P Xset f d)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (Measure.pi fun _ : Fin N ↦ P).real
      { D : Fin N → Ξ |
        shortfallProb P f ⟨m + d - 1, by omega⟩ D (empiricalCVaRSolution Xset f m D) ≤ ε } =
      ∫ p in (0 : ℝ)..ε,
        (Real.Gamma ((N + 1 : ℕ) : ℝ) /
          (Real.Gamma ((m + d : ℕ) : ℝ) * Real.Gamma ((N + 1 - m - d : ℕ) : ℝ))) *
          p ^ (m + d - 1) * (1 - p) ^ (N - m - d) := by
  rw [ramponi_campi_prob_shortfallProb_le_eq_cdf P hX_convex hX_closed hf_convex hf_cont
    hf_meas hf_noAtoms hm1 hN huniq htie ε]
  let a : ℝ := ((m + d : ℕ) : ℝ)
  let b : ℝ := ((N + 1 - m - d : ℕ) : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (by omega)
  have hb : 0 < b := Nat.cast_pos.mpr (by omega)
  have hab : a + b = ((N + 1 : ℕ) : ℝ) := by dsimp [a, b]; norm_cast; omega
  have ha_sub : a - 1 = ((m + d - 1 : ℕ) : ℝ) := by
    have hnat : (m + d - 1 : ℕ) + 1 = m + d := by omega
    have hreal : ((m + d - 1 : ℕ) : ℝ) + 1 = a := by dsimp [a]; exact_mod_cast hnat
    linarith
  have hb_sub : b - 1 = ((N - m - d : ℕ) : ℝ) := by
    have hnat : (N - m - d : ℕ) + 1 = N + 1 - m - d := by omega
    have hreal : ((N - m - d : ℕ) : ℝ) + 1 = b := by dsimp [b]; exact_mod_cast hnat
    linarith
  rw [TauCeti.Probability.cdf_betaMeasure_eq ha hb ε,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨hε0, hε1⟩,
    ProbabilityTheory.beta, hab, div_div_eq_mul_div, mul_comm _ (Real.Gamma _),
    mul_div_right_comm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun p _ ↦ ?_
  rw [ha_sub, hb_sub, Real.rpow_natCast, Real.rpow_natCast, mul_assoc]

/-- **Ramponi–Campi Binomial Upper-Tail Certificate**: under the hypotheses of
`ramponi_campi_shortfallProb_hasLaw_beta`, for every `ε : unitInterval`, the `P^N`-probability
that `shortfallProb ≤ ε` equals `∑ k ∈ Icc (m + d) N, N.choose k * ε^k * (1 - ε)^(N - k)`. -/
theorem ramponi_campi_prob_shortfallProb_le_eq_binomial_tail
    {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {Xset : Set X} (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset)
    {f : X → Ξ → ℝ}
    (hf_convex : ∀ ξ : Ξ, ConvexOn ℝ Xset (fun x ↦ f x ξ))
    (hf_cont : ∀ ξ : Ξ, ContinuousOn (fun x ↦ f x ξ) Xset)
    (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    (hf_noAtoms : ∀ x ∈ Xset, NullSingletonClass (P.map (f x)))
    {N m d : ℕ} (hm1 : 1 ≤ m) (hN : m + d ≤ N)
    (huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(Measure.pi fun _ : Fin k ↦ P),
      ∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m D' x)
    (htie : HasNoSimultaneousSampleTie P Xset f d)
    (ε : unitInterval) :
    (Measure.pi fun _ : Fin N ↦ P).real
      { D : Fin N → Ξ |
        shortfallProb P f ⟨m + d - 1, by omega⟩ D
          (empiricalCVaRSolution Xset f m D) ≤ (ε : ℝ) } =
      ∑ k ∈ Finset.Icc (m + d) N,
        (N.choose k : ℝ) * (ε : ℝ) ^ k * (1 - (ε : ℝ)) ^ (N - k) := by
  rw [ramponi_campi_prob_shortfallProb_le_eq_cdf P hX_convex hX_closed hf_convex hf_cont
    hf_meas hf_noAtoms hm1 hN huniq htie (ε : ℝ)]
  have ha : (0 : ℝ) < ((m + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : (0 : ℝ) < ((N + 1 - m - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_nat : N + 1 - m - d = N - (m + d) + 1 := by omega
  have hb_cast : ((N + 1 - m - d : ℕ) : ℝ) = (N : ℝ) - ((m + d : ℕ) : ℝ) + 1 := by
    rw [hb_nat, Nat.cast_add, Nat.cast_sub hN, Nat.cast_one]
  rw [TauCeti.Probability.cdf_betaMeasure_eq ha hb (ε : ℝ), hb_cast,
    TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta (m := m + d) (n := N) ε]

end MainTheorem

end PaperLib.ChanceConstrained
