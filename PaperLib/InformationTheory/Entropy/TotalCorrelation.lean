module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Total Correlation, Dual Total Correlation, and Watanabe–Han Inequality

Watanabe's total correlation (multi-information), Han's dual total correlation (binding
information), their abstract polymatroid formulations and Watanabe–Han comparison inequality
$TC(S) \le (|S| - 1)\,DTC(S)$, exact Kullback–Leibler divergence bridges to
`InformationTheory.multiInfo` and `ProbabilityTheory.prodPMF`, conditional total and dual total
correlations with Shannon fiber-grouping decompositions, and explicit witnesses on `Fin 3 → Bool`.

## Main declarations

- `InformationTheory.polymatroidTC`, `InformationTheory.polymatroidDTC`,
  `InformationTheory.IsPolymatroidRank.polymatroidTC_nonneg`,
  `InformationTheory.IsPolymatroidRank.polymatroidDTC_nonneg`,
  `InformationTheory.IsPolymatroidRank.polymatroidTC_le_pred_mul_polymatroidDTC`.
- `InformationTheory.totalCorrelationReal`, `InformationTheory.dualTotalCorrelationReal`,
  `InformationTheory.totalCorrelationRVReal`, `InformationTheory.dualTotalCorrelationRVReal`,
  `InformationTheory.pmfTotalCorrelationReal`, `InformationTheory.pmfDualTotalCorrelationReal`,
  `InformationTheory.totalCorrelationReal_nonneg`,
  `InformationTheory.dualTotalCorrelationReal_nonneg`,
  `InformationTheory.totalCorrelationReal_le_pred_mul_dualTotalCorrelationReal`,
  `InformationTheory.totalCorrelationReal_add_dualTotalCorrelationReal`.
- `InformationTheory.toReal_multiInfo_eq_totalCorrelationReal`,
  `InformationTheory.ofReal_totalCorrelationReal_eq_multiInfo`,
  `InformationTheory.klDiv_prodPMF_eq_ofReal_pmfTotalCorrelationReal_add_sum`,
  `InformationTheory.klDiv_prodPMF_eval_eq_ofReal_pmfTotalCorrelationReal`.
- `InformationTheory.condTotalCorrelationReal`, `InformationTheory.condDualTotalCorrelationReal`,
  `InformationTheory.isPolymatroidRank_condSubsetEntropyReal`,
  `InformationTheory.condTotalCorrelationReal_nonneg`,
  `InformationTheory.condDualTotalCorrelationReal_nonneg`,
  `InformationTheory.condTotalCorrelationReal_le_pred_mul_condDualTotalCorrelationReal`,
  `InformationTheory.condTotalCorrelationReal_pmf_eq_sum_fiber`,
  `InformationTheory.condDualTotalCorrelationReal_pmf_eq_sum_fiber`.
- `InformationTheory.pmfShannonEntropyReal_uniform_of_inj`,
  `InformationTheory.exists_fin_three_bool_totalCorrelation_pos_and_zero`.

## References

* Yunxiao Zhao, Changxiao Cai, *Adaptation to Intrinsic Dependence in Diffusion Language
  Models*, arXiv:2602.20126 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Polymatroid total correlation, dual total correlation, and Watanabe–Han bound -/

section PolymatroidTotalCorrelation

variable {I : Type*}

/-- Polymatroid total correlation $TC_f(S) = \sum_{i \in S} f(\{i\}) - f(S)$ of a set function
`f : Finset I → ℝ` on a finite subset `S : Finset I`. -/
def polymatroidTC (f : Finset I → ℝ) (S : Finset I) : ℝ :=
  ∑ i ∈ S, f {i} - f S

/-- Definitional unfolding of `polymatroidTC`. -/
lemma polymatroidTC_def (f : Finset I → ℝ) (S : Finset I) :
    polymatroidTC f S = ∑ i ∈ S, f {i} - f S := rfl

/-- Polymatroid dual total correlation
$DTC_f(S) = f(S) - \sum_{i \in S} (f(S) - f(S \setminus \{i\}))$
of a set function `f : Finset I → ℝ` on a finite subset `S : Finset I`. -/
def polymatroidDTC [DecidableEq I] (f : Finset I → ℝ) (S : Finset I) : ℝ :=
  f S - ∑ i ∈ S, (f S - f (S.erase i))

/-- Definitional unfolding of `polymatroidDTC`. -/
lemma polymatroidDTC_def [DecidableEq I] (f : Finset I → ℝ) (S : Finset I) :
    polymatroidDTC f S = f S - ∑ i ∈ S, (f S - f (S.erase i)) := rfl

/-- Evaluating `polymatroidTC f` on the empty set gives `-f ∅`. -/
@[simp, grind =] lemma polymatroidTC_empty (f : Finset I → ℝ) :
    polymatroidTC f ∅ = -f ∅ := by
  simp [polymatroidTC_def]

/-- Evaluating `polymatroidTC f` on any singleton `{i}` vanishes identically. -/
@[simp, grind =] lemma polymatroidTC_singleton (f : Finset I → ℝ) (i : I) :
    polymatroidTC f {i} = 0 := by
  simp [polymatroidTC_def]

/-- Evaluating `polymatroidDTC f` on the empty set gives `f ∅`. -/
@[simp, grind =] lemma polymatroidDTC_empty [DecidableEq I] (f : Finset I → ℝ) :
    polymatroidDTC f ∅ = f ∅ := by
  simp [polymatroidDTC_def]

/-- Evaluating `polymatroidDTC f` on any singleton `{i}` gives `f ∅`. -/
@[simp, grind =] lemma polymatroidDTC_singleton [DecidableEq I] (f : Finset I → ℝ) (i : I) :
    polymatroidDTC f {i} = f ∅ := by
  simp [polymatroidDTC_def]

/-- For a polymatroid rank function `f`, `polymatroidTC f ∅ = 0`. -/
lemma IsPolymatroidRank.polymatroidTC_empty [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) : polymatroidTC f ∅ = 0 := by
  simp [hf.map_empty]

/-- For a polymatroid rank function `f`, `polymatroidDTC f ∅ = 0`. -/
lemma IsPolymatroidRank.polymatroidDTC_empty [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) : polymatroidDTC f ∅ = 0 := by
  simp [hf.map_empty]

/-- For a polymatroid rank function `f`, `polymatroidDTC f {i} = 0`. -/
lemma IsPolymatroidRank.polymatroidDTC_singleton [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) (i : I) : polymatroidDTC f {i} = 0 := by
  simp [hf.map_empty]

/-- **Nonnegativity of polymatroid total correlation**: for any polymatroid rank function `f`
and any subset `S : Finset I`, `0 ≤ polymatroidTC f S`. -/
theorem IsPolymatroidRank.polymatroidTC_nonneg [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) (S : Finset I) : 0 ≤ polymatroidTC f S := by
  induction S using Finset.induction_on with
  | empty => simp [hf.map_empty]
  | insert a s ha ih =>
    rw [polymatroidTC_def, Finset.sum_insert ha]
    rw [polymatroidTC_def] at ih
    have hsub := hf.submodular {a} s
    rw [Finset.singleton_union, Finset.singleton_inter_of_notMem ha, hf.map_empty, add_zero] at hsub
    linarith

/-- **Nonnegativity of polymatroid dual total correlation**: for any polymatroid rank function `f`
and any subset `S : Finset I`, `0 ≤ polymatroidDTC f S`. -/
theorem IsPolymatroidRank.polymatroidDTC_nonneg [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) (S : Finset I) : 0 ≤ polymatroidDTC f S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [hf.map_empty]
  · have hcard : 1 ≤ S.card := hne.card_pos
    have hsh := hf.card_pred_mul_le_sum_erase S
    rw [Nat.cast_sub hcard, Nat.cast_one] at hsh
    rw [polymatroidDTC_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith

private def finRot (m : ℕ) (j : Fin (m + 1)) : Fin (m + 1) ≃ Fin (m + 1) where
  toFun k := ⟨(k.val + j.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  invFun k := ⟨(k.val + (m + 1 - j.val)) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  left_inv k := by
    ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show k.val + j.val + (m + 1 - j.val) = k.val + (m + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  right_inv k := by
    ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show k.val + (m + 1 - j.val) + j.val = k.val + (m + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

private lemma finRot_zero (m : ℕ) (j : Fin (m + 1)) : finRot m j 0 = j := by
  ext
  simp [finRot, Nat.mod_eq_of_lt j.isLt]

private lemma finRot_comm (m : ℕ) (j k : Fin (m + 1)) : finRot m j k = finRot m k j := by
  ext
  simp [finRot, Nat.add_comm]

/-- **Watanabe–Han polymatroid comparison inequality**: for any polymatroid rank function `f`
and any subset `S : Finset I`, `polymatroidTC f S ≤ ((S.card : ℝ) - 1) * polymatroidDTC f S`. -/
theorem IsPolymatroidRank.polymatroidTC_le_pred_mul_polymatroidDTC [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) (S : Finset I) :
    polymatroidTC f S ≤ ((S.card : ℝ) - 1) * polymatroidDTC f S := by
  rcases hcard : S.card with _ | m
  · have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    simp [hf.map_empty]
  · let e : Fin (m + 1) ≃ S := (Finset.equivFinOfCardEq hcard).symm
    let σ : Fin (m + 1) → Fin (m + 1) → I := fun j k ↦ (e (finRot m j k)).val
    have himg : ∀ j : Fin (m + 1), Finset.univ.image (σ j) = S := fun j ↦ by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, σ]
      refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e (finRot m j k)).property, fun hx ↦ ?_⟩
      refine ⟨(finRot m j).symm (e.symm ⟨x, hx⟩), ?_⟩
      simp
    have h0_le : Finset.univ.filter (· ≤ (0 : Fin (m + 1))) = {0} := by
      ext k; simp
    have h0_lt : Finset.univ.filter (· < (0 : Fin (m + 1))) = ∅ := by
      ext k; simp
    have hsucc_le : ∀ r : Fin m,
        Finset.univ.filter (· ≤ r.succ) = insert r.succ (Finset.univ.filter (· < r.succ)) := by
      intro r; ext k; simp [le_iff_eq_or_lt]
    have hrot_bound : ∀ j : Fin (m + 1),
        f {(e j).val} + ∑ r : Fin m, (f S - f (S.erase (σ j r.succ))) ≤ f S := fun j ↦ by
      have htele := hf.eq_sum_fin_insert_sub (σ j)
      rw [himg j, Fin.sum_univ_succ] at htele
      have hfirst :
          f ((Finset.univ.filter (· ≤ (0 : Fin (m + 1)))).image (σ j)) -
            f ((Finset.univ.filter (· < (0 : Fin (m + 1)))).image (σ j)) = f {(e j).val} := by
        rw [h0_le, h0_lt, Finset.image_singleton, Finset.image_empty, hf.map_empty, sub_zero]
        simp [σ, finRot_zero]
      have htail :
          ∑ r : Fin m, (f S - f (S.erase (σ j r.succ))) ≤
            ∑ r : Fin m,
              (f ((Finset.univ.filter (· ≤ r.succ)).image (σ j)) -
                f ((Finset.univ.filter (· < r.succ)).image (σ j))) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        let P : Finset I := (Finset.univ.filter (· < r.succ)).image (σ j)
        let x : I := σ j r.succ
        have hx_not_mem : x ∉ P := by
          intro hmem
          obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
          have hk_lt : k < r.succ := (Finset.mem_filter.mp hk).2
          have hfin : finRot m j k = finRot m j r.succ := e.injective (Subtype.ext heq)
          exact hk_lt.ne ((finRot m j).injective hfin)
        have hx_mem_S : x ∈ S := (e (finRot m j r.succ)).property
        have hP_sub : P ⊆ S.erase x := by
          intro y hy
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · rintro rfl; exact hx_not_mem hy
          · rw [← himg j]
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
        have hstep := hf.insert_sub_le_insert_sub hP_sub x
        rw [Finset.insert_erase hx_mem_S] at hstep
        simpa [P, x, hsucc_le r, Finset.image_insert] using hstep
      linarith
    have hsum_all := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (m + 1)))) ↦
      hrot_bound j
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_all
    have hsum_single : (∑ j : Fin (m + 1), f {(e j).val}) = ∑ i ∈ S, f {i} := by
      rw [e.sum_comp (fun x : ↥S ↦ f {x.val}), Finset.sum_coe_sort S (fun i ↦ f {i})]
    have hsum_erase :
        (∑ j : Fin (m + 1), ∑ r : Fin m, (f S - f (S.erase (σ j r.succ)))) =
          (m : ℝ) * ∑ i ∈ S, (f S - f (S.erase i)) := by
      rw [Finset.sum_comm]
      have hinner : ∀ r : Fin m,
          (∑ j : Fin (m + 1), (f S - f (S.erase (σ j r.succ)))) =
            ∑ i ∈ S, (f S - f (S.erase i)) := fun r ↦ by
        have hbij : ∀ j : Fin (m + 1), σ j r.succ = (((finRot m r.succ).trans e) j).val :=
            fun j ↦ by
          dsimp only [σ, Equiv.trans_apply]
          rw [finRot_comm m j r.succ]
        simp_rw [hbij]
        rw [((finRot m r.succ).trans e).sum_comp (fun x : ↥S ↦ f S - f (S.erase x.val)),
          Finset.sum_coe_sort S (fun i ↦ f S - f (S.erase i))]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_single, hsum_erase] at hsum_all
    rw [polymatroidTC_def, polymatroidDTC_def]
    push_cast at hsum_all ⊢
    linarith

end PolymatroidTotalCorrelation

/-! ### 2. Measure, random-variable, and `PMF` total correlation and KL bridges -/

section MeasureAndPMFTotalCorrelation

private lemma measurable_finset_restrict_local {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (S : Finset I) :
    Measurable (S.restrict : (∀ i : I, X i) → (∀ i : ↥S, X i.val)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val

private lemma shannonEntropyReal_map_eval_eq_subsetEntropyReal_singleton {I : Type*}
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : Measure (∀ i : I, X i)) (i : I) :
    shannonEntropyReal (μ.map (fun x ↦ x i)) = subsetEntropyReal μ {i} := by
  classical
  rw [subsetEntropyReal_eq_shannonEntropyReal]
  let e : (∀ j : ({i} : Finset I), X j.val) ≃ᵐ X i :=
    { toEquiv :=
        { toFun := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
          invFun := fun y (j : ↥({i} : Finset I)) ↦
            cast (congrArg X (Finset.mem_singleton.mp j.property).symm) y
          left_inv := fun f ↦ by
            ext ⟨j, hj⟩
            have hji : j = i := Finset.mem_singleton.mp hj
            subst hji; rfl
          right_inv := fun _ ↦ rfl }
      measurable_toFun := measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ↥({i} : Finset I))
      measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
        obtain ⟨j', hj⟩ := j
        have hji : j' = i := Finset.mem_singleton.mp hj
        subst hji; exact measurable_id }
  have hcomp : (fun x : ∀ j : I, X j ↦ x i) = e ∘ ({i} : Finset I).restrict := rfl
  rw [hcomp, ← Measure.map_map e.measurable (measurable_finset_restrict_local {i}),
    shannonEntropyReal_map_equiv]

private lemma condEntropyRVReal_eval_erase {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsFiniteMeasure μ] {U : Finset I} {i : I} (hi : i ∈ U) :
    condEntropyRVReal (fun x ↦ x i) (U.erase i).restrict μ =
      subsetEntropyReal μ U - subsetEntropyReal μ (U.erase i) := by
  classical
  have hU_meas : AEMeasurable (fun x : ∀ j : I, X j ↦ x i) μ :=
    (measurable_pi_apply i).aemeasurable
  have hV_meas : AEMeasurable ((U.erase i).restrict : (∀ j : I, X j) →
      (∀ j : ↥(U.erase i), X j.val))
      μ := (measurable_finset_restrict_local (U.erase i)).aemeasurable
  have hchain := shannonEntropyRVReal_prod_eq_right (P := μ) hU_meas hV_meas
  let e : X i × (∀ j : ↥(U.erase i), X j.val) ≃ᵐ (∀ j : ↥U, X j.val) :=
    { toEquiv :=
        { toFun := fun p j ↦
            if hji : j.val =
                i then hji ▸ p.1 else p.2 ⟨j.val, Finset.mem_erase.mpr ⟨hji, j.property⟩⟩
          invFun := fun z ↦ (z ⟨i, hi⟩, fun j ↦ z ⟨j.val, Finset.mem_of_mem_erase j.property⟩)
          left_inv := fun ⟨xi, y⟩ ↦ by
            ext1
            · dsimp only
              split_ifs with h
              · rfl
              · exact False.elim (h rfl)
            · ext ⟨j, hj⟩
              dsimp only
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              split_ifs with h
              · exact False.elim (hne h)
              · rfl
          right_inv := fun z ↦ by
            ext ⟨j, hj⟩
            dsimp only
            split_ifs with h
            · subst h; rfl
            · rfl }
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp : (U.restrict : (∀ j : I, X j) → (∀ j : ↥U, X j.val)) =
      e ∘ (fun x ↦ (x i, (U.erase i).restrict x)) := by
    funext x
    ext ⟨j, hj⟩
    simp only [Function.comp_apply, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    split_ifs with h
    · subst h; rfl
    · rfl
  have hjoint : shannonEntropyRVReal (fun x ↦ (x i, (U.erase i).restrict x)) μ =
      subsetEntropyReal μ U := by
    rw [← shannonEntropyRVReal_comp_equiv e (hU_meas.prodMk hV_meas), ← hcomp,
      shannonEntropyRVReal_def, subsetEntropyReal_eq_shannonEntropyReal]
  have herase : shannonEntropyRVReal (U.erase i).restrict μ = subsetEntropyReal μ (U.erase i) := by
    rw [shannonEntropyRVReal_def, subsetEntropyReal_eq_shannonEntropyReal]
  linarith

/-- Real-valued total correlation
$TC_\mu(S) = \sum_{i \in S} H_{\mathbb{R}}((\mathrm{ev}_i)_\# \mu) - h_\mu(S)$
of a coordinate subset `S : Finset I` under a measure `μ` on `∀ i : I, X i`. -/
def totalCorrelationReal {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i)) (S : Finset I) : ℝ :=
  ∑ i ∈ S, shannonEntropyReal (μ.map (fun x ↦ x i)) - subsetEntropyReal μ S

/-- Definitional unfolding of `totalCorrelationReal`. -/
lemma totalCorrelationReal_def {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i)) (S : Finset I) :
    totalCorrelationReal μ S =
      ∑ i ∈ S, shannonEntropyReal (μ.map (fun x ↦ x i)) - subsetEntropyReal μ S := rfl

/-- Real-valued dual total correlation
$DTC_\mu(S) = h_\mu(S) - \sum_{i \in S} H_{\mu,\mathbb{R}}(X_i \mid X_{S \setminus \{i\}})$
of a coordinate subset `S : Finset I` under a measure `μ` on `∀ i : I, X i`. -/
def dualTotalCorrelationReal {I : Type*} [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i)) (S : Finset I) : ℝ :=
  subsetEntropyReal μ S -
    ∑ i ∈ S, condEntropyRVReal (fun x ↦ x i) (S.erase i).restrict μ

/-- Definitional unfolding of `dualTotalCorrelationReal`. -/
lemma dualTotalCorrelationReal_def {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i))
    (S : Finset I) :
    dualTotalCorrelationReal μ S =
      subsetEntropyReal μ S -
        ∑ i ∈ S, condEntropyRVReal (fun x ↦ x i) (S.erase i).restrict μ := rfl

/-- Real-valued total correlation of a family of discrete random variables `U : ∀ i : I, Ω → X i`
on a subset `S : Finset I` under a measure `P` on `Ω`. -/
def totalCorrelationRVReal {Ω I : Type*} [MeasurableSpace Ω] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) : ℝ :=
  ∑ i ∈ S, shannonEntropyRVReal (U i) P - subsetEntropyRVReal U P S

/-- Definitional unfolding of `totalCorrelationRVReal`. -/
lemma totalCorrelationRVReal_def {Ω I : Type*} [MeasurableSpace Ω] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) :
    totalCorrelationRVReal U P S =
      ∑ i ∈ S, shannonEntropyRVReal (U i) P - subsetEntropyRVReal U P S := rfl

/-- Real-valued dual total correlation of a family of discrete random variables
`U : ∀ i : I, Ω → X i` on a subset `S : Finset I` under a measure `P` on `Ω`. -/
def dualTotalCorrelationRVReal {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) : ℝ :=
  subsetEntropyRVReal U P S -
    ∑ i ∈ S, condEntropyRVReal (U i) (fun ω (j : ↥(S.erase i)) ↦ U j.val ω) P

/-- Definitional unfolding of `dualTotalCorrelationRVReal`. -/
lemma dualTotalCorrelationRVReal_def {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) :
    dualTotalCorrelationRVReal U P S =
      subsetEntropyRVReal U P S -
        ∑ i ∈ S, condEntropyRVReal (U i) (fun ω (j : ↥(S.erase i)) ↦ U j.val ω) P := rfl

/-- Real-valued total correlation of a joint probability mass function `p : PMF (∀ i : I, X i)`
on a subset `S : Finset I`. -/
def pmfTotalCorrelationReal {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (p : PMF (∀ i : I, X i)) (S : Finset I) : ℝ :=
  totalCorrelationReal p.toMeasure S

/-- Definitional unfolding of `pmfTotalCorrelationReal`. -/
lemma pmfTotalCorrelationReal_def {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (p : PMF (∀ i : I, X i)) (S : Finset I) :
    pmfTotalCorrelationReal p S = totalCorrelationReal p.toMeasure S := rfl

/-- Real-valued dual total correlation of a joint probability mass function
`p : PMF (∀ i : I, X i)` on a subset `S : Finset I`. -/
def pmfDualTotalCorrelationReal {I : Type*} [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (p : PMF (∀ i : I, X i)) (S : Finset I) : ℝ :=
  dualTotalCorrelationReal p.toMeasure S

/-- Definitional unfolding of `pmfDualTotalCorrelationReal`. -/
lemma pmfDualTotalCorrelationReal_def {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] (p : PMF (∀ i : I, X i)) (S : Finset I) :
    pmfDualTotalCorrelationReal p S = dualTotalCorrelationReal p.toMeasure S := rfl

/-- Identification of `totalCorrelationReal μ S` with `polymatroidTC (subsetEntropyReal μ) S`. -/
theorem totalCorrelationReal_eq_polymatroidTC {I : Type*} {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) (S : Finset I) :
    totalCorrelationReal μ S = polymatroidTC (subsetEntropyReal μ) S := by
  rw [totalCorrelationReal_def, polymatroidTC_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    shannonEntropyReal_map_eval_eq_subsetEntropyReal_singleton μ i

/-- Identification of `dualTotalCorrelationReal μ S` with
`polymatroidDTC (subsetEntropyReal μ) S`. -/
theorem dualTotalCorrelationReal_eq_polymatroidDTC {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] (S : Finset I) :
    dualTotalCorrelationReal μ S = polymatroidDTC (subsetEntropyReal μ) S := by
  rw [dualTotalCorrelationReal_def, polymatroidDTC_def]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ condEntropyRVReal_eval_erase μ hi

/-- When all coordinates `U i` are measurable, `totalCorrelationRVReal U P S` equals
`totalCorrelationReal (P.map fun ω i ↦ U i ω) S`. -/
theorem totalCorrelationRVReal_eq_totalCorrelationReal_map {Ω I : Type*} [MeasurableSpace Ω]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] {U : ∀ i : I, Ω → X i}
    (hU : ∀ i, Measurable (U i)) (P : Measure Ω) (S : Finset I) :
    totalCorrelationRVReal U P S = totalCorrelationReal (P.map fun ω i ↦ U i ω) S := by
  rw [totalCorrelationRVReal_def, totalCorrelationReal_def,
    subsetEntropyRVReal_eq_subsetEntropyReal_map hU P S]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shannonEntropyRVReal_def,
    Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hU)]
  rfl

/-- When all coordinates `U i` are measurable, `dualTotalCorrelationRVReal U P S` equals
`dualTotalCorrelationReal (P.map fun ω i ↦ U i ω) S`. -/
theorem dualTotalCorrelationRVReal_eq_dualTotalCorrelationReal_map {Ω I : Type*}
    [MeasurableSpace Ω] [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] {U : ∀ i : I, Ω → X i} (hU : ∀ i, Measurable (U i))
    (P : Measure Ω) (S : Finset I) :
    dualTotalCorrelationRVReal U P S = dualTotalCorrelationReal (P.map fun ω i ↦ U i ω) S := by
  rw [dualTotalCorrelationRVReal_def, dualTotalCorrelationReal_def,
    subsetEntropyRVReal_eq_subsetEntropyReal_map hU P S]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condEntropyRVReal_def, condEntropyRVReal_def,
    Measure.map_map ((measurable_pi_apply i).prodMk (measurable_finset_restrict_local (S.erase i)))
      (measurable_pi_iff.mpr hU)]
  rfl

/-- **Nonnegativity of measure total correlation**: `0 ≤ totalCorrelationReal μ S`. -/
theorem totalCorrelationReal_nonneg {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] (S : Finset I) :
    0 ≤ totalCorrelationReal μ S := by
  classical
  rw [totalCorrelationReal_eq_polymatroidTC]
  exact (isPolymatroidRank_subsetEntropyReal μ).polymatroidTC_nonneg S

/-- **Nonnegativity of measure dual total correlation**: `0 ≤ dualTotalCorrelationReal μ S`. -/
theorem dualTotalCorrelationReal_nonneg {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] (S : Finset I) :
    0 ≤ dualTotalCorrelationReal μ S := by
  rw [dualTotalCorrelationReal_eq_polymatroidDTC]
  exact (isPolymatroidRank_subsetEntropyReal μ).polymatroidDTC_nonneg S

/-- **Watanabe–Han inequality for measure total correlation**:
`totalCorrelationReal μ S ≤ ((S.card : ℝ) - 1) * dualTotalCorrelationReal μ S`. -/
theorem totalCorrelationReal_le_pred_mul_dualTotalCorrelationReal {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ]
    (S : Finset I) :
    totalCorrelationReal μ S ≤ ((S.card : ℝ) - 1) * dualTotalCorrelationReal μ S := by
  rw [totalCorrelationReal_eq_polymatroidTC, dualTotalCorrelationReal_eq_polymatroidDTC]
  exact (isPolymatroidRank_subsetEntropyReal μ).polymatroidTC_le_pred_mul_polymatroidDTC S

/-- **Complementary sum identity** for total correlation and dual total correlation:
$TC_\mu(S) + DTC_\mu(S) = \sum_{i \in S} \bigl(H_{\mathbb{R}}((\mathrm{ev}_i)_\# \mu) -
H_{\mu,\mathbb{R}}(X_i \mid X_{S \setminus \{i\}})\bigr)$. -/
theorem totalCorrelationReal_add_dualTotalCorrelationReal {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (μ : Measure (∀ i : I, X i)) (S : Finset I) :
    totalCorrelationReal μ S + dualTotalCorrelationReal μ S =
      ∑ i ∈ S, (shannonEntropyReal (μ.map (fun x ↦ x i)) -
        condEntropyRVReal (fun x ↦ x i) (S.erase i).restrict μ) := by
  rw [totalCorrelationReal_def, dualTotalCorrelationReal_def, Finset.sum_sub_distrib]
  ring

/-- Nonnegativity of `PMF` total correlation: `0 ≤ pmfTotalCorrelationReal p S`. -/
theorem pmfTotalCorrelationReal_nonneg {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (p : PMF (∀ i : I, X i)) (S : Finset I) :
    0 ≤ pmfTotalCorrelationReal p S :=
  totalCorrelationReal_nonneg p.toMeasure S

/-- Nonnegativity of `PMF` dual total correlation: `0 ≤ pmfDualTotalCorrelationReal p S`. -/
theorem pmfDualTotalCorrelationReal_nonneg {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (p : PMF (∀ i : I, X i)) (S : Finset I) :
    0 ≤ pmfDualTotalCorrelationReal p S :=
  dualTotalCorrelationReal_nonneg p.toMeasure S

/-- **Watanabe–Han inequality for `PMF` total correlation**:
`pmfTotalCorrelationReal p S ≤ ((S.card : ℝ) - 1) * pmfDualTotalCorrelationReal p S`. -/
theorem pmfTotalCorrelationReal_le_pred_mul_pmfDualTotalCorrelationReal {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (p : PMF (∀ i : I, X i)) (S : Finset I) :
    pmfTotalCorrelationReal p S ≤ ((S.card : ℝ) - 1) * pmfDualTotalCorrelationReal p S :=
  totalCorrelationReal_le_pred_mul_dualTotalCorrelationReal p.toMeasure S

private lemma measure_eq_of_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) :
    μ = ν := by
  ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma pi_singleton {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i : I, Measure (X i)) [∀ i, SigmaFinite (ν i)]
    (x : ∀ i : I, X i) :
    Measure.pi ν {x} = ∏ i : I, ν i {x i} := by
  have hset : ({x} : Set (∀ i : I, X i)) = Set.univ.pi (fun i ↦ {x i}) := by
    ext y
    simp [funext_iff]
  rw [hset, Measure.pi_pi]

private lemma pi_real_singleton {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i : I, Measure (X i)) [∀ i, SigmaFinite (ν i)]
    (x : ∀ i : I, X i) :
    (Measure.pi ν).real {x} = ∏ i : I, (ν i).real {x i} := by
  simp only [Measure.real, pi_singleton, ENNReal.toReal_prod]

private lemma toMeasure_prodPMF {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (q : ∀ i : I, PMF (X i)) :
    (ProbabilityTheory.prodPMF q).toMeasure = Measure.pi (fun i ↦ (q i).toMeasure) := by
  refine measure_eq_of_singleton fun x ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    ProbabilityTheory.prodPMF_apply, pi_singleton]
  exact Finset.prod_congr rfl fun i _ ↦
    (PMF.toMeasure_apply_singleton (q i) (x i) (measurableSet_singleton (x i))).symm

private lemma singleton_le_map_eval_real {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsFiniteMeasure μ] (x : ∀ i : I, X i) (i : I) :
    μ.real {x} ≤ (μ.map (Function.eval i)).real {x i} := by
  rw [Measure.real, Measure.real,
    Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton (x i))]
  refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  simp [hy]

private lemma sum_singleton_fiber_eval_real {I : Type*} [DecidableEq I] [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : Measure (∀ i : I, X i)) [IsFiniteMeasure μ]
    (i : I) (a : X i) :
    (∑ x ∈ Finset.univ.filter (fun x : ∀ j : I, X j ↦ x i = a), μ.real {x}) =
      (μ.map (Function.eval i)).real {a} := by
  have hset : ((Finset.univ.filter (fun x : ∀ j : I, X j ↦ x i = a) : Finset (∀ j : I, X j)) :
      Set (∀ j : I, X j)) = Function.eval i ⁻¹' {a} := by
    ext x; simp
  rw [Measure.real, Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton a),
    ← hset, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  rfl

private lemma ac_pi_map_eval {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Finite (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] :
    μ ≪ Measure.pi (fun i ↦ μ.map (Function.eval i)) := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hπx : Measure.pi (fun i ↦ μ.map (Function.eval i)) {x} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
  rw [pi_singleton, Finset.prod_eq_zero_iff] at hπx
  obtain ⟨i, _, hi⟩ := hπx
  rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton (x i))] at hi
  exact measure_mono_null (fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; simp [hy]) hi

/-- **Real-valued multi-information identity**: on a finite product of finite measurable
singleton spaces, `(multiInfo μ).toReal = totalCorrelationReal μ Finset.univ`. -/
theorem toReal_multiInfo_eq_totalCorrelationReal {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] :
    (multiInfo μ).toReal = totalCorrelationReal μ Finset.univ := by
  classical
  let π : Measure (∀ i : I, X i) := Measure.pi (fun i ↦ μ.map (Function.eval i))
  have hac : μ ≪ π := ac_pi_map_eval μ
  rw [multiInfo_def, toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr μ π) (μ := μ) Integrable.of_finite]
  have hsum : (∑ x : ∀ i : I, X i, μ.real {x} • llr μ π x) =
      ∑ x : ∀ i : I, X i,
        ((∑ i : I, -(μ.real {x} * Real.log ((μ.map (Function.eval i)).real {x i}))) -
          Real.negMulLog (μ.real {x})) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [smul_eq_mul]
    by_cases hx : μ.real {x} = 0
    · simp [hx]
    · have hx_pos : 0 < μ.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx)
      have hmarg_pos : ∀ i : I, 0 < (μ.map (Function.eval i)).real {x i} := fun i ↦
        lt_of_lt_of_le hx_pos (singleton_le_map_eval_real μ x i)
      have hπ_pos : 0 < π.real {x} := by
        rw [pi_real_singleton]
        exact Finset.prod_pos fun i _ ↦ hmarg_pos i
      have hπ_ne : π {x} ≠ 0 := by
        intro h0
        have : π.real {x} = 0 := by simp [Measure.real, h0]
        linarith
      rw [Measure.llr_eq_log_real_div_real_singleton μ π x hπ_ne (measure_ne_top π _),
        pi_real_singleton,
        Real.log_div hx (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hmarg_pos i).ne'),
        Real.log_prod fun i _ ↦ (hmarg_pos i).ne',
        Real.negMulLog, mul_sub, Finset.mul_sum, Finset.sum_neg_distrib]
      ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_comm]
  have hfirst :
      (∑ i : I, ∑ x : ∀ j : I, X j,
        -(μ.real {x} * Real.log ((μ.map (Function.eval i)).real {x i}))) =
      ∑ i : I, shannonEntropyReal (μ.map (fun x ↦ x i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [shannonEntropyReal_def,
      ← Finset.sum_fiberwise_of_maps_to (g := fun x : ∀ j : I, X j ↦ x i)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hfib :
        (∑ x ∈ Finset.univ.filter (fun x : ∀ j : I, X j ↦ x i = a),
          -(μ.real {x} * Real.log ((μ.map (Function.eval i)).real {x i}))) =
        -(∑ x ∈ Finset.univ.filter (fun x : ∀ j : I, X j ↦ x i = a), μ.real {x}) *
          Real.log ((μ.map (Function.eval i)).real {a}) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hfib, sum_singleton_fiber_eval_real μ i a, Real.negMulLog]
  have hsecond : (∑ x : ∀ i : I, X i, Real.negMulLog (μ.real {x})) =
      subsetEntropyReal μ Finset.univ := by
    rw [subsetEntropyReal_univ, shannonEntropyReal_def]
  rw [hfirst, hsecond, totalCorrelationReal_def]

/-- **Multi-information bridge**:
`ENNReal.ofReal (totalCorrelationReal μ Finset.univ) = multiInfo μ`. -/
theorem ofReal_totalCorrelationReal_eq_multiInfo {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (totalCorrelationReal μ Finset.univ) = multiInfo μ := by
  have hfin : multiInfo μ ≠ ∞ := by
    rw [multiInfo_def]
    exact klDiv_ne_top (ac_pi_map_eval μ) Integrable.of_finite
  rw [← toReal_multiInfo_eq_totalCorrelationReal μ, ENNReal.ofReal_toReal hfin]

/-- **Exact product-PMF Kullback–Leibler decomposition**: for `p : PMF (∀ i : I, X i)` and
`q : ∀ i : I, PMF (X i)`,
$D(P_p \Vert P_{\prod_i q_i}) = \mathrm{ofReal}(TC_p(\mathrm{univ})) +
\sum_i D(P_{p_i} \Vert P_{q_i})$. -/
theorem klDiv_prodPMF_eq_ofReal_pmfTotalCorrelationReal_add_sum {I : Type*} [Fintype I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (p : PMF (∀ i : I, X i)) (q : ∀ i : I, PMF (X i)) :
    klDiv p.toMeasure (ProbabilityTheory.prodPMF q).toMeasure =
      ENNReal.ofReal (pmfTotalCorrelationReal p Finset.univ) +
        ∑ i : I, klDiv (p.map (fun x ↦ x i)).toMeasure (q i).toMeasure := by
  rw [toMeasure_prodPMF q, klDiv_pi_eq_multiInfo_add_sum,
    ← ofReal_totalCorrelationReal_eq_multiInfo p.toMeasure, pmfTotalCorrelationReal_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PMF.toMeasure_map (fun x ↦ x i) p (measurable_pi_apply i)]

/-- **Marginal-product KL identity**: for `p : PMF (∀ i : I, X i)`, the Kullback–Leibler
divergence from `p` to the product of its coordinate marginals equals
`ENNReal.ofReal (pmfTotalCorrelationReal p Finset.univ)`. -/
theorem klDiv_prodPMF_eval_eq_ofReal_pmfTotalCorrelationReal {I : Type*} [Fintype I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (p : PMF (∀ i : I, X i)) :
    klDiv p.toMeasure (ProbabilityTheory.prodPMF (fun i ↦ p.map (fun x ↦ x i))).toMeasure =
      ENNReal.ofReal (pmfTotalCorrelationReal p Finset.univ) := by
  rw [klDiv_prodPMF_eq_ofReal_pmfTotalCorrelationReal_add_sum]
  simp

/-- Real-valued marginal-product KL identity for `p : PMF (∀ i : I, X i)`. -/
theorem toReal_klDiv_prodPMF_eval_eq_pmfTotalCorrelationReal {I : Type*} [Fintype I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (p : PMF (∀ i : I, X i)) :
    (klDiv p.toMeasure (ProbabilityTheory.prodPMF (fun i ↦ p.map (fun x ↦ x i))).toMeasure).toReal =
      pmfTotalCorrelationReal p Finset.univ := by
  rw [klDiv_prodPMF_eval_eq_ofReal_pmfTotalCorrelationReal p,
    ENNReal.toReal_ofReal (pmfTotalCorrelationReal_nonneg p Finset.univ)]

end MeasureAndPMFTotalCorrelation

/-! ### 3. Conditional total correlation, dual total correlation, and fiber decomposition -/

section ConditionalTotalCorrelation

/-- Real-valued conditional total correlation
$TC_\mu(S \mid T) = \sum_{i \in S} H_{\mu,\mathbb{R}}(X_i \mid X_T) - (h_\mu(S \cup T) - h_\mu(T))$
of a coordinate subset `S : Finset I` given `T : Finset I` under `μ`. -/
def condTotalCorrelationReal {I : Type*} [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i)) (S T : Finset I) : ℝ :=
  ∑ i ∈ S, condEntropyRVReal (fun x ↦ x i) T.restrict μ -
    (subsetEntropyReal μ (S ∪ T) - subsetEntropyReal μ T)

/-- Definitional unfolding of `condTotalCorrelationReal`. -/
lemma condTotalCorrelationReal_def {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i))
    (S T : Finset I) :
    condTotalCorrelationReal μ S T =
      ∑ i ∈ S, condEntropyRVReal (fun x ↦ x i) T.restrict μ -
        (subsetEntropyReal μ (S ∪ T) - subsetEntropyReal μ T) := rfl

/-- Real-valued conditional dual total correlation
$DTC_\mu(S \mid T) = (h_\mu(S \cup T) - h_\mu(T)) -
\sum_{i \in S} H_{\mu,\mathbb{R}}(X_i \mid X_{(S \setminus \{i\}) \cup T})$
of a coordinate subset `S : Finset I` given `T : Finset I` under `μ`. -/
def condDualTotalCorrelationReal {I : Type*} [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i)) (S T : Finset I) : ℝ :=
  (subsetEntropyReal μ (S ∪ T) - subsetEntropyReal μ T) -
    ∑ i ∈ S, condEntropyRVReal (fun x ↦ x i) ((S.erase i) ∪ T).restrict μ

/-- Definitional unfolding of `condDualTotalCorrelationReal`. -/
lemma condDualTotalCorrelationReal_def {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i))
    (S T : Finset I) :
    condDualTotalCorrelationReal μ S T =
      (subsetEntropyReal μ (S ∪ T) - subsetEntropyReal μ T) -
        ∑ i ∈ S, condEntropyRVReal (fun x ↦ x i) ((S.erase i) ∪ T).restrict μ := rfl

/-- Conditioning a polymatroid rank function `f` on a fixed subset `T : Finset I` via
`A ↦ f (A ∪ T) - f T` preserves `IsPolymatroidRank`. -/
theorem IsPolymatroidRank.cond_union {I : Type*} [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) (T : Finset I) :
    IsPolymatroidRank (fun A : Finset I ↦ f (A ∪ T) - f T) := by
  refine ⟨by simp, fun A B hAB ↦ sub_le_sub_right (hf.mono (Finset.union_subset_union_left hAB)) _,
    fun A B ↦ ?_⟩
  dsimp only
  have hunion : (A ∪ B) ∪ T = (A ∪ T) ∪ (B ∪ T) := by
    ext x; simp only [Finset.mem_union]; tauto
  have hinter : (A ∩ B) ∪ T = (A ∪ T) ∩ (B ∪ T) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]; tauto
  rw [hunion, hinter]
  linarith [hf.submodular (A ∪ T) (B ∪ T)]

/-- Conditional subset entropy `A ↦ h_μ(A ∪ T) - h_μ(T)` is a polymatroid rank function for
any probability measure `μ` and any conditioning subset `T : Finset I`. -/
theorem isPolymatroidRank_condSubsetEntropyReal {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] (T : Finset I) :
    IsPolymatroidRank (fun A : Finset I ↦ subsetEntropyReal μ (A ∪ T) - subsetEntropyReal μ T) :=
  (isPolymatroidRank_subsetEntropyReal μ).cond_union T

/-- For disjoint `S` and `T`, `condTotalCorrelationReal μ S T` equals `polymatroidTC` of the
conditional subset entropy `A ↦ subsetEntropyReal μ (A ∪ T) - subsetEntropyReal μ T`. -/
theorem condTotalCorrelationReal_eq_polymatroidTC {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] {S T : Finset I}
    (hdisj : Disjoint S T) :
    condTotalCorrelationReal μ S T =
      polymatroidTC (fun A : Finset I ↦ subsetEntropyReal μ (A ∪ T) - subsetEntropyReal μ T) S := by
  rw [condTotalCorrelationReal_def, polymatroidTC_def]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiT : i ∉ T := Finset.disjoint_left.mp hdisj hi
  have herase : ({i} ∪ T).erase i = T := by
    rw [Finset.singleton_union, Finset.erase_insert hiT]
  have hcond := condEntropyRVReal_eval_erase μ (U := {i} ∪ T) (Finset.mem_union_left T
    (Finset.mem_singleton_self i))
  rwa [herase] at hcond

/-- For disjoint `S` and `T`, `condDualTotalCorrelationReal μ S T` equals `polymatroidDTC` of the
conditional subset entropy `A ↦ subsetEntropyReal μ (A ∪ T) - subsetEntropyReal μ T`. -/
theorem condDualTotalCorrelationReal_eq_polymatroidDTC {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] {S T : Finset I}
    (hdisj : Disjoint S T) :
    condDualTotalCorrelationReal μ S T =
      polymatroidDTC
        (fun A : Finset I ↦ subsetEntropyReal μ (A ∪ T) - subsetEntropyReal μ T) S := by
  rw [condDualTotalCorrelationReal_def, polymatroidDTC_def]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiT : i ∉ T := Finset.disjoint_left.mp hdisj hi
  have herase : (S ∪ T).erase i = (S.erase i) ∪ T := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hji, hjS | hjT⟩
      · exact Or.inl ⟨hji, hjS⟩
      · exact Or.inr hjT
    · rintro (⟨hji, hjS⟩ | hjT)
      · exact ⟨hji, Or.inl hjS⟩
      · exact ⟨fun h ↦ hiT (h ▸ hjT), Or.inr hjT⟩
  have hcond := condEntropyRVReal_eval_erase μ (U := S ∪ T) (Finset.mem_union_left T hi)
  rw [herase] at hcond
  linarith

/-- **Nonnegativity of conditional total correlation** for disjoint subsets `S, T`. -/
theorem condTotalCorrelationReal_nonneg {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] {S T : Finset I}
    (hdisj : Disjoint S T) :
    0 ≤ condTotalCorrelationReal μ S T := by
  rw [condTotalCorrelationReal_eq_polymatroidTC μ hdisj]
  exact (isPolymatroidRank_condSubsetEntropyReal μ T).polymatroidTC_nonneg S

/-- **Nonnegativity of conditional dual total correlation** for disjoint subsets `S, T`. -/
theorem condDualTotalCorrelationReal_nonneg {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] {S T : Finset I}
    (hdisj : Disjoint S T) :
    0 ≤ condDualTotalCorrelationReal μ S T := by
  rw [condDualTotalCorrelationReal_eq_polymatroidDTC μ hdisj]
  exact (isPolymatroidRank_condSubsetEntropyReal μ T).polymatroidDTC_nonneg S

/-- **Conditional Watanabe–Han inequality**: for disjoint subsets `S, T`,
`condTotalCorrelationReal μ S T ≤ ((S.card : ℝ) - 1) * condDualTotalCorrelationReal μ S T`. -/
theorem condTotalCorrelationReal_le_pred_mul_condDualTotalCorrelationReal {I : Type*}
    [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ]
    {S T : Finset I} (hdisj : Disjoint S T) :
    condTotalCorrelationReal μ S T ≤ ((S.card : ℝ) - 1) * condDualTotalCorrelationReal μ S T := by
  rw [condTotalCorrelationReal_eq_polymatroidTC μ hdisj,
    condDualTotalCorrelationReal_eq_polymatroidDTC μ hdisj]
  exact (isPolymatroidRank_condSubsetEntropyReal μ T).polymatroidTC_le_pred_mul_polymatroidDTC S

/-- **Subset-entropy fiber grouping identity**: for any `p : PMF (∀ i : I, X i)` and any subsets
`U, B : Finset I`, `subsetEntropyReal p.toMeasure (U ∪ B) - subsetEntropyReal p.toMeasure B`
equals the `B`-marginal expectation of
`subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure U`. -/
theorem subsetEntropyReal_union_sub_eq_sum_fiber {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (p : PMF (∀ i : I, X i)) (U B : Finset I) :
    subsetEntropyReal p.toMeasure (U ∪ B) - subsetEntropyReal p.toMeasure B =
      ∑ b : ∀ j : ↥B, X j.val,
        if hb : p.map B.restrict b ≠ 0 then
          (p.map B.restrict b).toReal *
            subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure U
        else 0 := by
  let q : PMF (∀ i : ↥(U ∪ B), X i.val) := p.map (U ∪ B).restrict
  let f : (∀ i : ↥(U ∪ B), X i.val) → (∀ j : ↥B, X j.val) :=
    Finset.restrict₂ (π := X) Finset.subset_union_right
  let g : (∀ i : ↥(U ∪ B), X i.val) → (∀ i : ↥U, X i.val) :=
    Finset.restrict₂ (π := X) Finset.subset_union_left
  have hqf : q.map f = p.map B.restrict := by
    dsimp only [q, f]
    rw [PMF.map_comp]
    rfl
  have hq_ent : pmfShannonEntropyReal q = subsetEntropyReal p.toMeasure (U ∪ B) := by
    rw [subsetEntropyReal_eq_shannonEntropyReal,
      PMF.toMeasure_map (U ∪ B).restrict p (measurable_finset_restrict_local (U ∪ B)),
      shannonEntropyReal_toMeasure]
  have hB_ent : pmfShannonEntropyReal (q.map f) = subsetEntropyReal p.toMeasure B := by
    rw [hqf, subsetEntropyReal_eq_shannonEntropyReal,
      PMF.toMeasure_map B.restrict p (measurable_finset_restrict_local B),
      shannonEntropyReal_toMeasure]
  have hgroup := pmfShannonEntropyReal_grouping q f
  rw [hq_ent, hB_ent] at hgroup
  have hfib_eq : ∀ b : ∀ j : ↥B, X j.val,
      (if hb : q.map f b ≠ 0 then
        (q.map f b).toReal * pmfShannonEntropyReal (q.fiberCond f b hb)
      else 0) =
      (if hb : p.map B.restrict b ≠ 0 then
        (p.map B.restrict b).toReal *
          subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure U
      else 0) := fun b ↦ by
    have hbeq : q.map f b = p.map B.restrict b := by rw [hqf]
    by_cases hb : p.map B.restrict b = 0
    · have hb' : q.map f b = 0 := hbeq.trans hb
      rw [dite_eq_right (not_not.mpr hb'), dite_eq_right (not_not.mpr hb)]
    · have hb' : q.map f b ≠ 0 := by rwa [hbeq]
      rw [dite_eq_left hb', dite_eq_left hb]
      congr 1
      · rw [hbeq]
      · let r : PMF (∀ i : I, X i) := p.fiberCond B.restrict b hb
        have hcond_map : q.fiberCond f b hb' = r.map (U ∪ B).restrict := by
          ext y
          rw [PMF.fiberCond_apply, hqf]
          simp only [q, r]
          by_cases hfb : f y = b
          · have hy_mem : y ∈ f ⁻¹' {b} := hfb
            rw [Set.indicator_of_mem hy_mem,
              PMF.map_apply (U ∪ B).restrict p y,
              PMF.map_apply (U ∪ B).restrict (p.fiberCond B.restrict b hb) y,
              ← ENNReal.tsum_mul_right]
            refine tsum_congr fun x ↦ ?_
            by_cases hyx : y = (U ∪ B).restrict x
            · subst hyx
              have hx_mem : x ∈ B.restrict ⁻¹' {b} := hfb
              rw [ite_eq_left rfl, ite_eq_left rfl, PMF.fiberCond_apply,
                Set.indicator_of_mem hx_mem]
            · rw [ite_eq_right hyx, ite_eq_right hyx, zero_mul]
          · have hy_nmem : y ∉ f ⁻¹' {b} := hfb
            rw [Set.indicator_of_notMem hy_nmem, zero_mul, PMF.map_apply]
            symm
            rw [tsum_eq_zero_iff]
            intro x
            by_cases hyx : y = (U ∪ B).restrict x
            · subst hyx
              have hx_nmem : x ∉ B.restrict ⁻¹' {b} := hfb
              rw [ite_eq_left rfl, PMF.fiberCond_apply, Set.indicator_of_notMem hx_nmem, zero_mul]
            · rw [ite_eq_right hyx]
        have hinj : Set.InjOn g (r.map (U ∪ B).restrict).support := by
          intro y₁ hy₁ y₂ hy₂ hgy
          rw [← hcond_map, PMF.support_fiberCond] at hy₁ hy₂
          have hf₁ : f y₁ = b := hy₁.1
          have hf₂ : f y₂ = b := hy₂.1
          ext ⟨i, hi⟩
          rcases Finset.mem_union.mp hi with hiU | hiB
          · exact congrFun hgy ⟨i, hiU⟩
          · exact congrFun (hf₁.trans hf₂.symm) ⟨i, hiB⟩
        have hg_comp : (r.map (U ∪ B).restrict).map g = r.map U.restrict := by
          rw [PMF.map_comp]
          rfl
        rw [hcond_map, ← (pmfShannonEntropyReal_map_eq_iff (r.map (U ∪ B).restrict) g).mpr hinj,
          hg_comp, subsetEntropyReal_eq_shannonEntropyReal,
          PMF.toMeasure_map U.restrict r (measurable_finset_restrict_local U),
          shannonEntropyReal_toMeasure]
  simp_rw [hfib_eq] at hgroup
  linarith

/-- **Fiber expectation identity for conditional total correlation**: for `p : PMF (∀ i : I, X i)`
and disjoint `A, B : Finset I`, `condTotalCorrelationReal p.toMeasure A B` equals the `B`-marginal
expectation of `pmfTotalCorrelationReal (p.fiberCond B.restrict b hb) A`. -/
theorem condTotalCorrelationReal_pmf_eq_sum_fiber {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (p : PMF (∀ i : I, X i)) (A B : Finset I) (hdisj : Disjoint A B) :
    (∑ b : ∀ j : ↥B, X j.val,
      if hb : p.map B.restrict b ≠ 0 then
        (p.map B.restrict b).toReal * pmfTotalCorrelationReal (p.fiberCond B.restrict b hb) A
      else 0) = condTotalCorrelationReal p.toMeasure A B := by
  have hterm : ∀ b : ∀ j : ↥B, X j.val,
      (if hb : p.map B.restrict b ≠ 0 then
        (p.map B.restrict b).toReal * pmfTotalCorrelationReal (p.fiberCond B.restrict b hb) A
      else 0) =
      (∑ i ∈ A, if hb : p.map B.restrict b ≠ 0 then
        (p.map B.restrict b).toReal *
          subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure {i}
      else 0) -
      (if hb : p.map B.restrict b ≠ 0 then
        (p.map B.restrict b).toReal *
          subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure A
      else 0) := fun b ↦ by
    by_cases hb : p.map B.restrict b = 0
    · simp [hb]
    · rw [dite_eq_left hb]
      simp_rw [dite_eq_left hb]
      rw [pmfTotalCorrelationReal_def, totalCorrelationReal_eq_polymatroidTC, polymatroidTC_def,
        mul_sub, Finset.mul_sum]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, ← subsetEntropyReal_union_sub_eq_sum_fiber p A B]
  have hsingle : ∀ i ∈ A,
      (∑ b : ∀ j : ↥B, X j.val,
        if hb : p.map B.restrict b ≠ 0 then
          (p.map B.restrict b).toReal *
            subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure {i}
        else 0) = condEntropyRVReal (fun x ↦ x i) B.restrict p.toMeasure := fun i hi ↦ by
    rw [← subsetEntropyReal_union_sub_eq_sum_fiber p {i} B]
    have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hi
    have herase : ({i} ∪ B).erase i = B := by
      rw [Finset.singleton_union, Finset.erase_insert hiB]
    have hcond := condEntropyRVReal_eval_erase p.toMeasure (U := {i} ∪ B)
      (Finset.mem_union_left B (Finset.mem_singleton_self i))
    rw [herase] at hcond
    exact hcond.symm
  rw [Finset.sum_congr rfl hsingle, condTotalCorrelationReal_def]

/-- **Fiber expectation identity for conditional dual total correlation**: for
`p : PMF (∀ i : I, X i)` and disjoint `A, B : Finset I`,
`condDualTotalCorrelationReal p.toMeasure A B` equals the `B`-marginal expectation of
`pmfDualTotalCorrelationReal (p.fiberCond B.restrict b hb) A`. -/
theorem condDualTotalCorrelationReal_pmf_eq_sum_fiber {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (p : PMF (∀ i : I, X i)) (A B : Finset I) (hdisj : Disjoint A B) :
    (∑ b : ∀ j : ↥B, X j.val,
      if hb : p.map B.restrict b ≠ 0 then
        (p.map B.restrict b).toReal * pmfDualTotalCorrelationReal (p.fiberCond B.restrict b hb) A
      else 0) = condDualTotalCorrelationReal p.toMeasure A B := by
  have hterm : ∀ b : ∀ j : ↥B, X j.val,
      (if hb : p.map B.restrict b ≠ 0 then
        (p.map B.restrict b).toReal * pmfDualTotalCorrelationReal (p.fiberCond B.restrict b hb) A
      else 0) =
      (if hb : p.map B.restrict b ≠ 0 then
        (p.map B.restrict b).toReal *
          subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure A
      else 0) -
      ∑ i ∈ A,
        ((if hb : p.map B.restrict b ≠ 0 then
          (p.map B.restrict b).toReal *
            subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure A
        else 0) -
        (if hb : p.map B.restrict b ≠ 0 then
          (p.map B.restrict b).toReal *
            subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure (A.erase i)
        else 0)) := fun b ↦ by
    by_cases hb : p.map B.restrict b = 0
    · simp [hb]
    · rw [dite_eq_left hb]
      simp_rw [dite_eq_left hb]
      rw [pmfDualTotalCorrelationReal_def, dualTotalCorrelationReal_eq_polymatroidDTC,
        polymatroidDTC_def, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
  rw [Finset.sum_congr rfl (fun b _ ↦ hterm b), Finset.sum_sub_distrib,
    ← subsetEntropyReal_union_sub_eq_sum_fiber p A B, Finset.sum_comm]
  have hinner_sub : ∀ i ∈ A,
      (∑ b : ∀ j : ↥B, X j.val,
        ((if hb : p.map B.restrict b ≠ 0 then
          (p.map B.restrict b).toReal *
            subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure A
        else 0) -
        (if hb : p.map B.restrict b ≠ 0 then
          (p.map B.restrict b).toReal *
            subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure (A.erase i)
        else 0))) =
      (subsetEntropyReal p.toMeasure (A ∪ B) - subsetEntropyReal p.toMeasure B) -
        (∑ b : ∀ j : ↥B, X j.val,
          if hb : p.map B.restrict b ≠ 0 then
            (p.map B.restrict b).toReal *
              subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure (A.erase i)
          else 0) := fun i _ ↦ by
    rw [Finset.sum_sub_distrib, ← subsetEntropyReal_union_sub_eq_sum_fiber p A B]
  rw [Finset.sum_congr rfl hinner_sub]
  have herase_term : ∀ i ∈ A,
      ((subsetEntropyReal p.toMeasure (A ∪ B) - subsetEntropyReal p.toMeasure B) -
        (∑ b : ∀ j : ↥B, X j.val,
          if hb : p.map B.restrict b ≠ 0 then
            (p.map B.restrict b).toReal *
              subsetEntropyReal (p.fiberCond B.restrict b hb).toMeasure (A.erase i)
          else 0)) =
      condEntropyRVReal (fun x ↦ x i) ((A.erase i) ∪ B).restrict p.toMeasure := fun i hi ↦ by
    rw [← subsetEntropyReal_union_sub_eq_sum_fiber p (A.erase i) B]
    have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hi
    have herase : (A ∪ B).erase i = (A.erase i) ∪ B := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hji, hjA | hjB⟩
        · exact Or.inl ⟨hji, hjA⟩
        · exact Or.inr hjB
      · rintro (⟨hji, hjA⟩ | hjB)
        · exact ⟨hji, Or.inl hjA⟩
        · exact ⟨fun h ↦ hiB (h ▸ hjB), Or.inr hjB⟩
    have hcond := condEntropyRVReal_eval_erase p.toMeasure (U := A ∪ B)
      (Finset.mem_union_left B hi)
    rw [herase] at hcond
    linarith
  rw [Finset.sum_congr rfl herase_term, condDualTotalCorrelationReal_def]

end ConditionalTotalCorrelation

/-! ### 4. Uniform-subspace entropy helper and concrete witnesses on `Fin 3 → Bool` -/

section Witnesses

/-- **Uniform-subspace Shannon entropy**: if `φ : M → Y` is injective and `p : PMF Y` equals
`(PMF.uniformFintype M).map φ`, then `pmfShannonEntropyReal p = Real.log (Fintype.card M)`. -/
theorem pmfShannonEntropyReal_uniform_of_inj {M Y : Type*} [Fintype M] [Nonempty M] [Fintype Y]
    (φ : M → Y) (hφ : Function.Injective φ) (p : PMF Y)
    (hp : p = (PMF.uniformFintype M).map φ) :
    pmfShannonEntropyReal p = Real.log (Fintype.card M) := by
  rw [hp, pmfShannonEntropyReal_map_of_injective (PMF.uniformFintype M) hφ,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype M)).mpr rfl]

/-- **Concrete witnesses on `Fin 3 → Bool`**:
1. The uniform even-parity distribution ($x_0 \oplus x_1 \oplus x_2 = \mathrm{false}$) has strictly
   positive total correlation $TC = \log 2 > 0$ and dual total correlation $DTC = 2 \log 2$.
2. The uniform product distribution has $TC = 0$ and $DTC = 0$. -/
theorem exists_fin_three_bool_totalCorrelation_pos_and_zero :
    (∃ μ : Measure (Fin 3 → Bool), IsProbabilityMeasure μ ∧
      totalCorrelationReal μ Finset.univ = Real.log 2 ∧
      0 < totalCorrelationReal μ Finset.univ ∧
      dualTotalCorrelationReal μ Finset.univ = 2 * Real.log 2) ∧
    (∃ μ : Measure (Fin 3 → Bool), IsProbabilityMeasure μ ∧
      totalCorrelationReal μ Finset.univ = 0 ∧
      dualTotalCorrelationReal μ Finset.univ = 0) := by
  have h24 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h44 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, h24]
  have h28 : (2 : ℝ≥0∞) * 8⁻¹ = 4⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hpow : (2⁻¹ : ℝ≥0∞) ^ 3 = 8⁻¹ := by
    rw [pow_succ, pow_succ, pow_one,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  let φ : Bool × Bool → (Fin 3 → Bool) := fun z i ↦
    match i with
    | ⟨0, _⟩ => z.1
    | ⟨1, _⟩ => z.2
    | ⟨2, _⟩ => z.1 ^^ z.2
  have hφ_inj : Function.Injective φ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    dsimp [φ] at h0 h1
    exact Prod.ext h0 h1
  let p_par : PMF (Fin 3 → Bool) := (PMF.uniformFintype (Bool × Bool)).map φ
  let μ_par : Measure (Fin 3 → Bool) := p_par.toMeasure
  have hlog4 : Real.log (Fintype.card (Bool × Bool)) = 2 * Real.log 2 := by
    rw [Fintype.card_prod, Fintype.card_bool, show (2 * 2 : ℕ) = 2 ^ 2 by norm_num,
      Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    ring
  have hpar_univ : subsetEntropyReal μ_par Finset.univ = 2 * Real.log 2 := by
    rw [subsetEntropyReal_univ, shannonEntropyReal_toMeasure,
      pmfShannonEntropyReal_uniform_of_inj φ hφ_inj p_par rfl, hlog4]
  have hpar_marg : ∀ i : Fin 3,
      shannonEntropyReal (μ_par.map (fun x ↦ x i)) = Real.log 2 := fun i ↦ by
    have hmap : μ_par.map (fun x ↦ x i) = (p_par.map (fun x ↦ x i)).toMeasure :=
      PMF.toMeasure_map (fun x ↦ x i) p_par (measurable_pi_apply i)
    have hunif : p_par.map (fun x ↦ x i) = PMF.uniformFintype Bool := by
      ext c
      dsimp only [p_par]
      rw [PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      fin_cases i <;> cases c <;>
        simp [φ, PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool, h24, h44]
    rw [hmap, hunif, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl, Fintype.card_bool]
    norm_num
  have hpar_erase : ∀ i : Fin 3,
      subsetEntropyReal μ_par (Finset.univ.erase i) = 2 * Real.log 2 := fun i ↦ by
    let ψ : Bool × Bool → (∀ j : ↥(Finset.univ.erase i), Bool) :=
      (Finset.univ.erase i).restrict ∘ φ
    have hψ_inj : Function.Injective ψ := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      fin_cases i
      · have h1 := congrFun h ⟨1, by decide⟩
        have h2 := congrFun h ⟨2, by decide⟩
        cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all [ψ, φ]
      · have h0 := congrFun h ⟨0, by decide⟩
        have h2 := congrFun h ⟨2, by decide⟩
        cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all [ψ, φ]
      · have h0 := congrFun h ⟨0, by decide⟩
        have h1 := congrFun h ⟨1, by decide⟩
        cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all [ψ, φ]
    have hmap : μ_par.map (Finset.univ.erase i).restrict =
        (p_par.map (Finset.univ.erase i).restrict).toMeasure :=
      PMF.toMeasure_map (Finset.univ.erase i).restrict p_par
        (measurable_finset_restrict_local (Finset.univ.erase i))
    have hcomp : p_par.map (Finset.univ.erase i).restrict = (PMF.uniformFintype (Bool × Bool)).map ψ
        := by
      dsimp only [p_par, ψ]
      rw [PMF.map_comp]
    rw [subsetEntropyReal_eq_shannonEntropyReal, hmap, shannonEntropyReal_toMeasure,
      pmfShannonEntropyReal_uniform_of_inj ψ hψ_inj _ hcomp, hlog4]
  have hpar_tc : totalCorrelationReal μ_par Finset.univ = Real.log 2 := by
    rw [totalCorrelationReal_def, hpar_univ]
    simp_rw [hpar_marg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hpar_dtc : dualTotalCorrelationReal μ_par Finset.univ = 2 * Real.log 2 := by
    rw [dualTotalCorrelationReal_eq_polymatroidDTC, polymatroidDTC_def, hpar_univ]
    simp_rw [hpar_erase, sub_self, Finset.sum_const_zero, sub_zero]
  let p_unif : PMF (Fin 3 → Bool) :=
    ProbabilityTheory.prodPMF (fun _ : Fin 3 ↦ PMF.uniformFintype Bool)
  let μ_unif : Measure (Fin 3 → Bool) := p_unif.toMeasure
  have hunif_tc : totalCorrelationReal μ_unif Finset.univ = 0 := by
    have heval : (fun i : Fin 3 ↦ p_unif.map (fun x ↦ x i)) =
        fun _ : Fin 3 ↦ PMF.uniformFintype Bool :=
      funext fun i ↦ ProbabilityTheory.map_eval_prodPMF _ i
    have hkl := toReal_klDiv_prodPMF_eval_eq_pmfTotalCorrelationReal p_unif
    rw [heval] at hkl
    change (klDiv μ_unif μ_unif).toReal = totalCorrelationReal μ_unif Finset.univ at hkl
    rw [klDiv_self, ENNReal.toReal_zero] at hkl
    exact hkl.symm
  have hunif_eq : p_unif = PMF.uniformFintype (Fin 3 → Bool) := by
    ext x
    rw [ProbabilityTheory.prodPMF_apply, PMF.uniformFintype_apply]
    simp [PMF.uniformFintype_apply, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin, hpow]
  have hunif_univ : subsetEntropyReal μ_unif Finset.univ = 3 * Real.log 2 := by
    rw [subsetEntropyReal_univ, shannonEntropyReal_toMeasure, hunif_eq,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin 3 → Bool))).mpr rfl,
      Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    ring
  have hunif_erase : ∀ i : Fin 3,
      subsetEntropyReal μ_unif (Finset.univ.erase i) = 2 * Real.log 2 := fun i ↦ by
    let S_i : Finset (Fin 3) := Finset.univ.erase i
    let e_split : Bool × (∀ j : ↥S_i, Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun ⟨b, y⟩ k ↦
          if hk : k = i then b else y ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
        invFun := fun x ↦ (x i, S_i.restrict x)
        left_inv := fun ⟨b, y⟩ ↦ by
          ext1
          · simp
          · ext ⟨k, hk⟩
            have hne : k ≠ i := (Finset.mem_erase.mp hk).1
            simp [hne]
        right_inv := fun x ↦ by
          ext k
          by_cases hk : k = i <;> simp [hk] }
    have hcard_Si : S_i.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hcard_type : Fintype.card (∀ j : ↥S_i, Bool) = 4 := by
      rw [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, hcard_Si]
      decide
    have hmap_unif : p_unif.map S_i.restrict = PMF.uniformFintype (∀ j : ↥S_i, Bool) := by
      ext y
      rw [PMF.map_apply, tsum_fintype, ← e_split.sum_comp, Fintype.sum_prod_type,
        PMF.uniformFintype_apply, hcard_type]
      have hterm : ∀ (b : Bool) (y' : ∀ j : ↥S_i, Bool),
          (if y = S_i.restrict (e_split (b, y')) then p_unif (e_split (b, y')) else 0) =
            if y = y' then (8 : ℝ≥0∞)⁻¹ else 0 := fun b y' ↦ by
        have hres : S_i.restrict (e_split (b, y')) = y' := by
          ext ⟨k, hk⟩
          have hne : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [e_split, hne]
        rw [hres]
        by_cases hy : y = y'
        · subst hy
          rw [ite_eq_left rfl, ite_eq_left rfl, ProbabilityTheory.prodPMF_apply]
          simp [PMF.uniformFintype_apply, Fintype.card_bool, hpow]
        · rw [ite_eq_right hy, ite_eq_right hy]
      have hsum_b : ∀ y' : ∀ j : ↥S_i, Bool,
          (∑ b : Bool, if y = S_i.restrict (e_split (b, y')) then p_unif (e_split (b, y')) else 0) =
            if y = y' then (4 : ℝ≥0∞)⁻¹ else 0 := fun y' ↦ by
        simp_rw [hterm]
        by_cases hy : y = y'
        · subst hy; simp [h28]
        · simp [hy]
      rw [Finset.sum_comm]
      trans (∑ y' : ∀ j : ↥S_i, Bool, if y = y' then (4 : ℝ≥0∞)⁻¹ else 0)
      · exact Finset.sum_congr rfl fun y' _ ↦ by convert hsum_b y'
      · rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'
          simp [hy'.symm]
        · intro hy
          exact False.elim (hy (Finset.mem_univ y))
    have hmap_meas : μ_unif.map S_i.restrict = (p_unif.map S_i.restrict).toMeasure :=
      PMF.toMeasure_map S_i.restrict p_unif (measurable_finset_restrict_local S_i)
    rw [subsetEntropyReal_eq_shannonEntropyReal, hmap_meas, hmap_unif,
      shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (∀ j : ↥S_i, Bool))).mpr rfl,
      hcard_type, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    ring
  have hunif_dtc : dualTotalCorrelationReal μ_unif Finset.univ = 0 := by
    rw [dualTotalCorrelationReal_eq_polymatroidDTC, polymatroidDTC_def, hunif_univ]
    simp_rw [hunif_erase, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact ⟨⟨μ_par, inferInstance, hpar_tc, hpar_tc ▸ Real.log_pos (by norm_num), hpar_dtc⟩,
    ⟨μ_unif, inferInstance, hunif_tc, hunif_dtc⟩⟩

end Witnesses

end InformationTheory

end
