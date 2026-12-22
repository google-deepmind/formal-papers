module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic

import PaperLib.Probability.Martingale.FukNagaev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Maximal Partial-Sum Inequalities and Prohorov Dyadic Peeling

This module provides reusable maximal inequalities for partial sums $S_k = \sum_{j=0}^{k-1} Y_j$
of mutually independent real random variables together with Prohorov's dyadic peeling lemma for
suprema with negative linear drift, following Kolmogorov (1928), Prohorov (1963),
Fuk--Nagaev (1971), and Nagaev (1979):

1. **Independence-based maximal inequalities** (for any `iIndepFun Y μ` without requiring a
   filtration or conditional expectation):
   - **Exponential maximal inequality**:
     $\mu(\{\exists k \le N,\; a \le S_k\}) \le
       e^{-\theta a} \prod_{j=0}^{N-1} \max(\mathbb{E}[e^{\theta Y_j}], 1)$
     for every $\theta > 0$ and $a \in \mathbb{R}$.
   - **Kolmogorov's $L^2$ maximal inequality**:
     $\mu(\{\exists k \le N,\; a \le |S_k|\}) \le a^{-2} \sum_{j=0}^{N-1} \mathbb{E}[Y_j^2]$
     for independent centered $L^2$ increments and $a > 0$.
   - **Maximal Fuk--Nagaev inequality ($p \ge 2$)**:
     truncated and optimized upper-tail bounds on $\mu(\{\exists k \le N,\; a \le S_k\})$ for
     centered $L^p$ increments via upper truncation and
     `MeasureTheory.exp_mul_le_trunc_fukNagaev`.
   - **Maximal stretched-exponential Nagaev inequality ($\beta \in (0, 1]$)**:
     upper bound on $\mu(\{\exists k \le N,\; a \le S_k\})$ when
     $\mathbb{E}[\exp(\alpha |Y_j|^\beta)] \le M$.
2. **Prohorov's dyadic peeling lemma**:
   covering $\{\exists i \ge 1,\; u \le Z_i - c i\}$ by dyadic blocks $k \le 2^j$ at shifted
   thresholds $u + c \cdot 2^j / 2$, together with a partial-sum specialization and an explicit
   $L^2$ Kolmogorov peeling tail bound.

## Main declarations

* `ProbabilityTheory.measureReal_exists_partialSum_ge_le_exp`,
  `ProbabilityTheory.measureReal_exists_abs_partialSum_ge_le_kolmogorov`,
  `ProbabilityTheory.measureReal_exists_partialSum_ge_le_fukNagaev_trunc`,
  `ProbabilityTheory.measureReal_exists_partialSum_ge_le_fukNagaev`,
  `ProbabilityTheory.measureReal_exists_partialSum_ge_le_stretchedExp`.
* `ProbabilityTheory.prohorov_dyadic_peeling_le`,
  `ProbabilityTheory.prohorov_dyadic_peeling_partialSum_le`,
  `ProbabilityTheory.prohorov_dyadic_peeling_kolmogorov_le`.

## References

* A. Puhalskii, *On tightness and exponential tightness in generalised Jackson networks*,
  arXiv:2511.00873 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section FirstExceed

variable {Ω : Type*}

private def firstExceedSet (Z : ℕ → Ω → ℝ) (a : ℝ) (k : ℕ) : Set Ω :=
  {ω | a ≤ Z k ω} ∩ ⋂ j ∈ Finset.range k, {ω | Z j ω < a}

private lemma disjoint_firstExceedSet (Z : ℕ → Ω → ℝ) (a : ℝ) :
    Pairwise fun i j ↦ Disjoint (firstExceedSet Z a i) (firstExceedSet Z a j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact not_lt_of_ge hi.1 (Set.mem_ofPred_eq.mp
      (Set.mem_iInter₂.mp hj.2 i (Finset.mem_range.mpr hlt)))
  · exact not_lt_of_ge hj.1 (Set.mem_ofPred_eq.mp
      (Set.mem_iInter₂.mp hi.2 j (Finset.mem_range.mpr hlt)))

private lemma iUnion_firstExceedSet_eq (Z : ℕ → Ω → ℝ) (a : ℝ) (N : ℕ) :
    (⋃ k ∈ Finset.range (N + 1), firstExceedSet Z a k) = {ω | ∃ k ≤ N, a ≤ Z k ω} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, hmem⟩; exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), hmem.1⟩
  · rintro ⟨k, hkN, hk⟩
    classical
    let S : Finset ℕ := (Finset.range (N + 1)).filter fun m ↦ a ≤ Z m ω
    have hS_ne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩⟩
    have hm₀ := S.min'_mem hS_ne
    rw [Finset.mem_filter, Finset.mem_range] at hm₀
    refine ⟨S.min' hS_ne, Finset.mem_range.mpr hm₀.1, hm₀.2, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    have hj_lt : j < S.min' hS_ne := Finset.mem_range.mp hj
    have hj_not : j ∉ S := fun hjs ↦ not_le_of_gt hj_lt (S.min'_le j hjs)
    rw [Finset.mem_filter, Finset.mem_range] at hj_not
    push Not at hj_not
    exact hj_not (by omega)

private lemma sum_fin_lt_eq_sum_range (v : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    (∑ j : Fin m, if (j : ℕ) < k then v j else 0) = ∑ j ∈ Finset.range k, v j := by
  rw [← Finset.sum_filter]
  have hsub : Finset.filter (fun j : Fin m ↦ (j : ℕ) < k) Finset.univ =
      Finset.map (Fin.castLEEmb hkm) Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨⟨j, h⟩, rfl⟩, fun ⟨b, hb⟩ ↦ hb ▸ b.isLt⟩
  rw [hsub, Finset.sum_map]
  simp [Fin.sum_univ_eq_sum_range]

private def upperTrunc (Y : ℕ → Ω → ℝ) (y : ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  if Y j ω ≤ y then Y j ω else 0

private lemma upperTrunc_le (Y : ℕ → Ω → ℝ) {y : ℝ} (hy : 0 < y) (j : ℕ) (ω : Ω) :
    upperTrunc Y y j ω ≤ y := by dsimp [upperTrunc]; split_ifs <;> linarith

private lemma upperTrunc_le_self (Y : ℕ → Ω → ℝ) {y : ℝ} (hy : 0 < y) (j : ℕ) (ω : Ω) :
    upperTrunc Y y j ω ≤ Y j ω := by dsimp [upperTrunc]; split_ifs <;> linarith

private lemma abs_upperTrunc_le (Y : ℕ → Ω → ℝ) (y : ℝ) (j : ℕ) (ω : Ω) :
    |upperTrunc Y y j ω| ≤ |Y j ω| := by
  dsimp [upperTrunc]; split_ifs
  · exact le_rfl
  · simp

end FirstExceed

section IndependenceMaximal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma measurableSet_firstExceedSet {Z : ℕ → Ω → ℝ}
    (hZ : ∀ k, Measurable (Z k)) (a : ℝ) (k : ℕ) :
    MeasurableSet (firstExceedSet Z a k) :=
  (measurableSet_le measurable_const (hZ k)).inter
    (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt (hZ j) measurable_const)

private lemma indepFun_prefix_of_iIndepFun_drop {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y μ)
    (hY : ∀ j, Measurable (Y j)) (k m : ℕ) :
    IndepFun (fun ω (j : Fin k) ↦ Y j ω) (fun ω (j : Fin (m - k)) ↦ Y (k + j) ω) μ := by
  have hdisj : Disjoint (Finset.image Fin.val (Finset.univ : Finset (Fin k)))
      (Finset.image (fun j : Fin (m - k) ↦ k + j.val) Finset.univ) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j2, _, h2⟩
    omega
  have hi := hind.indepFun_finset _ _ hdisj hY
  let p1 : (∀ _ : ↥(Finset.image Fin.val (Finset.univ : Finset (Fin k))), ℝ) → Fin k → ℝ :=
    fun v j ↦ v ⟨j.val, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  let p2 : (∀ _ : ↥(Finset.image (fun j : Fin (m - k) ↦ k + j.val) Finset.univ), ℝ) →
      Fin (m - k) → ℝ :=
    fun v j ↦ v ⟨k + j.val, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hp1 : Measurable p1 := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hp2 : Measurable p2 := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  simpa only [Function.comp_def, p1, p2] using hi.comp hp1 hp2

private lemma indepFun_prefix_of_iIndepFun {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y μ)
    (hY : ∀ j, Measurable (Y j)) (k : ℕ) :
    IndepFun (fun ω (j : Fin k) ↦ Y j ω) (Y k) μ := by
  have hi := indepFun_prefix_of_iIndepFun_drop hind hY k (k + 1)
  have hp2 : Measurable (fun w : Fin (k + 1 - k) → ℝ ↦ w ⟨0, by omega⟩) := measurable_pi_apply _
  simpa only [Function.comp_def, id_eq, Nat.add_zero] using hi.comp measurable_id hp2

private lemma measureReal_biUnion_disjoint_range [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hEm : ∀ k, MeasurableSet (E k))
    (hEd : Pairwise fun i j ↦ Disjoint (E i) (E j)) (n : ℕ) :
    μ.real (⋃ k ∈ Finset.range n, E k) = ∑ k ∈ Finset.range n, μ.real (E k) := by
  rw [measureReal_def, measure_biUnion_finset (fun i _ j _ hij ↦ hEd hij) (fun k _ ↦ hEm k),
    ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ _)]
  rfl

private lemma integrable_of_integrable_sq [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (hsq : Integrable (fun ω ↦ f ω ^ 2) μ) : Integrable f μ :=
  ((integrable_const (1 : ℝ)).fun_add hsq).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω)])

private lemma integrable_sq_of_integrable_abs_rpow [IsFiniteMeasure μ] {f : Ω → ℝ}
    {p : ℝ} (hp : 2 ≤ p) (hf : Measurable f)
    (hint : Integrable (fun ω ↦ |f ω| ^ p) μ) : Integrable (fun ω ↦ f ω ^ 2) μ := by
  refine ((integrable_const (1 : ℝ)).fun_add hint).mono' (hf.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f ω))]
  rcases le_or_gt |f ω| 1 with hle | hgt
  · nlinarith [sq_abs (f ω), abs_nonneg (f ω), Real.rpow_nonneg (abs_nonneg (f ω)) p]
  · have h2 : f ω ^ 2 ≤ |f ω| ^ p := by
      rw [← sq_abs (f ω), ← Real.rpow_natCast |f ω| 2]
      exact Real.rpow_le_rpow_of_exponent_le hgt.le (by norm_num; exact hp)
    linarith

private lemma integrable_exp_mul_partialSum [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y μ)
    {θ : ℝ} (hint : ∀ j, Integrable (fun ω ↦ Real.exp (θ * Y j ω)) μ) (k : ℕ) :
    Integrable (fun ω ↦ Real.exp (θ * ∑ j ∈ Finset.range k, Y j ω)) μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (fun ω ↦ Real.exp (θ * ∑ j ∈ Finset.range (k + 1), Y j ω)) =
        (fun ω ↦ Real.exp (θ * ∑ j ∈ Finset.range k, Y j ω)) *
          (fun ω ↦ Real.exp (θ * Y k ω)) := by
      ext ω; simp only [Pi.mul_apply, Finset.sum_range_succ, mul_add, Real.exp_add]
    rw [hsplit]
    let f : (Fin k → ℝ) → ℝ := fun v ↦ Real.exp (θ * ∑ j : Fin k, v j)
    let g : ℝ → ℝ := fun x ↦ Real.exp (θ * x)
    have hf : Measurable f := Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j))
    have hg : Measurable g :=
      Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
    have hf_eq : f ∘ (fun ω (j : Fin k) ↦ Y j ω) =
        fun ω ↦ Real.exp (θ * ∑ j ∈ Finset.range k, Y j ω) := by
      ext ω; simp only [Function.comp_apply, f]; rw [Fin.sum_univ_eq_sum_range (fun j ↦ Y j ω)]
    have h_ind : IndepFun (fun ω ↦ Real.exp (θ * ∑ j ∈ Finset.range k, Y j ω))
        (fun ω ↦ Real.exp (θ * Y k ω)) μ := by
      simpa only [hf_eq, Function.comp_def, g] using
        (indepFun_prefix_of_iIndepFun hind hY k).comp hf hg
    exact h_ind.integrable_mul ih (hint k)

private lemma integrable_sq_partialSum [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j))
    (hsq : ∀ j, Integrable (fun ω ↦ Y j ω ^ 2) μ) (k : ℕ) :
    Integrable (fun ω ↦ (∑ j ∈ Finset.range k, Y j ω) ^ 2) μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ((ih.const_mul 2).fun_add ((hsq k).const_mul 2)).mono'
      ((Finset.measurable_sum _ fun j _ ↦ hY j).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Finset.sum_range_succ]
    nlinarith [sq_nonneg ((∑ j ∈ Finset.range k, Y j ω) - Y k ω)]

private lemma integral_sq_partialSum_eq_sum [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y μ)
    (hsq : ∀ j, Integrable (fun ω ↦ Y j ω ^ 2) μ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂μ = 0) (N : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range N, Y j ω) ^ 2 ∂μ = ∑ j ∈ Finset.range N, ∫ ω, Y j ω ^ 2 ∂μ := by
  have hint : ∀ j, Integrable (Y j) μ := fun j ↦ integrable_of_integrable_sq (hY j) (hsq j)
  induction N with
  | zero => simp
  | succ N ih =>
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range N, Y j ω
    have hS_int : Integrable S μ := integrable_finsetSum _ fun j _ ↦ hint j
    have hS_sq : Integrable (fun ω ↦ S ω ^ 2) μ := integrable_sq_partialSum hY hsq N
    have h_ind : IndepFun S (Y N) μ := by
      have hf : Measurable (fun v : Fin N → ℝ ↦ ∑ j : Fin N, v j) :=
        Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
      have hf_eq : (fun v : Fin N → ℝ ↦ ∑ j : Fin N, v j) ∘ (fun ω (j : Fin N) ↦ Y j ω) = S := by
        ext ω; exact Fin.sum_univ_eq_sum_range (fun j ↦ Y j ω) N
      simpa only [hf_eq, Function.id_comp] using
        (indepFun_prefix_of_iIndepFun hind hY N).comp hf measurable_id
    have hSY_int : Integrable (fun ω ↦ S ω * Y N ω) μ := h_ind.integrable_mul hS_int (hint N)
    have hSY_zero : ∫ ω, S ω * Y N ω ∂μ = 0 := by
      rw [h_ind.integral_fun_mul_eq_mul_integral hS_int.aestronglyMeasurable
        (hint N).aestronglyMeasurable, hmean N, mul_zero]
    have hexpand : (fun ω ↦ (∑ j ∈ Finset.range (N + 1), Y j ω) ^ 2) =
        fun ω ↦ (S ω ^ 2 + 2 * (S ω * Y N ω)) + Y N ω ^ 2 := by
      ext ω; simp only [Finset.sum_range_succ, S]; ring
    rw [hexpand, integral_add (hS_sq.fun_add (hSY_int.const_mul 2)) (hsq N),
      integral_add hS_sq (hSY_int.const_mul 2), integral_const_mul, hSY_zero, mul_zero,
      add_zero, Finset.sum_range_succ, ← ih]

private lemma indepFun_exp_supermartingale_step
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y μ)
    {θ : ℝ} {B : ℕ → ℝ} (a : ℝ) (m : ℕ) :
    let Z : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, Y j ω
    let F : Set Ω := (⋃ k ∈ Finset.range (m + 1), firstExceedSet Z a k)ᶜ
    let U : Ω → ℝ := fun ω ↦ Real.exp (θ * Z m ω) / ∏ j ∈ Finset.range m, B j
    IndepFun (F.indicator U) (fun ω ↦ Real.exp (θ * Y m ω) / B m) μ := by
  intro Z F U
  classical
  let f : (Fin m → ℝ) → ℝ := fun v ↦
    if ∀ k : Fin (m + 1), (∑ j : Fin m, if (j : ℕ) < (k : ℕ) then v j else 0) < a
    then Real.exp (θ * ∑ j : Fin m, v j) / ∏ j ∈ Finset.range m, B j else 0
  let g : ℝ → ℝ := fun y ↦ Real.exp (θ * y) / B m
  have hf : Measurable f := by
    refine Measurable.ite ?_ ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        measurable_pi_apply j))).div_const _) measurable_const
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k ↦ measurableSet_lt
      (Finset.measurable_sum _ fun j _ ↦ by
        split_ifs
        · exact measurable_pi_apply j
        · exact measurable_const)
      measurable_const
  have hg : Measurable g :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).div_const _
  have hf_eq : f ∘ (fun ω (j : Fin m) ↦ Y j ω) = F.indicator U := by
    ext ω
    have hmem_iff : (ω ∈ F) ↔
        ∀ k : Fin (m + 1), (∑ j : Fin m, if (j : ℕ) < (k : ℕ) then Y j ω else 0) < a := by
      have hF : F = {ω | ∃ k ≤ m, a ≤ Z k ω}ᶜ := by dsimp [F]; rw [iUnion_firstExceedSet_eq Z a m]
      rw [hF, Set.mem_compl_iff, Set.mem_ofPred_eq]; push Not
      refine ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩
      · rw [sum_fin_lt_eq_sum_range (fun j ↦ Y j ω) (Nat.lt_succ_iff.mp k.isLt)]
        exact h k.val (Nat.lt_succ_iff.mp k.isLt)
      · have hk' := h ⟨k, Nat.lt_succ_of_le hk⟩
        rwa [sum_fin_lt_eq_sum_range (fun j ↦ Y j ω) hk] at hk'
    by_cases h : ω ∈ F
    · rw [Set.indicator_of_mem h]
      simp only [Function.comp_apply, f, ite_eq_left_iff.mpr (fun hn ↦ (hn (hmem_iff.mp h)).elim),
        U, Z]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ Y j ω)]
    · rw [Set.indicator_of_notMem h]
      simp only [Function.comp_apply, f, ite_eq_right_iff.mpr (fun hp ↦ (h (hmem_iff.mpr hp)).elim)]
  simpa only [hf_eq, Function.comp_def, g] using
    (indepFun_prefix_of_iIndepFun hind hY m).comp hf hg

/-- **Exponential maximal inequality for independent partial sums**: for mutually independent
measurable real random variables `Y_j` with finite exponential moments
`∫ ω, exp (θ * Y j ω) ∂μ` (`θ > 0`),
`μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ range k, Y j ω} ≤
  exp (-θ * a) * ∏ j ∈ range N, max (∫ ω, exp (θ * Y j ω) ∂μ) 1`. -/
theorem measureReal_exists_partialSum_ge_le_exp [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y μ)
    {θ : ℝ} (hθ : 0 < θ) (hint : ∀ j, Integrable (fun ω ↦ Real.exp (θ * Y j ω)) μ)
    (N : ℕ) (a : ℝ) :
    μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, Y j ω} ≤
      Real.exp (-θ * a) *
        ∏ j ∈ Finset.range N, max (∫ ω, Real.exp (θ * Y j ω) ∂μ) 1 := by
  let Z : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, Y j ω
  let B : ℕ → ℝ := fun j ↦ max (∫ ω, Real.exp (θ * Y j ω) ∂μ) 1
  have hB_ge1 : ∀ j, 1 ≤ B j := fun j ↦ le_max_right _ _
  have hB_pos : ∀ j, 0 < B j := fun j ↦ lt_of_lt_of_le zero_lt_one (hB_ge1 j)
  let U : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (θ * Z k ω) / ∏ j ∈ Finset.range k, B j
  have hU_nn : ∀ k ω, 0 ≤ U k ω := fun k ω ↦
    div_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ ↦ (hB_pos j).le)
  have hU_int : ∀ k, Integrable (U k) μ := fun k ↦
    (integrable_exp_mul_partialSum hY hind hint k).div_const _
  let E := firstExceedSet Z a
  let F : ℕ → Set Ω := fun m ↦ (⋃ k ∈ Finset.range m, E k)ᶜ
  have hE_meas : ∀ k, MeasurableSet (E k) :=
    measurableSet_firstExceedSet (fun k ↦ Finset.measurable_sum _ fun j _ ↦ hY j) a
  have hF_meas : ∀ m, MeasurableSet (F m) := fun m ↦
    (Finset.measurableSet_biUnion _ fun k _ ↦ hE_meas k).compl
  have hind_bound : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, ∫ ω, (E k).indicator (U k) ω ∂μ) +
        ∫ ω, (F m).indicator (U m) ω ∂μ ≤ 1 := by
    intro m; induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      have hU0 : U 0 = fun _ ↦ (1 : ℝ) := by ext ω; simp [U, Z]
      have hF0 : F 0 = Set.univ := by simp [F]
      rw [hU0, hF0, Set.indicator_univ, integral_const, probReal_univ, one_smul]
    | succ m ih =>
      have hF_split : (F m).indicator (U m) =
          fun ω ↦ (E m).indicator (U m) ω + (F (m + 1)).indicator (U m) ω := by
        ext ω; by_cases hFm : ω ∈ F m
        · by_cases hEm : ω ∈ E m
          · have hnot : ω ∉ F (m + 1) := fun h ↦ h (Set.mem_iUnion₂.mpr ⟨m, by simp, hEm⟩)
            simp [Set.indicator_of_mem hFm, Set.indicator_of_mem hEm, Set.indicator_of_notMem hnot]
          · have hmem : ω ∈ F (m + 1) := fun h ↦ by
              rcases Set.mem_iUnion₂.mp h with ⟨k, hk, hmem⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
              · exact hFm (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hlt, hmem⟩)
              · exact hEm hmem
            simp [Set.indicator_of_mem hFm, Set.indicator_of_notMem hEm, Set.indicator_of_mem hmem]
        · have hnotEm : ω ∉ E m := fun h ↦ by
            rcases (by simpa [F] using hFm : ∃ k ∈ Finset.range m, ω ∈ E k) with ⟨k, hk, hmemk⟩
            exact (disjoint_firstExceedSet Z a (Finset.mem_range.mp hk).ne).le_bot ⟨hmemk, h⟩
          have hnotFm1 : ω ∉ F (m + 1) := fun h ↦ hFm fun hu ↦ by
            rcases Set.mem_iUnion₂.mp hu with ⟨k, hk, hkmem⟩
            have hkm : k < m := Finset.mem_range.mp hk
            exact h (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), hkmem⟩)
          simp [Set.indicator_of_notMem hFm, Set.indicator_of_notMem hnotEm,
            Set.indicator_of_notMem hnotFm1]
      have hstep : ∫ ω, (F (m + 1)).indicator (U (m + 1)) ω ∂μ ≤
          ∫ ω, (F (m + 1)).indicator (U m) ω ∂μ := by
        have hU_succ : (F (m + 1)).indicator (U (m + 1)) =
            fun ω ↦ (F (m + 1)).indicator (U m) ω * (Real.exp (θ * Y m ω) / B m) := by
          ext ω; by_cases h : ω ∈ F (m + 1)
          · simp only [Set.indicator_of_mem h, U, Z, Finset.sum_range_succ,
              Finset.prod_range_succ, mul_add, Real.exp_add]; ring
          · simp [Set.indicator_of_notMem h]
        rw [hU_succ,
          (indepFun_exp_supermartingale_step hY hind a m).integral_fun_mul_eq_mul_integral
            ((hU_int m).indicator (hF_meas (m + 1))).aestronglyMeasurable
            ((hint m).div_const _).aestronglyMeasurable]
        have h_left_nn : 0 ≤ ∫ ω, (F (m + 1)).indicator (U m) ω ∂μ :=
          integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hU_nn m ω) ω
        have h_right_le : ∫ ω, Real.exp (θ * Y m ω) / B m ∂μ ≤ 1 := by
          rw [integral_div, div_le_one (hB_pos m)]; exact le_max_left _ _
        exact (mul_le_mul_of_nonneg_left h_right_le h_left_nn).trans_eq (mul_one _)
      have hsplit_int : ∫ ω, (F m).indicator (U m) ω ∂μ =
          (∫ ω, (E m).indicator (U m) ω ∂μ) + ∫ ω, (F (m + 1)).indicator (U m) ω ∂μ := by
        rw [hF_split]
        exact integral_add ((hU_int m).indicator (hE_meas m))
          ((hU_int m).indicator (hF_meas (m + 1)))
      rw [Finset.sum_range_succ]; linarith
  have hsum_le : ∑ k ∈ Finset.range (N + 1), ∫ ω, (E k).indicator (U k) ω ∂μ ≤ 1 := by
    have hF_nn : 0 ≤ ∫ ω, (F (N + 1)).indicator (U (N + 1)) ω ∂μ :=
      integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hU_nn (N + 1) ω) ω
    linarith [hind_bound (N + 1)]
  let P_N : ℝ := ∏ j ∈ Finset.range N, B j
  have hP_pos : 0 < P_N := Finset.prod_pos fun j _ ↦ hB_pos j
  let c : ℝ := Real.exp (θ * a) / P_N
  have h_each : ∀ k ∈ Finset.range (N + 1),
      c * μ.real (E k) ≤ ∫ ω, (E k).indicator (U k) ω ∂μ := fun k hk ↦ by
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hprod_le : ∏ j ∈ Finset.range k, B j ≤ P_N :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hkN)
        (fun j _ ↦ (hB_pos j).le) (fun j _ _ ↦ hB_ge1 j)
    have hmono := integral_mono ((integrable_const c).indicator (hE_meas k))
      ((hU_int k).indicator (hE_meas k)) fun ω ↦ by
      by_cases hω : ω ∈ E k
      · simp only [Set.indicator_of_mem hω, c, U]
        calc Real.exp (θ * a) / P_N
            ≤ Real.exp (θ * Z k ω) / P_N := div_le_div_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.1 hθ.le)) hP_pos.le
          _ ≤ Real.exp (θ * Z k ω) / ∏ j ∈ Finset.range k, B j :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le
                (Finset.prod_pos fun j _ ↦ hB_pos j) hprod_le
      · simp [Set.indicator_of_notMem hω]
    rwa [integral_indicator_const c (hE_meas k), smul_eq_mul, mul_comm] at hmono
  have h_total : c * μ.real {ω | ∃ k ≤ N, a ≤ Z k ω} ≤ 1 := by
    rw [← iUnion_firstExceedSet_eq Z a N,
      measureReal_biUnion_disjoint_range hE_meas (disjoint_firstExceedSet Z a) (N + 1),
      Finset.mul_sum]
    exact (Finset.sum_le_sum h_each).trans hsum_le
  have hdiv := (le_div_iff₀' (div_pos (Real.exp_pos _) hP_pos)).mpr h_total
  have hrew : 1 / c = Real.exp (-θ * a) * P_N := by
    dsimp [c]; rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]
  rwa [hrew] at hdiv

private lemma indepFun_kolmogorov_step
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y μ)
    (a : ℝ) (k N : ℕ) :
    let Z : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, Y j ω
    let E : Set Ω := firstExceedSet (fun m ω ↦ |Z m ω|) a k
    let R : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (N - k), Y (k + j) ω
    IndepFun (E.indicator (Z k)) R μ := by
  intro Z E R
  classical
  let f : (Fin k → ℝ) → ℝ := fun v ↦
    if (a ≤ |∑ j : Fin k, v j|) ∧
        ∀ m : Fin k, |∑ j : Fin k, if (j : ℕ) < (m : ℕ) then v j else 0| < a
    then ∑ j : Fin k, v j else 0
  let g : (Fin (N - k) → ℝ) → ℝ := fun w ↦ ∑ j : Fin (N - k), w j
  have hf : Measurable f := by
    refine Measurable.ite ?_ (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
      measurable_const
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine (measurableSet_le measurable_const (continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j))).inter
      (MeasurableSet.iInter fun m ↦ measurableSet_lt (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun j _ ↦ by
          split_ifs
          · exact measurable_pi_apply j
          · exact measurable_const)) measurable_const)
  have hg : Measurable g := Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hf_eq : f ∘ (fun ω (j : Fin k) ↦ Y j ω) = E.indicator (Z k) := by
    ext ω
    have hmem_iff : (ω ∈ E) ↔
        (a ≤ |∑ j : Fin k, Y j ω|) ∧
          ∀ m : Fin k, |∑ j : Fin k, if (j : ℕ) < (m : ℕ) then Y j ω else 0| < a := by
      simp only [E, firstExceedSet, Z, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ Y j ω)]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun m ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm ↦ ?_⟩⟩
      · rw [sum_fin_lt_eq_sum_range (fun j ↦ Y j ω) m.isLt.le]
        exact Set.mem_ofPred_eq.mp (h2 m.val (Finset.mem_range.mpr m.isLt))
      · have hm' := Finset.mem_range.mp hm
        have h2m := h2 ⟨m, hm'⟩
        rwa [sum_fin_lt_eq_sum_range (fun j ↦ Y j ω) hm'.le] at h2m
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h]
      simp only [Function.comp_apply, f, ite_eq_left_iff.mpr (fun hn ↦ (hn (hmem_iff.mp h)).elim),
        Z]
      exact Fin.sum_univ_eq_sum_range (fun j ↦ Y j ω) k
    · rw [Set.indicator_of_notMem h]
      simp only [Function.comp_apply, f, ite_eq_right_iff.mpr (fun hp ↦ (h (hmem_iff.mpr hp)).elim)]
  have hg_eq : g ∘ (fun ω (j : Fin (N - k)) ↦ Y (k + j) ω) = R := by
    ext ω; exact Fin.sum_univ_eq_sum_range (fun j ↦ Y (k + j) ω) (N - k)
  simpa only [hf_eq, hg_eq] using (indepFun_prefix_of_iIndepFun_drop hind hY k N).comp hf hg

/-- **Kolmogorov's maximal inequality**: for mutually independent measurable centered real random
variables `Y_j` with finite second moments and any `a > 0`,
`μ.real {ω | ∃ k ≤ N, a ≤ |∑ j ∈ range k, Y j ω|} ≤ (∑ j ∈ range N, ∫ ω, Y j ω ^ 2 ∂μ) / a ^ 2`.
-/
theorem measureReal_exists_abs_partialSum_ge_le_kolmogorov [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y μ)
    (hsq : ∀ j, Integrable (fun ω ↦ Y j ω ^ 2) μ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂μ = 0)
    (N : ℕ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ k ≤ N, a ≤ |∑ j ∈ Finset.range k, Y j ω|} ≤
      (∑ j ∈ Finset.range N, ∫ ω, Y j ω ^ 2 ∂μ) / a ^ 2 := by
  have hint : ∀ j, Integrable (Y j) μ := fun j ↦ integrable_of_integrable_sq (hY j) (hsq j)
  let Z : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, Y j ω
  let W : ℕ → Ω → ℝ := fun k ω ↦ |Z k ω|
  let E := firstExceedSet W a
  have hE_meas : ∀ k, MeasurableSet (E k) := measurableSet_firstExceedSet
    (fun k ↦ continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ ↦ hY j)) a
  have hZ_int : ∀ k, Integrable (Z k) μ := fun k ↦ integrable_finsetSum _ fun j _ ↦ hint j
  have hZ_sq : ∀ k, Integrable (fun ω ↦ Z k ω ^ 2) μ := integrable_sq_partialSum hY hsq
  have h_each : ∀ k ∈ Finset.range (N + 1),
      a ^ 2 * μ.real (E k) ≤ ∫ ω, (E k).indicator (fun ω ↦ Z N ω ^ 2) ω ∂μ := fun k hk ↦ by
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let R : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (N - k), Y (k + j) ω
    have hR_int : Integrable R μ := integrable_finsetSum _ fun j _ ↦ hint (k + j)
    have hR_mean : ∫ ω, R ω ∂μ = 0 := by
      rw [integral_finsetSum _ fun j _ ↦ hint (k + j)]
      exact Finset.sum_eq_zero fun j _ ↦ hmean (k + j)
    have hZN_eq : ∀ ω, Z N ω = Z k ω + R ω := fun ω ↦ by
      dsimp [Z, R]; conv_lhs => rw [← Nat.add_sub_of_le hkN]
      exact Finset.sum_range_add (fun j ↦ Y j ω) k (N - k)
    have h_ind_k := indepFun_kolmogorov_step hY hind a k N
    have hcross_int : Integrable (fun ω ↦ (E k).indicator (Z k) ω * R ω) μ :=
      h_ind_k.integrable_mul ((hZ_int k).indicator (hE_meas k)) hR_int
    have hcross_zero : ∫ ω, (E k).indicator (Z k) ω * R ω ∂μ = 0 := by
      rw [h_ind_k.integral_fun_mul_eq_mul_integral
        ((hZ_int k).indicator (hE_meas k)).aestronglyMeasurable hR_int.aestronglyMeasurable,
        hR_mean, mul_zero]
    have hstep1 : a ^ 2 * μ.real (E k) ≤ ∫ ω, (E k).indicator (fun ω ↦ Z k ω ^ 2) ω ∂μ := by
      have hmono := integral_mono ((integrable_const (a ^ 2)).indicator (hE_meas k))
        ((hZ_sq k).indicator (hE_meas k)) fun ω ↦ by
        by_cases hω : ω ∈ E k
        · simp only [Set.indicator_of_mem hω]; have h1 : a ≤ |Z k ω| := hω.1
          nlinarith [sq_abs (Z k ω)]
        · simp [Set.indicator_of_notMem hω]
      rwa [integral_indicator_const (a ^ 2) (hE_meas k), smul_eq_mul, mul_comm] at hmono
    have hstep2 : ∫ ω, (E k).indicator (fun ω ↦ Z k ω ^ 2) ω ∂μ ≤
        ∫ ω, (E k).indicator (fun ω ↦ Z N ω ^ 2) ω ∂μ := by
      have hmono := integral_mono
        (((hZ_sq k).indicator (hE_meas k)).fun_add (hcross_int.const_mul 2))
        ((hZ_sq N).indicator (hE_meas k)) fun ω ↦ by
        by_cases hω : ω ∈ E k
        · simp only [Set.indicator_of_mem hω, hZN_eq ω]; nlinarith [sq_nonneg (R ω)]
        · simp [Set.indicator_of_notMem hω]
      rwa [integral_add ((hZ_sq k).indicator (hE_meas k)) (hcross_int.const_mul 2),
        integral_const_mul, hcross_zero, mul_zero, add_zero] at hmono
    exact hstep1.trans hstep2
  have hsum_le : a ^ 2 * μ.real {ω | ∃ k ≤ N, a ≤ W k ω} ≤ ∫ ω, Z N ω ^ 2 ∂μ := by
    rw [← iUnion_firstExceedSet_eq W a N,
      measureReal_biUnion_disjoint_range hE_meas (disjoint_firstExceedSet W a) (N + 1),
      Finset.mul_sum]
    calc ∑ k ∈ Finset.range (N + 1), a ^ 2 * μ.real (E k)
        ≤ ∑ k ∈ Finset.range (N + 1), ∫ ω, (E k).indicator (fun ω ↦ Z N ω ^ 2) ω ∂μ :=
          Finset.sum_le_sum h_each
      _ = ∫ ω, ∑ k ∈ Finset.range (N + 1), (E k).indicator (fun ω ↦ Z N ω ^ 2) ω ∂μ :=
          (integral_finsetSum _ fun k _ ↦ (hZ_sq N).indicator (hE_meas k)).symm
      _ ≤ ∫ ω, Z N ω ^ 2 ∂μ :=
          integral_mono (integrable_finsetSum _ fun k _ ↦ (hZ_sq N).indicator (hE_meas k))
            (hZ_sq N) fun ω ↦ by
            by_cases hex : ∃ k ∈ Finset.range (N + 1), ω ∈ E k
            · rcases hex with ⟨k₀, hk₀, hmem₀⟩
              rw [Finset.sum_eq_single k₀]
              · simp [Set.indicator_of_mem hmem₀]
              · intro k _ hkne
                exact Set.indicator_of_notMem
                  (fun hkmem ↦ (disjoint_firstExceedSet W a hkne).le_bot ⟨hkmem, hmem₀⟩) _
              · intro hnot; exact (hnot hk₀).elim
            · push Not at hex
              rw [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _]
              exact sq_nonneg (Z N ω)
  rw [integral_sq_partialSum_eq_sum hY hind hsq hmean N] at hsum_le
  exact (le_div_iff₀' (sq_pos_of_pos ha)).mpr hsum_le

end IndependenceMaximal

section TruncationHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma measurable_upperTrunc {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (y : ℝ) (j : ℕ) :
    Measurable (upperTrunc Y y j) :=
  Measurable.ite (measurableSet_le (hY j) measurable_const) (hY j) measurable_const

private lemma iIndepFun_upperTrunc {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y μ) (y : ℝ) :
    iIndepFun (upperTrunc Y y) μ :=
  hind.comp (fun _ t ↦ if t ≤ y then t else 0)
    (fun _ ↦ Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_id measurable_const)

private lemma integrable_upperTrunc {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j))
    (hL1 : ∀ j, Integrable (Y j) μ) (y : ℝ) (j : ℕ) :
    Integrable (upperTrunc Y y j) μ :=
  (hL1 j).mono (measurable_upperTrunc hY y j).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ abs_upperTrunc_le Y y j ω)

private lemma integral_upperTrunc_le_zero {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j))
    (hL1 : ∀ j, Integrable (Y j) μ) (hmean : ∀ j, ∫ ω, Y j ω ∂μ = 0)
    {y : ℝ} (hy : 0 < y) (j : ℕ) :
    ∫ ω, upperTrunc Y y j ω ∂μ ≤ 0 :=
  (integral_mono (integrable_upperTrunc hY hL1 y j) (hL1 j) (upperTrunc_le_self Y hy j)).trans_eq
    (hmean j)

private lemma integrable_exp_mul_upperTrunc [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) {y θ : ℝ} (hy : 0 < y) (hθ : 0 < θ) (j : ℕ) :
    Integrable (fun ω ↦ Real.exp (θ * upperTrunc Y y j ω)) μ :=
  (integrable_const (Real.exp (θ * y))).mono'
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_upperTrunc hY y j))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (upperTrunc_le Y hy j ω) hθ.le))

private lemma measureReal_exists_partialSum_ge_le_trunc_union [IsFiniteMeasure μ]
    (Y : ℕ → Ω → ℝ) (y : ℝ) (N : ℕ) (a : ℝ) :
    μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, Y j ω} ≤
      (∑ j ∈ Finset.range N, μ.real {ω | y < Y j ω}) +
        μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, upperTrunc Y y j ω} := by
  have hsub : {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, Y j ω} ⊆
      (⋃ j ∈ Finset.range N, {ω | y < Y j ω}) ∪
        {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, upperTrunc Y y j ω} := by
    intro ω ⟨k, hkN, hk⟩
    by_cases hall : ∀ j ∈ Finset.range N, Y j ω ≤ y
    · right; refine ⟨k, hkN, ?_⟩
      have hsum : ∑ j ∈ Finset.range k, upperTrunc Y y j ω = ∑ j ∈ Finset.range k, Y j ω :=
        Finset.sum_congr rfl fun j hj ↦
          ite_eq_left_iff.mpr fun hn ↦
            (hn (hall j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hkN)))).elim
      rwa [hsum]
    · left; push Not at hall; rcases hall with ⟨j, hj, hjgt⟩
      exact Set.mem_iUnion₂.mpr ⟨j, hj, hjgt⟩
  have h1 : μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, Y j ω} ≤
      μ.real (⋃ j ∈ Finset.range N, {ω | y < Y j ω}) +
        μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, upperTrunc Y y j ω} :=
    (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  have h2 : μ.real (⋃ j ∈ Finset.range N, {ω | y < Y j ω}) ≤
      ∑ j ∈ Finset.range N, μ.real {ω | y < Y j ω} := by
    rw [measureReal_def]
    calc (μ (⋃ j ∈ Finset.range N, {ω | y < Y j ω})).toReal
        ≤ (∑ j ∈ Finset.range N, μ {ω | y < Y j ω}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top μ _)
            (measure_biUnion_finset_le _ _)
      _ = ∑ j ∈ Finset.range N, μ.real {ω | y < Y j ω} :=
          ENNReal.toReal_sum fun j _ ↦ measure_ne_top μ _
  linarith

private lemma measureReal_exists_partialSum_ge_le_exp_sum [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y μ)
    {θ : ℝ} (hθ : 0 < θ) (hint : ∀ j, Integrable (fun ω ↦ Real.exp (θ * Y j ω)) μ)
    {g : ℕ → ℝ} (hg : ∀ j, max (∫ ω, Real.exp (θ * Y j ω) ∂μ) 1 ≤ Real.exp (g j))
    (N : ℕ) (a : ℝ) :
    μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, Y j ω} ≤
      Real.exp (-θ * a + ∑ j ∈ Finset.range N, g j) := by
  have hprod : ∏ j ∈ Finset.range N, max (∫ ω, Real.exp (θ * Y j ω) ∂μ) 1 ≤
      Real.exp (∑ j ∈ Finset.range N, g j) := by
    calc ∏ j ∈ Finset.range N, max (∫ ω, Real.exp (θ * Y j ω) ∂μ) 1
        ≤ ∏ j ∈ Finset.range N, Real.exp (g j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ le_trans zero_le_one (le_max_right _ _))
            (fun j _ ↦ hg j)
      _ = Real.exp (∑ j ∈ Finset.range N, g j) := (Real.exp_sum _ _).symm
  calc μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, Y j ω}
      ≤ Real.exp (-θ * a) * ∏ j ∈ Finset.range N, max (∫ ω, Real.exp (θ * Y j ω) ∂μ) 1 :=
        measureReal_exists_partialSum_ge_le_exp hY hind hθ hint N a
    _ ≤ Real.exp (-θ * a) * Real.exp (∑ j ∈ Finset.range N, g j) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (-θ * a + ∑ j ∈ Finset.range N, g j) := (Real.exp_add _ _).symm

end TruncationHelpers

section FukNagaevMaximal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Truncated maximal Fuk--Nagaev inequality ($p \ge 2$)**: for mutually independent measurable
centered real random variables `Y_j` with finite `p`-th absolute moments (`2 ≤ p`), any truncation
level `y > 0`, exponential tilt `θ > 0`, horizon `N`, and threshold `a`,
`μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ range k, Y j ω} ≤
  M_{p,N} / y ^ p + exp (-θ * a + K_p * θ ^ 2 * V_N + r)`,
where `K_p = (exp p - 1 - p) / p ^ 2`, `V_N = ∑ j < N, ∫ Y_j^2`, `M_{p,N} = ∑ j < N, ∫ |Y_j|^p`,
and `r = if θ * y ≤ p then 0 else (exp (θ * y) / y ^ p) * M_{p,N}`. -/
theorem measureReal_exists_partialSum_ge_le_fukNagaev_trunc [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y μ)
    {p : ℝ} (hp : 2 ≤ p)
    (hint : ∀ j, Integrable (fun ω ↦ |Y j ω| ^ p) μ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂μ = 0)
    {y θ : ℝ} (hy : 0 < y) (hθ : 0 < θ) (N : ℕ) (a : ℝ) :
    let K_p : ℝ := (Real.exp p - 1 - p) / p ^ 2
    let V_N : ℝ := ∑ j ∈ Finset.range N, ∫ ω, Y j ω ^ 2 ∂μ
    let M_p : ℝ := ∑ j ∈ Finset.range N, ∫ ω, |Y j ω| ^ p ∂μ
    μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, Y j ω} ≤
      M_p / y ^ p +
        Real.exp (-θ * a + K_p * θ ^ 2 * V_N +
          if θ * y ≤ p then 0 else (Real.exp (θ * y) / y ^ p) * M_p) := by
  intro K_p V_N M_p
  have hp_pos : 0 < p := by linarith
  have hsq : ∀ j, Integrable (fun ω ↦ Y j ω ^ 2) μ := fun j ↦
    integrable_sq_of_integrable_abs_rpow hp (hY j) (hint j)
  have hL1 : ∀ j, Integrable (Y j) μ := fun j ↦ integrable_of_integrable_sq (hY j) (hsq j)
  have h_markov : ∑ j ∈ Finset.range N, μ.real {ω | y < Y j ω} ≤ M_p / y ^ p := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsub : {ω | y < Y j ω} ⊆ {ω | y ^ p ≤ |Y j ω| ^ p} := fun ω hω ↦
      Real.rpow_le_rpow hy.le (hω.le.trans (le_abs_self _)) hp_pos.le
    have h1 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (abs_nonneg (Y j ω)) p) (hint j) (y ^ p)
    exact (measureReal_mono hsub).trans ((le_div_iff₀' (Real.rpow_pos_of_pos hy p)).mpr h1)
  have hK_nn : 0 ≤ K_p := div_nonneg (by linarith [add_one_le_exp p]) (sq_nonneg p)
  let c_tail : ℝ := if θ * y ≤ p then 0 else Real.exp (θ * y) / y ^ p
  have hc_tail_nn : 0 ≤ c_tail := by dsimp [c_tail]; split_ifs <;> positivity
  let g : ℕ → ℝ := fun j ↦
    K_p * θ ^ 2 * (∫ ω, Y j ω ^ 2 ∂μ) + c_tail * (∫ ω, |Y j ω| ^ p ∂μ)
  have hg : ∀ j, max (∫ ω, Real.exp (θ * upperTrunc Y y j ω) ∂μ) 1 ≤ Real.exp (g j) := fun j ↦ by
    have hg_nn : 0 ≤ g j := add_nonneg
      (mul_nonneg (mul_nonneg hK_nn (sq_nonneg θ)) (integral_nonneg fun ω ↦ sq_nonneg (Y j ω)))
      (mul_nonneg hc_tail_nn (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p))
    refine max_le ?_ (Real.one_le_exp hg_nn)
    have hpt : ∀ ω, Real.exp (θ * upperTrunc Y y j ω) ≤
        ((1 + θ * upperTrunc Y y j ω) + K_p * θ ^ 2 * Y j ω ^ 2) + c_tail * |Y j ω| ^ p :=
      fun ω ↦ by
        have hfn := MeasureTheory.exp_mul_le_trunc_fukNagaev hp hθ hy (upperTrunc_le Y hy j ω)
        have hsq' : upperTrunc Y y j ω ^ 2 ≤ Y j ω ^ 2 := by
          rw [← sq_abs, ← sq_abs (Y j ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_upperTrunc_le Y y j ω) 2
        have hquad := mul_le_mul_of_nonneg_left hsq' (mul_nonneg hK_nn (sq_nonneg θ))
        have htail : (if θ * y ≤ p then 0 else
            (Real.exp (θ * y) / y ^ p) * |upperTrunc Y y j ω| ^ p) ≤ c_tail * |Y j ω| ^ p := by
          dsimp [c_tail]; split_ifs
          · simp
          · exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) (abs_upperTrunc_le Y y j ω) hp_pos.le)
              (by positivity)
        linarith
    have h1_int :=
      (integrable_const (1 : ℝ)).fun_add ((integrable_upperTrunc hY hL1 y j).const_mul θ)
    have h2_int := h1_int.fun_add ((hsq j).const_mul (K_p * θ ^ 2))
    have hint_mono := integral_mono (integrable_exp_mul_upperTrunc hY hy hθ j)
      (h2_int.fun_add ((hint j).const_mul c_tail)) hpt
    rw [integral_add h2_int ((hint j).const_mul c_tail),
      integral_add h1_int ((hsq j).const_mul (K_p * θ ^ 2)),
      integral_add (integrable_const (1 : ℝ)) ((integrable_upperTrunc hY hL1 y j).const_mul θ),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul] at hint_mono
    have hθ_mean : θ * ∫ ω, upperTrunc Y y j ω ∂μ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθ.le (integral_upperTrunc_le_zero hY hL1 hmean hy j)
    linarith [add_one_le_exp (g j)]
  have hsum_g : ∑ j ∈ Finset.range N, g j = K_p * θ ^ 2 * V_N +
      if θ * y ≤ p then 0 else (Real.exp (θ * y) / y ^ p) * M_p := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1; dsimp [c_tail, M_p]; split_ifs <;> simp
  have h_trunc := measureReal_exists_partialSum_ge_le_exp_sum (measurable_upperTrunc hY y)
    (iIndepFun_upperTrunc hind y) hθ (integrable_exp_mul_upperTrunc hY hy hθ) hg N a
  rw [hsum_g, ← add_assoc] at h_trunc
  linarith [measureReal_exists_partialSum_ge_le_trunc_union (μ := μ) Y y N a]

private lemma fukNagaev_opt_step {p K V M a : ℝ} (hp : 2 ≤ p) (hK : 0 < K) (hV : 0 < V)
    (hM : 0 < M) (ha : 0 < a) (hM_lt : M < (a / 4) ^ p) :
    let y := a / 4
    let θ := min (Real.log (y ^ p / M) / y) (a / (2 * K * V))
    0 < θ ∧
      M / y ^ p + Real.exp (-θ * a + K * θ ^ 2 * V +
        if θ * y ≤ p then 0 else (Real.exp (θ * y) / y ^ p) * M) ≤
      2 * (4 : ℝ) ^ p * M / a ^ p + Real.exp (-3 * a ^ 2 / (16 * K * V)) := by
  intro y θ
  have hy : 0 < y := by positivity
  set θ₁ := Real.log (y ^ p / M) / y; set θ₂ := a / (2 * K * V)
  have hθ₁ : 0 < θ₁ := div_pos (Real.log_pos ((one_lt_div hM).mpr hM_lt)) hy
  have hθ₂ : 0 < θ₂ := by positivity
  have hθ : 0 < θ := lt_min hθ₁ hθ₂
  refine ⟨hθ, ?_⟩
  have h2 : 2 * (4 : ℝ) ^ p * M / a ^ p = 2 * (M / y ^ p) := by
    dsimp [y]; rw [Real.div_rpow ha.le (by norm_num : (0 : ℝ) ≤ 4), div_div_eq_mul_div]; ring
  have htail_le1 : (Real.exp (θ * y) / y ^ p) * M ≤ 1 := by
    have hθy_le : θ * y ≤ Real.log (y ^ p / M) :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hy.le).trans_eq (div_mul_cancel₀ _ hy.ne')
    have hexp_le : Real.exp (θ * y) ≤ y ^ p / M :=
      (Real.exp_le_exp.mpr hθy_le).trans_eq (Real.exp_log (div_pos (Real.rpow_pos_of_pos hy p) hM))
    calc (Real.exp (θ * y) / y ^ p) * M
        ≤ ((y ^ p / M) / y ^ p) * M := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hexp_le (Real.rpow_nonneg hy.le p)) hM.le
      _ = 1 := by field_simp [(Real.rpow_pos_of_pos hy p).ne', hM.ne']
  rcases le_total θ₁ θ₂ with hle | hle
  · have hθ_eq : θ = θ₁ := min_eq_left hle
    have hKV : K * θ * V ≤ a / 2 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * K * V)).mp (hθ_eq ▸ hle); linarith
    have hquad_le : -θ * a + K * θ ^ 2 * V ≤ -2 * (θ * y) := by
      have h1 : K * θ ^ 2 * V ≤ (a / 2) * θ :=
        (show K * θ ^ 2 * V = (K * θ * V) * θ by ring) ▸ mul_le_mul_of_nonneg_right hKV hθ.le
      dsimp [y]; linarith
    have hexp_arg : -θ * a + K * θ ^ 2 * V +
        (if θ * y ≤ p then 0 else (Real.exp (θ * y) / y ^ p) * M) ≤ -(θ₁ * y) := by
      have hθy_eq : θ * y = θ₁ * y := by rw [hθ_eq]
      split_ifs with hty
      · linarith [mul_pos hθ₁ hy]
      · push Not at hty; linarith
    have hexp_val : Real.exp (-(θ₁ * y)) = M / y ^ p := by
      rw [show θ₁ * y = Real.log (y ^ p / M) from div_mul_cancel₀ _ hy.ne', Real.exp_neg,
        Real.exp_log (div_pos (Real.rpow_pos_of_pos hy p) hM), inv_div]
    linarith [(Real.exp_le_exp.mpr hexp_arg).trans_eq hexp_val,
      Real.exp_pos (-3 * a ^ 2 / (16 * K * V))]
  · have hθ_eq : θ = θ₂ := min_eq_right hle
    have hquad_eq : -θ * a + K * θ ^ 2 * V = -a ^ 2 / (4 * K * V) := by
      rw [hθ_eq]; dsimp [θ₂]; field_simp [hK.ne', hV.ne']; ring
    have hexp_arg : -θ * a + K * θ ^ 2 * V +
        (if θ * y ≤ p then 0 else (Real.exp (θ * y) / y ^ p) * M) ≤
          -3 * a ^ 2 / (16 * K * V) := by
      rw [hquad_eq]; split_ifs with hty
      · rw [add_zero, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg a, mul_pos hK hV]
      · push Not at hty
        have hθy_val : θ * y = a ^ 2 / (8 * K * V) := by
          rw [hθ_eq]; dsimp [θ₂, y]; field_simp [hK.ne', hV.ne']; ring
        have h16 : 1 ≤ a ^ 2 / (16 * K * V) := by
          have h2lt : (2 : ℝ) ≤ a ^ 2 / (8 * K * V) := by linarith
          rw [le_div_iff₀ (by positivity)] at h2lt ⊢; linarith
        have hcomb : -a ^ 2 / (4 * K * V) + a ^ 2 / (16 * K * V) = -3 * a ^ 2 / (16 * K * V) := by
          field_simp [hK.ne', hV.ne']; ring
        linarith
    have hM_nn : 0 ≤ M / y ^ p := div_nonneg hM.le (Real.rpow_nonneg hy.le p)
    linarith [Real.exp_le_exp.mpr hexp_arg]

/-- **Maximal Fuk--Nagaev inequality ($p \ge 2$)**: for mutually independent measurable centered
real random variables `Y_j` with finite `p`-th absolute moments (`2 ≤ p`), any horizon `N`, and
any threshold `a > 0`,
`μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ range k, Y j ω} ≤
  2 * 4 ^ p * M_{p,N} / a ^ p + if V_N = 0 then 0 else exp (-3 * a ^ 2 / (16 * K_p * V_N))`,
where `K_p = (exp p - 1 - p) / p ^ 2`, `V_N = ∑ j < N, ∫ Y_j^2`, and
`M_{p,N} = ∑ j < N, ∫ |Y_j|^p`. -/
theorem measureReal_exists_partialSum_ge_le_fukNagaev [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y μ)
    {p : ℝ} (hp : 2 ≤ p)
    (hint : ∀ j, Integrable (fun ω ↦ |Y j ω| ^ p) μ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂μ = 0)
    (N : ℕ) {a : ℝ} (ha : 0 < a) :
    let K_p : ℝ := (Real.exp p - 1 - p) / p ^ 2
    let V_N : ℝ := ∑ j ∈ Finset.range N, ∫ ω, Y j ω ^ 2 ∂μ
    let M_p : ℝ := ∑ j ∈ Finset.range N, ∫ ω, |Y j ω| ^ p ∂μ
    μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, Y j ω} ≤
      2 * (4 : ℝ) ^ p * M_p / a ^ p +
        if V_N = 0 then 0 else Real.exp (-3 * a ^ 2 / (16 * K_p * V_N)) := by
  intro K_p V_N M_p
  have hp_pos : 0 < p := by linarith
  have hsq : ∀ j, Integrable (fun ω ↦ Y j ω ^ 2) μ := fun j ↦
    integrable_sq_of_integrable_abs_rpow hp (hY j) (hint j)
  have hV_nn : 0 ≤ V_N := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg (Y j ω)
  have hM_nn : 0 ≤ M_p :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hK_pos : 0 < K_p := by
    have h := Real.sum_le_exp_of_nonneg hp_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num [Nat.factorial_succ] at h
    exact div_pos (by nlinarith) (sq_pos_of_pos hp_pos)
  by_cases hV0 : V_N = 0
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hV0).elim), add_zero]
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      integral_nonneg fun ω ↦ sq_nonneg (Y j ω)).mp hV0
    have hset : ∀ᵐ ω ∂μ, ∀ j ∈ (Finset.range N : Set ℕ), Y j ω = 0 :=
      (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr fun j hj ↦ by
        filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (Y j ω))
          (hsq j)).mp (hall_zero j hj)] with ω hω
        exact sq_eq_zero_iff.mp hω
    have hnull : μ {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, Y j ω} = 0 := by
      have hae_not : ∀ᵐ ω ∂μ, ¬ ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, Y j ω := by
        filter_upwards [hset] with ω hω ⟨k, hkN, hk⟩
        have hsum : ∑ j ∈ Finset.range k, Y j ω = 0 := Finset.sum_eq_zero fun j hj ↦
          hω j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hkN))
        linarith
      simpa only [not_not] using ae_iff.mp hae_not
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
  · rw [ite_eq_right_iff.mpr (fun hp' ↦ (hV0 hp').elim)]
    have hV_pos : 0 < V_N := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    let y : ℝ := a / 4
    have hy : 0 < y := by positivity
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have hM0' : M_p = 0 := hM0.symm
      let θ : ℝ := a / (2 * K_p * V_N)
      have htr := measureReal_exists_partialSum_ge_le_fukNagaev_trunc
        hY hind hp hint hmean hy (by positivity : 0 < θ) N a
      have hquad : -θ * a + K_p * θ ^ 2 * V_N = -a ^ 2 / (4 * K_p * V_N) := by
        dsimp [θ]; field_simp [hK_pos.ne', hV_pos.ne']; ring
      have hzero : (if θ * y ≤ p then (0 : ℝ) else (Real.exp (θ * y) / y ^ p) * M_p) = 0 := by
        split_ifs <;> simp [hM0']
      change μ.real _ ≤ M_p / y ^ p + Real.exp (-θ * a + K_p * θ ^ 2 * V_N +
        if θ * y ≤ p then 0 else (Real.exp (θ * y) / y ^ p) * M_p) at htr
      rw [hzero, hM0', zero_div, zero_add, add_zero, hquad] at htr
      have hexp_le : -a ^ 2 / (4 * K_p * V_N) ≤ -3 * a ^ 2 / (16 * K_p * V_N) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg a, mul_pos hK_pos hV_pos]
      rw [hM0', mul_zero, zero_div, zero_add]
      exact htr.trans (Real.exp_le_exp.mpr hexp_le)
    · by_cases hbig : y ^ p ≤ M_p
      · have hge1 : 1 ≤ M_p / y ^ p := (one_le_div (Real.rpow_pos_of_pos hy p)).mpr hbig
        have h2 : 2 * (4 : ℝ) ^ p * M_p / a ^ p = 2 * (M_p / y ^ p) := by
          dsimp [y]; rw [Real.div_rpow ha.le (by norm_num : (0 : ℝ) ≤ 4), div_div_eq_mul_div]; ring
        linarith [measureReal_le_one (μ := μ)
            (s := {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, Y j ω}),
          Real.exp_pos (-3 * a ^ 2 / (16 * K_p * V_N))]
      · push Not at hbig
        obtain ⟨hθ_pos, hopt⟩ := fukNagaev_opt_step hp hK_pos hV_pos hM_pos ha hbig
        exact (measureReal_exists_partialSum_ge_le_fukNagaev_trunc
          hY hind hp hint hmean hy hθ_pos N a).trans hopt

end FukNagaevMaximal

section StretchedExpMaximal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma exp_sub_one_sub_le_half_sq_mul_exp {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - 1 - u ≤ u ^ 2 / 2 * Real.exp u := by
  have hexp : HasSum (fun n : ℕ ↦ u ^ n / (n.factorial : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp u
  have h2 : HasSum (fun n : ℕ ↦ u ^ (n + 2) / ((n + 2).factorial : ℝ)) (Real.exp u - 1 - u) := by
    simpa [Finset.sum_range_succ, sub_sub] using (hasSum_nat_add_iff' 2).2 hexp
  refine hasSum_le (fun n ↦ ?_) h2 (hexp.mul_left (u ^ 2 / 2))
  have hfac : (2 : ℝ) * (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
    have hnat : 2 * n.factorial ≤ (n + 2).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      calc 2 * n.factorial ≤ (n + 2) * (n + 1) * n.factorial :=
            Nat.mul_le_mul_right _ (by nlinarith)
        _ = (n + 2) * ((n + 1) * n.factorial) := by ring
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [pow_add, mul_comm (u ^ n), div_mul_div_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg u) (pow_nonneg hu n)) (by positivity) hfac

private lemma rpow_mul_exp_neg_le {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    s ^ r * Real.exp (-s) ≤ (r / Real.exp 1) ^ r := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [Real.zero_rpow hr.ne', zero_mul]; positivity
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hs_pos hr)
    rw [Real.log_div hs_pos.ne' hr.ne'] at hlog
    have hmul : r * (Real.log s - Real.log r) ≤ s - r := by
      have h1 := mul_le_mul_of_nonneg_left hlog hr.le
      rwa [show r * (s / r - 1) = s - r by field_simp [hr.ne']] at h1
    rw [Real.rpow_def_of_pos hs_pos, Real.rpow_def_of_pos (div_pos hr (Real.exp_pos 1)),
      ← Real.exp_add, Real.log_div hr.ne' (Real.exp_pos 1).ne', Real.log_exp]
    exact Real.exp_le_exp.mpr (by linarith)

private lemma sq_mul_exp_half_rpow_le {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (α / 2 * x ^ β) ≤
      (4 / (α * β * Real.exp 1)) ^ (2 / β) * Real.exp (α * x ^ β) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul]; positivity
  · let r : ℝ := 2 / β; let s : ℝ := α / 2 * x ^ β
    have hr : 0 < r := by positivity
    have hs : 0 < s := by positivity
    have hx2 : x ^ 2 = (2 / α) ^ r * s ^ r := by
      rw [← Real.mul_rpow (by positivity) hs.le,
        show (2 / α) * s = x ^ β by dsimp [s]; field_simp [hα.ne'],
        ← Real.rpow_mul hx_pos.le,
        show β * r = (2 : ℕ) by dsimp [r]; field_simp [hβ.ne'], Real.rpow_natCast]
    have hconst : (2 / α) ^ r * (r / Real.exp 1) ^ r = (4 / (α * β * Real.exp 1)) ^ (2 / β) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; dsimp [r]; field_simp [hα.ne', hβ.ne', (Real.exp_pos 1).ne']; ring
    have hneg : x ^ 2 * Real.exp (-s) ≤ (4 / (α * β * Real.exp 1)) ^ (2 / β) := by
      calc x ^ 2 * Real.exp (-s) = (2 / α) ^ r * (s ^ r * Real.exp (-s)) := by rw [hx2, mul_assoc]
        _ ≤ (2 / α) ^ r * (r / Real.exp 1) ^ r :=
            mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_le hr hs.le) (by positivity)
        _ = (4 / (α * β * Real.exp 1)) ^ (2 / β) := hconst
    have hmul_exp := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (α * x ^ β)).le
    have hcomb : Real.exp (-s) * Real.exp (α * x ^ β) = Real.exp (α / 2 * x ^ β) := by
      rw [← Real.exp_add]; congr 1; dsimp [s]; ring
    rwa [mul_assoc, hcomb] at hmul_exp

private lemma exp_mul_le_one_add_mul_add_stretchedExp {α β a θ t : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a)
    (hθ0 : 0 < θ) (hθ : θ ≤ α / 2 * a ^ (β - 1)) (hta : t ≤ a) :
    Real.exp (θ * t) ≤ 1 + θ * t +
      (1 / 2) * θ ^ 2 * (4 / (α * β * Real.exp 1)) ^ (2 / β) * Real.exp (α * |t| ^ β) := by
  have hC : t ^ 2 * Real.exp (α / 2 * |t| ^ β) ≤
      (4 / (α * β * Real.exp 1)) ^ (2 / β) * Real.exp (α * |t| ^ β) := by
    simpa only [sq_abs] using sq_mul_exp_half_rpow_le hα hβ0 (abs_nonneg t)
  rcases le_or_gt t 0 with ht0 | ht_pos
  · have hnonpos := Real.exp_le_one_add_add_sq_div_two_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hθ0.le ht0)
    have h1 : t ^ 2 ≤ t ^ 2 * Real.exp (α / 2 * |t| ^ β) :=
      le_mul_of_one_le_right (sq_nonneg t)
        (Real.one_le_exp (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg t) β)))
    have hmul := mul_le_mul_of_nonneg_left (h1.trans hC) (by positivity : 0 ≤ (1 / 2) * θ ^ 2)
    linarith [show (θ * t) ^ 2 / 2 = (1 / 2) * θ ^ 2 * t ^ 2 by ring]
  · have hθt_le : θ * t ≤ α / 2 * |t| ^ β := by
      rw [abs_of_pos ht_pos]
      have ht_eq : t = t ^ (1 - β) * t ^ β := by
        rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
      have hprod_a : a ^ (β - 1) * a ^ (1 - β) = 1 := by
        rw [← Real.rpow_add ha, show (β - 1) + (1 - β) = 0 by ring, Real.rpow_zero]
      calc θ * t = θ * (t ^ (1 - β) * t ^ β) := by rw [← ht_eq]
        _ ≤ θ * (a ^ (1 - β) * t ^ β) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht_pos.le hta (by linarith))
                (Real.rpow_nonneg ht_pos.le β)) hθ0.le
        _ = (θ * a ^ (1 - β)) * t ^ β := by ring
        _ ≤ ((α / 2 * a ^ (β - 1)) * a ^ (1 - β)) * t ^ β := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hθ (Real.rpow_nonneg ha.le _))
              (Real.rpow_nonneg ht_pos.le β)
        _ = α / 2 * (a ^ (β - 1) * a ^ (1 - β)) * t ^ β := by ring
        _ = α / 2 * t ^ β := by rw [hprod_a, mul_one]
    have hser := exp_sub_one_sub_le_half_sq_mul_exp (mul_pos hθ0 ht_pos).le
    have hterm : (θ * t) ^ 2 / 2 * Real.exp (θ * t) ≤
        (1 / 2) * θ ^ 2 * (4 / (α * β * Real.exp 1)) ^ (2 / β) * Real.exp (α * |t| ^ β) := by
      calc (θ * t) ^ 2 / 2 * Real.exp (θ * t)
          ≤ (θ * t) ^ 2 / 2 * Real.exp (α / 2 * |t| ^ β) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hθt_le) (by positivity)
        _ = (1 / 2) * θ ^ 2 * (t ^ 2 * Real.exp (α / 2 * |t| ^ β)) := by ring
        _ ≤ (1 / 2) * θ ^ 2 * ((4 / (α * β * Real.exp 1)) ^ (2 / β) * Real.exp (α * |t| ^ β)) :=
            mul_le_mul_of_nonneg_left hC (by positivity)
        _ = (1 / 2) * θ ^ 2 * (4 / (α * β * Real.exp 1)) ^ (2 / β) * Real.exp (α * |t| ^ β) := by
            ring
    linarith

private lemma stretchedExp_opt_step {α β a n B : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hn : 0 < n) (hB : 0 < B) :
    let θ := min (α / 2 * a ^ (β - 1)) (a / (n * B))
    Real.exp (-θ * a + (1 / 2) * n * B * θ ^ 2) ≤
      Real.exp (-α * a ^ β / 4) + Real.exp (-a ^ 2 / (2 * n * B)) := by
  intro θ
  set θ_max := α / 2 * a ^ (β - 1); set θ_opt := a / (n * B)
  have hθ_max : 0 < θ_max := by positivity
  rcases le_total θ_opt θ_max with hle | hle
  · have hval : -θ * a + (1 / 2) * n * B * θ ^ 2 = -a ^ 2 / (2 * n * B) := by
      rw [show θ = θ_opt from min_eq_right hle]; dsimp [θ_opt]
      field_simp [hn.ne', hB.ne']; ring
    rw [hval]; linarith [Real.exp_pos (-α * a ^ β / 4)]
  · have hnB : n * B * θ_max ≤ a := by
      have h1 := (le_div_iff₀ (mul_pos hn hB)).mp hle; linarith
    have ha_beta : θ_max * a = α * a ^ β / 2 := by
      have hpow : a ^ (β - 1) * a = a ^ β := by
        calc a ^ (β - 1) * a = a ^ (β - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = a ^ (β - 1 + 1) := (Real.rpow_add ha _ _).symm
          _ = a ^ β := by ring_nf
      calc θ_max * a = α / 2 * (a ^ (β - 1) * a) := by dsimp [θ_max]; ring
        _ = α * a ^ β / 2 := by rw [hpow]; ring
    have hexp_le : -θ * a + (1 / 2) * n * B * θ ^ 2 ≤ -α * a ^ β / 4 := by
      rw [show θ = θ_max from min_eq_left hle]
      have h2 : (1 / 2) * n * B * θ_max ^ 2 ≤ (1 / 2) * a * θ_max :=
        (show (1 / 2) * n * B * θ_max ^ 2 = (1 / 2) * (n * B * θ_max) * θ_max by ring) ▸
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnB (by norm_num)) hθ_max.le
      linarith
    linarith [Real.exp_le_exp.mpr hexp_le, Real.exp_pos (-a ^ 2 / (2 * n * B))]

/-- **Maximal stretched-exponential Nagaev inequality ($\beta \in (0, 1]$)**: for mutually
independent measurable centered real random variables `Y_j` satisfying
`∫ ω, exp (α * |Y j ω| ^ β) ∂μ ≤ M` (`0 < α`, `0 < β ≤ 1`, `1 ≤ M`), any horizon `N`, and any
threshold `a > 0`,
`μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ range k, Y j ω} ≤
  N * M * exp (-α * a ^ β) + exp (-α * a ^ β / 4) +
    if N = 0 then 0 else exp (-a ^ 2 / (2 * N * B))`,
where `B = M * (4 / (α * β * exp 1)) ^ (2 / β)`. -/
theorem measureReal_exists_partialSum_ge_le_stretchedExp [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y μ)
    {α β M : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM1 : 1 ≤ M)
    (hint : ∀ j, Integrable (fun ω ↦ Real.exp (α * |Y j ω| ^ β)) μ)
    (hM : ∀ j, ∫ ω, Real.exp (α * |Y j ω| ^ β) ∂μ ≤ M)
    (hmean : ∀ j, ∫ ω, Y j ω ∂μ = 0)
    (N : ℕ) {a : ℝ} (ha : 0 < a) :
    let B : ℝ := M * (4 / (α * β * Real.exp 1)) ^ (2 / β)
    μ.real {ω | ∃ k ≤ N, a ≤ ∑ j ∈ Finset.range k, Y j ω} ≤
      (N : ℝ) * M * Real.exp (-α * a ^ β) + Real.exp (-α * a ^ β / 4) +
        if N = 0 then 0 else Real.exp (-a ^ 2 / (2 * (N : ℝ) * B)) := by
  intro B
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hB_pos : 0 < B := mul_pos hM_pos (by positivity)
  by_cases hN0 : N = 0
  · subst hN0
    have hempty : {ω | ∃ k ≤ 0, a ≤ ∑ j ∈ Finset.range k, Y j ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro k hk; have hk0 : k = 0 := Nat.le_zero.mp hk; subst hk0; simp; linarith
    rw [hempty, measureReal_empty]
    simp only [Nat.cast_zero, zero_mul, zero_add, ↓reduceIte, add_zero]
    exact (Real.exp_pos _).le
  · rw [ite_eq_right_iff.mpr (fun hp' ↦ (hN0 hp').elim)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hL1 : ∀ j, Integrable (Y j) μ := fun j ↦
      ((integrable_const (1 : ℝ)).fun_add
        ((hint j).const_mul ((4 / (α * β * Real.exp 1)) ^ (2 / β)))).mono'
        (hY j).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          have h1 := sq_mul_exp_half_rpow_le hα hβ0 (abs_nonneg (Y j ω))
          rw [sq_abs] at h1
          have hsq_le : Y j ω ^ 2 ≤
              (4 / (α * β * Real.exp 1)) ^ (2 / β) * Real.exp (α * |Y j ω| ^ β) :=
            (le_mul_of_one_le_right (sq_nonneg _)
              (Real.one_le_exp (mul_nonneg (by positivity)
                (Real.rpow_nonneg (abs_nonneg _) β)))).trans h1
          nlinarith [sq_nonneg (|Y j ω| - 1), sq_abs (Y j ω)])
    have h_markov : ∑ j ∈ Finset.range N, μ.real {ω | a < Y j ω} ≤
        (N : ℝ) * M * Real.exp (-α * a ^ β) := by
      calc ∑ j ∈ Finset.range N, μ.real {ω | a < Y j ω}
          ≤ ∑ _j ∈ Finset.range N, M * Real.exp (-α * a ^ β) := Finset.sum_le_sum fun j _ ↦ by
            have hsub : {ω | a < Y j ω} ⊆
                {ω | Real.exp (α * a ^ β) ≤ Real.exp (α * |Y j ω| ^ β)} := fun ω hω ↦
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow ha.le (hω.le.trans (le_abs_self _)) hβ0.le) hα.le)
            have h1 := mul_meas_ge_le_integral_of_nonneg
              (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) (hint j) (Real.exp (α * a ^ β))
            have h2 := (measureReal_mono hsub).trans
              ((le_div_iff₀' (Real.exp_pos (α * a ^ β))).mpr (h1.trans (hM j)))
            rwa [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at h2
        _ = (N : ℝ) * M * Real.exp (-α * a ^ β) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    let θ : ℝ := min (α / 2 * a ^ (β - 1)) (a / ((N : ℝ) * B))
    have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
    have hg : ∀ j, max (∫ ω, Real.exp (θ * upperTrunc Y a j ω) ∂μ) 1 ≤
        Real.exp ((1 / 2) * θ ^ 2 * B) := fun j ↦ by
      refine max_le ?_ (Real.one_le_exp (by positivity))
      let C_β : ℝ := (1 / 2) * θ ^ 2 * (4 / (α * β * Real.exp 1)) ^ (2 / β)
      have hpt : ∀ ω, Real.exp (θ * upperTrunc Y a j ω) ≤
          (1 + θ * upperTrunc Y a j ω) + C_β * Real.exp (α * |Y j ω| ^ β) := fun ω ↦ by
        have h1 := exp_mul_le_one_add_mul_add_stretchedExp hα hβ0 hβ1 ha hθ_pos
          (min_le_left _ _) (upperTrunc_le Y ha j ω)
        have h2 : Real.exp (α * |upperTrunc Y a j ω| ^ β) ≤ Real.exp (α * |Y j ω| ^ β) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (abs_upperTrunc_le Y a j ω) hβ0.le) hα.le)
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C_β)
        dsimp only [C_β] at h3 ⊢; linarith
      have h1_int :=
        (integrable_const (1 : ℝ)).fun_add ((integrable_upperTrunc hY hL1 a j).const_mul θ)
      have hint_mono := integral_mono (integrable_exp_mul_upperTrunc hY ha hθ_pos j)
        (h1_int.fun_add ((hint j).const_mul C_β)) hpt
      rw [integral_add h1_int ((hint j).const_mul C_β),
        integral_add (integrable_const (1 : ℝ)) ((integrable_upperTrunc hY hL1 a j).const_mul θ),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
        at hint_mono
      have hθ_mean : θ * ∫ ω, upperTrunc Y a j ω ∂μ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hθ_pos.le (integral_upperTrunc_le_zero hY hL1 hmean ha j)
      have hM_mul : C_β * (∫ ω, Real.exp (α * |Y j ω| ^ β) ∂μ) ≤ (1 / 2) * θ ^ 2 * B := by
        have h := mul_le_mul_of_nonneg_left (hM j) (by positivity : 0 ≤ C_β)
        dsimp [C_β, B] at h ⊢; linarith
      linarith [add_one_le_exp ((1 / 2) * θ ^ 2 * B)]
    have h_trunc := measureReal_exists_partialSum_ge_le_exp_sum (measurable_upperTrunc hY a)
      (iIndepFun_upperTrunc hind a) hθ_pos (integrable_exp_mul_upperTrunc hY ha hθ_pos) hg N a
    have hsum_eq : -θ * a + ∑ _j ∈ Finset.range N, (1 / 2) * θ ^ 2 * B =
        -θ * a + (1 / 2) * (N : ℝ) * B * θ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [hsum_eq] at h_trunc
    linarith [measureReal_exists_partialSum_ge_le_trunc_union (μ := μ) Y a N a,
      stretchedExp_opt_step (β := β) hα ha hN_pos hB_pos]

end StretchedExpMaximal

section ProhorovPeeling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Prohorov's dyadic peeling lemma**: for any real process `Z : ℕ → Ω → ℝ`, drift `c ≥ 0`,
threshold `u : ℝ`, and summable upper bounds `b : ℕ → ℝ` controlling each dyadic block
`μ.real {ω | ∃ k ≤ 2 ^ j, u + c * (2 ^ j : ℝ) / 2 ≤ Z k ω} ≤ b j`,
we have `μ.real {ω | ∃ i ≥ 1, u ≤ Z i ω - c * (i : ℝ)} ≤ ∑' j : ℕ, b j`. -/
theorem prohorov_dyadic_peeling_le [IsFiniteMeasure μ]
    {Z : ℕ → Ω → ℝ} {c u : ℝ} (hc : 0 ≤ c)
    {b : ℕ → ℝ} (hb_sum : Summable b)
    (hb : ∀ j : ℕ,
      μ.real {ω | ∃ k ≤ 2 ^ j, u + c * (2 ^ j : ℝ) / 2 ≤ Z k ω} ≤ b j) :
    μ.real {ω | ∃ i ≥ 1, u ≤ Z i ω - c * (i : ℝ)} ≤ ∑' j : ℕ, b j := by
  let B : ℕ → Set Ω := fun j ↦ {ω | ∃ k ≤ 2 ^ j, u + c * (2 ^ j : ℝ) / 2 ≤ Z k ω}
  have hsub : {ω | ∃ i ≥ 1, u ≤ Z i ω - c * (i : ℝ)} ⊆ ⋃ j : ℕ, B j := by
    intro ω ⟨i, hi1, hi⟩
    let j : ℕ := Nat.clog 2 i
    refine Set.mem_iUnion.mpr ⟨j, i, Nat.le_pow_clog (by norm_num) i, ?_⟩
    have hhalf : (2 ^ j : ℝ) / 2 ≤ (i : ℝ) := by
      cases hj : j with
      | zero =>
        simp only [pow_zero]
        have hi1' : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi1
        linarith
      | succ m =>
        have hlt' : (2 ^ m : ℝ) < (i : ℝ) := by
          exact_mod_cast (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega : m < Nat.clog 2 i)
        rw [pow_succ]; linarith
    have hdrift : c * (2 ^ j : ℝ) / 2 ≤ c * (i : ℝ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hhalf hc
    linarith
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ measureReal_nonneg.trans (hb j)
  have hμ_le : μ {ω | ∃ i ≥ 1, u ≤ Z i ω - c * (i : ℝ)} ≤ ENNReal.ofReal (∑' j : ℕ, b j) :=
    calc μ {ω | ∃ i ≥ 1, u ≤ Z i ω - c * (i : ℝ)}
        ≤ μ (⋃ j : ℕ, B j) := measure_mono hsub
      _ ≤ ∑' j : ℕ, μ (B j) := measure_iUnion_le B
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (b j) := tsum_le_tsum fun j ↦ by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ (B j))]
            exact ENNReal.ofReal_le_ofReal (hb j)
      _ = ENNReal.ofReal (∑' j : ℕ, b j) := (ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum).symm
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hb_nn) hμ_le

/-- **Prohorov's dyadic peeling lemma for partial sums**: specialization of
`prohorov_dyadic_peeling_le` to `Z i ω = ∑ r ∈ Finset.range i, Y r ω`. -/
theorem prohorov_dyadic_peeling_partialSum_le [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} {c u : ℝ} (hc : 0 ≤ c)
    {b : ℕ → ℝ} (hb_sum : Summable b)
    (hb : ∀ j : ℕ,
      μ.real {ω | ∃ k ≤ 2 ^ j,
        u + c * (2 ^ j : ℝ) / 2 ≤ ∑ r ∈ Finset.range k, Y r ω} ≤ b j) :
    μ.real {ω | ∃ i ≥ 1,
      u ≤ (∑ r ∈ Finset.range i, Y r ω) - c * (i : ℝ)} ≤ ∑' j : ℕ, b j :=
  prohorov_dyadic_peeling_le hc hb_sum hb

private lemma dyadic_peeling_l2_tsum_le {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    Summable (fun j : ℕ ↦ (2 ^ j : ℝ) / (u + c * (2 ^ j : ℝ) / 2) ^ 2) ∧
      (∑' j : ℕ, (2 ^ j : ℝ) / (u + c * (2 ^ j : ℝ) / 2) ^ 2) ≤ 8 / (c * u) := by
  let f : ℕ → ℝ := fun j ↦ (2 ^ j : ℝ) / (u + c * (2 ^ j : ℝ) / 2) ^ 2
  have hf_tail : ∀ j, f j ≤ (4 / c ^ 2) * ((1 / 2 : ℝ) ^ j) := fun j ↦ by
    dsimp [f]
    calc (2 ^ j : ℝ) / (u + c * (2 ^ j : ℝ) / 2) ^ 2
        ≤ (2 ^ j : ℝ) / (c * (2 ^ j : ℝ) / 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      _ = (4 / c ^ 2) * ((1 / 2 : ℝ) ^ j) := by
          rw [one_div_pow]; field_simp [hc.ne', (show (2 : ℝ) ^ j ≠ 0 by positivity)]; ring
  have hf_sum : Summable f := Summable.of_nonneg_of_le (fun j ↦ by positivity) hf_tail
    ((summable_geometric_two).mul_left (4 / c ^ 2))
  refine ⟨hf_sum, ?_⟩
  by_cases hcu : 2 * u < c
  · calc ∑' j : ℕ, f j
        ≤ ∑' j : ℕ, (4 / c ^ 2) * ((1 / 2 : ℝ) ^ j) :=
          hf_sum.tsum_le_tsum hf_tail ((summable_geometric_two).mul_left (4 / c ^ 2))
      _ = 8 / c ^ 2 := by rw [tsum_mul_left, tsum_geometric_two]; ring
      _ ≤ 8 / (c * u) := by rw [div_le_div_iff₀ (sq_pos_of_pos hc) (mul_pos hc hu)]; nlinarith
  · push Not at hcu
    let m : ℕ := Nat.log 2 ⌊2 * u / c⌋₊
    have hfloor_ge1 : 1 ≤ ⌊2 * u / c⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hc]; linarith)
    have hm_le : (2 : ℝ) ^ m ≤ 2 * u / c :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) :
        (2 : ℝ) ^ m ≤ (⌊2 * u / c⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hm_gt : 2 * u / c < (2 : ℝ) ^ (m + 1) := by
      have h1 : (⌊2 * u / c⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) ⌊2 * u / c⌋₊
      linarith [Nat.lt_floor_add_one (2 * u / c)]
    rw [← hf_sum.sum_add_tsum_nat_add (m + 1)]
    have hhead : ∑ j ∈ Finset.range (m + 1), f j ≤ 4 / (c * u) :=
      calc ∑ j ∈ Finset.range (m + 1), f j
          ≤ ∑ j ∈ Finset.range (m + 1), (2 ^ j : ℝ) / u ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hpos : (0 : ℝ) ≤ c * (2 ^ j : ℝ) / 2 := by positivity
            exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hu)
              (pow_le_pow_left₀ hu.le (by linarith) 2)
        _ = ((2 : ℝ) ^ (m + 1) - 1) / u ^ 2 := by
            rw [← Finset.sum_div, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
        _ ≤ (2 * (2 * u / c)) / u ^ 2 := div_le_div_of_nonneg_right
            (by rw [pow_succ]; linarith) (sq_nonneg u)
        _ = 4 / (c * u) := by field_simp [hc.ne', hu.ne']; ring
    have htail : ∑' j : ℕ, f (j + (m + 1)) ≤ 4 / (c * u) :=
      calc ∑' j : ℕ, f (j + (m + 1))
          ≤ ∑' j : ℕ, (4 / c ^ 2) * ((1 / 2 : ℝ) ^ (j + (m + 1))) :=
            (hf_sum.comp_injective (add_left_injective (m + 1))).tsum_le_tsum
              (fun j ↦ hf_tail (j + (m + 1)))
              (((summable_geometric_two).comp_injective (add_left_injective (m + 1))).mul_left _)
        _ = ∑' j : ℕ, ((4 / c ^ 2) * ((1 / 2 : ℝ) ^ (m + 1))) * ((1 / 2 : ℝ) ^ j) := by
            congr 1; ext j; rw [pow_add]; ring
        _ = 8 / (c ^ 2 * (2 : ℝ) ^ (m + 1)) := by
            rw [tsum_mul_left, tsum_geometric_two, one_div_pow]
            field_simp [hc.ne', (show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity)]; ring
        _ ≤ 8 / (c ^ 2 * (2 * u / c)) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hm_gt.le (sq_nonneg c))
        _ = 4 / (c * u) := by field_simp [hc.ne', hu.ne']; ring
    calc ∑ j ∈ Finset.range (m + 1), f j + ∑' j : ℕ, f (j + (m + 1))
        ≤ 4 / (c * u) + 4 / (c * u) := add_le_add hhead htail
      _ = 8 / (c * u) := by ring

/-- **Prohorov--Kolmogorov $L^2$ peeling tail bound**: for mutually independent measurable
centered real random variables `Y_j` with uniformly bounded second moments
`∫ ω, Y j ω ^ 2 ∂μ ≤ v`, any linear drift `c > 0`, and any threshold `u > 0`,
`μ.real {ω | ∃ i ≥ 1, u ≤ (∑ r ∈ range i, Y r ω) - c * i} ≤ 8 * v / (c * u)`. -/
theorem prohorov_dyadic_peeling_kolmogorov_le [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y μ)
    (hsq : ∀ j, Integrable (fun ω ↦ Y j ω ^ 2) μ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂μ = 0)
    {v c u : ℝ} (hv : ∀ j, ∫ ω, Y j ω ^ 2 ∂μ ≤ v) (hc : 0 < c) (hu : 0 < u) :
    μ.real {ω | ∃ i ≥ 1, u ≤ (∑ r ∈ Finset.range i, Y r ω) - c * (i : ℝ)} ≤
      8 * v / (c * u) := by
  have hv_nn : 0 ≤ v := (integral_nonneg fun ω ↦ sq_nonneg (Y 0 ω)).trans (hv 0)
  obtain ⟨hsum, htsum⟩ := dyadic_peeling_l2_tsum_le hc hu
  let b : ℕ → ℝ := fun j ↦ v * ((2 ^ j : ℝ) / (u + c * (2 ^ j : ℝ) / 2) ^ 2)
  have hb : ∀ j : ℕ,
      μ.real {ω | ∃ k ≤ 2 ^ j,
        u + c * (2 ^ j : ℝ) / 2 ≤ ∑ r ∈ Finset.range k, Y r ω} ≤ b j := fun j ↦ by
    have hsub : {ω | ∃ k ≤ 2 ^ j,
        u + c * (2 ^ j : ℝ) / 2 ≤ ∑ r ∈ Finset.range k, Y r ω} ⊆
      {ω | ∃ k ≤ 2 ^ j,
        u + c * (2 ^ j : ℝ) / 2 ≤ |∑ r ∈ Finset.range k, Y r ω|} :=
      fun ω ⟨k, hk, hle⟩ ↦ ⟨k, hk, hle.trans (le_abs_self _)⟩
    have hsum_v : ∑ r ∈ Finset.range (2 ^ j), ∫ ω, Y r ω ^ 2 ∂μ ≤ (2 ^ j : ℝ) * v := by
      calc ∑ r ∈ Finset.range (2 ^ j), ∫ ω, Y r ω ^ 2 ∂μ
          ≤ ∑ _r ∈ Finset.range (2 ^ j), v := Finset.sum_le_sum fun r _ ↦ hv r
        _ = (2 ^ j : ℝ) * v := by simp [Finset.sum_const, nsmul_eq_mul]
    calc μ.real {ω | ∃ k ≤ 2 ^ j,
            u + c * (2 ^ j : ℝ) / 2 ≤ ∑ r ∈ Finset.range k, Y r ω}
        ≤ (∑ r ∈ Finset.range (2 ^ j), ∫ ω, Y r ω ^ 2 ∂μ) / (u + c * (2 ^ j : ℝ) / 2) ^ 2 :=
          (measureReal_mono hsub).trans (measureReal_exists_abs_partialSum_ge_le_kolmogorov
            hY hind hsq hmean (2 ^ j) (by positivity))
      _ ≤ ((2 ^ j : ℝ) * v) / (u + c * (2 ^ j : ℝ) / 2) ^ 2 :=
          div_le_div_of_nonneg_right hsum_v (sq_nonneg _)
      _ = b j := by dsimp [b]; ring
  calc μ.real {ω | ∃ i ≥ 1, u ≤ (∑ r ∈ Finset.range i, Y r ω) - c * (i : ℝ)}
      ≤ ∑' j : ℕ, b j := prohorov_dyadic_peeling_partialSum_le hc.le (hsum.mul_left v) hb
    _ = v * ∑' j : ℕ, (2 ^ j : ℝ) / (u + c * (2 ^ j : ℝ) / 2) ^ 2 := tsum_mul_left
    _ ≤ v * (8 / (c * u)) := mul_le_mul_of_nonneg_left htsum hv_nn
    _ = 8 * v / (c * u) := by ring

end ProhorovPeeling

end ProbabilityTheory
