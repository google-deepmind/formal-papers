module

public import PaperLib.Analysis.Fourier.TorusGaussianWindow
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import PaperLib.Analysis.FunctionSpace.MixedBesov.MixedNormNikolskii
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Temlyakov Hyperbolic Dyadic Block Aggregation on `UnitAddTorus`

Temlyakov's hyperbolic dyadic block square-sum aggregation inequality on `UnitAddTorus (Fin d)`
for $1 < p < q < \infty$, derived from the anisotropic mixed-norm Nikolskii and multivariate
Hölder inequalities under standard Lean axioms.

## Main declarations

* `UnitAddTorus.eLpNorm_dyadicBlockSquareSum_le_weightedSum`: hyperbolic dyadic block square-sum
  aggregation inequality in $L^q(\mathbb{T}^d)$ for $1 < p < q < \infty$.

## References

* Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces*, arXiv:2611.12558
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped ENNReal

namespace UnitAddTorus

private lemma cont_int {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma continuous_eLpNorm_ne_top {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    [SecondCountableTopologyEither X E] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → E} (hf : Continuous f) (p : ℝ≥0∞) : eLpNorm f p μ ≠ ∞ := by
  obtain ⟨B, hB⟩ := IsCompact.bddAbove (isCompact_univ.image hf.norm)
  exact (MemLp.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x ↦ hB ⟨x, Set.mem_univ x, rfl⟩)).eLpNorm_ne_top

private lemma continuous_sum {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CommMonoid β] [ContinuousMul β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eLpNorm_toReal_rpow_eq_integral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {f : X → E} (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x ↦ ‖f x‖ ^ r) μ) :
    (eLpNorm f (ENNReal.ofReal r) μ).toReal ^ r = ∫ x, ‖f x‖ ^ r ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top
    hf, ENNReal.toReal_ofReal hr.le]
  have hlin : ∫⁻ x, ‖f x‖ₑ ^ r ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ r ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  have hI0 : 0 ≤ ∫ x, ‖f x‖ ^ r ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg hI0 (one_div_pos.2 hr).le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _), one_div, Real.rpow_inv_rpow hI0 hr.ne']

/-! ### 4. Temlyakov Block Square-Sum Aggregation -/

section TemlyakovAggregation

private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑ i ∈ s, a i) ^ α ≤ ∑ i ∈ s, a i ^ α := by
  set S := ∑ i ∈ s, a i; have hS0 : 0 ≤ S := Finset.sum_nonneg ha
  rcases eq_or_lt_of_le hS0 with hS_eq | hS_pos
  · have hzero : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).1 hS_eq.symm
    rw [← hS_eq, Real.zero_rpow hα0.ne']
    exact le_of_eq (Finset.sum_eq_zero fun i hi ↦ by
      rw [hzero i hi, Real.zero_rpow hα0.ne']).symm
  · have hterm (i : ι) (hi : i ∈ s) : a i / S ≤ (a i / S) ^ α := by
      rcases eq_or_lt_of_le (ha i hi) with h0 | hpos
      · rw [← h0, zero_div, Real.zero_rpow hα0.ne']
      · exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge
          (div_pos hpos hS_pos) ((div_le_one hS_pos).2 (Finset.single_le_sum ha hi)) hα1)
    have hsum_le : 1 ≤ ∑ i ∈ s, (a i / S) ^ α := by
      rw [← show ∑ i ∈ s, a i / S = 1 by rw [← Finset.sum_div, div_self hS_pos.ne']]
      exact Finset.sum_le_sum hterm
    have hdiv : ∑ i ∈ s, (a i / S) ^ α = (∑ i ∈ s, a i ^ α) / S ^ α := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i hi ↦ Real.div_rpow (ha i hi) hS0 α
    rw [hdiv] at hsum_le; exact (one_le_div (Real.rpow_pos_of_pos hS_pos α)).1 hsum_le

private lemma sum_piFinset_succ {α R : Type*} [AddCommMonoid R] {n : ℕ}
    (T : Fin (n + 1) → Finset α) (F : (Fin (n + 1) → α) → R) :
    ∑ g ∈ Fintype.piFinset T, F g =
      ∑ a ∈ T 0, ∑ t ∈ Fintype.piFinset (Fin.tail T), F (Fin.cons a t) := by
  classical
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro p hp; obtain ⟨ha, ht⟩ := Finset.mem_product.1 hp
    exact Fintype.mem_piFinset.2 fun i ↦ Fin.cases ha (Fintype.mem_piFinset.1 ht) i
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (by simpa using congrFun heq 0)
      (funext fun r ↦ by simpa using congrFun heq r.succ)
  · intro j hj; have hj' := Fintype.mem_piFinset.1 hj
    exact ⟨(j 0, Fin.tail j), Finset.mem_product.2 ⟨hj' 0,
      Fintype.mem_piFinset.2 fun r ↦ hj' r.succ⟩, funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩

private lemma prod_sum_fin {α R : Type*} [CommSemiring R] :
    ∀ {n : ℕ} (T : Fin n → Finset α) (f : Fin n → α → R),
      ∏ i : Fin n, ∑ a ∈ T i, f i a = ∑ g ∈ Fintype.piFinset T, ∏ i : Fin n, f i (g i)
  | 0, _, _ => by simp [Finset.univ_unique]
  | _ + 1, T, f => by
      classical
      rw [Fin.prod_univ_succ, prod_sum_fin (fun i ↦ T i.succ) (fun i ↦ f i.succ),
        sum_piFinset_succ]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ by
        rw [Fin.prod_univ_succ]; rfl

private lemma finset_sum_two_neg_abs_sub_le {δ : ℝ} (hδ : 0 < δ) (T : Finset ℤ) (n : ℕ) :
    ∑ z ∈ T, (2 : ℝ) ^ (-δ * |(z.natAbs : ℝ) - (n : ℝ)|) ≤ 4 / (1 - (2 : ℝ) ^ (-δ)) := by
  classical
  set r : ℝ := (2 : ℝ) ^ (-δ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hδ)
  have h1r_pos : 0 < 1 - r := sub_pos.2 hr_lt1
  let M : ℕ := n + 1 + T.sup Int.natAbs
  let P : Finset ℤ := (Finset.range (M + 1)).image (fun m : ℕ ↦ (m : ℤ))
  let Q : Finset ℤ := (Finset.range (M + 1)).image (fun m : ℕ ↦ -(m : ℤ))
  have hsub : T ⊆ P ∪ Q := fun z hz ↦ by
    have hlt : z.natAbs < M + 1 := by
      have := Finset.le_sup (f := Int.natAbs) hz; dsimp [M]; omega
    rcases Int.natAbs_eq z with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨z.natAbs, Finset.mem_range.2 hlt, h.symm⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.2 ⟨z.natAbs, Finset.mem_range.2 hlt, h.symm⟩)
  simp_rw [show ∀ z : ℤ, (2 : ℝ) ^ (-δ * |(z.natAbs : ℝ) - (n : ℝ)|) =
    r ^ |(z.natAbs : ℝ) - (n : ℝ)| from fun z ↦ by dsimp only [r]; rw [← Real.rpow_mul zero_le_two]]
  have hP_eq : ∑ z ∈ P, r ^ |(z.natAbs : ℝ) - (n : ℝ)| =
      ∑ m ∈ Finset.range (M + 1), r ^ |(m : ℝ) - (n : ℝ)| := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hQ_eq : ∑ z ∈ Q, r ^ |(z.natAbs : ℝ) - (n : ℝ)| =
      ∑ m ∈ Finset.range (M + 1), r ^ |(m : ℝ) - (n : ℝ)| := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective (neg_inj.1 h))]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hgeom (K : ℕ) : ∑ t ∈ Finset.range K, r ^ t ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr_lt1.ne, show (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) by
      field_simp [sub_ne_zero.2 hr_lt1.ne, h1r_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le K)) h1r_pos.le
  have hM_split : ∑ m ∈ Finset.range (M + 1), r ^ |(m : ℝ) - (n : ℝ)| ≤ 2 / (1 - r) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show n ≤ M + 1 by dsimp [M]; omega)]
    have h1 : ∑ m ∈ Finset.range n, r ^ |(m : ℝ) - (n : ℝ)| ≤ 1 / (1 - r) := by
      have hrew1 (m : ℕ) (hm : m ∈ Finset.range n) : r ^ |(m : ℝ) - (n : ℝ)| = r ^ (n - m) := by
        have hm_lt : m < n := Finset.mem_range.1 hm
        rw [abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 hm_lt.le)), neg_sub,
          ← Nat.cast_sub hm_lt.le, Real.rpow_natCast]
      rw [Finset.sum_congr rfl hrew1, ← Finset.sum_range_reflect (fun m ↦ r ^ (n - m)) n,
        Finset.sum_congr rfl fun j hj ↦
          congrArg (r ^ ·) (show n - (n - 1 - j) = j + 1 by have := Finset.mem_range.1 hj; omega)]
      calc ∑ j ∈ Finset.range n, r ^ (j + 1)
          = r * ∑ j ∈ Finset.range n, r ^ j := by simp_rw [pow_succ', ← Finset.mul_sum]
        _ ≤ 1 * (1 / (1 - r)) := mul_le_mul hr_lt1.le (hgeom n) (Finset.sum_nonneg
            fun _ _ ↦ pow_nonneg hr_pos.le _) zero_le_one
        _ = 1 / (1 - r) := one_mul _
    have h2 : ∑ m ∈ Finset.Ico n (M + 1), r ^ |(m : ℝ) - (n : ℝ)| ≤ 1 / (1 - r) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp_rw [show ∀ t : ℕ, r ^ |((n + t : ℕ) : ℝ) - (n : ℝ)| = r ^ t from fun t ↦ by
        push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg t), Real.rpow_natCast]]
      exact hgeom (M + 1 - n)
    exact (add_le_add h1 h2).trans_eq (by ring)
  calc ∑ z ∈ T, r ^ |(z.natAbs : ℝ) - (n : ℝ)|
      ≤ ∑ z ∈ P ∪ Q, r ^ |(z.natAbs : ℝ) - (n : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.rpow_nonneg hr_pos.le _
    _ ≤ ∑ z ∈ P ∪ Q, r ^ |(z.natAbs : ℝ) - (n : ℝ)| + ∑ z ∈ P ∩ Q, r ^ |(z.natAbs : ℝ) - (n : ℝ)| :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg hr_pos.le _)
    _ = ∑ z ∈ P, r ^ |(z.natAbs : ℝ) - (n : ℝ)| + ∑ z ∈ Q, r ^ |(z.natAbs : ℝ) - (n : ℝ)| :=
        Finset.sum_union_inter
    _ = 2 * ∑ m ∈ Finset.range (M + 1), r ^ |(m : ℝ) - (n : ℝ)| := by rw [hP_eq, hQ_eq]; ring
    _ ≤ 2 * (2 / (1 - r)) := by gcongr
    _ = 4 / (1 - r) := by ring

private lemma finset_sum_pi_symm_agg {d k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin d → ℤ))
    (s : Fin (k + 1) → ℝ) (hs_nn : ∀ m, 0 ≤ s m) {q : ℝ} (hq : 0 < q)
    (hsum_s : ∑ m : Fin (k + 1), s m = q) (X : (Fin d → ℤ) → ℝ) (hX : ∀ a, 0 ≤ X a)
    (w : ℤ → ℤ → ℝ) (hw_nn : ∀ x y, 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {B : ℝ} (hB0 : 0 ≤ B) (hw_bd : ∀ (T : Finset ℤ) (y : ℤ), ∑ x ∈ T, w x y ≤ B) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ S),
      (∏ m : Fin (k + 1), X (j m) ^ (s m / q)) * ∏ r : Fin k, ∏ i : Fin d, w (j 0 i) (j r.succ i) ≤
      (B ^ d) ^ k * ∑ a ∈ S, X a := by
  classical
  let W : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun a b ↦ ∏ i : Fin d, w (a i) (b i)
  have hW_nn (a b : Fin d → ℤ) : 0 ≤ W a b := Finset.prod_nonneg fun i _ ↦ hw_nn (a i) (b i)
  have hW_symm (a b : Fin d → ℤ) : W a b = W b a :=
    Finset.prod_congr rfl fun i _ ↦ hw_symm (a i) (b i)
  have hW_sum (b : Fin d → ℤ) : ∑ a ∈ S, W a b ≤ B ^ d := by
    let Ti : Fin d → Finset ℤ := fun i ↦ S.image (fun a ↦ a i)
    calc ∑ a ∈ S, W a b
        ≤ ∑ a ∈ Fintype.piFinset Ti, ∏ i : Fin d, w (a i) (b i) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha ↦ Fintype.mem_piFinset.2 fun i ↦ Finset.mem_image_of_mem _ ha)
            fun a _ _ ↦ hW_nn a b
      _ = ∏ i : Fin d, ∑ x ∈ Ti i, w x (b i) := (prod_sum_fin Ti (fun i x ↦ w x (b i))).symm
      _ ≤ ∏ _i : Fin d, B := Finset.prod_le_prod₀
          (fun i _ ↦ Finset.sum_nonneg fun x _ ↦ hw_nn x (b i)) fun i _ ↦ hw_bd (Ti i) (b i)
      _ = B ^ d := by simp
  have hsum_w : ∑ m : Fin (k + 1), s m / q = 1 := by rw [← Finset.sum_div, hsum_s, div_self hq.ne']
  let J := Fintype.piFinset (fun _ : Fin (k + 1) ↦ S)
  let Jk := Fintype.piFinset (fun _ : Fin k ↦ S)
  have hgm (j : Fin (k + 1) → (Fin d → ℤ)) :
      (∏ m : Fin (k + 1), X (j m) ^ (s m / q)) * ∏ r : Fin k, W (j 0) (j r.succ) ≤
        ∑ m : Fin (k + 1), (s m / q) * (X (j m) * ∏ r : Fin k, W (j 0) (j r.succ)) := by
    have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun m ↦ s m / q)
      (fun m ↦ X (j m)) (fun m _ ↦ div_nonneg (hs_nn m) hq.le) hsum_w (fun m _ ↦ hX (j m))
    calc (∏ m : Fin (k + 1), X (j m) ^ (s m / q)) * ∏ r : Fin k, W (j 0) (j r.succ)
        ≤ (∑ m : Fin (k + 1), (s m / q) * X (j m)) * ∏ r : Fin k, W (j 0) (j r.succ) :=
          mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun r _ ↦ hW_nn _ _)
      _ = ∑ m : Fin (k + 1), (s m / q) * (X (j m) * ∏ r : Fin k, W (j 0) (j r.succ)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hterm_le (m : Fin (k + 1)) :
      ∑ j ∈ J, X (j m) * ∏ r : Fin k, W (j 0) (j r.succ) ≤ (B ^ d) ^ k * ∑ a ∈ S, X a := by
    rw [sum_piFinset_succ]
    induction m using Fin.cases with
    | zero =>
        simp_rw [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
        have hprod (a : Fin d → ℤ) : ∑ t ∈ Jk, ∏ r : Fin k, W a (t r) ≤ (B ^ d) ^ k := by
          rw [← prod_sum_fin (fun _ ↦ S) (fun (_ : Fin k) b ↦ W a b)]
          calc ∏ _r : Fin k, ∑ b ∈ S, W a b ≤ ∏ _r : Fin k, B ^ d :=
                Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun b _ ↦ hW_nn a b)
                  fun _ _ ↦ by simpa only [hW_symm a] using hW_sum a
            _ = (B ^ d) ^ k := by simp
        calc ∑ a ∈ S, X a * ∑ t ∈ Jk, ∏ r : Fin k, W a (t r)
            ≤ ∑ a ∈ S, X a * (B ^ d) ^ k :=
              Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hprod a) (hX a)
          _ = (B ^ d) ^ k * ∑ a ∈ S, X a := by rw [← Finset.sum_mul, mul_comm]
    | succ r₀ =>
        have heq (a : Fin d → ℤ) (t : Fin k → (Fin d → ℤ)) :
            X (Fin.cons (α := fun _ ↦ (Fin d → ℤ)) a t r₀.succ) *
              ∏ r : Fin k, W (Fin.cons (α := fun _ ↦ (Fin d → ℤ)) a t 0)
                (Fin.cons (α := fun _ ↦ (Fin d → ℤ)) a t r.succ) =
              ∏ r : Fin k, (if r = r₀ then X (t r) * W a (t r) else W a (t r)) := by
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ W a (t r)) (Finset.mem_univ r₀),
            ← Finset.mul_prod_erase Finset.univ
              (fun r ↦ if r = r₀ then X (t r) * W a (t r) else W a (t r)) (Finset.mem_univ r₀),
            (ite_eq_left_iff.mpr fun h ↦ absurd rfl h), Finset.prod_congr rfl fun r hr ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hr)]
          ring
        simp_rw [heq]
        have hJk_prod (a : Fin d → ℤ) :
            ∑ t ∈ Jk, ∏ r : Fin k, (if r = r₀ then X (t r) * W a (t r) else W a (t r)) ≤
              (B ^ d) ^ (k - 1) * ∑ b ∈ S, X b * W a b := by
          rw [← prod_sum_fin (fun _ ↦ S) (fun r b ↦ if r = r₀ then X b * W a b else W a b),
            ← Finset.mul_prod_erase Finset.univ
              (fun r ↦ ∑ b ∈ S, if r = r₀ then X b * W a b else W a b) (Finset.mem_univ r₀),
            Finset.sum_congr rfl fun b _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          have hrest :
              ∏ r ∈ Finset.univ.erase r₀, ∑ b ∈ S, (if r = r₀ then X b * W a b else W a b) ≤
                (B ^ d) ^ (k - 1) := by
            rw [Finset.prod_congr rfl fun r hr ↦ Finset.sum_congr rfl fun b _ ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hr)]
            calc ∏ _r ∈ Finset.univ.erase r₀, ∑ b ∈ S, W a b
                ≤ ∏ _r ∈ Finset.univ.erase r₀, B ^ d :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun b _ ↦ hW_nn a b)
                    fun _ _ ↦ by simpa only [hW_symm a] using hW_sum a
              _ = (B ^ d) ^ (k - 1) := by simp [Finset.card_erase_of_mem]
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hrest
            (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hX b) (hW_nn a b))
        calc ∑ a ∈ S, ∑ t ∈ Jk, ∏ r : Fin k, (if r = r₀ then X (t r) * W a (t r) else W a (t r))
            ≤ ∑ a ∈ S, (B ^ d) ^ (k - 1) * ∑ b ∈ S, X b * W a b :=
              Finset.sum_le_sum fun a _ ↦ hJk_prod a
          _ = (B ^ d) ^ (k - 1) * ∑ b ∈ S, X b * ∑ a ∈ S, W a b := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              exact congrArg _ (Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.mul_sum])
          _ ≤ (B ^ d) ^ (k - 1) * ∑ b ∈ S, X b * B ^ d := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hW_sum b) (hX b))
              (pow_nonneg (pow_nonneg hB0 d) _)
          _ = (B ^ d) ^ k * ∑ b ∈ S, X b := by
              rw [← Finset.sum_mul, mul_left_comm, ← pow_succ,
                show k - 1 + 1 = k by omega, mul_comm]
  calc ∑ j ∈ J, (∏ m : Fin (k + 1), X (j m) ^ (s m / q)) * ∏ r : Fin k, W (j 0) (j r.succ)
      ≤ ∑ j ∈ J, ∑ m : Fin (k + 1), (s m / q) * (X (j m) * ∏ r : Fin k, W (j 0) (j r.succ)) :=
        Finset.sum_le_sum fun j _ ↦ hgm j
    _ = ∑ m : Fin (k + 1), (s m / q) * ∑ j ∈ J, X (j m) * ∏ r : Fin k, W (j 0) (j r.succ) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum]
    _ ≤ ∑ m : Fin (k + 1), (s m / q) * ((B ^ d) ^ k * ∑ a ∈ S, X a) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hterm_le m)
          (div_nonneg (hs_nn m) hq.le)
    _ = (B ^ d) ^ k * ∑ a ∈ S, X a := by rw [← Finset.sum_mul, hsum_w, one_mul]

private lemma block_nikolskii_real_bound {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {inv_r : Fin d → ℝ} (hinv_pos : ∀ i, 0 < inv_r i) (hinv_le : ∀ i, inv_r i ≤ 1 / p)
    (j : Fin d → ℤ) (box_j : Finset (Fin d → ℤ))
    (hbox : ∀ i : Fin d, ∃ (a : ℤ) (N : ℕ), N + 1 ≤ 2 ^ (j i).natAbs ∧
      ∀ k ∈ box_j, k i ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ))) (c : (Fin d → ℤ) → ℂ) :
    (mixedELpNorm (fun i ↦ ENNReal.ofReal (inv_r i)⁻¹) (torusTrigPoly box_j c)).toReal ≤
      ((15 : ℝ) ^ d * ∏ i : Fin d, (2 : ℝ) ^ (((j i).natAbs : ℝ) * (1 / p - inv_r i))) *
        (eLpNorm (torusTrigPoly box_j c) (ENNReal.ofReal p) volume).toReal := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  let u : Fin d → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (inv_r i)⁻¹
  have hpu (i : Fin d) : ENNReal.ofReal p ≤ u i := ENNReal.ofReal_le_ofReal (by
    rw [← one_div, ← one_div_one_div p]; exact one_div_le_one_div_of_le (hinv_pos i) (hinv_le i))
  choose a N hN_pow hN_box using hbox
  have hnik' : mixedELpNorm u (torusTrigPoly box_j c) ≤
      (∏ i : Fin d, ENNReal.ofReal (15 * ((N i : ℝ) + 1) ^ (1 / p - inv_r i))) *
        eLpNorm (torusTrigPoly box_j c) (ENNReal.ofReal p) volume := by
    refine (mixedELpNorm_trigPoly_nikolskii_le hp1_enn ENNReal.ofReal_ne_top hpu a N box_j
      (fun k hk i ↦ hN_box i k hk) c).trans_eq ?_
    congr 2; ext i; rw [ENNReal.toReal_ofReal hp_pos.le,
      ENNReal.toReal_ofReal (inv_nonneg.2 (hinv_pos i).le), div_inv_eq_mul, one_mul]
  have hr_fin :
      (∏ i : Fin d, ENNReal.ofReal (15 * ((N i : ℝ) + 1) ^ (1 / p - inv_r i))) *
        eLpNorm (torusTrigPoly box_j c) (ENNReal.ofReal p) volume ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.prod_ne_top (s := Finset.univ) fun _ _ ↦ ENNReal.ofReal_ne_top)
      (continuous_eLpNorm_ne_top volume (continuous_torusTrigPoly box_j c) (ENNReal.ofReal p))
  have hto : (mixedELpNorm u (torusTrigPoly box_j c)).toReal ≤
      (∏ i : Fin d, 15 * ((N i : ℝ) + 1) ^ (1 / p - inv_r i)) *
        (eLpNorm (torusTrigPoly box_j c) (ENNReal.ofReal p) volume).toReal := by
    have h1 := ENNReal.toReal_mono hr_fin hnik'
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod] at h1
    exact h1.trans_eq (congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦
      ENNReal.toReal_ofReal (by positivity)))
  have hprod_le : (∏ i : Fin d, 15 * ((N i : ℝ) + 1) ^ (1 / p - inv_r i)) ≤
      (15 : ℝ) ^ d * ∏ i : Fin d, (2 : ℝ) ^ (((j i).natAbs : ℝ) * (1 / p - inv_r i)) := by
    calc ∏ i : Fin d, 15 * ((N i : ℝ) + 1) ^ (1 / p - inv_r i)
        ≤ ∏ i : Fin d, 15 * ((2 : ℝ) ^ (j i).natAbs) ^ (1 / p - inv_r i) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
          have hNi : (N i : ℝ) + 1 ≤ (2 : ℝ) ^ (j i).natAbs := by exact_mod_cast hN_pow i
          have hexp_nn : 0 ≤ 1 / p - inv_r i := sub_nonneg.2 (hinv_le i)
          gcongr
      _ = (15 : ℝ) ^ d * ∏ i : Fin d, (2 : ℝ) ^ (((j i).natAbs : ℝ) * (1 / p - inv_r i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by
            rw [← Real.rpow_natCast (2 : ℝ) (j i).natAbs, ← Real.rpow_mul zero_le_two])
  exact hto.trans (mul_le_mul_of_nonneg_right hprod_le ENNReal.toReal_nonneg)

private lemma eLpNorm_dyadicBlockSquareSum_real_le_two {d : ℕ} {p q : ℝ} (hp : 1 < p)
    (hpq : p < q) (hq2 : q ≤ 2) :
    ∃ C_real : ℝ, 0 < C_real ∧
      ∀ (S : Finset (Fin d → ℤ)) (box : (Fin d → ℤ) → Finset (Fin d → ℤ)),
        (∀ j ∈ S, ∀ i : Fin d, ∃ (a : ℤ) (N : ℕ), N + 1 ≤ 2 ^ (j i).natAbs ∧
          ∀ k ∈ box j, k i ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ))) →
        ∀ (c : (Fin d → ℤ) → ℂ),
          ∫ x : UnitAddTorus (Fin d), (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2) ≤
            C_real * ∑ j ∈ S,
              (eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume).toReal ^ q *
                (2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := hp_pos.trans hpq
  have hq0_enn : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  have hqp_mul : q * (1 / p - 1 / q) = q / p - 1 := by field_simp [hp_pos.ne', hq_pos.ne']
  refine ⟨(15 : ℝ) ^ (d * q), Real.rpow_pos_of_pos (by norm_num) _, fun S box hbox c ↦ ?_⟩
  have hLHS_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2)) volume :=
    cont_int ((continuous_sum S _ fun j _ ↦
      ((continuous_torusTrigPoly (box j) c).norm).pow 2).rpow_const fun _ ↦ Or.inr (by positivity))
  have hRHS_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ q) volume :=
    integrable_finsetSum S fun j _ ↦
      cont_int ((continuous_torusTrigPoly (box j) c).norm.rpow_const fun _ ↦ Or.inr hq_pos.le)
  have hpt (x : UnitAddTorus (Fin d)) :
      (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2) ≤
        ∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ q := by
    refine (rpow_sum_le_sum_rpow S (fun j ↦ ‖torusTrigPoly (box j) c x‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (α := q / 2) (by positivity) (by linarith)).trans_eq
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← Real.rpow_natCast ‖torusTrigPoly (box j) c x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; norm_num; ring
  have hterm_le (j : Fin d → ℤ) (hj : j ∈ S) :
      ∫ x : UnitAddTorus (Fin d), ‖torusTrigPoly (box j) c x‖ ^ q ≤
        (15 : ℝ) ^ (d * q) *
          ((eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume).toReal ^ q *
            (2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1))) := by
    have heLq := (eLpNorm_toReal_rpow_eq_integral
      (continuous_torusTrigPoly (box j) c).aestronglyMeasurable hq_pos
      (cont_int (μ := volume) ((continuous_torusTrigPoly (box j) c).norm.rpow_const
        fun _ ↦ Or.inr hq_pos.le))).symm
    have hnik := block_nikolskii_real_bound (d := d) hp.le (inv_r := fun _ ↦ 1 / q)
      (fun _ ↦ one_div_pos.2 hq_pos)
      (fun _ ↦ one_div_le_one_div_of_le hp_pos hpq.le) j (box j) (hbox j hj) c
    have hnik_q : (eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal q) volume).toReal ≤
        (15 : ℝ) ^ d * (2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (1 / p - 1 / q)) *
          (eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume).toReal := by
      rw [show (fun _ : Fin d ↦ ENNReal.ofReal (1 / q)⁻¹) = fun _ ↦ ENNReal.ofReal q from
          funext fun _ ↦ by rw [one_div, inv_inv],
        mixedELpNorm_const_eq_eLpNorm hq0_enn ENNReal.ofReal_ne_top
          (continuous_torusTrigPoly (box j) c).aestronglyMeasurable] at hnik
      refine hnik.trans_eq ?_; congr 2; rw [← Real.rpow_sum_of_pos zero_lt_two, Finset.sum_mul]
    rw [heLq]
    calc (eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal q) volume).toReal ^ q
        ≤ ((15 : ℝ) ^ d * (2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (1 / p - 1 / q)) *
            (eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume).toReal) ^ q :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hnik_q hq_pos.le
      _ = (15 : ℝ) ^ (d * q) *
            ((eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume).toReal ^ q *
              (2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1))) := by
          rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
            Real.mul_rpow (by positivity) (Real.rpow_nonneg zero_le_two _),
            ← Real.rpow_natCast (15 : ℝ) d, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul zero_le_two,
            show ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (1 / p - 1 / q)) * q =
              (∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1) by
              rw [mul_assoc, mul_comm _ q, hqp_mul]]; ring
  calc ∫ x : UnitAddTorus (Fin d), (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2)
      ≤ ∫ x : UnitAddTorus (Fin d), ∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ q :=
        integral_mono hLHS_int hRHS_int hpt
    _ = ∑ j ∈ S, ∫ x : UnitAddTorus (Fin d), ‖torusTrigPoly (box j) c x‖ ^ q :=
        integral_finsetSum S fun j _ ↦
          cont_int ((continuous_torusTrigPoly (box j) c).norm.rpow_const fun _ ↦ Or.inr hq_pos.le)
    _ ≤ ∑ j ∈ S, (15 : ℝ) ^ (d * q) *
          ((eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume).toReal ^ q *
            (2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1))) :=
        Finset.sum_le_sum hterm_le
    _ = (15 : ℝ) ^ (d * q) * ∑ j ∈ S,
          (eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume).toReal ^ q *
            (2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1)) := by rw [← Finset.mul_sum]

private lemma exists_balanced_exponents {k : ℕ} (hk : 1 ≤ k) {s : Fin (k + 1) → ℝ}
    (hs_pos : ∀ m, 0 < s m) {δ B : ℝ} (hδ_pos : 0 < δ) (hδ_bd : ∀ m, δ / s m ≤ B)
    (ν : Fin (k + 1) → ℝ) :
    ∃ ε : Fin (k + 1) → ℝ,
      (∀ m, |ε m| ≤ B) ∧ (∑ m : Fin (k + 1), s m * ε m = 0) ∧
      (δ / (k : ℝ)) * ∑ r : Fin k, |ν r.succ - ν 0| ≤ ∑ m : Fin (k + 1), s m * ν m * ε m := by
  classical
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨m_max, _, hm_max⟩ := Finset.univ.exists_max_image ν ⟨0, Finset.mem_univ _⟩
  obtain ⟨m_min, _, hm_min⟩ := Finset.univ.exists_min_image ν ⟨0, Finset.mem_univ _⟩
  let ε : Fin (k + 1) → ℝ := fun m ↦
    if m_max = m_min then 0 else if m = m_max then δ / s m else if m = m_min then -(δ / s m) else 0
  refine ⟨ε, fun m ↦ ?_, ?_, ?_⟩
  · have hB0 : 0 ≤ B := (div_pos hδ_pos (hs_pos m)).le.trans (hδ_bd m)
    dsimp only [ε]; split_ifs
    · simpa using hB0
    · rw [abs_of_pos (div_pos hδ_pos (hs_pos m))]; exact hδ_bd m
    · rw [abs_neg, abs_of_pos (div_pos hδ_pos (hs_pos m))]; exact hδ_bd m
    · simpa using hB0
  · dsimp only [ε]; by_cases heq : m_max = m_min
    · simp [heq]
    · have hne : m_min ≠ m_max := Ne.symm heq
      have hterm (m : Fin (k + 1)) : s m * (if m_max = m_min then 0 else if m = m_max then δ / s m
          else if m = m_min then -(δ / s m) else 0) =
          (if m = m_max then δ else 0) + (if m = m_min then -δ else 0) := by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
        by_cases h1 : m = m_max
        · subst h1; simp [hne.symm]; field_simp [(hs_pos _).ne']
        · by_cases h2 : m = m_min
          · subst h2; simp [h1]; field_simp [(hs_pos _).ne']
          · simp [h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  · have hdiff_le (r : Fin k) : |ν r.succ - ν 0| ≤ ν m_max - ν m_min := by
      rw [abs_le]; constructor <;> linarith [hm_min r.succ (Finset.mem_univ _),
        hm_max r.succ (Finset.mem_univ _), hm_min 0 (Finset.mem_univ _),
        hm_max 0 (Finset.mem_univ _)]
    have hsum_diff : (δ / (k : ℝ)) * ∑ r : Fin k, |ν r.succ - ν 0| ≤
        δ * (ν m_max - ν m_min) := by
      calc (δ / (k : ℝ)) * ∑ r : Fin k, |ν r.succ - ν 0|
          ≤ (δ / (k : ℝ)) * ∑ _r : Fin k, (ν m_max - ν m_min) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hdiff_le r)
              (div_nonneg hδ_pos.le hk_real.le)
        _ = δ * (ν m_max - ν m_min) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hk_real.ne']
    refine hsum_diff.trans_eq ?_; dsimp only [ε]; by_cases heq : m_max = m_min
    · simp [heq]
    · have hne : m_min ≠ m_max := Ne.symm heq
      have hterm (m : Fin (k + 1)) : s m * ν m * (if m_max = m_min then 0
          else if m = m_max then δ / s m else if m = m_min then -(δ / s m) else 0) =
          (if m = m_max then δ * ν m else 0) + (if m = m_min then -(δ * ν m) else 0) := by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
        by_cases h1 : m = m_max
        · subst h1; simp [hne.symm]; field_simp [(hs_pos _).ne']
        · by_cases h2 : m = m_min
          · subst h2; simp [h1]; field_simp [(hs_pos _).ne']
          · simp [h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

private lemma block_prod_integral_le {d k : ℕ} (hk : 1 ≤ k) {p q δ : ℝ} (hp : 1 < p)
    (hpq : p < q) {s : Fin (k + 1) → ℝ} (hs_pos : ∀ m, 0 < s m)
    (hs_sum : ∑ m : Fin (k + 1), s m = q) (hδ_pos : 0 < δ)
    (hδ_bd : ∀ m, δ / s m ≤ (1 / 2) * min (1 / q) (1 / p - 1 / q))
    (S : Finset (Fin d → ℤ)) (box : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (hbox : ∀ j ∈ S, ∀ i : Fin d, ∃ (a : ℤ) (N : ℕ), N + 1 ≤ 2 ^ (j i).natAbs ∧
      ∀ k' ∈ box j, k' i ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ)))
    (c : (Fin d → ℤ) → ℂ) (j : Fin (k + 1) → (Fin d → ℤ)) (hj : ∀ m, j m ∈ S) :
    ∫ x : UnitAddTorus (Fin d), ∏ m : Fin (k + 1), ‖torusTrigPoly (box (j m)) c x‖ ^ s m ≤
      (15 : ℝ) ^ (d * q) *
        ((∏ m : Fin (k + 1),
          ((eLpNorm (torusTrigPoly (box (j m)) c) (ENNReal.ofReal p) volume).toReal ^ q *
            (2 : ℝ) ^ ((∑ i : Fin d, ((j m i).natAbs : ℝ)) * (q / p - 1))) ^ (s m / q)) *
          ∏ r : Fin k, ∏ i : Fin d,
            (2 : ℝ) ^ (-(δ / (k : ℝ)) *
              |((j r.succ i).natAbs : ℝ) - ((j 0 i).natAbs : ℝ)|)) := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := hp_pos.trans hpq
  have hqp_mul : q * (1 / p - 1 / q) = q / p - 1 := by field_simp [hp_pos.ne', hq_pos.ne']
  let ν : Fin d → Fin (k + 1) → ℝ := fun i m ↦ ((j m i).natAbs : ℝ)
  choose ε hε_bd hε_sum hε_spread using fun i : Fin d ↦
    exists_balanced_exponents hk hs_pos hδ_pos hδ_bd (ν i)
  let inv_r : Fin (k + 1) → Fin d → ℝ := fun m i ↦ 1 / q + ε i m
  have hinv_pos (m : Fin (k + 1)) (i : Fin d) : 0 < inv_r m i := by
    have hbd := (abs_le.1 (hε_bd i m)).1
    have hmin := min_le_left (1 / q) (1 / p - 1 / q)
    dsimp [inv_r]; linarith [show 0 < 1 / q by positivity]
  have hinv_le_p (m : Fin (k + 1)) (i : Fin d) : inv_r m i ≤ 1 / p := by
    have hbd := (abs_le.1 (hε_bd i m)).2
    have hmin := min_le_right (1 / q) (1 / p - 1 / q)
    have hqp_nn : 0 ≤ 1 / p - 1 / q := sub_nonneg.2 (one_div_le_one_div_of_le hp_pos hpq.le)
    dsimp [inv_r]; linarith
  let u : Fin (k + 1) → Fin d → ℝ≥0∞ := fun m i ↦ ENNReal.ofReal (inv_r m i)⁻¹
  have hholder (i : Fin d) : ∑ m : Fin (k + 1), s m / (u m i).toReal = 1 := by
    have heq (m : Fin (k + 1)) : s m / (u m i).toReal = s m * (1 / q) + s m * ε i m := by
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (hinv_pos m i).le), div_inv_eq_mul]
      dsimp [inv_r]; ring
    rw [Finset.sum_congr rfl fun m _ ↦ heq m, Finset.sum_add_distrib, ← Finset.sum_mul,
      hs_sum, hε_sum i, add_zero, mul_one_div, div_self hq_pos.ne']
  have hhold_int := integral_prod_rpow_le_mixedELpNorm hs_pos
    (fun m i ↦ ENNReal.ofReal_pos.2 (inv_pos.2 (hinv_pos m i))) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    hholder (fun m x ↦ torusTrigPoly (box (j m)) c x) (fun _ ↦ continuous_torusTrigPoly _ _)
  have hnik_m (m : Fin (k + 1)) := block_nikolskii_real_bound hp.le (hinv_pos m) (hinv_le_p m) (j m)
    (box (j m)) (hbox (j m) (hj m)) c
  let Np : Fin (k + 1) → ℝ := fun m ↦
    (eLpNorm (torusTrigPoly (box (j m)) c) (ENNReal.ofReal p) volume).toReal
  have hprod_nik :
      ∏ m : Fin (k + 1), (mixedELpNorm (u m) (torusTrigPoly (box (j m)) c)).toReal ^ s m ≤
        (15 : ℝ) ^ (d * q) *
          (∏ m : Fin (k + 1), (∏ i : Fin d, (2 : ℝ) ^ (ν i m * (1 / p - inv_r m i))) ^ s m) *
          ∏ m : Fin (k + 1), Np m ^ s m := by
    refine (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin (k + 1))))
      (fun m _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
      fun m _ ↦ Real.rpow_le_rpow ENNReal.toReal_nonneg (hnik_m m) (hs_pos m).le).trans_eq ?_
    have hsplit1 (m : Fin (k + 1)) : (((15 : ℝ) ^ d *
        ∏ i : Fin d, (2 : ℝ) ^ (ν i m * (1 / p - inv_r m i))) * Np m) ^ s m =
        (((15 : ℝ) ^ d) ^ s m * (∏ i : Fin d, (2 : ℝ) ^ (ν i m * (1 / p - inv_r m i))) ^
          s m) * Np m ^ s m := by
      rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
        Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)]
    have h15m (m : Fin (k + 1)) : ((15 : ℝ) ^ d) ^ s m = (15 : ℝ) ^ ((d : ℝ) * s m) := by
      rw [← Real.rpow_natCast (15 : ℝ) d, ← Real.rpow_mul (by norm_num)]
    have h15 : ∏ m : Fin (k + 1), ((15 : ℝ) ^ d) ^ s m = (15 : ℝ) ^ (d * q) := by
      rw [Finset.prod_congr rfl fun m _ ↦ h15m m,
        ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 15), ← Finset.mul_sum, hs_sum]
    rw [Finset.prod_congr rfl fun m _ ↦ hsplit1 m, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, h15]
  have htwo_le :
      ∏ m : Fin (k + 1), (∏ i : Fin d, (2 : ℝ) ^ (ν i m * (1 / p - inv_r m i))) ^ s m ≤
        (∏ m : Fin (k + 1), ((2 : ℝ) ^ ((∑ i : Fin d, ν i m) * (q / p - 1))) ^ (s m / q)) *
          ∏ r : Fin k, ∏ i : Fin d, (2 : ℝ) ^ (-(δ / (k : ℝ)) * |ν i r.succ - ν i 0|) := by
    have hm_eqL (m : Fin (k + 1)) :
        (∏ i : Fin d, (2 : ℝ) ^ (ν i m * (1 / p - inv_r m i))) ^ s m =
          (2 : ℝ) ^ (∑ i : Fin d, (s m * ν i m * (1 / p - 1 / q) - s m * ν i m * ε i m)) := by
      rw [← Real.rpow_sum_of_pos zero_lt_two, ← Real.rpow_mul (by positivity), Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by dsimp only [inv_r]; ring)
    have hL_eq :
        ∏ m : Fin (k + 1), (∏ i : Fin d, (2 : ℝ) ^ (ν i m * (1 / p - inv_r m i))) ^ s m =
          (2 : ℝ) ^ (∑ i : Fin d, ∑ m : Fin (k + 1), s m * ν i m * (1 / p - 1 / q) -
            ∑ i : Fin d, ∑ m : Fin (k + 1), s m * ν i m * ε i m) := by
      rw [Finset.prod_congr rfl fun m _ ↦ hm_eqL m, ← Real.rpow_sum_of_pos zero_lt_two]
      congr 1; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_sub_distrib]
    have hm_eqR (m : Fin (k + 1)) :
        ((2 : ℝ) ^ ((∑ i : Fin d, ν i m) * (q / p - 1))) ^ (s m / q) =
          (2 : ℝ) ^ (∑ i : Fin d, s m * ν i m * (1 / p - 1 / q)) := by
      rw [← Real.rpow_mul zero_le_two, Finset.sum_mul, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
        rw [← hqp_mul]; field_simp [hq_pos.ne'])
    have hr_eq : (∏ r : Fin k, ∏ i : Fin d, (2 : ℝ) ^ (-(δ / (k : ℝ)) * |ν i r.succ - ν i 0|)) =
        (2 : ℝ) ^ (-∑ i : Fin d, (δ / (k : ℝ)) * ∑ r : Fin k, |ν i r.succ - ν i 0|) := by
      have hr1 (r : Fin k) : ∏ i : Fin d, (2 : ℝ) ^ (-(δ / (k : ℝ)) * |ν i r.succ - ν i 0|) =
          (2 : ℝ) ^ (∑ i : Fin d, -(δ / (k : ℝ)) * |ν i r.succ - ν i 0|) :=
        (Real.rpow_sum_of_pos zero_lt_two _ _).symm
      rw [Finset.prod_congr rfl fun r _ ↦ hr1 r, ← Real.rpow_sum_of_pos zero_lt_two]
      congr 1; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hR_eq :
        (∏ m : Fin (k + 1), ((2 : ℝ) ^ ((∑ i : Fin d, ν i m) * (q / p - 1))) ^ (s m / q)) *
          (∏ r : Fin k, ∏ i : Fin d, (2 : ℝ) ^ (-(δ / (k : ℝ)) * |ν i r.succ - ν i 0|)) =
          (2 : ℝ) ^ (∑ i : Fin d, ∑ m : Fin (k + 1), s m * ν i m * (1 / p - 1 / q) -
            ∑ i : Fin d, (δ / (k : ℝ)) * ∑ r : Fin k, |ν i r.succ - ν i 0|) := by
      rw [Finset.prod_congr rfl fun m _ ↦ hm_eqR m, ← Real.rpow_sum_of_pos zero_lt_two, hr_eq,
        ← Real.rpow_add zero_lt_two, ← sub_eq_add_neg]
      congr 2; rw [Finset.sum_comm]
    rw [hL_eq, hR_eq]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ hε_spread i) _)
  have hpow_comb :
      (∏ m : Fin (k + 1), ((2 : ℝ) ^ ((∑ i : Fin d, ν i m) * (q / p - 1))) ^ (s m / q)) *
        ∏ m : Fin (k + 1), Np m ^ s m =
        ∏ m : Fin (k + 1),
          (Np m ^ q * (2 : ℝ) ^ ((∑ i : Fin d, ν i m) * (q / p - 1))) ^ (s m / q) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity),
        ← Real.rpow_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hq_pos.ne', mul_comm]
  calc ∫ x : UnitAddTorus (Fin d), ∏ m : Fin (k + 1), ‖torusTrigPoly (box (j m)) c x‖ ^ s m
      ≤ ∏ m : Fin (k + 1), (mixedELpNorm (u m) (torusTrigPoly (box (j m)) c)).toReal ^ s m :=
        hhold_int
    _ ≤ (15 : ℝ) ^ (d * q) *
          (∏ m : Fin (k + 1), (∏ i : Fin d, (2 : ℝ) ^ (ν i m * (1 / p - inv_r m i))) ^ s m) *
          ∏ m : Fin (k + 1), Np m ^ s m := hprod_nik
    _ ≤ (15 : ℝ) ^ (d * q) *
          (((∏ m : Fin (k + 1), ((2 : ℝ) ^ ((∑ i : Fin d, ν i m) * (q / p - 1))) ^ (s m / q)) *
            ∏ r : Fin k, ∏ i : Fin d, (2 : ℝ) ^ (-(δ / (k : ℝ)) * |ν i r.succ - ν i 0|)) *
          ∏ m : Fin (k + 1), Np m ^ s m) := by rw [mul_assoc ((15 : ℝ) ^ (d * q))]; gcongr
    _ = (15 : ℝ) ^ (d * q) *
          ((∏ m : Fin (k + 1), (Np m ^ q * (2 : ℝ) ^ ((∑ i : Fin d, ν i m) * (q / p - 1))) ^
            (s m / q)) *
          ∏ r : Fin k, ∏ i : Fin d, (2 : ℝ) ^ (-(δ / (k : ℝ)) * |ν i r.succ - ν i 0|)) := by
        rw [← hpow_comb]; ring

private lemma eLpNorm_dyadicBlockSquareSum_real_gt_two {d : ℕ} {p q : ℝ} (hp : 1 < p)
    (hpq : p < q) (hq2 : 2 < q) :
    ∃ C_real : ℝ, 0 < C_real ∧
      ∀ (S : Finset (Fin d → ℤ)) (box : (Fin d → ℤ) → Finset (Fin d → ℤ)),
        (∀ j ∈ S, ∀ i : Fin d, ∃ (a : ℤ) (N : ℕ), N + 1 ≤ 2 ^ (j i).natAbs ∧
          ∀ k ∈ box j, k i ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ))) →
        ∀ (c : (Fin d → ℤ) → ℂ),
          ∫ x : UnitAddTorus (Fin d), (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2) ≤
            C_real * ∑ j ∈ S,
              (eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume).toReal ^ q *
                (2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1)) := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := hp_pos.trans hpq
  have hqp_sub : 0 < 1 / p - 1 / q := sub_pos.2 (one_div_lt_one_div_of_lt hp_pos hpq)
  let n_ceil : ℕ := Nat.ceil (q / 2)
  have hn_ge2 : 2 ≤ n_ceil := by
    have h1 : 1 < n_ceil := Nat.lt_ceil.2 (by exact_mod_cast (show 1 < q / 2 by linarith)); omega
  let k : ℕ := n_ceil - 1
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos
  have hk_succ : k + 1 = n_ceil := by dsimp [k]; omega
  have hk_lt_half : (k : ℝ) < q / 2 := by
    by_contra hle; push Not at hle; have : n_ceil ≤ k := Nat.ceil_le.2 hle; omega
  have hhalf_le_succ : q / 2 ≤ (k : ℝ) + 1 := by
    have : q / 2 ≤ (n_ceil : ℝ) := Nat.le_ceil _; rw [← hk_succ] at this; simpa using this
  let s : Fin (k + 1) → ℝ := fun m ↦ if m.val < k then 2 else q - 2 * (k : ℝ)
  have hs_pos (m : Fin (k + 1)) : 0 < s m := by dsimp [s]; split_ifs <;> linarith
  have hs_sum : ∑ m : Fin (k + 1), s m = q := by
    have h1 : ∑ i : Fin k, s i.castSucc = 2 * (k : ℝ) := by
      have hterm (i : Fin k) : s i.castSucc = 2 := ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : s (Fin.last k) = q - 2 * (k : ℝ) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl k)
    rw [Fin.sum_univ_castSucc, h1, h2]; ring
  let δ : ℝ := (1 / 2) * min 2 (q - 2 * (k : ℝ)) * min (1 / q) (1 / p - 1 / q)
  have hδ_pos : 0 < δ := by
    have h1 : 0 < min 2 (q - 2 * (k : ℝ)) := lt_min (by norm_num) (by linarith)
    have h2 : 0 < min (1 / q) (1 / p - 1 / q) := lt_min (by positivity) hqp_sub
    dsimp [δ]; positivity
  have hδ_bound (m : Fin (k + 1)) : δ / s m ≤ (1 / 2) * min (1 / q) (1 / p - 1 / q) := by
    have hmin_le : min 2 (q - 2 * (k : ℝ)) ≤ s m := by
      dsimp [s]; split_ifs; exacts [min_le_left _ _, min_le_right _ _]
    rw [div_le_iff₀ (hs_pos m)]; dsimp [δ]
    have h2 : 0 ≤ min (1 / q) (1 / p - 1 / q) := le_min (by positivity) hqp_sub.le; nlinarith
  let B : ℝ := 4 / (1 - (2 : ℝ) ^ (-(δ / (k : ℝ))))
  have hB_pos : 0 < B := div_pos (by norm_num) (sub_pos.2
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (div_pos hδ_pos hk_real))))
  refine ⟨(15 : ℝ) ^ (d * q) * (B ^ d) ^ k, mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (pow_pos (pow_pos hB_pos d) k), fun S box hbox c ↦ ?_⟩
  let J := Fintype.piFinset (fun _ : Fin (k + 1) ↦ S)
  let X : (Fin d → ℤ) → ℝ := fun a ↦
    (eLpNorm (torusTrigPoly (box a) c) (ENNReal.ofReal p) volume).toReal ^ q *
      (2 : ℝ) ^ ((∑ i : Fin d, ((a i).natAbs : ℝ)) * (q / p - 1))
  let w : ℤ → ℤ → ℝ := fun z₁ z₂ ↦
    (2 : ℝ) ^ (-(δ / (k : ℝ)) * |(z₁.natAbs : ℝ) - (z₂.natAbs : ℝ)|)
  have hpt_x (x : UnitAddTorus (Fin d)) :
      (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2) ≤
        ∑ j ∈ J, ∏ m : Fin (k + 1), ‖torusTrigPoly (box (j m)) c x‖ ^ s m := by
    set A_x : ℝ := ∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2
    have hA_nn : 0 ≤ A_x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hA_prod : A_x ^ (q / 2) = (∏ _i : Fin k, A_x) * A_x ^ ((q - 2 * (k : ℝ)) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast A_x k]
      rcases eq_or_lt_of_le hA_nn with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), zero_mul]
      · rw [← Real.rpow_add hpos]; congr 1; ring
    have hlast_le : A_x ^ ((q - 2 * (k : ℝ)) / 2) ≤
        ∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ (q - 2 * (k : ℝ)) := by
      refine (rpow_sum_le_sum_rpow S (fun j ↦ ‖torusTrigPoly (box j) c x‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (α := (q - 2 * (k : ℝ)) / 2) (by linarith)
        (by linarith)).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← Real.rpow_natCast ‖torusTrigPoly (box j) c x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; norm_num; ring
    have hprod_sum : (∏ m : Fin (k + 1), ∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ s m) =
        (∏ _i : Fin k, A_x) * ∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ (q - 2 * (k : ℝ)) := by
      rw [Fin.prod_univ_castSucc]; congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hsi : s i.castSucc = 2 := ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
        simp_rw [hsi]; norm_cast
      · have hsl : s (Fin.last k) = q - 2 * (k : ℝ) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl k)
        simp_rw [hsl]
    calc A_x ^ (q / 2) = (∏ _i : Fin k, A_x) * A_x ^ ((q - 2 * (k : ℝ)) / 2) := hA_prod
      _ ≤ (∏ _i : Fin k, A_x) * ∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ (q - 2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hlast_le (Finset.prod_nonneg fun _ _ ↦ hA_nn)
      _ = ∏ m : Fin (k + 1), ∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ s m := hprod_sum.symm
      _ = ∑ j ∈ J, ∏ m : Fin (k + 1), ‖torusTrigPoly (box (j m)) c x‖ ^ s m :=
          prod_sum_fin (fun _ ↦ S) (fun m a ↦ ‖torusTrigPoly (box a) c x‖ ^ s m)
  have hLHS_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2)) volume :=
    cont_int ((continuous_sum S _ fun j _ ↦
      ((continuous_torusTrigPoly (box j) c).norm).pow 2).rpow_const fun _ ↦ Or.inr (by positivity))
  have hterm_cont (j : Fin (k + 1) → (Fin d → ℤ)) : Continuous (fun x : UnitAddTorus (Fin d) ↦
      ∏ m : Fin (k + 1), ‖torusTrigPoly (box (j m)) c x‖ ^ s m) :=
    continuous_prod Finset.univ _ fun m _ ↦
      (continuous_torusTrigPoly (box (j m)) c).norm.rpow_const fun _ ↦ Or.inr (hs_pos m).le
  have hRHS_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ∑ j ∈ J, ∏ m : Fin (k + 1), ‖torusTrigPoly (box (j m)) c x‖ ^ s m) volume :=
    integrable_finsetSum J fun j _ ↦ cont_int (hterm_cont j)
  have hterm_J (j : Fin (k + 1) → (Fin d → ℤ)) (hj : j ∈ J) :
      ∫ x : UnitAddTorus (Fin d), ∏ m : Fin (k + 1), ‖torusTrigPoly (box (j m)) c x‖ ^ s m ≤
        (15 : ℝ) ^ (d * q) *
          ((∏ m : Fin (k + 1), X (j m) ^ (s m / q)) * ∏ r : Fin k, ∏ i : Fin d,
            w (j 0 i) (j r.succ i)) := by
    simpa only [X, w, abs_sub_comm] using
      block_prod_integral_le hk_pos hp hpq hs_pos hs_sum hδ_pos hδ_bound S box hbox c j
        (Fintype.mem_piFinset.1 hj)
  have hagg : ∑ j ∈ J, (∏ m : Fin (k + 1), X (j m) ^ (s m / q)) *
      ∏ r : Fin k, ∏ i : Fin d, w (j 0 i) (j r.succ i) ≤ (B ^ d) ^ k * ∑ a ∈ S, X a :=
    finset_sum_pi_symm_agg hk_pos S s (fun m ↦ (hs_pos m).le) hq_pos hs_sum X
      (fun _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity))
      w (fun _ _ ↦ by positivity) (fun z₁ z₂ ↦ by dsimp [w]; rw [abs_sub_comm]) hB_pos.le
      fun T z₂ ↦ finset_sum_two_neg_abs_sub_le (div_pos hδ_pos hk_real) T z₂.natAbs
  calc ∫ x : UnitAddTorus (Fin d), (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2)
      ≤ ∫ x : UnitAddTorus (Fin d), ∑ j ∈ J,
          ∏ m : Fin (k + 1), ‖torusTrigPoly (box (j m)) c x‖ ^ s m :=
        integral_mono hLHS_int hRHS_int hpt_x
    _ = ∑ j ∈ J, ∫ x : UnitAddTorus (Fin d),
          ∏ m : Fin (k + 1), ‖torusTrigPoly (box (j m)) c x‖ ^ s m :=
        integral_finsetSum J fun j _ ↦ cont_int (hterm_cont j)
    _ ≤ ∑ j ∈ J, (15 : ℝ) ^ (d * q) *
          ((∏ m : Fin (k + 1), X (j m) ^ (s m / q)) *
            ∏ r : Fin k, ∏ i : Fin d, w (j 0 i) (j r.succ i)) := Finset.sum_le_sum hterm_J
    _ = (15 : ℝ) ^ (d * q) * ∑ j ∈ J, (∏ m : Fin (k + 1), X (j m) ^ (s m / q)) *
          ∏ r : Fin k, ∏ i : Fin d, w (j 0 i) (j r.succ i) := by rw [← Finset.mul_sum]
    _ ≤ ((15 : ℝ) ^ (d * q) * (B ^ d) ^ k) * ∑ a ∈ S, X a := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hagg (by positivity)

/-- **Temlyakov hyperbolic dyadic block square-sum aggregation inequality** on
`UnitAddTorus (Fin d)`: for $1 < p < q < \infty$, there exists a constant $C = C(d, p, q) \in
(0, \infty)$ such that for any finite family of trigonometric polynomials
`g_j = torusTrigPoly (box j) c` whose $i$-th frequency projections lie in intervals of half-width
$N_i + 1 \le 2^{|j_i|}$,
$$\left\|\left(\sum_{j \in S} |g_j|^2\right)^{1/2}\right\|_{L^q(\mathbb{T}^d)}
  \le C \left(\sum_{j \in S} \|g_j\|_{L^p(\mathbb{T}^d)}^q
    2^{\left(\sum_i |j_i|\right)(q/p - 1)}\right)^{1/q}.$$ -/
theorem eLpNorm_dyadicBlockSquareSum_le_weightedSum {d : ℕ} {p q : ℝ} (hp : 1 < p)
    (hpq : p < q) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (S : Finset (Fin d → ℤ)) (box : (Fin d → ℤ) → Finset (Fin d → ℤ)),
        (∀ j ∈ S, ∀ i : Fin d, ∃ (a : ℤ) (N : ℕ), N + 1 ≤ 2 ^ (j i).natAbs ∧
          ∀ k ∈ box j, k i ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ))) →
        ∀ (c : (Fin d → ℤ) → ℂ),
          eLpNorm (fun x : UnitAddTorus (Fin d) ↦
            √(∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2)) (ENNReal.ofReal q) volume ≤
            C * (∑ j ∈ S,
              (eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume) ^ q *
                ENNReal.ofReal ((2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1)))) ^
              (1 / q) := by
  have ⟨C_real, hC_pos, hmain⟩ : ∃ C_real : ℝ, 0 < C_real ∧
      ∀ (S : Finset (Fin d → ℤ)) (box : (Fin d → ℤ) → Finset (Fin d → ℤ)),
        (∀ j ∈ S, ∀ i : Fin d, ∃ (a : ℤ) (N : ℕ), N + 1 ≤ 2 ^ (j i).natAbs ∧
          ∀ k ∈ box j, k i ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ))) →
        ∀ (c : (Fin d → ℤ) → ℂ),
          ∫ x : UnitAddTorus (Fin d), (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2) ≤
            C_real * ∑ j ∈ S,
              (eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume).toReal ^ q *
                (2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1)) := by
    by_cases hq2 : q ≤ 2
    · exact eLpNorm_dyadicBlockSquareSum_real_le_two hp hpq hq2
    · exact eLpNorm_dyadicBlockSquareSum_real_gt_two hp hpq (lt_of_not_ge hq2)
  have hq_pos : 0 < q := (zero_lt_one.trans hp).trans hpq
  refine ⟨ENNReal.ofReal (C_real ^ (1 / q)),
    ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hC_pos _), ENNReal.ofReal_ne_top,
    fun S box hbox c ↦ ?_⟩
  let F : UnitAddTorus (Fin d) → ℝ := fun x ↦ √(∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2)
  have hF_cont : Continuous F :=
    (continuous_sum S _ fun j _ ↦ ((continuous_torusTrigPoly (box j) c).norm).pow 2).sqrt
  have hF_rpow (x : UnitAddTorus (Fin d)) :
      ‖F x‖ ^ q = (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2) := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    congr 1; ring
  have hLHS : eLpNorm F (ENNReal.ofReal q) volume =
      ENNReal.ofReal ((∫ x : UnitAddTorus (Fin d),
        (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2)) ^ (1 / q)) := by
    have hr := eLpNorm_toReal_rpow_eq_integral hF_cont.aestronglyMeasurable hq_pos
      (cont_int (μ := volume) (hF_cont.norm.rpow_const fun _ ↦ Or.inr hq_pos.le))
    simp_rw [hF_rpow] at hr
    rw [← ENNReal.ofReal_toReal (continuous_eLpNorm_ne_top volume hF_cont (ENNReal.ofReal q))]
    congr 1
    calc (eLpNorm F (ENNReal.ofReal q) volume).toReal
        = ((eLpNorm F (ENNReal.ofReal q) volume).toReal ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      _ = (∫ x : UnitAddTorus (Fin d),
            (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2)) ^ (1 / q) := by rw [hr]
  let R_real : ℝ := ∑ j ∈ S,
    (eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume).toReal ^ q *
      (2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1))
  have hR_nn : 0 ≤ R_real := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity)
  have hRHS : (∑ j ∈ S,
      (eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume) ^ q *
        ENNReal.ofReal ((2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1)))) ^ (1 / q) =
      ENNReal.ofReal (R_real ^ (1 / q)) := by
    have hterm (j : Fin d → ℤ) :
        (eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume) ^ q *
          ENNReal.ofReal ((2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1))) =
        ENNReal.ofReal ((eLpNorm (torusTrigPoly (box j) c) (ENNReal.ofReal p) volume).toReal ^ q *
          (2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1))) := by
      nth_rw 1 [← ENNReal.ofReal_toReal
        (continuous_eLpNorm_ne_top volume (continuous_torusTrigPoly (box j) c) (ENNReal.ofReal p))]
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity)),
      ENNReal.ofReal_rpow_of_nonneg hR_nn (by positivity)]
  rw [hLHS, hRHS, ← ENNReal.ofReal_mul (Real.rpow_nonneg hC_pos.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (∫ x : UnitAddTorus (Fin d),
          (∑ j ∈ S, ‖torusTrigPoly (box j) c x‖ ^ 2) ^ (q / 2)) ^ (1 / q)
      ≤ (C_real * R_real) ^ (1 / q) :=
        Real.rpow_le_rpow
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
          (hmain S box hbox c) (by positivity)
    _ = C_real ^ (1 / q) * R_real ^ (1 / q) := Real.mul_rpow hC_pos.le hR_nn

end TemlyakovAggregation

end UnitAddTorus
