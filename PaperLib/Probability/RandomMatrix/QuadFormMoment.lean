module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.RandomMatrix.QuadraticForm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Fourth-Moment Bounds for Sums and Sesquilinear Quadratic Forms

This module establishes the fourth-moment inequality for finite sums of mutually independent
centered `L⁴` complex random variables and the deterministic Frobenius-norm fourth-moment
Hanson–Wright inequality for centered `L⁸` random vectors (Wagner–Couillet–Debbah–Slock 2012,
Lemma 4; Bai–Silverstein fourth-moment bound).

## Main declarations

* `ProbabilityTheory.integral_norm_finsetSum_pow_four_le_of_indepFun`: fourth-moment bound for
  finite sums of mutually independent centered `L⁴` complex random variables.
* `ProbabilityTheory.integral_norm_star_dotProduct_mulVec_sub_trace_pow_four_le`: deterministic
  Frobenius fourth-moment Hanson–Wright inequality for centered `L⁸` independent vectors.

## References

* Zehua Li, Raviraj Adve, Israfil Bahceci, Yahia Ahmed, *Scalable Distortion-Aware Clustering
  for Fronthaul-Limited Cell-Free MIMO Networks*, arXiv:2610.04776 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate ENNReal

namespace ProbabilityTheory

/-! ### Fourth-moment bound for sums of independent centered complex variables -/

section FourthMomentSum

private lemma memLp_two_mul_of_memLp_four {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedRing 𝕜]
    {P : Measure Ω} {f g : Ω → 𝕜} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact hf.fun_mul hg

private lemma memLp_four_mul_of_memLp_eight {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedRing 𝕜]
    {P : Measure Ω} {f g : Ω → 𝕜} (hf : MemLp f 8 P) (hg : MemLp g 8 P) :
    MemLp (fun ω ↦ f ω * g ω) 4 P := by
  let : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact hf.fun_mul hg

private lemma integrable_norm_pow_four_of_memLp_four {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 4) P := by
  have hsq : MemLp (fun ω ↦ ‖f ω‖ ^ 2) 2 P := by
    simpa only [sq] using memLp_two_mul_of_memLp_four hf.norm hf.norm
  exact ((memLp_two_iff_integrable_sq_norm hsq.aestronglyMeasurable).1 hsq).congr
    (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring)

private lemma memLp_four_sq_norm_of_memLp_eight {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 8 P) :
    MemLp (fun ω ↦ ‖f ω‖ ^ 2) 4 P := by
  simpa only [sq] using memLp_four_mul_of_memLp_eight hf.norm hf.norm

private lemma integrable_norm_pow_eight_of_memLp_eight {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 8 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 8) P := by
  have h4 := integrable_norm_pow_four_of_memLp_four (memLp_four_sq_norm_of_memLp_eight hf)
  exact h4.congr (.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]; ring)

private lemma not_mem_of_not_pairings {α : Type*} [DecidableEq α] {a b c e : α}
    (h : ¬ ((a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c))) :
    a ∉ ({b, c, e} : Finset α) ∨ b ∉ ({a, c, e} : Finset α) ∨
      c ∉ ({a, b, e} : Finset α) ∨ e ∉ ({a, b, c} : Finset α) := by
  by_contra h'
  push Not at h'
  simp only [Finset.mem_insert, Finset.mem_singleton] at h'
  rcases h' with ⟨ha, hb, hc, he⟩
  rcases ha with rfl | rfl | rfl
  · rcases hc with rfl | rfl | rfl <;> simp_all
  · rcases hb with rfl | rfl | rfl <;> simp_all
  · rcases hb with rfl | rfl | rfl <;> simp_all

private lemma integral_four_factor_eq_zero {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : α → Ω → ℂ} (hindep : iIndepFun Y P)
    (hY_meas : ∀ a, AEMeasurable (Y a) P) (hmean : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (a b c e : α) (hnot : ¬ ((a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c))) :
    ∫ ω, star (Y a ω) * Y b ω * star (Y c ω) * Y e ω ∂P = 0 := by
  classical
  have hcase : ∀ (S : Finset α) (t : α), t ∉ S →
      ∀ (g : (S → ℂ) → ℂ), Measurable g → ∀ (f : ℂ → ℂ), Measurable f →
      ∫ ω, f (Y t ω) ∂P = 0 →
      ∫ ω, g (fun k : S ↦ Y k.val ω) * f (Y t ω) ∂P = 0 := by
    intro S t ht g hg f hf hf0
    have hf_proj : Measurable (fun u : ({t} : Finset α) → ℂ ↦
        f (u ⟨t, Finset.mem_singleton_self t⟩)) := hf.comp (measurable_pi_apply _)
    have hind : IndepFun (fun ω ↦ g (fun k : S ↦ Y k.val ω)) (fun ω ↦ f (Y t ω)) P :=
      (hindep.indepFun_finset₀ S {t} (Finset.disjoint_singleton_right.mpr ht) hY_meas).comp
        hg hf_proj
    rw [hind.integral_fun_mul_eq_mul_integral
      (hg.aestronglyMeasurable.comp_aemeasurable (aemeasurable_pi_iff.2 fun k ↦ hY_meas k.val))
      (hf.aestronglyMeasurable.comp_aemeasurable (hY_meas t)), hf0, mul_zero]
  have hstar_zero (t : α) : ∫ ω, star (Y t ω) ∂P = 0 := by
    simp_rw [RCLike.star_def, integral_conj, hmean t, map_zero]
  rcases not_mem_of_not_pairings hnot with ha' | hb' | hc' | he'
  · let g : (({b, c, e} : Finset α) → ℂ) → ℂ := fun u ↦
      u ⟨b, by simp⟩ * star (u ⟨c, by simp⟩) * u ⟨e, by simp⟩
    rw [show (fun ω ↦ star (Y a ω) * Y b ω * star (Y c ω) * Y e ω) =
        fun ω ↦ g (fun k : ({b, c, e} : Finset α) ↦ Y k.val ω) * star (Y a ω) from
      funext fun ω ↦ by dsimp only [g]; ring]
    exact hcase {b, c, e} a ha' g (by dsimp only [g]; fun_prop) star
      continuous_star.measurable (hstar_zero a)
  · let g : (({a, c, e} : Finset α) → ℂ) → ℂ := fun u ↦
      star (u ⟨a, by simp⟩) * star (u ⟨c, by simp⟩) * u ⟨e, by simp⟩
    rw [show (fun ω ↦ star (Y a ω) * Y b ω * star (Y c ω) * Y e ω) =
        fun ω ↦ g (fun k : ({a, c, e} : Finset α) ↦ Y k.val ω) * id (Y b ω) from
      funext fun ω ↦ by dsimp only [g, id_eq]; ring]
    exact hcase {a, c, e} b hb' g (by dsimp only [g]; fun_prop) id measurable_id (hmean b)
  · let g : (({a, b, e} : Finset α) → ℂ) → ℂ := fun u ↦
      star (u ⟨a, by simp⟩) * u ⟨b, by simp⟩ * u ⟨e, by simp⟩
    rw [show (fun ω ↦ star (Y a ω) * Y b ω * star (Y c ω) * Y e ω) =
        fun ω ↦ g (fun k : ({a, b, e} : Finset α) ↦ Y k.val ω) * star (Y c ω) from
      funext fun ω ↦ by dsimp only [g]; ring]
    exact hcase {a, b, e} c hc' g (by dsimp only [g]; fun_prop) star
      continuous_star.measurable (hstar_zero c)
  · let g : (({a, b, c} : Finset α) → ℂ) → ℂ := fun u ↦
      star (u ⟨a, by simp⟩) * u ⟨b, by simp⟩ * star (u ⟨c, by simp⟩)
    rw [show (fun ω ↦ star (Y a ω) * Y b ω * star (Y c ω) * Y e ω) =
        fun ω ↦ g (fun k : ({a, b, c} : Finset α) ↦ Y k.val ω) * id (Y e ω) from
      funext fun ω ↦ by dsimp only [g, id_eq]]
    exact hcase {a, b, c} e he' g (by dsimp only [g]; fun_prop) id measurable_id (hmean e)

private lemma iIndepFun_ite_mem {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset α) {Y : α → Ω → ℂ}
    (hindep : iIndepFun Y P) :
    iIndepFun (fun a ω ↦ if a ∈ s then Y a ω else 0) P := by
  let Y' : α → Ω → ℂ := fun a ω ↦ if a ∈ s then Y a ω else 0
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun t S hS ↦ ?_
  let t1 := t.filter (· ∈ s)
  let t2 := t.filter (· ∉ s)
  have hdisj : Disjoint t1 t2 := Finset.disjoint_left.mpr fun a h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : t = t1 ∪ t2 := (Finset.filter_union_filter_not_eq (· ∈ s) t).symm
  have hset (a : α) (ha : a ∈ t2) : Y' a ⁻¹' S a = ∅ ∨ Y' a ⁻¹' S a = Set.univ := by
    have ha' : a ∉ s := (Finset.mem_filter.mp ha).2
    simp only [Y', ha', ↓reduceIte]
    by_cases h0 : (0 : ℂ) ∈ S a
    · exact Or.inr (Set.ext fun _ ↦ by simp [h0])
    · exact Or.inl (Set.ext fun _ ↦ by simp [h0])
  by_cases h_empty : ∃ a ∈ t2, Y' a ⁻¹' S a = ∅
  · rcases h_empty with ⟨a, ha, ha_empty⟩
    have hinter : (⋂ i ∈ t, Y' i ⁻¹' S i) = ∅ := Set.eq_empty_of_subset_empty
      (fun ω hω ↦ by
        have := Set.mem_iInter₂.mp hω a (Finset.mem_filter.mp ha).1
        rw [ha_empty] at this; exact this)
    rw [hinter, measure_empty, Finset.prod_eq_zero (Finset.mem_filter.mp ha).1
      (by rw [ha_empty, measure_empty])]
  · push Not at h_empty
    have ht2_univ : ∀ a ∈ t2, Y' a ⁻¹' S a = Set.univ := fun a ha ↦
      (hset a ha).resolve_left (h_empty a ha).ne_empty
    have hinter : (⋂ i ∈ t, Y' i ⁻¹' S i) = ⋂ i ∈ t1, Y i ⁻¹' S i := by
      ext ω; simp only [Set.mem_iInter]
      constructor
      · intro h i hi
        have his : i ∈ s := (Finset.mem_filter.mp hi).2
        simpa [Y', his] using h i (Finset.mem_filter.mp hi).1
      · intro h i hi
        by_cases his : i ∈ s
        · simpa [Y', his] using h i (Finset.mem_filter.mpr ⟨hi, his⟩)
        · have : ω ∈ Y' i ⁻¹' S i := by
            rw [ht2_univ i (Finset.mem_filter.mpr ⟨hi, his⟩)]; trivial
          exact this
    rw [hinter, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep t1
      (fun i hi ↦ hS i (Finset.mem_filter.mp hi).1), hunion, Finset.prod_union hdisj]
    have hp1 : ∏ x ∈ t1, P (Y x ⁻¹' S x) = ∏ x ∈ t1, P (Y' x ⁻¹' S x) :=
      Finset.prod_congr rfl fun x hx ↦ by simp [Y', (Finset.mem_filter.mp hx).2]
    have hp2 : ∏ x ∈ t2, P (Y' x ⁻¹' S x) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by rw [ht2_univ x hx, measure_univ]
    rw [hp1, hp2, mul_one]

private lemma integral_four_term_re_le {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset α} {Y : α → Ω → ℂ}
    (hindep : iIndepFun Y P) (hmem : ∀ a ∈ s, MemLp (Y a) 4 P)
    (hmean : ∀ a ∈ s, ∫ ω, Y a ω ∂P = 0) (a b c e : α) (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) :
    let Y' : α → Ω → ℂ := fun k ω ↦ if k ∈ s then Y k ω else 0
    let F : α → ℝ := fun k ↦ ∫ ω, ‖Y k ω‖ ^ 2 ∂P
    (∫ ω, star (Y' a ω) * Y' b ω * star (Y' c ω) * Y' e ω ∂P).re ≤
      (if a = b ∧ b = c ∧ c = e then ∫ ω, ‖Y a ω‖ ^ 4 ∂P else 0) +
      (if a = b ∧ c = e ∧ a ≠ c then F a * F c else 0) +
      (if a = c ∧ b = e ∧ a ≠ b then F a * F b else 0) +
      (if a = e ∧ b = c ∧ a ≠ b then F a * F b else 0) := by
  intro Y' F
  have hindep' : iIndepFun Y' P := iIndepFun_ite_mem s hindep
  have hmem' (k : α) : MemLp (Y' k) 4 P := by
    by_cases hk : k ∈ s
    · simpa [Y', hk] using hmem k hk
    · simp only [Y', hk, ↓reduceIte]; exact memLp_const 0
  have hmean' (k : α) : ∫ ω, Y' k ω ∂P = 0 := by
    by_cases hk : k ∈ s
    · simp only [Y', hk, ↓reduceIte, hmean k hk]
    · simp [Y', hk]
  have hY'_meas (k : α) : AEMeasurable (Y' k) P := (hmem' k).aestronglyMeasurable.aemeasurable
  have hconj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [RCLike.star_def, RCLike.conj_mul]; exact Complex.ofReal_pow ‖z‖ 2
  have hF_nn (k : α) : 0 ≤ F k := integral_nonneg fun _ ↦ sq_nonneg _
  have h_diag4 (x : α) (hx : x ∈ s) :
      ∫ ω, star (Y' x ω) * Y' x ω * star (Y' x ω) * Y' x ω ∂P =
        ((∫ ω, ‖Y x ω‖ ^ 4 ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [Y', hx, ↓reduceIte]
    rw [show star (Y x ω) * Y x ω * star (Y x ω) * Y x ω =
        (star (Y x ω) * Y x ω) * (star (Y x ω) * Y x ω) by ring, ← hconj]
    push_cast; ring
  have h_indep2 (x y : α) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
      ∫ ω, ‖Y x ω‖ ^ 2 * ‖Y y ω‖ ^ 2 ∂P = F x * F y := by
    have h2x : MemLp (fun ω ↦ ‖Y x ω‖ ^ 2) 2 P := by
      simpa only [sq] using memLp_two_mul_of_memLp_four (hmem x hx).norm (hmem x hx).norm
    have h2y : MemLp (fun ω ↦ ‖Y y ω‖ ^ 2) 2 P := by
      simpa only [sq] using memLp_two_mul_of_memLp_four (hmem y hy).norm (hmem y hy).norm
    exact ((hindep.indepFun hxy).comp (continuous_norm.measurable.pow_const 2)
      (continuous_norm.measurable.pow_const 2)).integral_fun_mul_eq_mul_integral
      h2x.aestronglyMeasurable h2y.aestronglyMeasurable
  by_cases hp : (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c)
  · have hle_norm :
        (∫ ω, star (Y' a ω) * Y' b ω * star (Y' c ω) * Y' e ω ∂P).re ≤
          ‖∫ ω, star (Y' a ω) * Y' b ω * star (Y' c ω) * Y' e ω ∂P‖ := Complex.re_le_norm _
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hac : a = c
      · subst hac
        simp only [true_and, ↓reduceIte, ne_eq, not_true_eq_false, and_false, add_zero]
        rw [h_diag4 a ha, Complex.ofReal_re]
      · have h_eq : ∫ ω, star (Y' a ω) * Y' a ω * star (Y' c ω) * Y' c ω ∂P =
            ((F a * F c : ℝ) : ℂ) := by
          rw [← h_indep2 a c ha hc hac, ← integral_complex_ofReal]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          simp only [Y', ha, hc, ↓reduceIte]
          rw [show star (Y a ω) * Y a ω * star (Y c ω) * Y c ω =
              (star (Y a ω) * Y a ω) * (star (Y c ω) * Y c ω) by ring, ← hconj, ← hconj]
          push_cast; rfl
        rw [h_eq, Complex.ofReal_re]
        simp only [true_and, hac, false_and, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
          not_true_eq_false, zero_add, add_zero, le_refl]
    · by_cases hab : a = b
      · subst hab
        simp only [true_and, ↓reduceIte, ne_eq, not_true_eq_false, and_false, add_zero]
        rw [h_diag4 a ha, Complex.ofReal_re]
      · have h2a : MemLp (fun ω ↦ star (Y a ω) ^ 2) 2 P :=
          (memLp_two_mul_of_memLp_four (hmem a ha).star (hmem a ha).star).ae_eq
            (.of_forall fun _ ↦ (sq _).symm)
        have h2b : MemLp (fun ω ↦ Y b ω ^ 2) 2 P :=
          (memLp_two_mul_of_memLp_four (hmem b hb) (hmem b hb)).ae_eq
            (.of_forall fun _ ↦ (sq _).symm)
        have hind_ab : IndepFun (fun ω ↦ star (Y a ω) ^ 2) (fun ω ↦ Y b ω ^ 2) P :=
          (hindep.indepFun hab).comp (continuous_star.measurable.pow_const 2)
            (measurable_id.pow_const 2)
        have h_eq : ∫ ω, star (Y' a ω) * Y' b ω * star (Y' a ω) * Y' b ω ∂P =
            (∫ ω, star (Y a ω) ^ 2 ∂P) * (∫ ω, Y b ω ^ 2 ∂P) := by
          rw [← hind_ab.integral_fun_mul_eq_mul_integral h2a.aestronglyMeasurable
            h2b.aestronglyMeasurable]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          simp only [Y', ha, hb, ↓reduceIte]; ring
        have ha_n : ‖∫ ω, star (Y a ω) ^ 2 ∂P‖ ≤ F a :=
          (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae (.of_forall fun ω ↦ by
            simp [norm_pow])
        have hb_n : ‖∫ ω, Y b ω ^ 2 ∂P‖ ≤ F b :=
          (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae (.of_forall fun ω ↦ by
            simp [norm_pow])
        have hle : (∫ ω, star (Y' a ω) * Y' b ω * star (Y' a ω) * Y' b ω ∂P).re ≤ F a * F b := by
          refine hle_norm.trans ?_
          rw [h_eq, norm_mul]
          exact mul_le_mul ha_n hb_n (norm_nonneg _) (hF_nn a)
        have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, false_and, ↓reduceIte, ne_eq, not_false_eq_true,
          and_self, zero_add, add_zero]
        exact hle
    · by_cases hab : a = b
      · subst hab
        simp only [true_and, ↓reduceIte, ne_eq, not_true_eq_false, and_false, add_zero]
        rw [h_diag4 a ha, Complex.ofReal_re]
      · have h_eq : ∫ ω, star (Y' a ω) * Y' b ω * star (Y' b ω) * Y' a ω ∂P =
            ((F a * F b : ℝ) : ℂ) := by
          rw [← h_indep2 a b ha hb hab, ← integral_complex_ofReal]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          simp only [Y', ha, hb, ↓reduceIte]
          rw [show star (Y a ω) * Y b ω * star (Y b ω) * Y a ω =
              (star (Y a ω) * Y a ω) * (star (Y b ω) * Y b ω) by ring, ← hconj, ← hconj]
          push_cast; rfl
        rw [h_eq, Complex.ofReal_re]
        have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, false_and, ↓reduceIte, ne_eq, not_false_eq_true,
          and_self, zero_add, le_refl]
  · rw [integral_four_factor_eq_zero hindep' hY'_meas hmean' a b c e hp, Complex.zero_re]
    positivity

private lemma sum_pairing_indicators_le {α : Type*} [DecidableEq α] (s : Finset α)
    (G F : α → ℝ) (hF_nn : ∀ a, 0 ≤ F a) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s,
      ((if a = b ∧ b = c ∧ c = e then G a else 0) +
      (if a = b ∧ c = e ∧ a ≠ c then F a * F c else 0) +
      (if a = c ∧ b = e ∧ a ≠ b then F a * F b else 0) +
      (if a = e ∧ b = c ∧ a ≠ b then F a * F b else 0)) ≤
      (∑ a ∈ s, G a) + 3 * (∑ a ∈ s, F a) ^ 2 := by
  have h1 : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s,
      if a = b ∧ b = c ∧ c = e then G a else 0) = ∑ a ∈ s, G a := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_eq_single a _ (fun h ↦ absurd ha h),
      Finset.sum_eq_single a _ (fun h ↦ absurd ha h),
      Finset.sum_eq_single a _ (fun h ↦ absurd ha h)]
    · simp
    · intro e _ hea; simp [hea.symm]
    · intro c _ hca; simp [hca.symm]
    · intro b _ hba; simp [hba.symm]
  have h2 : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s,
      if a = b ∧ c = e ∧ a ≠ c then F a * F c else 0) ≤ (∑ a ∈ s, F a) ^ 2 := by
    calc (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s,
          if a = b ∧ c = e ∧ a ≠ c then F a * F c else 0)
        ≤ ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s, if a = b ∧ c = e then F a * F c else 0 := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
          have hnn := mul_nonneg (hF_nn a) (hF_nn c)
          split_ifs <;> first | linarith | tauto
      _ = (∑ a ∈ s, F a) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.sum_eq_single a _ (fun h ↦ absurd ha h), Finset.mul_sum]
          · refine Finset.sum_congr rfl fun c hc ↦ ?_
            rw [Finset.sum_eq_single c _ (fun h ↦ absurd hc h)]
            · simp
            · intro e _ hec; simp [hec.symm]
          · intro b _ hba; simp [hba.symm]
  have h3 : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s,
      if a = c ∧ b = e ∧ a ≠ b then F a * F b else 0) ≤ (∑ a ∈ s, F a) ^ 2 := by
    calc (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s,
          if a = c ∧ b = e ∧ a ≠ b then F a * F b else 0)
        ≤ ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s, if a = c ∧ b = e then F a * F b else 0 := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
          have hnn := mul_nonneg (hF_nn a) (hF_nn b)
          split_ifs <;> first | linarith | tauto
      _ = (∑ a ∈ s, F a) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          rw [Finset.sum_eq_single a _ (fun h ↦ absurd ha h),
            Finset.sum_eq_single b _ (fun h ↦ absurd hb h)]
          · simp
          · intro e _ heb; simp [heb.symm]
          · intro c _ hca; simp [hca.symm]
  have h4 : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s,
      if a = e ∧ b = c ∧ a ≠ b then F a * F b else 0) ≤ (∑ a ∈ s, F a) ^ 2 := by
    calc (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s,
          if a = e ∧ b = c ∧ a ≠ b then F a * F b else 0)
        ≤ ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s, if a = e ∧ b = c then F a * F b else 0 := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
          have hnn := mul_nonneg (hF_nn a) (hF_nn b)
          split_ifs <;> first | linarith | tauto
      _ = (∑ a ∈ s, F a) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          rw [Finset.sum_eq_single b _ (fun h ↦ absurd hb h),
            Finset.sum_eq_single a _ (fun h ↦ absurd ha h)]
          · simp
          · intro e _ hea; simp [hea.symm]
          · intro c _ hcb; simp [hcb.symm]
  simp only [Finset.sum_add_distrib]
  linarith [h1, h2, h3, h4]

/-- **Fourth-moment bound for sums of mutually independent centered `L⁴` variables.** If
`(Y a)_{a ∈ s}` are mutually independent, centered, and in `L⁴(P)`, then
`∫ ω, ‖∑ a ∈ s, Y a ω‖ ^ 4 ∂P ≤`
`(∑ a ∈ s, ∫ ω, ‖Y a ω‖ ^ 4 ∂P) + 3 * (∑ a ∈ s, ∫ ω, ‖Y a ω‖ ^ 2 ∂P) ^ 2`. -/
theorem integral_norm_finsetSum_pow_four_le_of_indepFun {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset α} {Y : α → Ω → ℂ}
    (hindep : iIndepFun Y P) (hmem : ∀ a ∈ s, MemLp (Y a) 4 P)
    (hmean : ∀ a ∈ s, ∫ ω, Y a ω ∂P = 0) :
    ∫ ω, ‖∑ a ∈ s, Y a ω‖ ^ 4 ∂P ≤
      (∑ a ∈ s, ∫ ω, ‖Y a ω‖ ^ 4 ∂P) + 3 * (∑ a ∈ s, ∫ ω, ‖Y a ω‖ ^ 2 ∂P) ^ 2 := by
  classical
  let Y' : α → Ω → ℂ := fun a ω ↦ if a ∈ s then Y a ω else 0
  have hmem' (a : α) : MemLp (Y' a) 4 P := by
    by_cases ha : a ∈ s
    · simpa [Y', ha] using hmem a ha
    · simp only [Y', ha, ↓reduceIte]; exact memLp_const 0
  have hconj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [RCLike.star_def, RCLike.conj_mul]; exact Complex.ofReal_pow ‖z‖ 2
  let g : α → α → α → α → Ω → ℂ := fun a b c e ω ↦
    star (Y' a ω) * Y' b ω * star (Y' c ω) * Y' e ω
  have hg_int (a b c e : α) : Integrable (g a b c e) P := by
    have h1 := memLp_two_mul_of_memLp_four (hmem' a).star (hmem' b)
    have h2 := memLp_two_mul_of_memLp_four (hmem' c).star (hmem' e)
    exact (h1.integrable_mul h2).congr (.of_forall fun ω ↦ by
      dsimp only [g, Pi.mul_apply, Pi.star_apply]; ring)
  have hsum_eq (ω : Ω) :
      ((‖∑ a ∈ s, Y a ω‖ ^ 4 : ℝ) : ℂ) =
        ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s, g a b c e ω := by
    have hY_eq : (∑ a ∈ s, Y a ω) = ∑ a ∈ s, Y' a ω :=
      Finset.sum_congr rfl fun a ha ↦ by simp [Y', ha]
    rw [hY_eq, show ((‖∑ a ∈ s, Y' a ω‖ ^ 4 : ℝ) : ℂ) =
        ((‖∑ a ∈ s, Y' a ω‖ ^ 2 : ℝ) : ℂ) * ((‖∑ a ∈ s, Y' a ω‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring]
    have hsq : ((‖∑ a ∈ s, Y' a ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ s, ∑ b ∈ s, star (Y' a ω) * Y' b ω := by
      rw [hconj, star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hsq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by dsimp only [g]; ring
  have h_re :
      ∫ ω, ‖∑ a ∈ s, Y a ω‖ ^ 4 ∂P =
        ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s, (∫ ω, g a b c e ω ∂P).re := by
    apply Complex.ofReal_injective
    have hint_4 : Integrable (fun ω ↦ ((‖∑ a ∈ s, Y a ω‖ ^ 4 : ℝ) : ℂ)) P := by
      have hL4 : MemLp (fun ω ↦ ∑ a ∈ s, Y a ω) 4 P :=
        (memLp_finsetSum' s fun a ha ↦ hmem a ha).ae_eq
          (.of_forall fun ω ↦ by simp only [Finset.sum_apply])
      exact (integrable_norm_pow_four_of_memLp_four hL4).ofReal
    rw [← integral_complex_ofReal]
    have h_c := integral_congr_ae (ae_of_all P hsum_eq)
    rw [h_c, integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
        integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hg_int _ _ _ _]
    have h_sum_c : (∑ a ∈ s, ∫ ω, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s, g a b c e ω ∂P) =
        ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s, ∫ ω, g a b c e ω ∂P := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
          integrable_finsetSum _ fun _ _ ↦ hg_int _ _ _ _]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hg_int _ _ _ _]
      exact Finset.sum_congr rfl fun c _ ↦ integral_finsetSum _ fun _ _ ↦ hg_int _ _ _ _
    rw [h_sum_c]
    have hzero : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s, ∫ ω, g a b c e ω ∂P).im = 0 := by
      rw [← h_sum_c, ← integral_finsetSum _ fun _ _ ↦
          integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
          integrable_finsetSum _ fun _ _ ↦ hg_int _ _ _ _, ← h_c, integral_complex_ofReal]
      exact Complex.ofReal_im _
    apply Complex.ext <;> simp [Complex.re_sum, hzero]
  rw [h_re]
  let F : α → ℝ := fun a ↦ ∫ ω, ‖Y a ω‖ ^ 2 ∂P
  have hF_nn (a : α) : 0 ≤ F a := integral_nonneg fun _ ↦ sq_nonneg _
  have hle_sum :
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s, (∫ ω, g a b c e ω ∂P).re ≤
        ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s,
          ((if a = b ∧ b = c ∧ c = e then ∫ ω, ‖Y a ω‖ ^ 4 ∂P else 0) +
          (if a = b ∧ c = e ∧ a ≠ c then F a * F c else 0) +
          (if a = c ∧ b = e ∧ a ≠ b then F a * F b else 0) +
          (if a = e ∧ b = c ∧ a ≠ b then F a * F b else 0)) :=
    Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦
      Finset.sum_le_sum fun c hc ↦ Finset.sum_le_sum fun e _ ↦
        integral_four_term_re_le hindep hmem hmean a b c e ha hb hc
  exact hle_sum.trans (sum_pairing_indicators_le s (fun a ↦ ∫ ω, ‖Y a ω‖ ^ 4 ∂P) F hF_nn)

end FourthMomentSum

/-! ### Deterministic Frobenius fourth-moment Hanson–Wright inequality -/

section FourthMomentQuadForm

private lemma norm_finsetSum_pow_four_le {α E : Type*} [NormedAddCommGroup E] (s : Finset α)
    (f : α → E) :
    ‖∑ a ∈ s, f a‖ ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ a ∈ s, ‖f a‖ ^ 4 := by
  have h1 : (∑ a ∈ s, ‖f a‖) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖f a‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : (∑ a ∈ s, ‖f a‖ ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (‖f a‖ ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h0 : ‖∑ a ∈ s, f a‖ ^ 4 ≤ (∑ a ∈ s, ‖f a‖) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 4
  calc ‖∑ a ∈ s, f a‖ ^ 4
      ≤ ((∑ a ∈ s, ‖f a‖) ^ 2) ^ 2 := by
        rw [show ((∑ a ∈ s, ‖f a‖) ^ 2) ^ 2 = (∑ a ∈ s, ‖f a‖) ^ 4 by ring]
        exact h0
    _ ≤ ((s.card : ℝ) * ∑ a ∈ s, ‖f a‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (s.card : ℝ) ^ 2 * (∑ a ∈ s, ‖f a‖ ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ a ∈ s, (‖f a‖ ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (s.card : ℝ) ^ 3 * ∑ a ∈ s, ‖f a‖ ^ 4 := by simp_rw [← pow_mul]; ring

private lemma offDiag_eq_bool_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (x : ι → ℂ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, star (x i) * B i j * x j) =
      (4 : ℂ) * ((2 : ℂ)⁻¹ ^ Fintype.card ι) *
        ∑ δ : ι → Bool, ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
          star (x i) * ∑ j ∈ Finset.univ.filter (fun j ↦ δ j = false), B i j * x j := by
  have hswap : (∑ δ : ι → Bool, ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
      star (x i) * ∑ j ∈ Finset.univ.filter (fun j ↦ δ j = false), B i j * x j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        ((∑ δ : ι → Bool, if δ i = true ∧ δ j = false then (1 : ℂ) else 0) *
          (star (x i) * B i j * x j)) := by
    simp_rw [Finset.mul_sum, Finset.sum_filter, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ δ : ι → Bool,
          (if δ i = true then ∑ j, if δ j = false then star (x i) * B i j * x j else 0 else 0)
        = ∑ δ : ι → Bool, ∑ j ∈ Finset.univ.erase i,
            if δ i = true ∧ δ j = false then star (x i) * B i j * x j else 0 := by
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          by_cases hdi : δ i = true
          · simp only [hdi, ↓reduceIte, true_and]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp [hdi]
          · simp [hdi]
      _ = ∑ j ∈ Finset.univ.erase i, ∑ δ : ι → Bool,
            if δ i = true ∧ δ j = false then star (x i) * B i j * x j else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.univ.erase i,
            (∑ δ : ι → Bool, if δ i = true ∧ δ j = false then (1 : ℂ) else 0) *
              (star (x i) * B i j * x j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun δ _ ↦ by split_ifs <;> ring
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcount (i j : ι) (hij : i ≠ j) :
      (∑ δ : ι → Bool, if δ i = true ∧ δ j = false then (1 : ℂ) else 0) =
        (2 : ℂ) ^ (Fintype.card ι - 2) := by
    let e : (ι → Bool) ≃ Bool × Bool × ({k : ι // k ≠ i ∧ k ≠ j} → Bool) :=
      { toFun := fun δ ↦ (δ i, δ j, fun k ↦ δ k.val)
        invFun := fun p k ↦
          if hk1 : k = i then p.1 else if hk2 : k = j then p.2.1 else p.2.2 ⟨k, hk1, hk2⟩
        left_inv := fun δ ↦ by
          funext k
          by_cases h1 : k = i
          · simp [h1]
          · by_cases h2 : k = j
            · subst h2; simp [h1]
            · simp [h1, h2]
        right_inv := fun ⟨b1, b2, f⟩ ↦ by
          refine Prod.ext (by simp) (Prod.ext (by simp [hij.symm]) ?_)
          funext ⟨k, hk1, hk2⟩; simp [hk1, hk2] }
    have hsum_e : (∑ δ : ι → Bool, if δ i = true ∧ δ j = false then (1 : ℂ) else 0) =
        ∑ p : Bool × Bool × ({k : ι // k ≠ i ∧ k ≠ j} → Bool),
          if p.1 = true ∧ p.2.1 = false then (1 : ℂ) else 0 :=
      Fintype.sum_equiv e _ (fun p ↦ if p.1 = true ∧ p.2.1 = false then (1 : ℂ) else 0)
        fun _ ↦ rfl
    rw [hsum_e]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.true_eq_false, false_and, ↓reduceIte, true_and,
      Bool.false_eq_true, and_false, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_bool]
    have hcard : Fintype.card {k : ι // k ≠ i ∧ k ≠ j} = Fintype.card ι - 2 := by
      have hsub : Finset.card (Finset.univ.filter fun k : ι ↦ k ≠ i ∧ k ≠ j) =
          Fintype.card ι - 2 := by
        have hfe : (Finset.univ.filter fun k : ι ↦ k ≠ i ∧ k ≠ j) =
            (Finset.univ.erase i).erase j := by ext k; simp [and_comm]
        rw [hfe, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        omega
      simpa [Fintype.card_subtype] using hsub
    rw [hcard]; norm_cast; ring
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [hcount i j hji, ← mul_assoc]
  have h2le : 2 ≤ Fintype.card ι :=
    Finset.one_lt_card.mpr ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hji⟩
  have hpow : (4 : ℂ) * ((2 : ℂ)⁻¹ ^ Fintype.card ι) * (2 : ℂ) ^ (Fintype.card ι - 2) = 1 := by
    have hne : (2 : ℂ) ^ (Fintype.card ι - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    calc (4 : ℂ) * ((2 : ℂ)⁻¹ ^ Fintype.card ι) * (2 : ℂ) ^ (Fintype.card ι - 2)
        = (4 : ℂ) * ((2 : ℂ)⁻¹ ^ ((Fintype.card ι - 2) + 2)) * (2 : ℂ) ^ (Fintype.card ι - 2) := by
          rw [Nat.sub_add_cancel h2le]
      _ = (4 : ℂ) * ((2 : ℂ)⁻¹ ^ (Fintype.card ι - 2) * (2 : ℂ)⁻¹ ^ 2) *
            (2 : ℂ) ^ (Fintype.card ι - 2) := by rw [pow_add]
      _ = ((4 : ℂ) * (2 : ℂ)⁻¹ ^ 2) *
            (((2 : ℂ)⁻¹ * (2 : ℂ)) ^ (Fintype.card ι - 2)) := by
          rw [mul_pow]; ring
      _ = 1 := by norm_num
  rw [hpow, one_mul]

private lemma norm_sub_sq_pow_four_le {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    (x - s) ^ 4 ≤ x ^ 4 + s ^ 4 := by
  have hpow4 (y : ℝ) : |y| ^ 4 = y ^ 4 := by
    rw [show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, sq_abs]; ring
  rcases le_total x s with hxs | hsx
  · have h1 : |x - s| ≤ s := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : (x - s) ^ 4 ≤ s ^ 4 :=
      (hpow4 (x - s)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 4)
    linarith [pow_nonneg hx 4]
  · have h1 : |x - s| ≤ x := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : (x - s) ^ 4 ≤ x ^ 4 :=
      (hpow4 (x - s)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 4)
    linarith [pow_nonneg hs 4]

private lemma integral_norm_weightedSum_pow_four_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {U : ι → Ω → ℂ} {s M4 : ℝ}
    (hind : iIndepFun U P) (hmem : ∀ i, MemLp (U i) 4 P) (hmean : ∀ i, ∫ ω, U i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖U i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖U i ω‖ ^ 4 ∂P ≤ M4)
    (hM4 : 0 ≤ M4) (w : ι → ℂ) :
    ∫ ω, ‖∑ i, w i * U i ω‖ ^ 4 ∂P ≤ (M4 + 3 * s ^ 2) * (∑ i, ‖w i‖ ^ 2) ^ 2 := by
  let Z : ι → Ω → ℂ := fun i ω ↦ w i * U i ω
  have hZ_indep : iIndepFun Z P := hind.comp (fun i z ↦ w i * z) (fun _ ↦ by fun_prop)
  have hZ_mem (i : ι) : MemLp (Z i) 4 P := (hmem i).const_mul (w i)
  have hZ_mean (i : ι) : ∫ ω, Z i ω ∂P = 0 := by
    dsimp only [Z]; rw [integral_const_mul, hmean i, mul_zero]
  have hZ_bound : ∫ ω, ‖∑ i, Z i ω‖ ^ 4 ∂P ≤
      (∑ i, ∫ ω, ‖Z i ω‖ ^ 4 ∂P) + 3 * (∑ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P) ^ 2 :=
    integral_norm_finsetSum_pow_four_le_of_indepFun (s := Finset.univ) hZ_indep
      (fun i _ ↦ hZ_mem i) (fun i _ ↦ hZ_mean i)
  have hZ4_le : ∑ i, ∫ ω, ‖Z i ω‖ ^ 4 ∂P ≤ M4 * (∑ i, ‖w i‖ ^ 2) ^ 2 := by
    have hsum4 : ∑ i, ∫ ω, ‖Z i ω‖ ^ 4 ∂P ≤ ∑ i, (‖w i‖ ^ 2) ^ 2 * M4 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp_rw [show ∀ ω, ‖Z i ω‖ ^ 4 = (‖w i‖ ^ 2) ^ 2 * ‖U i ω‖ ^ 4 from fun ω ↦ by
        dsimp only [Z]; rw [norm_mul, mul_pow]; ring]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hm4 i) (sq_nonneg _)
    refine hsum4.trans ?_
    rw [← Finset.sum_mul, mul_comm _ M4]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ sq_nonneg _) hM4
  have hZ2_eq : 3 * (∑ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P) ^ 2 = 3 * s ^ 2 * (∑ i, ‖w i‖ ^ 2) ^ 2 := by
    have hsum2 : ∑ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P = s * ∑ i, ‖w i‖ ^ 2 := by
      simp_rw [show ∀ i ω, ‖Z i ω‖ ^ 2 = ‖w i‖ ^ 2 * ‖U i ω‖ ^ 2 from fun i ω ↦ by
        dsimp only [Z]; rw [norm_mul, mul_pow]]
      simp_rw [integral_const_mul, hvar, ← Finset.sum_mul, mul_comm _ s]
    rw [hsum2]; ring
  exact hZ_bound.trans (by linarith)

open scoped Matrix.Norms.Frobenius in
private lemma offDiag_bool_inner_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℂ} {s M4 : ℝ}
    (hindep : iIndepFun X P) (hmem4 : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hM4 : 0 ≤ M4) (S T : Finset ι) (B : Matrix ι ι ℂ) (yT : T → ℂ) :
    let YS : Ω → S → ℂ := fun ω i ↦ X i.val ω
    let v : (T → ℂ) → S → ℂ := fun yT i ↦ ∑ j : T, B i.val j.val * yT j
    let Φ_enn : (T → ℂ) × (S → ℂ) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (‖∑ i : S, star (p.2 i) * v p.1 i‖ ^ 4)
    ∫⁻ yS, Φ_enn (yT, yS) ∂(P.map YS) ≤
      ENNReal.ofReal ((M4 + 3 * s ^ 2) * (∑ i : S, ‖v yT i‖ ^ 2) ^ 2) := by
  classical
  intro YS v Φ_enn
  have hX_meas (i : ι) : AEMeasurable (X i) P := (hmem4 i).aestronglyMeasurable.aemeasurable
  have hYS_meas : AEMeasurable YS P := aemeasurable_pi_iff.2 fun i ↦ hX_meas i.val
  have hΦ_meas : Measurable Φ_enn := by dsimp only [Φ_enn, v]; fun_prop
  have h_meas_yS : Measurable (fun yS : S → ℂ ↦ Φ_enn (yT, yS)) :=
    hΦ_meas.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_map' h_meas_yS.aemeasurable hYS_meas]
  have hU_indep : iIndepFun (fun i : S ↦ fun ω ↦ star (X i.val ω)) P :=
    (hindep.precomp Subtype.coe_injective).comp (fun _ z ↦ star z) (fun _ ↦ by fun_prop)
  have hU_mean (i : S) : ∫ ω, star (X i.val ω) ∂P = 0 := by
    simp_rw [RCLike.star_def, integral_conj, hmean i.val, map_zero]
  have h_comb := integral_norm_weightedSum_pow_four_le (s := s) (M4 := M4) hU_indep
    (fun i ↦ (hmem4 i.val).star) hU_mean (fun i ↦ by simp only [norm_star]; exact hvar i.val)
    (fun i ↦ by simp only [norm_star]; exact hm4 i.val) hM4 (fun i ↦ v yT i)
  have hZ_int : Integrable (fun ω ↦ ‖∑ i : S, v yT i * star (X i.val ω)‖ ^ 4) P :=
    integrable_norm_pow_four_of_memLp_four
      ((memLp_finsetSum' (Finset.univ : Finset S) fun i _ ↦
        (hmem4 i.val).star.const_mul (v yT i)).ae_eq
        (.of_forall fun ω ↦ by simp [Finset.sum_apply]))
  have h_lhs_eq : (∫⁻ a : Ω, Φ_enn (yT, YS a) ∂P) =
      ∫⁻ ω : Ω, ENNReal.ofReal (‖∑ i : S, v yT i * star (X i.val ω)‖ ^ 4) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    dsimp only [Φ_enn, YS]
    congr 3
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h_lhs_eq, ← ofReal_integral_eq_lintegral_ofReal hZ_int
    (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
  exact ENNReal.ofReal_le_ofReal h_comb

open scoped Matrix.Norms.Frobenius in
private lemma offDiag_bool_outer_sq_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {X : ι → Ω → ℂ} {s M4 : ℝ}
    (hindep : iIndepFun X P) (hmem4 : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hM4 : 0 ≤ M4) (S T : Finset ι) (B : Matrix ι ι ℂ) :
    let YT : Ω → T → ℂ := fun ω j ↦ X j.val ω
    let v : (T → ℂ) → S → ℂ := fun yT i ↦ ∑ j : T, B i.val j.val * yT j
    ∫ ω, (M4 + 3 * s ^ 2) * (∑ i : S, ‖v (YT ω) i‖ ^ 2) ^ 2 ∂P ≤
      (M4 + 3 * s ^ 2) ^ 2 * ‖B‖ ^ 4 := by
  classical
  intro YT v
  have hfrob : ‖B‖ ^ 2 = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp_rw [Complex.normSq_eq_norm_sq]
  have hv_mem (i : S) : MemLp (fun ω ↦ v (YT ω) i) 4 P :=
    (memLp_finsetSum' (Finset.univ : Finset T) fun (j : T) _ ↦
      (hmem4 j.val).const_mul (B i.val j.val)).ae_eq
      (.of_forall fun ω ↦ by
        dsimp only [v, YT]
        exact Finset.sum_apply ω (Finset.univ : Finset T)
          (fun (j : T) ω ↦ B i.val j.val * X j.val ω))
  have hv_sq_mem (i : S) : MemLp (fun ω ↦ ‖v (YT ω) i‖ ^ 2) 2 P := by
    simpa only [sq] using memLp_two_mul_of_memLp_four (hv_mem i).norm (hv_mem i).norm
  have h_vi4 (i : S) : ∫ ω, ‖v (YT ω) i‖ ^ 4 ∂P ≤
      (M4 + 3 * s ^ 2) * (∑ j : T, ‖B i.val j.val‖ ^ 2) ^ 2 := by
    have h_eq : (fun ω ↦ ‖v (YT ω) i‖ ^ 4) = fun ω ↦ ‖∑ j : T, B i.val j.val * X j.val ω‖ ^ 4 :=
      funext fun ω ↦ by dsimp only [v, YT]
    rw [h_eq]
    exact integral_norm_weightedSum_pow_four_le (hindep.precomp Subtype.coe_injective)
      (fun j ↦ hmem4 j.val) (fun j ↦ hmean j.val) (fun j ↦ hvar j.val) (fun j ↦ hm4 j.val)
      hM4 (fun j ↦ B i.val j.val)
  have h_each (i1 i2 : S) :
      ∫ ω, ‖v (YT ω) i1‖ ^ 2 * ‖v (YT ω) i2‖ ^ 2 ∂P ≤
        (M4 + 3 * s ^ 2) * (∑ j : T, ‖B i1.val j.val‖ ^ 2) * (∑ j : T, ‖B i2.val j.val‖ ^ 2) := by
    have hcs : ∫ ω, ‖v (YT ω) i1‖ ^ 2 * ‖v (YT ω) i2‖ ^ 2 ∂P ≤
        Real.sqrt (∫ ω, (‖v (YT ω) i1‖ ^ 2) ^ 2 ∂P) *
          Real.sqrt (∫ ω, (‖v (YT ω) i2‖ ^ 2) ^ 2 ∂P) := by
      rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le <|
        TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hv_sq_mem i1) (hv_sq_mem i2)
    have hsq4 (i : S) : Real.sqrt (∫ ω, (‖v (YT ω) i‖ ^ 2) ^ 2 ∂P) ≤
        Real.sqrt (M4 + 3 * s ^ 2) * ∑ j : T, ‖B i.val j.val‖ ^ 2 := by
      have h_int_eq : ∫ ω, (‖v (YT ω) i‖ ^ 2) ^ 2 ∂P = ∫ ω, ‖v (YT ω) i‖ ^ 4 ∂P :=
        integral_congr_ae (μ := P) (.of_forall fun ω ↦ by ring)
      rw [h_int_eq]
      exact (Real.sqrt_le_sqrt (h_vi4 i)).trans_eq <| by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∫ ω, ‖v (YT ω) i1‖ ^ 2 * ‖v (YT ω) i2‖ ^ 2 ∂P
        ≤ Real.sqrt (∫ ω, (‖v (YT ω) i1‖ ^ 2) ^ 2 ∂P) *
            Real.sqrt (∫ ω, (‖v (YT ω) i2‖ ^ 2) ^ 2 ∂P) := hcs
      _ ≤ (Real.sqrt (M4 + 3 * s ^ 2) * ∑ j : T, ‖B i1.val j.val‖ ^ 2) *
            (Real.sqrt (M4 + 3 * s ^ 2) * ∑ j : T, ‖B i2.val j.val‖ ^ 2) :=
          mul_le_mul (hsq4 i1) (hsq4 i2) (Real.sqrt_nonneg _) (by positivity)
      _ = (M4 + 3 * s ^ 2) * (∑ j : T, ‖B i1.val j.val‖ ^ 2) * (∑ j : T, ‖B i2.val j.val‖ ^ 2) := by
          rw [show (Real.sqrt (M4 + 3 * s ^ 2) * ∑ j : T, ‖B i1.val j.val‖ ^ 2) *
              (Real.sqrt (M4 + 3 * s ^ 2) * ∑ j : T, ‖B i2.val j.val‖ ^ 2) =
              (Real.sqrt (M4 + 3 * s ^ 2) ^ 2) *
              (∑ j : T, ‖B i1.val j.val‖ ^ 2) * (∑ j : T, ‖B i2.val j.val‖ ^ 2) by ring,
            Real.sq_sqrt (by positivity)]
  have h_sub : ∑ i : S, ∑ j : T, ‖B i.val j.val‖ ^ 2 ≤ ‖B‖ ^ 2 := by
    rw [hfrob]
    calc ∑ i : S, ∑ j : T, ‖B i.val j.val‖ ^ 2
        = ∑ i ∈ S, ∑ j ∈ T, ‖B i j‖ ^ 2 := by
          have hS_eq : ∑ i : S, ∑ j : T, ‖B i.val j.val‖ ^ 2 = ∑ i ∈ S, ∑ j : T, ‖B i j.val‖ ^ 2 :=
            (Finset.sum_subtype S (fun _ ↦ by simp) (fun i ↦ ∑ j : T, ‖B i j.val‖ ^ 2)).symm
          rw [hS_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (Finset.sum_subtype T (fun _ ↦ by simp) (fun j ↦ ‖B i j‖ ^ 2)).symm
      _ ≤ ∑ i : ι, ∑ j ∈ T, ‖B i j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      _ ≤ ∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2 :=
          Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ ↦ sq_nonneg _
  have h_each_int (i1 i2 : S) : Integrable (fun ω ↦ ‖v (YT ω) i1‖ ^ 2 * ‖v (YT ω) i2‖ ^ 2) P :=
    (hv_sq_mem i1).integrable_mul (hv_sq_mem i2)
  have h_exp_pt (ω : Ω) : (∑ i : S, ‖v (YT ω) i‖ ^ 2) ^ 2 =
      ∑ i1 : S, ∑ i2 : S, ‖v (YT ω) i1‖ ^ 2 * ‖v (YT ω) i2‖ ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have h_sq : ∫ ω, (∑ i : S, ‖v (YT ω) i‖ ^ 2) ^ 2 ∂P ≤ (M4 + 3 * s ^ 2) * ‖B‖ ^ 4 := by
    simp_rw [h_exp_pt]
    rw [integral_finsetSum (Finset.univ : Finset S)
      (fun i1 _ ↦ integrable_finsetSum (Finset.univ : Finset S) fun i2 _ ↦ h_each_int i1 i2)]
    calc ∑ i1 : S, ∫ ω, ∑ i2 : S, ‖v (YT ω) i1‖ ^ 2 * ‖v (YT ω) i2‖ ^ 2 ∂P
        = ∑ i1 : S, ∑ i2 : S, ∫ ω, ‖v (YT ω) i1‖ ^ 2 * ‖v (YT ω) i2‖ ^ 2 ∂P :=
          Finset.sum_congr rfl fun i1 _ ↦ integral_finsetSum _ fun i2 _ ↦ h_each_int i1 i2
      _ ≤ ∑ i1 : S, ∑ i2 : S,
            (M4 + 3 * s ^ 2) * (∑ j : T, ‖B i1.val j.val‖ ^ 2) * (∑ j : T, ‖B i2.val j.val‖ ^ 2) :=
          Finset.sum_le_sum fun i1 _ ↦ Finset.sum_le_sum fun i2 _ ↦ h_each i1 i2
      _ = (M4 + 3 * s ^ 2) * (∑ i : S, ∑ j : T, ‖B i.val j.val‖ ^ 2) ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ (M4 + 3 * s ^ 2) * (‖B‖ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h_sub 2)
            (by positivity)
      _ = (M4 + 3 * s ^ 2) * ‖B‖ ^ 4 := by ring
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h_sq (by positivity)).trans_eq (by ring)

open scoped Matrix.Norms.Frobenius in
private lemma offDiag_bool_fourth_moment_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℂ} {s M4 : ℝ}
    (hindep : iIndepFun X P) (hmem8 : ∀ i, MemLp (X i) 8 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hM4 : 0 ≤ M4) (B : Matrix ι ι ℂ) (δ : ι → Bool) :
    ∫ ω, ‖∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
        star (X i ω) * ∑ j ∈ Finset.univ.filter (fun j ↦ δ j = false), B i j * X j ω‖ ^ 4 ∂P ≤
      (M4 + 3 * s ^ 2) ^ 2 * ‖B‖ ^ 4 := by
  let S := Finset.univ.filter (fun i : ι ↦ δ i = true)
  let T := Finset.univ.filter (fun j : ι ↦ δ j = false)
  let Oδ : Ω → ℂ := fun ω ↦ ∑ i ∈ S, star (X i ω) * ∑ j ∈ T, B i j * X j ω
  have hmem4 (i : ι) : MemLp (X i) 4 P := (hmem8 i).mono_exponent (by norm_num)
  have hX_meas (i : ι) : AEMeasurable (X i) P := (hmem8 i).aestronglyMeasurable.aemeasurable
  have hOδ_mem : MemLp Oδ 4 P := by
    have h_eq' : Oδ = fun ω ↦ ∑ i ∈ S, ∑ j ∈ T, B i j * (star (X i ω) * X j ω) := by
      funext ω; dsimp only [Oδ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h_eq']
    exact (memLp_finsetSum' S fun i _ ↦ memLp_finsetSum' T fun j _ ↦
      (memLp_four_mul_of_memLp_eight (hmem8 i).star (hmem8 j)).const_mul (B i j)).ae_eq
      (.of_forall fun ω ↦ by simp [Finset.sum_apply])
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun i hS hT ↦ by
    have h1 := (Finset.mem_filter.mp hS).2
    have h2 := (Finset.mem_filter.mp hT).2
    rw [h1] at h2; cases h2
  let YS : Ω → S → ℂ := fun ω i ↦ X i.val ω
  let YT : Ω → T → ℂ := fun ω j ↦ X j.val ω
  have hYS_meas : AEMeasurable YS P := aemeasurable_pi_iff.2 fun i ↦ hX_meas i.val
  have hYT_meas : AEMeasurable YT P := aemeasurable_pi_iff.2 fun j ↦ hX_meas j.val
  have hind_ST : IndepFun YT YS P := hindep.indepFun_finset₀ T S hdisj.symm hX_meas
  let v : (T → ℂ) → S → ℂ := fun yT i ↦ ∑ j : T, B i.val j.val * yT j
  have hv_eq (ω : Ω) : Oδ ω = ∑ i : S, star (YS ω i) * v (YT ω) i := by
    dsimp only [Oδ, v, YS, YT]
    rw [← Finset.sum_coe_sort S (fun i ↦ star (X i ω) * ∑ j ∈ T, B i j * X j ω)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; exact (Finset.sum_coe_sort T (fun j ↦ B i.val j * X j ω)).symm
  let Φ_enn : (T → ℂ) × (S → ℂ) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖∑ i : S, star (p.2 i) * v p.1 i‖ ^ 4)
  have hΦ_meas : Measurable Φ_enn := by dsimp only [Φ_enn, v]; fun_prop
  have hmap_prod : P.map (fun ω ↦ (YT ω, YS ω)) = (P.map YT).prod (P.map YS) :=
    hind_ST.map_prod_eq_prod_map_map hYT_meas hYS_meas
  have h_lin_eq : ENNReal.ofReal (∫ ω, ‖Oδ ω‖ ^ 4 ∂P) =
      ∫⁻ yT, ∫⁻ yS, Φ_enn (yT, yS) ∂(P.map YS) ∂(P.map YT) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_pow_four_of_memLp_four hOδ_mem)
      (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
    simp_rw [hv_eq]
    rw [← lintegral_map' hΦ_meas.aemeasurable (hYT_meas.prodMk hYS_meas), hmap_prod,
      lintegral_prod _ hΦ_meas.aemeasurable]
  have hv_mem (i : S) : MemLp (fun ω ↦ v (YT ω) i) 4 P :=
    (memLp_finsetSum' (Finset.univ : Finset T) fun (j : T) _ ↦
      (hmem4 j.val).const_mul (B i.val j.val)).ae_eq
      (.of_forall fun ω ↦ by
        dsimp only [v, YT]
        exact Finset.sum_apply ω (Finset.univ : Finset T)
          (fun (j : T) ω ↦ B i.val j.val * X j.val ω))
  have hv_sq_mem (i : S) : MemLp (fun ω ↦ ‖v (YT ω) i‖ ^ 2) 2 P := by
    simpa only [sq] using memLp_two_mul_of_memLp_four (hv_mem i).norm (hv_mem i).norm
  have hv_sum_int :
      Integrable (fun ω ↦ (M4 + 3 * s ^ 2) * (∑ i : S, ‖v (YT ω) i‖ ^ 2) ^ 2) P := by
    have hsum2 : MemLp (fun ω ↦ ∑ i : S, ‖v (YT ω) i‖ ^ 2) 2 P :=
      (memLp_finsetSum' Finset.univ fun i _ ↦ hv_sq_mem i).ae_eq
        (.of_forall fun ω ↦ by simp [Finset.sum_apply])
    exact ((memLp_two_iff_integrable_sq_norm hsum2.aestronglyMeasurable).1 hsum2 |>.congr
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])).const_mul _
  have h_meas_rhs : Measurable (fun yT : T → ℂ ↦
      ENNReal.ofReal ((M4 + 3 * s ^ 2) * (∑ i : S, ‖v yT i‖ ^ 2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp <| measurable_const.mul <|
      (Finset.measurable_sum Finset.univ fun i _ ↦
        ((Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (measurable_pi_apply j)).norm).pow_const 2).pow_const 2
  have h_lint_le : ENNReal.ofReal (∫ ω, ‖Oδ ω‖ ^ 4 ∂P) ≤
      ENNReal.ofReal ((M4 + 3 * s ^ 2) ^ 2 * ‖B‖ ^ 4) := by
    calc ENNReal.ofReal (∫ ω, ‖Oδ ω‖ ^ 4 ∂P)
        = ∫⁻ yT, ∫⁻ yS, Φ_enn (yT, yS) ∂(P.map YS) ∂(P.map YT) := h_lin_eq
      _ ≤ ∫⁻ yT, ENNReal.ofReal ((M4 + 3 * s ^ 2) * (∑ i : S, ‖v yT i‖ ^ 2) ^ 2) ∂(P.map YT) :=
          lintegral_mono (offDiag_bool_inner_le hindep hmem4 hmean hvar hm4 hM4 S T B)
      _ = ∫⁻ ω, ENNReal.ofReal ((M4 + 3 * s ^ 2) * (∑ i : S, ‖v (YT ω) i‖ ^ 2) ^ 2) ∂P :=
          lintegral_map' h_meas_rhs.aemeasurable hYT_meas
      _ = ENNReal.ofReal (∫ ω, (M4 + 3 * s ^ 2) * (∑ i : S, ‖v (YT ω) i‖ ^ 2) ^ 2 ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hv_sum_int (.of_forall fun _ ↦ by positivity)).symm
      _ ≤ ENNReal.ofReal ((M4 + 3 * s ^ 2) ^ 2 * ‖B‖ ^ 4) :=
          ENNReal.ofReal_le_ofReal (offDiag_bool_outer_sq_le hindep hmem4 hmean hvar hm4 hM4 S T B)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_lint_le

open scoped Matrix.Norms.Frobenius in
private lemma diag_quadform_sub_trace_pow_four_le {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℂ} {s M4 M8 : ℝ} (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 8 P)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s)
    (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4) (hm8 : ∀ i, ∫ ω, ‖X i ω‖ ^ 8 ∂P ≤ M8)
    (hM4 : 0 ≤ M4) (hM8 : 0 ≤ M8) (hs_nonneg : 0 ≤ s) (B : Matrix ι ι ℂ) :
    let D : ι → Ω → ℂ := fun i ω ↦ B i i * ((‖X i ω‖ ^ 2 - s : ℝ) : ℂ)
    MemLp (fun ω ↦ ∑ i, D i ω) 4 P ∧
      ∫ ω, ‖∑ i, D i ω‖ ^ 4 ∂P ≤ (M8 + s ^ 4 + 3 * M4 ^ 2) * ‖B‖ ^ 4 := by
  intro D
  have hmem4 (i : ι) : MemLp (X i) 4 P := (hmem i).mono_exponent (by norm_num)
  have hfrob : ‖B‖ ^ 2 = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp_rw [Complex.normSq_eq_norm_sq]
  have hD_mem (i : ι) : MemLp (D i) 4 P :=
    (((memLp_four_sq_norm_of_memLp_eight (hmem i)).sub (memLp_const s)).ofReal).const_mul _
  have hDsum_mem : MemLp (fun ω ↦ ∑ i, D i ω) 4 P :=
    (memLp_finsetSum' Finset.univ fun i _ ↦ hD_mem i).ae_eq (.of_forall fun ω ↦ by simp)
  refine ⟨hDsum_mem, ?_⟩
  have hD_indep : iIndepFun D P := hindep.comp
    (fun i z ↦ B i i * ((‖z‖ ^ 2 - s : ℝ) : ℂ)) (fun _ ↦ by fun_prop)
  have hD_mean (i : ι) : ∫ ω, D i ω ∂P = 0 := by
    dsimp only [D]
    have h2_int : Integrable (fun ω ↦ ‖X i ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hmem i).aestronglyMeasurable).1
        ((hmem i).mono_exponent (by norm_num))
    rw [integral_const_mul, integral_complex_ofReal, integral_sub h2_int (integrable_const s),
      hvar i, integral_const, probReal_univ, one_smul, sub_self, Complex.ofReal_zero, mul_zero]
  have h1 := integral_norm_finsetSum_pow_four_le_of_indepFun (s := Finset.univ) hD_indep
    (fun i _ ↦ hD_mem i) (fun i _ ↦ hD_mean i)
  have hdiag4 : ∑ i, ∫ ω, ‖D i ω‖ ^ 4 ∂P ≤ (M8 + s ^ 4) * ‖B‖ ^ 4 := by
    calc ∑ i, ∫ ω, ‖D i ω‖ ^ 4 ∂P
        = ∑ i, ‖B i i‖ ^ 4 * ∫ ω, (‖X i ω‖ ^ 2 - s) ^ 4 ∂P := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [show ∀ ω, ‖D i ω‖ ^ 4 = ‖B i i‖ ^ 4 * (‖X i ω‖ ^ 2 - s) ^ 4 from fun ω ↦ by
            dsimp only [D]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
              show |‖X i ω‖ ^ 2 - s| ^ 4 = (|‖X i ω‖ ^ 2 - s| ^ 2) ^ 2 by ring, sq_abs]; ring]
          rw [integral_const_mul]
      _ ≤ ∑ i, ‖B i i‖ ^ 4 * (M8 + s ^ 4) := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) 4)
          have h8i := integrable_norm_pow_eight_of_memLp_eight (hmem i)
          have hsub_mem : MemLp (fun ω ↦ ‖X i ω‖ ^ 2 - s) 4 P :=
            (memLp_four_sq_norm_of_memLp_eight (hmem i)).sub (memLp_const s)
          have h_mono : ∫ ω, (‖X i ω‖ ^ 2 - s) ^ 4 ∂P ≤ ∫ ω, (‖X i ω‖ ^ 8 + s ^ 4) ∂P := by
            refine integral_mono ?_ (h8i.add (integrable_const _)) fun ω ↦ ?_
            · exact (integrable_norm_pow_four_of_memLp_four hsub_mem).congr
                (.of_forall fun ω ↦ by
                  dsimp only
                  rw [Real.norm_eq_abs,
                    show |‖X i ω‖ ^ 2 - s| ^ 4 = (|‖X i ω‖ ^ 2 - s| ^ 2) ^ 2 by ring, sq_abs]; ring)
            · calc (‖X i ω‖ ^ 2 - s) ^ 4 ≤ (‖X i ω‖ ^ 2) ^ 4 + s ^ 4 :=
                  norm_sub_sq_pow_four_le (sq_nonneg ‖X i ω‖) hs_nonneg
                _ = ‖X i ω‖ ^ 8 + s ^ 4 := by ring
          refine h_mono.trans ?_
          rw [integral_add h8i (integrable_const _), integral_const, probReal_univ, one_smul]
          linarith [hm8 i]
      _ ≤ (M8 + s ^ 4) * ‖B‖ ^ 4 := by
          rw [← Finset.sum_mul, mul_comm _ (M8 + s ^ 4)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum_sq : ∑ i, ‖B i i‖ ^ 2 ≤ ‖B‖ ^ 2 := by
            rw [hfrob]
            exact Finset.sum_le_sum fun i _ ↦
              Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖B i j‖) (Finset.mem_univ i)
          calc ∑ i, ‖B i i‖ ^ 4
              = ∑ i, (‖B i i‖ ^ 2) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring
            _ ≤ (∑ i, ‖B i i‖ ^ 2) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ sq_nonneg _
            _ ≤ (‖B‖ ^ 2) ^ 2 :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_sq 2
            _ = ‖B‖ ^ 4 := by ring
  have hdiag2 : ∑ i, ∫ ω, ‖D i ω‖ ^ 2 ∂P ≤ M4 * ‖B‖ ^ 2 := by
    calc ∑ i, ∫ ω, ‖D i ω‖ ^ 2 ∂P
        = ∑ i, ‖B i i‖ ^ 2 *
            ((∫ ω, ‖X i ω‖ ^ 4 ∂P) - 2 * s * (∫ ω, ‖X i ω‖ ^ 2 ∂P) + s ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [show ∀ ω, ‖D i ω‖ ^ 2 =
              ‖B i i‖ ^ 2 * (‖X i ω‖ ^ 4 - 2 * s * ‖X i ω‖ ^ 2 + s ^ 2) from
            fun ω ↦ by
              dsimp only [D]
              rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring]
          rw [integral_const_mul]
          congr 1
          have h4i := integrable_norm_pow_four_of_memLp_four (hmem4 i)
          have h2i : Integrable (fun ω ↦ ‖X i ω‖ ^ 2) P :=
            (memLp_two_iff_integrable_sq_norm (hmem i).aestronglyMeasurable).1
              ((hmem i).mono_exponent (by norm_num))
          have h_lin : ∫ ω, (‖X i ω‖ ^ 4 - 2 * s * ‖X i ω‖ ^ 2 + s ^ 2) ∂P =
              (∫ ω, (‖X i ω‖ ^ 4 - 2 * s * ‖X i ω‖ ^ 2) ∂P) + ∫ _ : Ω, s ^ 2 ∂P :=
            integral_add (h4i.sub (h2i.const_mul (2 * s))) (integrable_const _)
          rw [h_lin, integral_sub h4i (h2i.const_mul (2 * s)), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ ∑ i, ‖B i i‖ ^ 2 * M4 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [hvar i]; linarith [hm4 i, sq_nonneg s]
      _ ≤ M4 * ‖B‖ ^ 2 := by
          rw [← Finset.sum_mul, mul_comm _ M4]
          refine mul_le_mul_of_nonneg_left ?_ hM4
          rw [hfrob]
          exact Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖B i j‖) (Finset.mem_univ i)
  calc ∫ ω, ‖∑ i, D i ω‖ ^ 4 ∂P
      ≤ (∑ i, ∫ ω, ‖D i ω‖ ^ 4 ∂P) + 3 * (∑ i, ∫ ω, ‖D i ω‖ ^ 2 ∂P) ^ 2 := h1
    _ ≤ (M8 + s ^ 4) * ‖B‖ ^ 4 + 3 * (M4 * ‖B‖ ^ 2) ^ 2 :=
        add_le_add hdiag4 (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            hdiag2 2) (by norm_num))
    _ = (M8 + s ^ 4 + 3 * M4 ^ 2) * ‖B‖ ^ 4 := by ring

open scoped Matrix.Norms.Frobenius in
/-- **Deterministic fourth-moment Hanson–Wright inequality (Frobenius form).** For mutually
independent centered coordinates `X i ∈ L⁸(P)` with second moment `s`, fourth moment at most `M4`,
and eighth moment at most `M8`, and any deterministic matrix `B : Matrix ι ι ℂ`,
`∫ ω, ‖star X ⬝ᵥ (B *ᵥ X) - (s : ℂ) * B.trace‖ ^ 4 ∂P ≤ 8 * (M8 + 4100 * M4 ^ 2) * ‖B‖ ^ 4`. -/
theorem integral_norm_star_dotProduct_mulVec_sub_trace_pow_four_le {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℂ} {s M4 M8 : ℝ} (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 8 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s)
    (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4) (hm8 : ∀ i, ∫ ω, ‖X i ω‖ ^ 8 ∂P ≤ M8)
    (hM4 : 0 ≤ M4) (hM8 : 0 ≤ M8) (B : Matrix ι ι ℂ) :
    ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) - (s : ℂ) * B.trace‖ ^ 4 ∂P ≤
      8 * (M8 + 4100 * M4 ^ 2) * ‖B‖ ^ 4 := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · have hzero :
        (fun ω ↦ ‖star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) - (s : ℂ) * B.trace‖ ^ 4) =
          fun _ ↦ 0 := by
      funext ω; simp [dotProduct, Matrix.trace]
    rw [hzero, integral_zero]
    positivity
  have hmem4 (i : ι) : MemLp (X i) 4 P := (hmem i).mono_exponent (by norm_num)
  have hs_nonneg : 0 ≤ s := by
    rw [← hvar i₀]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hs2_le : s ^ 2 ≤ M4 := by
    have hv := variance_nonneg (fun ω ↦ ‖X i₀ ω‖ ^ 2) P
    have hsq2 : MemLp (fun ω ↦ ‖X i₀ ω‖ ^ 2) 2 P :=
      (memLp_four_sq_norm_of_memLp_eight (hmem i₀)).mono_exponent (by norm_num)
    rw [variance_eq_sub hsq2, hvar i₀] at hv
    dsimp only [Pi.pow_apply] at hv
    have h_int4 : ∫ ω, (‖X i₀ ω‖ ^ 2) ^ 2 ∂P = ∫ ω, ‖X i₀ ω‖ ^ 4 ∂P :=
      integral_congr_ae (μ := P) (.of_forall fun ω ↦ by ring)
    rw [h_int4] at hv
    linarith [hm4 i₀]
  let D : ι → Ω → ℂ := fun i ω ↦ B i i * ((‖X i ω‖ ^ 2 - s : ℝ) : ℂ)
  let Dsum : Ω → ℂ := fun ω ↦ ∑ i, D i ω
  let Osum : Ω → ℂ := fun ω ↦ ∑ i, ∑ j ∈ Finset.univ.erase i, star (X i ω) * B i j * X j ω
  have hsplit (ω : Ω) :
      star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) - (s : ℂ) * B.trace = Dsum ω + Osum ω := by
    rw [Matrix.star_dotProduct_mulVec_eq_diag_add_offDiag, add_sub_right_comm]
    congr 1
    simp only [Dsum, D, Matrix.trace, Matrix.diag_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.ofReal_sub, mul_sub, mul_comm (s : ℂ)]; rfl
  obtain ⟨hDsum_mem, hD_bound⟩ :=
    diag_quadform_sub_trace_pow_four_le hindep hmem hvar hm4 hm8 hM4 hM8 hs_nonneg B
  have hOsum_mem : MemLp Osum 4 P :=
    (memLp_finsetSum' Finset.univ fun i _ ↦
      memLp_finsetSum' (Finset.univ.erase i) fun j _ ↦
        ((memLp_four_mul_of_memLp_eight (hmem i).star (hmem j)).const_mul (B i j)).ae_eq
          (.of_forall fun ω ↦ by
            change B i j * (star (X i ω) * X j ω) = star (X i ω) * B i j * X j ω
            ring)).ae_eq
      (.of_forall fun ω ↦ by
        dsimp only [Osum]
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦
          Finset.sum_apply ω (Finset.univ.erase i) (fun j ω ↦ star (X i ω) * B i j * X j ω))
  let Oδ : (ι → Bool) → Ω → ℂ := fun δ ω ↦
    ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
      star (X i ω) * ∑ j ∈ Finset.univ.filter (fun j ↦ δ j = false), B i j * X j ω
  have hOδ_mem (δ : ι → Bool) : MemLp (Oδ δ) 4 P := by
    let S := Finset.univ.filter (fun i : ι ↦ δ i = true)
    let T := Finset.univ.filter (fun j : ι ↦ δ j = false)
    have h_eq' : Oδ δ = fun ω ↦ ∑ i ∈ S, ∑ j ∈ T, B i j * (star (X i ω) * X j ω) := by
      funext ω; dsimp only [Oδ, S, T]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h_eq']
    exact (memLp_finsetSum' S fun i _ ↦ memLp_finsetSum' T fun j _ ↦
      (memLp_four_mul_of_memLp_eight (hmem i).star (hmem j)).const_mul (B i j)).ae_eq
      (.of_forall fun ω ↦ by simp [Finset.sum_apply])
  have hO_bound : ∫ ω, ‖Osum ω‖ ^ 4 ∂P ≤ 256 * (M4 + 3 * s ^ 2) ^ 2 * ‖B‖ ^ 4 := by
    have hpt (ω : Ω) : ‖Osum ω‖ ^ 4 ≤
        (256 : ℝ) * (2 : ℝ)⁻¹ ^ Fintype.card ι * ∑ δ : ι → Bool, ‖Oδ δ ω‖ ^ 4 := by
      rw [show Osum ω = (4 : ℂ) * ((2 : ℂ)⁻¹ ^ Fintype.card ι) * ∑ δ : ι → Bool, Oδ δ ω from
          offDiag_eq_bool_sum B (fun i ↦ X i ω), norm_mul, mul_pow]
      have hc : ‖(4 : ℂ) * ((2 : ℂ)⁻¹ ^ Fintype.card ι)‖ ^ 4 =
          (256 : ℝ) * ((2 : ℝ)⁻¹ ^ Fintype.card ι) ^ 4 := by
        rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, mul_pow]; norm_num
      have hs := norm_finsetSum_pow_four_le (Finset.univ : Finset (ι → Bool)) (fun δ ↦ Oδ δ ω)
      have hcard : ((Finset.univ : Finset (ι → Bool)).card : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
        simp [Fintype.card_bool]
      rw [hcard] at hs
      calc ‖(4 : ℂ) * ((2 : ℂ)⁻¹ ^ Fintype.card ι)‖ ^ 4 * ‖∑ δ : ι → Bool, Oδ δ ω‖ ^ 4
          ≤ ((256 : ℝ) * ((2 : ℝ)⁻¹ ^ Fintype.card ι) ^ 4) *
              (((2 : ℝ) ^ Fintype.card ι) ^ 3 * ∑ δ : ι → Bool, ‖Oδ δ ω‖ ^ 4) :=
            mul_le_mul (le_of_eq hc) hs (pow_nonneg (norm_nonneg _) 4) (by positivity)
        _ = (256 : ℝ) * (2 : ℝ)⁻¹ ^ Fintype.card ι * ∑ δ : ι → Bool, ‖Oδ δ ω‖ ^ 4 := by
            rw [inv_pow]; field_simp
    have hO_int := integrable_norm_pow_four_of_memLp_four hOsum_mem
    have hOδ_int (δ : ι → Bool) := integrable_norm_pow_four_of_memLp_four (hOδ_mem δ)
    refine (integral_mono hO_int ((integrable_finsetSum _ fun δ _ ↦
      hOδ_int δ).const_mul _) hpt).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun δ _ ↦ hOδ_int δ]
    calc (256 : ℝ) * (2 : ℝ)⁻¹ ^ Fintype.card ι * ∑ δ : ι → Bool, ∫ ω, ‖Oδ δ ω‖ ^ 4 ∂P
        ≤ (256 : ℝ) * (2 : ℝ)⁻¹ ^ Fintype.card ι *
            ∑ _δ : ι → Bool, (M4 + 3 * s ^ 2) ^ 2 * ‖B‖ ^ 4 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ _ ↦
            offDiag_bool_fourth_moment_le hindep hmem hmean hvar hm4 hM4 B δ) (by positivity)
      _ = 256 * (M4 + 3 * s ^ 2) ^ 2 * ‖B‖ ^ 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [inv_pow]; field_simp
  have hDO_pt (ω : Ω) :
      ‖star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) - (s : ℂ) * B.trace‖ ^ 4 ≤
        8 * (‖Dsum ω‖ ^ 4 + ‖Osum ω‖ ^ 4) := by
    rw [hsplit]
    have h1 : ‖Dsum ω + Osum ω‖ ≤ ‖Dsum ω‖ + ‖Osum ω‖ := norm_add_le _ _
    have h2 : (‖Dsum ω‖ + ‖Osum ω‖) ^ 2 ≤ 2 * (‖Dsum ω‖ ^ 2 + ‖Osum ω‖ ^ 2) := by
      nlinarith [sq_nonneg (‖Dsum ω‖ - ‖Osum ω‖)]
    have h3 : (‖Dsum ω‖ ^ 2 + ‖Osum ω‖ ^ 2) ^ 2 ≤ 2 * (‖Dsum ω‖ ^ 4 + ‖Osum ω‖ ^ 4) := by
      nlinarith [sq_nonneg (‖Dsum ω‖ ^ 2 - ‖Osum ω‖ ^ 2)]
    have h4 : ‖Dsum ω + Osum ω‖ ^ 4 ≤ (‖Dsum ω‖ + ‖Osum ω‖) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 4
    calc ‖Dsum ω + Osum ω‖ ^ 4
        ≤ ((‖Dsum ω‖ + ‖Osum ω‖) ^ 2) ^ 2 := by
          have heq : ((‖Dsum ω‖ + ‖Osum ω‖) ^ 2) ^ 2 = (‖Dsum ω‖ + ‖Osum ω‖) ^ 4 := by ring
          rw [heq]; exact h4
      _ ≤ (2 * (‖Dsum ω‖ ^ 2 + ‖Osum ω‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      _ = 4 * (‖Dsum ω‖ ^ 2 + ‖Osum ω‖ ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * (‖Dsum ω‖ ^ 4 + ‖Osum ω‖ ^ 4)) := by linarith
      _ = 8 * (‖Dsum ω‖ ^ 4 + ‖Osum ω‖ ^ 4) := by ring
  have hDO_int : Integrable (fun ω ↦
      ‖star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) - (s : ℂ) * B.trace‖ ^ 4) P :=
    integrable_norm_pow_four_of_memLp_four
      ((hDsum_mem.add hOsum_mem).ae_eq (.of_forall fun ω ↦ (hsplit ω).symm))
  have hD4_int := integrable_norm_pow_four_of_memLp_four hDsum_mem
  have hO4_int := integrable_norm_pow_four_of_memLp_four hOsum_mem
  refine (integral_mono hDO_int ((hD4_int.add hO4_int).const_mul 8) hDO_pt).trans ?_
  rw [integral_const_mul]
  have hadd_eq : ∫ ω, ((fun ω ↦ ‖Dsum ω‖ ^ 4) + fun ω ↦ ‖Osum ω‖ ^ 4) ω ∂P =
      ∫ ω, ‖Dsum ω‖ ^ 4 ∂P + ∫ ω, ‖Osum ω‖ ^ 4 ∂P :=
    integral_add hD4_int hO4_int
  rw [hadd_eq]
  have hs4_le : s ^ 4 ≤ M4 ^ 2 := by
    have hsq := mul_self_le_mul_self (sq_nonneg s) hs2_le
    linarith [show (s ^ 2) * (s ^ 2) = s ^ 4 by ring, show M4 * M4 = M4 ^ 2 by ring]
  have hM4_comb : (M4 + 3 * s ^ 2) ^ 2 ≤ 16 * M4 ^ 2 := by
    have h1 : M4 + 3 * s ^ 2 ≤ 4 * M4 := by linarith
    have h2 := mul_self_le_mul_self (by positivity) h1
    linarith [show (M4 + 3 * s ^ 2) * (M4 + 3 * s ^ 2) = (M4 + 3 * s ^ 2) ^ 2 by ring,
      show (4 * M4) * (4 * M4) = 16 * M4 ^ 2 by ring]
  calc 8 * (∫ ω, ‖Dsum ω‖ ^ 4 ∂P + ∫ ω, ‖Osum ω‖ ^ 4 ∂P)
      ≤ 8 * ((M8 + s ^ 4 + 3 * M4 ^ 2) * ‖B‖ ^ 4 + 256 * (M4 + 3 * s ^ 2) ^ 2 * ‖B‖ ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add hD_bound hO_bound) (by norm_num)
    _ ≤ 8 * ((M8 + M4 ^ 2 + 3 * M4 ^ 2) * ‖B‖ ^ 4 + 256 * (16 * M4 ^ 2) * ‖B‖ ^ 4) := by
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (by linarith [hs4_le]) (pow_nonneg (norm_nonneg _) 4))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM4_comb (by norm_num))
            (pow_nonneg (norm_nonneg _) 4))) (by norm_num)
    _ = 8 * (M8 + 4100 * M4 ^ 2) * ‖B‖ ^ 4 := by ring

end FourthMomentQuadForm

end ProbabilityTheory
