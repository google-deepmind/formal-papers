module

public import PaperLib.Probability.RandomMatrixUniversality.WignerProductLaw

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Quadratic Large Deviation Inequalities and Schur Fluctuation Bounds for Real Wigner Ensembles

standard Lean axioms `L^{2q}` off-diagonal quadratic large deviation inequality via subset
decoupling,
centered diagonal-square LDI, rescaled Wigner row linear and Schur quadratic fluctuation LDIs,
and rough Frobenius/operator-norm tail bound.

## Main declarations

* `offDiag_indicator_eq_avg_subsets`, `offDiagQuadLDIConst`, `diagQuadLDIConst`,
  `integral_norm_pow_two_mul_offDiagQuad_le`, `integral_norm_pow_two_mul_diagQuad_le`.
* `wignerMomentBound`, `schurLDIConst`, `integral_norm_pow_two_mul_row_linear_le`,
  `integral_norm_pow_two_mul_row_schur_le`.
* `measureReal_l2_opNorm_gt_le`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Decoupled Off-Diagonal & Diagonal Quadratic LDIs -/

/-- Exact decoupling identity for off-diagonal indicators via averaging over all subsets `S ⊆ ι`:
for every `a, b : ι`, `1_{a ≠ b} = (4 / 2^|ι|) * ∑_{S ⊆ ι} 1_{a ∈ S ∧ b ∉ S}`. -/
theorem offDiag_indicator_eq_avg_subsets {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    (if a ≠ b then (1 : ℂ) else 0) =
      (4 : ℂ) / ((2 : ℂ) ^ Fintype.card ι) *
        ∑ S : Finset ι, (if a ∈ S ∧ b ∉ S then (1 : ℂ) else 0) := by
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ne_eq, not_false_eq_true, ↓reduceIte, Finset.sum_boole]
    let U : Finset ι := (Finset.univ.erase a).erase b
    have hcard_eq : (Finset.univ.filter fun S : Finset ι ↦ a ∈ S ∧ b ∉ S).card =
        U.powerset.card := by
      symm
      refine Finset.card_bij (fun T _ ↦ insert a T) ?_ ?_ ?_
      · intro T hT
        have hTU : T ⊆ U := Finset.mem_powerset.mp hT
        have hbU : b ∉ U := Finset.notMem_erase b _
        have hbT : b ∉ T := fun hb ↦ hbU (hTU hb)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨Or.inl trivial, fun h ↦ ?_⟩
        rcases h with hba | hb
        · exact hab hba.symm
        · exact hbT hb
      · intro T₁ hT₁ T₂ hT₂ heq
        have haU : a ∉ U := fun ha ↦
          (Finset.notMem_erase a Finset.univ) (Finset.mem_of_mem_erase ha)
        have ha₁ : a ∉ T₁ := fun h ↦ haU (Finset.mem_powerset.mp hT₁ h)
        have ha₂ : a ∉ T₂ := fun h ↦ haU (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun S : Finset ι ↦ S.erase a) heq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · intro S hS
        obtain ⟨haS, hbS⟩ := (Finset.mem_filter.mp hS).2
        refine ⟨S.erase a, Finset.mem_powerset.mpr fun x hx ↦ ?_, Finset.insert_erase haS⟩
        have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
        have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
        have hxb : x ≠ b := fun h ↦ hbS (h ▸ hxS)
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩
    have hUcard : U.card + 2 = Fintype.card ι := by
      have hb_in : b ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
      have h1 : U.card + 1 = (Finset.univ.erase a).card := Finset.card_erase_add_one hb_in
      have h2 : (Finset.univ.erase a).card + 1 = Fintype.card ι :=
        Finset.card_erase_add_one (Finset.mem_univ a)
      omega
    rw [hcard_eq, Finset.card_powerset]
    have hpow : (2 : ℂ) ^ Fintype.card ι = 4 * (2 : ℂ) ^ U.card := by
      rw [← hUcard, pow_add]; norm_num; ring
    have hne : (2 : ℂ) ^ U.card ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [hpow]
    push_cast
    field_simp [hne]

/-- Explicit constant for the `L^{2q}` off-diagonal quadratic large deviation inequality. -/
def offDiagQuadLDIConst (q : ℕ) (B : ℝ) : ℝ := 16 ^ q * linearComplexLDIConst q B ^ 2

/-- Definitional expansion of `offDiagQuadLDIConst`. -/
theorem offDiagQuadLDIConst_def (q : ℕ) (B : ℝ) :
    offDiagQuadLDIConst q B = 16 ^ q * linearComplexLDIConst q B ^ 2 := by rfl

/-- Positivity of `offDiagQuadLDIConst`. -/
theorem offDiagQuadLDIConst_pos (q : ℕ) {B : ℝ} (hB : 0 < B) :
    0 < offDiagQuadLDIConst q B := by
  rw [offDiagQuadLDIConst_def]
  exact mul_pos (by positivity) (sq_pos_of_pos (linearComplexLDIConst_pos q hB))

/-- Helper: integrability of `‖∑ a ∈ S, ∑ b ∈ Sᶜ, A a b * x a * x b‖ ^ (2 * q)` on `Measure.pi ν`
using only `2 * q`-th coordinate moments (since `a ∈ S` and `b ∈ Sᶜ` are distinct). -/
private lemma integrable_bipartite_quad_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)] {q : ℕ} {B : ℝ}
    (hmom : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * q → ∀ a : ι,
      MemLp id m (ν a) ∧ ∫ t, |t| ^ m ∂(ν a) ≤ B)
    (A : ι → ι → ℂ) (S : Finset ι) :
    Integrable (fun x : ι → ℝ ↦
        ‖∑ a ∈ S, ∑ b ∈ Sᶜ, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q))
      (Measure.pi ν) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hmeas : Measurable (fun x : ι → ℝ ↦
      ‖∑ a ∈ S, ∑ b ∈ Sᶜ, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q)) := by
    have hcont : Continuous (fun x : ι → ℝ ↦
        ‖∑ a ∈ S, ∑ b ∈ Sᶜ, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q)) := by fun_prop
    exact hcont.measurable
  let P : Finset (ι × ι) := S ×ˢ Sᶜ
  by_cases hP : P.card = 0
  · have hP0 : S ×ˢ Sᶜ = ∅ := Finset.card_eq_zero.mp hP
    have hzero : ∀ x : ι → ℝ, ∑ a ∈ S, ∑ b ∈ Sᶜ, A a b * (x a : ℂ) * (x b : ℂ) = 0 := fun x ↦ by
      rw [← Finset.sum_product', hP0, Finset.sum_empty]
    simp_rw [hzero, norm_zero, zero_pow (by omega : 2 * q ≠ 0)]
    exact integrable_const 0
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP)
  have hpt : ∀ x : ι → ℝ, ‖∑ a ∈ S, ∑ b ∈ Sᶜ, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q) ≤
      (P.card : ℝ) ^ (2 * q) * ∑ ab ∈ P,
        ‖A ab.1 ab.2‖ ^ (2 * q) * (|x ab.1| ^ (2 * q) * |x ab.2| ^ (2 * q)) := by
    intro x
    have h1 : ‖∑ a ∈ S, ∑ b ∈ Sᶜ, A a b * (x a : ℂ) * (x b : ℂ)‖ ≤
        ∑ ab ∈ P, ‖A ab.1 ab.2‖ * (|x ab.1| * |x ab.2|) := by
      rw [← Finset.sum_product']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _ ↦ ?_)
      simp [Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    have h2 : (∑ ab ∈ P, ‖A ab.1 ab.2‖ * (|x ab.1| * |x ab.2|)) ^ (2 * q) ≤
        (P.card : ℝ) ^ (2 * q) * ∑ ab ∈ P,
          (‖A ab.1 ab.2‖ * (|x ab.1| * |x ab.2|)) ^ (2 * q) := by
      have hconv := (convexOn_pow (𝕜 := ℝ) (2 * q)).map_sum_le
        (t := P) (w := fun _ ↦ (P.card : ℝ)⁻¹)
        (p := fun ab ↦ ‖A ab.1 ab.2‖ * (|x ab.1| * |x ab.2|))
        (fun _ _ ↦ inv_nonneg.mpr hPpos.le)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hPpos.ne'])
        (fun _ _ ↦ Set.mem_Ici.mpr (mul_nonneg (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))))
      simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hPpos.le (2 * q))
      have hlhs : (P.card : ℝ) ^ (2 * q) *
          ((P.card : ℝ)⁻¹ * ∑ ab ∈ P, ‖A ab.1 ab.2‖ * (|x ab.1| * |x ab.2|)) ^ (2 * q) =
          (∑ ab ∈ P, ‖A ab.1 ab.2‖ * (|x ab.1| * |x ab.2|)) ^ (2 * q) := by
        rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hPpos.ne', one_mul]
      rw [hlhs] at hmul
      refine hmul.trans ?_
      have hge1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP
      have hinv_le : (P.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (pow_nonneg hPpos.le _) hinv_le)
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by positivity) _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans (h2.trans (le_of_eq ?_))
    congr 1
    exact Finset.sum_congr rfl fun ab _ ↦ by rw [mul_pow, mul_pow]
  have hdom : Integrable (fun x : ι → ℝ ↦ (P.card : ℝ) ^ (2 * q) * ∑ ab ∈ P,
      ‖A ab.1 ab.2‖ ^ (2 * q) * (|x ab.1| ^ (2 * q) * |x ab.2| ^ (2 * q))) (Measure.pi ν) := by
    refine Integrable.const_mul (integrable_finsetSum P fun ab hab ↦ ?_) _
    have hne : ab.1 ≠ ab.2 := by
      have hmem := Finset.mem_product.mp hab
      intro heq
      exact (Finset.mem_compl.mp hmem.2) (heq ▸ hmem.1)
    have hfac : ∀ x : ι → ℝ, |x ab.1| ^ (2 * q) * |x ab.2| ^ (2 * q) =
        ∏ c : ι, (if c = ab.1 ∨ c = ab.2 then |x c| ^ (2 * q) else 1) := fun x ↦ by
      rw [← Finset.prod_subset (s₁ := {ab.1, ab.2}) (Finset.subset_univ _)]
      · rw [Finset.prod_pair hne]; simp
      · intro c _ hc
        have hc1 : c ≠ ab.1 := fun h ↦ hc (by simp [h])
        have hc2 : c ≠ ab.2 := fun h ↦ hc (by simp [h])
        simp [hc1, hc2]
    refine Integrable.const_mul ?_ _
    simp_rw [hfac]
    refine Integrable.fintype_prod
      (f := fun c (t : ℝ) ↦ if c = ab.1 ∨ c = ab.2 then |t| ^ (2 * q) else 1) fun c ↦ ?_
    by_cases hc : c = ab.1 ∨ c = ab.2
    · simp only [hc, ↓reduceIte]
      simpa [Real.norm_eq_abs] using
        (hmom (2 * q) (by omega) le_rfl c).1.integrable_norm_pow (by omega)
    · simp only [hc, ↓reduceIte]
      exact integrable_const 1
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact hpt x

/-- **Bipartite decoupled quadratic LDI** for a fixed subset `S : Finset ι`. -/
private lemma integral_norm_pow_two_mul_bipartiteQuad_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)] {q : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (hzero : ∀ a, ∫ t, t ∂(ν a) = 0)
    (hmom : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * q → ∀ a : ι,
      MemLp id m (ν a) ∧ ∫ t, |t| ^ m ∂(ν a) ≤ B)
    (A : ι → ι → ℂ) (S : Finset ι) :
    ∫ x : ι → ℝ, ‖∑ a ∈ S, ∑ b ∈ Sᶜ, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q) ∂(Measure.pi ν) ≤
      linearComplexLDIConst q B ^ 2 * (∑ a ∈ S, ∑ b ∈ Sᶜ, ‖A a b‖ ^ 2) ^ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [linearComplexLDIConst_def, linearLDIConst_def, probReal_univ]
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hCpos : 0 < linearComplexLDIConst q B := linearComplexLDIConst_pos q hBpos
  let ν₁ : {a : ι // a ∈ S} → Measure ℝ := fun a ↦ ν a.val
  let ν₂ : {b : ι // b ∉ S} → Measure ℝ := fun b ↦ ν b.val
  have hmp0 := measurePreserving_piEquivPiSubtypeProd ν (fun a ↦ a ∈ S)
  have hmeas_eq : ((@Measure.pi _ _ (Subtype.fintype fun a ↦ a ∈ S) _ fun i ↦ ν i.val).prod
        (Measure.pi fun i ↦ ν i.val)) = (Measure.pi ν₁).prod (Measure.pi ν₂) := by
    congr!
  have hmp : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (fun a ↦ a ∈ S))
      (Measure.pi ν) ((Measure.pi ν₁).prod (Measure.pi ν₂)) := hmeas_eq ▸ hmp0
  let embCompl : {b : ι // b ∈ Sᶜ} ↪ {b : ι // b ∉ S} :=
    ⟨fun b ↦ ⟨b.val, Finset.mem_compl.mp b.property⟩,
      fun b₁ b₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hcomp_univ : Sᶜ.attach.map embCompl = (Finset.univ : Finset {b : ι // b ∉ S}) := by
    ext ⟨b, hb⟩
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Finset.mem_univ, iff_true]
    exact ⟨⟨b, Finset.mem_compl.mpr hb⟩, rfl⟩
  let F : ({a : ι // a ∈ S} → ℝ) × ({b : ι // b ∉ S} → ℝ) → ℝ := fun y ↦
    ‖∑ a : {a : ι // a ∈ S}, (∑ b : {b : ι // b ∉ S}, A a.val b.val * (y.2 b : ℂ)) *
        (y.1 a : ℂ)‖ ^ (2 * q)
  have hF_eq : ∀ x : ι → ℝ, ‖∑ a ∈ S, ∑ b ∈ Sᶜ, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q) =
      F (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (fun a ↦ a ∈ S) x) := fun x ↦ by
    dsimp only [F, MeasurableEquiv.piEquivPiSubtypeProd]
    congr 2
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_attach Sᶜ, Finset.sum_mul, ← hcomp_univ, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change A a.val b.val * (x a.val : ℂ) * (x b.val : ℂ) =
        A a.val b.val * (x b.val : ℂ) * (x a.val : ℂ)
    ring
  have hF_int : Integrable F ((Measure.pi ν₁).prod (Measure.pi ν₂)) := by
    have hint_orig := integrable_bipartite_quad_pow hmom A S
    have hcomp : Integrable (F ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (fun a ↦ a ∈ S))
        (Measure.pi ν) := by simpa only [Function.comp_def, ← hF_eq] using hint_orig
    exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp hcomp
  have hsplit : ∫ x : ι → ℝ, ‖∑ a ∈ S, ∑ b ∈ Sᶜ, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q)
        ∂(Measure.pi ν) =
      ∫ y₂ : {b : ι // b ∉ S} → ℝ, (∫ y₁ : {a : ι // a ∈ S} → ℝ, F (y₁, y₂) ∂(Measure.pi ν₁))
        ∂(Measure.pi ν₂) := by
    simp_rw [hF_eq]
    rw [hmp.integral_comp' (g := F)]
    exact integral_prod_symm F hF_int
  rw [hsplit]
  have hinner_bd : ∀ y₂ : {b : ι // b ∉ S} → ℝ,
      ∫ y₁ : {a : ι // a ∈ S} → ℝ, F (y₁, y₂) ∂(Measure.pi ν₁) ≤
        linearComplexLDIConst q B *
          (∑ a : {a : ι // a ∈ S}, ‖∑ b : {b : ι // b ∉ S}, A a.val b.val * (y₂ b : ℂ)‖ ^ 2) ^ q :=
    fun y₂ ↦ (integral_norm_pow_two_mul_sum_le hB (fun a : {a : ι // a ∈ S} ↦ hzero a.val)
      (fun m hm1 hm2 (a : {a : ι // a ∈ S}) ↦ hmom m hm1 hm2 a.val)
      (fun a : {a : ι // a ∈ S} ↦ ∑ b : {b : ι // b ∉ S}, A a.val b.val * (y₂ b : ℂ))).2
  let w : {a : ι // a ∈ S} → ℝ := fun a ↦ ∑ b : {b : ι // b ∉ S}, ‖A a.val b.val‖ ^ 2
  set W : ℝ := ∑ a : {a : ι // a ∈ S}, w a
  have hW_eq : W = ∑ a ∈ S, ∑ b ∈ Sᶜ, ‖A a b‖ ^ 2 := by
    dsimp only [W, w]
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_attach Sᶜ, ← hcomp_univ, Finset.sum_map]
    rfl
  rw [← hW_eq]
  have hw_nn : ∀ a, 0 ≤ w a := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hW0 : W = 0
  · have hA0 : ∀ (a : {a : ι // a ∈ S}) (b : {b : ι // b ∉ S}), A a.val b.val = 0 := fun a b ↦ by
      have hwa0 : w a = 0 := le_antisymm
        (by
          rw [← hW0]
          exact Finset.single_le_sum (f := w) (fun a' _ ↦ hw_nn a') (Finset.mem_univ a))
        (hw_nn a)
      have hsq0 : ‖A a.val b.val‖ ^ 2 = 0 := le_antisymm
        (by
          rw [← hwa0]
          exact Finset.single_le_sum (f := fun b' : {b : ι // b ∉ S} ↦ ‖A a.val b'.val‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b))
        (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hF0 : ∀ y, F y = 0 := fun y ↦ by simp [F, hA0, zero_pow (by omega : 2 * q ≠ 0)]
    simp [hF0, hW0, zero_pow hq.ne']
  have hW_pos : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ hw_nn _) (Ne.symm hW0)
  let Spos : Finset {a : ι // a ∈ S} := Finset.univ.filter fun a ↦ 0 < w a
  have hW_Spos : ∑ a ∈ Spos, w a = W := by
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    have hle : w a ≤ 0 := by
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha; exact ha
    exact le_antisymm hle (hw_nn a)
  let G : ({b : ι // b ∉ S} → ℝ) → ℝ := fun y₂ ↦
    linearComplexLDIConst q B * W ^ q * ∑ a ∈ Spos, (w a / W) *
      (‖∑ b : {b : ι // b ∉ S}, A a.val b.val * (y₂ b : ℂ)‖ ^ (2 * q) / w a ^ q)
  have houter_pt : ∀ y₂ : {b : ι // b ∉ S} → ℝ,
      ∫ y₁ : {a : ι // a ∈ S} → ℝ, F (y₁, y₂) ∂(Measure.pi ν₁) ≤ G y₂ := fun y₂ ↦ by
    refine (hinner_bd y₂).trans ?_
    dsimp only [G]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCpos.le
    have hsum_eq : ∑ a : {a : ι // a ∈ S},
          ‖∑ b : {b : ι // b ∉ S}, A a.val b.val * (y₂ b : ℂ)‖ ^ 2 =
        ∑ a ∈ Spos, ‖∑ b : {b : ι // b ∉ S}, A a.val b.val * (y₂ b : ℂ)‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
      have hwa0 : w a = 0 := le_antisymm
        (by simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha; exact ha)
        (hw_nn a)
      have hAb0 : ∀ b : {b : ι // b ∉ S}, A a.val b.val = 0 := fun b ↦ by
        have hsq0 : ‖A a.val b.val‖ ^ 2 = 0 := le_antisymm
          (by
            rw [← hwa0]
            exact Finset.single_le_sum (f := fun b' : {b : ι // b ∉ S} ↦ ‖A a.val b'.val‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b))
          (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      simp [hAb0]
    rw [hsum_eq]
    have hconv := (convexOn_pow (𝕜 := ℝ) q).map_sum_le
      (t := Spos) (w := fun a ↦ w a / W)
      (p := fun a ↦ ‖∑ b : {b : ι // b ∉ S}, A a.val b.val * (y₂ b : ℂ)‖ ^ 2 / w a)
      (fun a _ ↦ div_nonneg (hw_nn a) hW_pos.le)
      (by rw [← Finset.sum_div, hW_Spos, div_self hW_pos.ne'])
      (fun a _ ↦ Set.mem_Ici.mpr (div_nonneg (sq_nonneg _) (hw_nn a)))
    simp only [smul_eq_mul] at hconv
    have hlin_sum : ∑ a ∈ Spos, (w a / W) *
          (‖∑ b : {b : ι // b ∉ S}, A a.val b.val * (y₂ b : ℂ)‖ ^ 2 / w a) =
        W⁻¹ * ∑ a ∈ Spos, ‖∑ b : {b : ι // b ∉ S}, A a.val b.val * (y₂ b : ℂ)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hwa_pos : 0 < w a := (Finset.mem_filter.mp ha).2
      field_simp [hwa_pos.ne', hW_pos.ne']
    rw [hlin_sum] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hW_pos.le q)
    have hlhs : W ^ q *
        (W⁻¹ * ∑ a ∈ Spos, ‖∑ b : {b : ι // b ∉ S}, A a.val b.val * (y₂ b : ℂ)‖ ^ 2) ^ q =
        (∑ a ∈ Spos, ‖∑ b : {b : ι // b ∉ S}, A a.val b.val * (y₂ b : ℂ)‖ ^ 2) ^ q := by
      rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hW_pos.ne', one_mul]
    rw [hlhs] at hmul
    refine hmul.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [div_pow, ← pow_mul]
  have hG_int : Integrable G (Measure.pi ν₂) := by
    refine Integrable.const_mul (integrable_finsetSum Spos fun a _ ↦ ?_) _
    have hl := (integral_norm_pow_two_mul_sum_le hB (fun b : {b : ι // b ∉ S} ↦ hzero b.val)
      (fun m hm1 hm2 (b : {b : ι // b ∉ S}) ↦ hmom m hm1 hm2 b.val)
      (fun b : {b : ι // b ∉ S} ↦ A a.val b.val)).1
    exact (hl.div_const _).const_mul _
  calc ∫ y₂ : {b : ι // b ∉ S} → ℝ, (∫ y₁ : {a : ι // a ∈ S} → ℝ, F (y₁, y₂) ∂(Measure.pi ν₁))
        ∂(Measure.pi ν₂)
      ≤ ∫ y₂ : {b : ι // b ∉ S} → ℝ, G y₂ ∂(Measure.pi ν₂) :=
        integral_mono (hF_int.integral_prod_right) hG_int houter_pt
    _ = linearComplexLDIConst q B * W ^ q * ∑ a ∈ Spos, (w a / W) *
          ((∫ y₂, ‖∑ b : {b : ι // b ∉ S}, A a.val b.val * (y₂ b : ℂ)‖ ^ (2 * q) ∂(Measure.pi ν₂)) /
            w a ^ q) := by
        dsimp only [G]
        rw [integral_const_mul, integral_finsetSum Spos fun a _ ↦
          (((integral_norm_pow_two_mul_sum_le hB (fun b : {b : ι // b ∉ S} ↦ hzero b.val)
            (fun m hm1 hm2 (b : {b : ι // b ∉ S}) ↦ hmom m hm1 hm2 b.val)
            (fun b : {b : ι // b ∉ S} ↦ A a.val b.val)).1).div_const _).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_const_mul, integral_div]
    _ ≤ linearComplexLDIConst q B * W ^ q *
          ∑ a ∈ Spos, (w a / W) * linearComplexLDIConst q B := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha ↦ ?_) (by positivity)
        have hwa_pos : 0 < w a := (Finset.mem_filter.mp ha).2
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hwa_pos.le hW_pos.le)
        have hbd := (integral_norm_pow_two_mul_sum_le hB (fun b : {b : ι // b ∉ S} ↦ hzero b.val)
          (fun m hm1 hm2 (b : {b : ι // b ∉ S}) ↦ hmom m hm1 hm2 b.val)
          (fun b : {b : ι // b ∉ S} ↦ A a.val b.val)).2
        exact (div_le_iff₀ (pow_pos hwa_pos q)).mpr hbd
    _ = linearComplexLDIConst q B ^ 2 * W ^ q := by
        rw [← Finset.sum_mul, ← Finset.sum_div, hW_Spos, div_self hW_pos.ne', one_mul]
        ring

/-- **Off-diagonal quadratic `L^{2q}` large deviation inequality** via decoupling on `Measure.pi ν`:
`∫ ‖∑_{a ≠ b} A a b * x a * x b‖^(2q) ≤ offDiagQuadLDIConst q B * (∑_{a ≠ b} ‖A a b‖^2)^q`. -/
theorem integral_norm_pow_two_mul_offDiagQuad_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)] {q : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (hzero : ∀ a, ∫ t, t ∂(ν a) = 0)
    (hmom : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * q → ∀ a : ι,
      MemLp id m (ν a) ∧ ∫ t, |t| ^ m ∂(ν a) ≤ B)
    (A : ι → ι → ℂ) :
    Integrable (fun x : ι → ℝ ↦
        ‖∑ a : ι, ∑ b ∈ Finset.univ.erase a, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q))
      (Measure.pi ν) ∧
    ∫ x : ι → ℝ,
        ‖∑ a : ι, ∑ b ∈ Finset.univ.erase a, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q)
        ∂(Measure.pi ν) ≤
      offDiagQuadLDIConst q B * (∑ a : ι, ∑ b ∈ Finset.univ.erase a, ‖A a b‖ ^ 2) ^ q := by
  let Q : Finset ι → (ι → ℝ) → ℂ := fun S x ↦
    ∑ a ∈ S, ∑ b ∈ Sᶜ, A a b * (x a : ℂ) * (x b : ℂ)
  have hdec : ∀ x : ι → ℝ,
      ∑ a : ι, ∑ b ∈ Finset.univ.erase a, A a b * (x a : ℂ) * (x b : ℂ) =
        ((4 : ℂ) / ((2 : ℂ) ^ Fintype.card ι)) * ∑ S : Finset ι, Q S x := fun x ↦ by
    have hstep1 : ∑ a : ι, ∑ b ∈ Finset.univ.erase a, A a b * (x a : ℂ) * (x b : ℂ) =
        ∑ a : ι, ∑ b : ι, (if a ≠ b then (1 : ℂ) else 0) * (A a b * (x a : ℂ) * (x b : ℂ)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext b; simp [ne_comm]) fun _ _ ↦ rfl
    rw [hstep1]
    have hstep2 : ∀ a b : ι,
        (if a ≠ b then (1 : ℂ) else 0) * (A a b * (x a : ℂ) * (x b : ℂ)) =
          ((4 : ℂ) / ((2 : ℂ) ^ Fintype.card ι)) *
            ∑ S : Finset ι, (if a ∈ S ∧ b ∉ S then (1 : ℂ) else 0) *
              (A a b * (x a : ℂ) * (x b : ℂ)) := fun a b ↦ by
      rw [offDiag_indicator_eq_avg_subsets, mul_assoc, Finset.sum_mul]
    simp_rw [hstep2, ← Finset.mul_sum]
    congr 1
    calc ∑ a : ι, ∑ b : ι, ∑ S : Finset ι,
            (if a ∈ S ∧ b ∉ S then (1 : ℂ) else 0) * (A a b * (x a : ℂ) * (x b : ℂ))
        = ∑ a : ι, ∑ S : Finset ι, ∑ b : ι,
            (if a ∈ S ∧ b ∉ S then (1 : ℂ) else 0) * (A a b * (x a : ℂ) * (x b : ℂ)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ S : Finset ι, ∑ a : ι, ∑ b : ι,
            (if a ∈ S ∧ b ∉ S then (1 : ℂ) else 0) * (A a b * (x a : ℂ) * (x b : ℂ)) :=
          Finset.sum_comm
      _ = ∑ S : Finset ι, Q S x := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          dsimp only [Q]
          rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ _)]
          · refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [← Finset.sum_subset (s₁ := Sᶜ) (Finset.subset_univ _)]
            · refine Finset.sum_congr rfl fun b hb ↦ ?_
              have hnb : b ∉ S := Finset.mem_compl.mp hb
              simp [ha, hnb]
            · intro b _ hbc
              have hbS : b ∈ S := by simpa [Finset.mem_compl] using hbc
              simp [hbS]
          · intro a _ haS
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [haS]
  have hpt : ∀ x : ι → ℝ,
      ‖∑ a : ι, ∑ b ∈ Finset.univ.erase a, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q) ≤
        16 ^ q * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ S : Finset ι, ‖Q S x‖ ^ (2 * q)) := by
    intro x
    rw [hdec x, norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_ofNat, mul_pow]
    have h4 : (4 : ℝ) ^ (2 * q) = 16 ^ q := by rw [pow_mul]; norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
    rw [div_pow, h4, div_eq_mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htri : ‖∑ S : Finset ι, Q S x‖ ≤ ∑ S : Finset ι, ‖Q S x‖ := norm_sum_le _ _
    have hconv := (convexOn_pow (𝕜 := ℝ) (2 * q)).map_sum_le
      (t := (Finset.univ : Finset (Finset ι)))
      (w := fun _ ↦ ((2 : ℝ) ^ Fintype.card ι)⁻¹)
      (p := fun S ↦ ‖Q S x‖)
      (fun _ _ ↦ inv_nonneg.mpr h2pos.le)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
        push_cast
        exact mul_inv_cancel₀ h2pos.ne')
      (fun _ _ ↦ Set.mem_Ici.mpr (norm_nonneg _))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    calc (((2 : ℝ) ^ Fintype.card ι) ^ (2 * q))⁻¹ * ‖∑ S : Finset ι, Q S x‖ ^ (2 * q)
        = (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ‖∑ S : Finset ι, Q S x‖) ^ (2 * q) := by
          rw [mul_pow, inv_pow]
      _ ≤ (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ S : Finset ι, ‖Q S x‖) ^ (2 * q) :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr h2pos.le)) _
      _ ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ S : Finset ι, ‖Q S x‖ ^ (2 * q) := hconv
  have hQ_int : ∀ S : Finset ι, Integrable (fun x : ι → ℝ ↦ ‖Q S x‖ ^ (2 * q)) (Measure.pi ν) :=
    fun S ↦ integrable_bipartite_quad_pow hmom A S
  have hmeas : Measurable (fun x : ι → ℝ ↦
      ‖∑ a : ι, ∑ b ∈ Finset.univ.erase a, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q)) := by
    have hcont : Continuous (fun x : ι → ℝ ↦
        ‖∑ a : ι, ∑ b ∈ Finset.univ.erase a, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q)) := by
      fun_prop
    exact hcont.measurable
  have hdom : Integrable (fun x : ι → ℝ ↦
      16 ^ q * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ S : Finset ι, ‖Q S x‖ ^ (2 * q)))
      (Measure.pi ν) :=
    ((integrable_finsetSum _ fun S _ ↦ hQ_int S).const_mul _).const_mul _
  have hint : Integrable (fun x : ι → ℝ ↦
      ‖∑ a : ι, ∑ b ∈ Finset.univ.erase a, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q))
      (Measure.pi ν) := by
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hpt x
  refine ⟨hint, ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hS_sub : ∀ S : Finset ι,
      ∑ a ∈ S, ∑ b ∈ Sᶜ, ‖A a b‖ ^ 2 ≤ ∑ a : ι, ∑ b ∈ Finset.univ.erase a, ‖A a b‖ ^ 2 := by
    intro S
    refine (Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ sq_nonneg _)).trans
      (Finset.sum_le_univ_sum_of_nonneg (s := S) fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    intro b hb
    exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_compl.mp hb) (h ▸ ha), Finset.mem_univ b⟩
  calc ∫ x : ι → ℝ,
        ‖∑ a : ι, ∑ b ∈ Finset.univ.erase a, A a b * (x a : ℂ) * (x b : ℂ)‖ ^ (2 * q)
        ∂(Measure.pi ν)
      ≤ ∫ x : ι → ℝ, 16 ^ q * (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ S : Finset ι, ‖Q S x‖ ^ (2 * q)) ∂(Measure.pi ν) :=
        integral_mono hint hdom hpt
    _ = 16 ^ q * (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ S : Finset ι, ∫ x, ‖Q S x‖ ^ (2 * q) ∂(Measure.pi ν)) := by
        rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun S _ ↦ hQ_int S]
    _ ≤ 16 ^ q * (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ _ : Finset ι, linearComplexLDIConst q B ^ 2 *
            (∑ a : ι, ∑ b ∈ Finset.univ.erase a, ‖A a b‖ ^ 2) ^ q) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun S _ ↦ ?_) (inv_nonneg.mpr h2pos.le)) (by positivity)
        refine (integral_norm_pow_two_mul_bipartiteQuad_le hB hzero hmom A S).trans ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (hS_sub S) q) (sq_nonneg _)
    _ = offDiagQuadLDIConst q B * (∑ a : ι, ∑ b ∈ Finset.univ.erase a, ‖A a b‖ ^ 2) ^ q := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
        push_cast
        rw [← mul_assoc ((2 : ℝ) ^ Fintype.card ι)⁻¹, inv_mul_cancel₀ h2pos.ne', one_mul,
          offDiagQuadLDIConst_def]; ring

/-- Explicit constant for the `L^{2q}` centered diagonal-square large deviation inequality. -/
def diagQuadLDIConst (q : ℕ) (B : ℝ) : ℝ :=
  linearComplexLDIConst q (2 ^ (2 * q + 1) * B ^ (2 * q))

/-- Definitional expansion of `diagQuadLDIConst`. -/
theorem diagQuadLDIConst_def (q : ℕ) (B : ℝ) :
    diagQuadLDIConst q B = linearComplexLDIConst q (2 ^ (2 * q + 1) * B ^ (2 * q)) := by rfl

/-- **Centered diagonal-square `L^{2q}` large deviation inequality** on `Measure.pi ν`:
using `4q`-th coordinate moments `≤ B`,
`∫ ‖∑ a, d a * (x a ^ 2 - E[x a ^ 2])‖^(2q) ≤ diagQuadLDIConst q B * (∑ a, ‖d a‖^2)^q`. -/
theorem integral_norm_pow_two_mul_diagQuad_le {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)] {q : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (hmom : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * q → ∀ a : ι,
      MemLp id m (ν a) ∧ ∫ t, |t| ^ m ∂(ν a) ≤ B)
    (d : ι → ℂ) :
    Integrable (fun x : ι → ℝ ↦
        ‖∑ a : ι, d a * ((x a ^ 2 - ∫ t, t ^ 2 ∂(ν a) : ℝ) : ℂ)‖ ^ (2 * q)) (Measure.pi ν) ∧
    ∫ x : ι → ℝ,
        ‖∑ a : ι, d a * ((x a ^ 2 - ∫ t, t ^ 2 ∂(ν a) : ℝ) : ℂ)‖ ^ (2 * q) ∂(Measure.pi ν) ≤
      diagQuadLDIConst q B * (∑ a : ι, ‖d a‖ ^ 2) ^ q := by
  classical
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨by simp, ?_⟩
    simp [diagQuadLDIConst_def, linearComplexLDIConst_def, linearLDIConst_def, probReal_univ]
  let g : ι → ℝ → ℝ := fun a t ↦ t ^ 2 - ∫ s, s ^ 2 ∂(ν a)
  have hg_meas : ∀ a, Measurable (g a) := fun a ↦
    ((continuous_pow 2).sub continuous_const).measurable
  let ν' : ι → Measure ℝ := fun a ↦ (ν a).map (g a)
  have hprob' : ∀ a, IsProbabilityMeasure (ν' a) := fun _ ↦ inferInstance
  set B' : ℝ := 2 ^ (2 * q + 1) * B ^ (2 * q)
  have hB'1 : 1 ≤ B' := by
    have h1 : (1 : ℝ) ≤ 2 ^ (2 * q + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ B ^ (2 * q) := one_le_pow₀ hB
    nlinarith
  have hzero' : ∀ a, ∫ s, s ∂(ν' a) = 0 := fun a ↦ by
    dsimp only [ν']
    rw [integral_map (f := fun s : ℝ ↦ s) (hg_meas a).aemeasurable aestronglyMeasurable_id]
    have hsq_int : Integrable (fun t : ℝ ↦ t ^ 2) (ν a) :=
      (hmom 2 (by decide) (by omega) a).1.integrable_sq
    rw [integral_sub hsq_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hmom' : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * q → ∀ a : ι,
      MemLp id m (ν' a) ∧ ∫ s, |s| ^ m ∂(ν' a) ≤ B' := by
    intro m hm1 hm2 a
    have h2m : 2 * m ≤ 4 * q := by omega
    have hv_nn : 0 ≤ ∫ s, s ^ 2 ∂(ν a) := integral_nonneg fun _ ↦ sq_nonneg _
    have hv_le : ∫ s, s ^ 2 ∂(ν a) ≤ B := by
      have h := (hmom 2 (by decide) (by omega) a).2
      simpa [sq_abs] using h
    have hmem_sq : MemLp (fun t : ℝ ↦ t ^ 2) m (ν a) := by
      have h2 := (hmom (2 * m) (by omega) h2m a).1
      have hmeas_sq : AEStronglyMeasurable (fun t : ℝ ↦ t ^ 2) (ν a) :=
        (continuous_pow 2).measurable.aestronglyMeasurable
      rw [memLp_iff_lintegral_rpow_eNorm_lt_top
        (by exact_mod_cast (show m ≠ 0 by omega)) (ENNReal.natCast_ne_top m) hmeas_sq]
      have h2fin := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
        (by exact_mod_cast (show (2 * m : ℕ) ≠ 0 by omega))
        (ENNReal.natCast_ne_top (2 * m)) h2.eLpNorm_lt_top
      have heq : (∫⁻ t, ‖t ^ 2‖ₑ ^ (m : ℝ) ∂(ν a)) =
          ∫⁻ t, ‖t‖ₑ ^ (((2 * m : ℕ) : ℝ)) ∂(ν a) := by
        refine lintegral_congr fun t ↦ ?_
        rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        push_cast; ring_nf
      rw [ENNReal.toReal_natCast, heq]
      simpa [ENNReal.toReal_natCast] using h2fin
    have hmem_g : MemLp (g a) m (ν a) := hmem_sq.sub (memLp_const _)
    refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id (hg_meas a).aemeasurable).mpr hmem_g, ?_⟩
    dsimp only [ν']
    have habs_meas : Measurable (fun s : ℝ ↦ |s| ^ m) :=
      (continuous_abs.pow m).measurable
    rw [integral_map (f := fun s : ℝ ↦ |s| ^ m) (hg_meas a).aemeasurable
      habs_meas.aestronglyMeasurable]
    have hpt : ∀ t : ℝ, |g a t| ^ m ≤ 2 ^ m * (|t| ^ (2 * m) + (∫ s, s ^ 2 ∂(ν a)) ^ m) := by
      intro t
      dsimp only [g]
      rw [sub_eq_add_neg]
      refine (abs_add_pow_le_two_pow _ _ m).trans (le_of_eq ?_)
      rw [abs_pow, ← pow_mul, abs_neg, abs_of_nonneg hv_nn]
    have hi_lhs : Integrable (fun t : ℝ ↦ |g a t| ^ m) (ν a) := by
      simpa [Real.norm_eq_abs] using hmem_g.integrable_norm_pow (by omega)
    have hi_pow : Integrable (fun t : ℝ ↦ |t| ^ (2 * m)) (ν a) := by
      simpa [Real.norm_eq_abs] using
        (hmom (2 * m) (by omega) h2m a).1.integrable_norm_pow (by omega)
    calc ∫ t, |g a t| ^ m ∂(ν a)
        ≤ ∫ t, 2 ^ m * (|t| ^ (2 * m) + (∫ s, s ^ 2 ∂(ν a)) ^ m) ∂(ν a) :=
          integral_mono hi_lhs ((hi_pow.add (integrable_const _)).const_mul _) hpt
      _ = 2 ^ m * ((∫ t, |t| ^ (2 * m) ∂(ν a)) + (∫ s, s ^ 2 ∂(ν a)) ^ m) := by
          rw [integral_const_mul, integral_add hi_pow (integrable_const _), integral_const,
            probReal_univ, one_smul]
      _ ≤ 2 ^ m * (B + B ^ m) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hmom (2 * m) (by omega) h2m a).2 (pow_le_pow_left₀ hv_nn hv_le m))
            (by positivity)
      _ ≤ 2 ^ (2 * q) * (B ^ (2 * q) + B ^ (2 * q)) := by
          refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hm2) ?_ (by positivity) (by positivity)
          have hB1 : B ≤ B ^ (2 * q) := by
            conv_lhs => rw [← pow_one B]
            exact pow_le_pow_right₀ hB (by omega)
          exact add_le_add hB1 (pow_le_pow_right₀ hB hm2)
      _ = B' := by dsimp only [B']; ring
  have hlin := integral_norm_pow_two_mul_sum_le hB'1 hzero' hmom' d
  have hmap := measure_pi_map_comp (ν := ν) g hg_meas
  have hG_meas : Measurable (fun x : ι → ℝ ↦ fun a ↦ g a (x a)) :=
    Measurable.of_eval fun a ↦ (hg_meas a).comp (measurable_pi_apply a)
  have hf_cont : Continuous (fun y : ι → ℝ ↦ ‖∑ a : ι, d a * (y a : ℂ)‖ ^ (2 * q)) := by fun_prop
  have hint_orig : Integrable (fun x : ι → ℝ ↦
      ‖∑ a : ι, d a * ((x a ^ 2 - ∫ t, t ^ 2 ∂(ν a) : ℝ) : ℂ)‖ ^ (2 * q)) (Measure.pi ν) := by
    have h1 := hlin.1
    rw [← hmap] at h1
    exact (integrable_map_measure hf_cont.measurable.aestronglyMeasurable
      hG_meas.aemeasurable).mp h1
  refine ⟨hint_orig, ?_⟩
  have heq : ∫ x : ι → ℝ, ‖∑ a : ι, d a * ((x a ^ 2 - ∫ t, t ^ 2 ∂(ν a) : ℝ) : ℂ)‖ ^ (2 * q)
        ∂(Measure.pi ν) =
      ∫ y : ι → ℝ, ‖∑ a : ι, d a * (y a : ℂ)‖ ^ (2 * q) ∂(Measure.pi ν') := by
    rw [← hmap, integral_map hG_meas.aemeasurable hf_cont.measurable.aestronglyMeasurable]
  rw [heq, diagQuadLDIConst_def]
  exact hlin.2

/-! ### Section 2: Scaled Wigner Row LDIs, Schur Fluctuation LDI, and Rough Norm Bound -/

/-- Uniform rescaled moment bound `max 1 (∑_{m=1}^{2q} μ m)` for a Wigner moment sequence `μ`. -/
def wignerMomentBound (μ : ℕ → ℝ) (q : ℕ) : ℝ :=
  max 1 (∑ m ∈ Finset.Icc 1 (2 * q), μ m)

/-- Definitional expansion of `wignerMomentBound`. -/
theorem wignerMomentBound_def (μ : ℕ → ℝ) (q : ℕ) :
    wignerMomentBound μ q = max 1 (∑ m ∈ Finset.Icc 1 (2 * q), μ m) := by rfl

/-- `wignerMomentBound μ 0 = 1`. -/
@[simp]
theorem wignerMomentBound_zero (μ : ℕ → ℝ) : wignerMomentBound μ 0 = 1 := by
  simp [wignerMomentBound_def]

/-- `wignerMomentBound μ q ≥ 1`. -/
theorem one_le_wignerMomentBound (μ : ℕ → ℝ) (q : ℕ) : 1 ≤ wignerMomentBound μ q :=
  le_max_left _ _

/-- Any `m ∈ [1, 2q]` satisfies `μ m ≤ wignerMomentBound μ q` if `μ` is positive on `[1, 2q]`. -/
theorem le_wignerMomentBound {μ : ℕ → ℝ} {q m : ℕ}
    (hpos : ∀ r, 1 ≤ r → 0 < μ r) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * q) :
    μ m ≤ wignerMomentBound μ q := by
  rw [wignerMomentBound_def]
  refine (Finset.single_le_sum (fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).le)
    (Finset.mem_Icc.mpr ⟨hm1, hm2⟩)).trans (le_max_right _ _)

/-- Rescaled row-`i` off-diagonal **Linear LDI** for a standard real Wigner family:
integrating over `y : {k : Fin N // k ≠ i} → ℝ` with product law `k ↦ ν (upperTriIdx i k.1)` yields
`∫ ‖∑_{k ≠ i} b k * y k‖^(2q) ≤ linearComplexLDIConst q (wignerMomentBound μ q) *`
`(N⁻¹ ∑ ‖b k‖²)^q`. -/
theorem integral_norm_pow_two_mul_row_linear_le {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ) (i : Fin N) (q : ℕ)
    (b : {k : Fin N // k ≠ i} → ℂ) :
    let νRow : {k : Fin N // k ≠ i} → Measure ℝ := fun k ↦ ν (upperTriIdx i k.val)
    Integrable (fun y : {k : Fin N // k ≠ i} → ℝ ↦
        ‖∑ k : {k : Fin N // k ≠ i}, b k * (y k : ℂ)‖ ^ (2 * q)) (Measure.pi νRow) ∧
    ∫ y : {k : Fin N // k ≠ i} → ℝ,
        ‖∑ k : {k : Fin N // k ≠ i}, b k * (y k : ℂ)‖ ^ (2 * q) ∂(Measure.pi νRow) ≤
      linearComplexLDIConst q (wignerMomentBound μ q) *
        ((N : ℝ)⁻¹ * ∑ k : {k : Fin N // k ≠ i}, ‖b k‖ ^ 2) ^ q := by
  rw [isStandardRealWignerFamily_def] at hW
  rcases hW with ⟨hprob, hzero, _, _, hmom⟩
  intro νRow
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsc_meas : Measurable (fun t : ℝ ↦ Real.sqrt N * t) := measurable_const.mul measurable_id
  let νScaled : {k : Fin N // k ≠ i} → Measure ℝ :=
    fun k ↦ (νRow k).map (fun t ↦ Real.sqrt N * t)
  have hprob_s : ∀ k, IsProbabilityMeasure (νScaled k) := fun _ ↦ inferInstance
  have hzero_s : ∀ k, ∫ s, s ∂(νScaled k) = 0 := fun k ↦ by
    dsimp only [νScaled]
    rw [integral_map (f := fun s : ℝ ↦ s) hsc_meas.aemeasurable aestronglyMeasurable_id,
      integral_const_mul, hzero, mul_zero]
  have hmom_s : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * q → ∀ k : {k : Fin N // k ≠ i},
      MemLp id m (νScaled k) ∧ ∫ s, |s| ^ m ∂(νScaled k) ≤ wignerMomentBound μ q := by
    intro m hm1 hm2 k
    obtain ⟨_, hmk⟩ := hmom m hm1
    refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hsc_meas.aemeasurable).mpr
      ((hmk _).1.const_mul _), ?_⟩
    dsimp only [νScaled]
    rw [integral_map (f := fun s : ℝ ↦ |s| ^ m) hsc_meas.aemeasurable
      (continuous_abs.pow m).measurable.aestronglyMeasurable]
    exact (hmk _).2.trans (le_wignerMomentBound (fun r hr ↦ (hmom r hr).1) hm1 hm2)
  have hlin := integral_norm_pow_two_mul_sum_le (one_le_wignerMomentBound μ q) hzero_s hmom_s
    (fun k ↦ ((Real.sqrt N : ℝ)⁻¹ : ℂ) * b k)
  have hmap := measure_pi_map_comp (ν := νRow) (fun _ t ↦ Real.sqrt N * t) (fun _ ↦ hsc_meas)
  have hG_meas : Measurable (fun y : {k : Fin N // k ≠ i} → ℝ ↦ fun k ↦ Real.sqrt N * y k) :=
    Measurable.of_eval fun k ↦ hsc_meas.comp (measurable_pi_apply k)
  have hrew : ∀ y : {k : Fin N // k ≠ i} → ℝ,
      ∑ k : {k : Fin N // k ≠ i},
          (((Real.sqrt N : ℝ)⁻¹ : ℂ) * b k) * ((Real.sqrt N * y k : ℝ) : ℂ) =
        ∑ k : {k : Fin N // k ≠ i}, b k * (y k : ℂ) := fun y ↦
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Complex.ofReal_mul]
      have hne : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      calc (((Real.sqrt N : ℝ)⁻¹ : ℂ) * b k) * (((Real.sqrt N : ℝ) : ℂ) * (y k : ℂ))
          = ((((Real.sqrt N : ℝ) : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)) * b k) * (y k : ℂ) := by
            ring
        _ = b k * (y k : ℂ) := by rw [inv_mul_cancel₀ hne, one_mul]
  have hf_cont : Continuous (fun z : {k : Fin N // k ≠ i} → ℝ ↦
      ‖∑ k : {k : Fin N // k ≠ i}, (((Real.sqrt N : ℝ)⁻¹ : ℂ) * b k) * (z k : ℂ)‖ ^ (2 * q)) := by
    fun_prop
  have hint_orig : Integrable (fun y : {k : Fin N // k ≠ i} → ℝ ↦
      ‖∑ k : {k : Fin N // k ≠ i}, b k * (y k : ℂ)‖ ^ (2 * q)) (Measure.pi νRow) := by
    have h1 := hlin.1
    rw [← hmap] at h1
    have h2 := (integrable_map_measure hf_cont.measurable.aestronglyMeasurable
      hG_meas.aemeasurable).mp h1
    simpa only [Function.comp_def, hrew] using h2
  refine ⟨hint_orig, ?_⟩
  have heq : ∫ y : {k : Fin N // k ≠ i} → ℝ,
        ‖∑ k : {k : Fin N // k ≠ i}, b k * (y k : ℂ)‖ ^ (2 * q) ∂(Measure.pi νRow) =
      ∫ z : {k : Fin N // k ≠ i} → ℝ,
        ‖∑ k : {k : Fin N // k ≠ i}, (((Real.sqrt N : ℝ)⁻¹ : ℂ) * b k) * (z k : ℂ)‖ ^ (2 * q)
        ∂(Measure.pi νScaled) := by
    rw [← hmap, integral_map hG_meas.aemeasurable hf_cont.measurable.aestronglyMeasurable]
    simp_rw [hrew]
  rw [heq]
  refine hlin.2.trans (le_of_eq ?_)
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, mul_pow,
    inv_pow, Real.sq_sqrt hNpos.le]

/-- Explicit constant for the `L^{2q}` row Schur quadratic fluctuation LDI. -/
def schurLDIConst (q : ℕ) (B : ℝ) : ℝ :=
  2 ^ (2 * q) * (diagQuadLDIConst q B + offDiagQuadLDIConst q B)

/-- Definitional expansion of `schurLDIConst`. -/
theorem schurLDIConst_def (q : ℕ) (B : ℝ) :
    schurLDIConst q B = 2 ^ (2 * q) * (diagQuadLDIConst q B + offDiagQuadLDIConst q B) := by rfl

/-- **Scaled Wigner row Schur quadratic fluctuation LDI**: for any deterministic matrix
`R : {k : Fin N // k ≠ i} → {l : Fin N // l ≠ i} → ℂ`,
`∫ ‖∑_{k,l ≠ i} R k l * y k * y l - N⁻¹ ∑_{k ≠ i} R k k‖^(2q) ≤ C * (N⁻² ∑_{k,l} ‖R k l‖²)^q`. -/
theorem integral_norm_pow_two_mul_row_schur_le {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ) (i : Fin N) (q : ℕ)
    (R : {k : Fin N // k ≠ i} → {l : Fin N // l ≠ i} → ℂ) :
    let νRow : {k : Fin N // k ≠ i} → Measure ℝ := fun k ↦ ν (upperTriIdx i k.val)
    Integrable (fun y : {k : Fin N // k ≠ i} → ℝ ↦
        ‖(∑ k : {k : Fin N // k ≠ i}, ∑ l : {l : Fin N // l ≠ i},
            R k l * (y k : ℂ) * (y l : ℂ)) -
          ((N : ℝ)⁻¹ : ℂ) * ∑ k : {k : Fin N // k ≠ i}, R k k‖ ^ (2 * q))
      (Measure.pi νRow) ∧
    ∫ y : {k : Fin N // k ≠ i} → ℝ,
        ‖(∑ k : {k : Fin N // k ≠ i}, ∑ l : {l : Fin N // l ≠ i},
            R k l * (y k : ℂ) * (y l : ℂ)) -
          ((N : ℝ)⁻¹ : ℂ) * ∑ k : {k : Fin N // k ≠ i}, R k k‖ ^ (2 * q)
        ∂(Measure.pi νRow) ≤
      schurLDIConst q (wignerMomentBound μ (2 * q)) *
        ((N : ℝ)⁻¹ ^ 2 * ∑ k : {k : Fin N // k ≠ i}, ∑ l : {l : Fin N // l ≠ i},
          ‖R k l‖ ^ 2) ^ q := by
  rw [isStandardRealWignerFamily_def] at hW
  rcases hW with ⟨hprob, hzero, hoff, _, hmom⟩
  intro νRow
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsc_meas : Measurable (fun t : ℝ ↦ Real.sqrt N * t) := measurable_const.mul measurable_id
  set B₂ : ℝ := wignerMomentBound μ (2 * q)
  have hB₂1 : 1 ≤ B₂ := one_le_wignerMomentBound μ (2 * q)
  let νScaled : {k : Fin N // k ≠ i} → Measure ℝ :=
    fun k ↦ (νRow k).map (fun t ↦ Real.sqrt N * t)
  have hprob_s : ∀ k, IsProbabilityMeasure (νScaled k) := fun _ ↦ inferInstance
  have hzero_s : ∀ k, ∫ s, s ∂(νScaled k) = 0 := fun k ↦ by
    dsimp only [νScaled]
    rw [integral_map (f := fun s : ℝ ↦ s) hsc_meas.aemeasurable aestronglyMeasurable_id,
      integral_const_mul, hzero, mul_zero]
  have hvar_s : ∀ k, ∫ s, s ^ 2 ∂(νScaled k) = 1 := fun k ↦ by
    dsimp only [νScaled]
    rw [integral_map (f := fun s : ℝ ↦ s ^ 2) hsc_meas.aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable]
    have hsq : (fun t : ℝ ↦ (Real.sqrt N * t) ^ 2) = fun t ↦ (N : ℝ) * t ^ 2 := by
      ext t; rw [mul_pow, Real.sq_sqrt hNpos.le]
    rw [hsq, integral_const_mul]
    have hlt : (upperTriIdx i k.val).val.1 < (upperTriIdx i k.val).val.2 := by
      rw [upperTriIdx_def]
      split_ifs with hle
      · exact lt_of_le_of_ne hle k.property.symm
      · exact lt_of_not_ge hle
    rw [hoff _ hlt, mul_inv_cancel₀ hNpos.ne']
  have hmom_s : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * q → ∀ k : {k : Fin N // k ≠ i},
      MemLp id m (νScaled k) ∧ ∫ s, |s| ^ m ∂(νScaled k) ≤ B₂ := by
    intro m hm1 hm2 k
    obtain ⟨_, hmk⟩ := hmom m hm1
    refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hsc_meas.aemeasurable).mpr
      ((hmk _).1.const_mul _), ?_⟩
    dsimp only [νScaled]
    rw [integral_map (f := fun s : ℝ ↦ |s| ^ m) hsc_meas.aemeasurable
      (continuous_abs.pow m).measurable.aestronglyMeasurable]
    exact (hmk _).2.trans (le_wignerMomentBound (q := 2 * q) (fun r hr ↦ (hmom r hr).1) hm1
      (by omega))
  let R' : {k : Fin N // k ≠ i} → {l : Fin N // l ≠ i} → ℂ :=
    fun k l ↦ ((N : ℝ)⁻¹ : ℂ) * R k l
  have hdiag := integral_norm_pow_two_mul_diagQuad_le hB₂1 hmom_s (fun k ↦ R' k k)
  have hoffQ := integral_norm_pow_two_mul_offDiagQuad_le (q := q) hB₂1 hzero_s
    (fun m hm1 hm2 ↦ hmom_s m hm1 (by omega)) R'
  let Dpart : ({k : Fin N // k ≠ i} → ℝ) → ℂ := fun z ↦
    ∑ k : {k : Fin N // k ≠ i}, R' k k * ((z k ^ 2 - 1 : ℝ) : ℂ)
  let Opart : ({k : Fin N // k ≠ i} → ℝ) → ℂ := fun z ↦
    ∑ k : {k : Fin N // k ≠ i}, ∑ l ∈ Finset.univ.erase k, R' k l * (z k : ℂ) * (z l : ℂ)
  have hD_eq : ∀ z, Dpart z =
      ∑ k : {k : Fin N // k ≠ i}, R' k k * ((z k ^ 2 - ∫ t, t ^ 2 ∂(νScaled k) : ℝ) : ℂ) :=
    fun z ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hvar_s k]
  have hsplit_z : ∀ z : {k : Fin N // k ≠ i} → ℝ,
      (∑ k, ∑ l, R' k l * (z k : ℂ) * (z l : ℂ)) - ∑ k, R' k k = Dpart z + Opart z := by
    intro z
    have hdiag_off : ∀ k : {k : Fin N // k ≠ i},
        ∑ l : {l : Fin N // l ≠ i}, R' k l * (z k : ℂ) * (z l : ℂ) =
          R' k k * (z k : ℂ) * (z k : ℂ) +
            ∑ l ∈ Finset.univ.erase k, R' k l * (z k : ℂ) * (z l : ℂ) := fun k ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp_rw [hdiag_off, Finset.sum_add_distrib]
    dsimp only [Dpart, Opart]
    have hsub : (∑ k : {k : Fin N // k ≠ i}, R' k k * (z k : ℂ) * (z k : ℂ)) -
          ∑ k : {k : Fin N // k ≠ i}, R' k k =
        ∑ k : {k : Fin N // k ≠ i}, R' k k * ((z k ^ 2 - 1 : ℝ) : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [add_sub_right_comm, hsub]
  have hpt_z : ∀ z : {k : Fin N // k ≠ i} → ℝ,
      ‖(∑ k, ∑ l, R' k l * (z k : ℂ) * (z l : ℂ)) - ∑ k, R' k k‖ ^ (2 * q) ≤
        2 ^ (2 * q) * (‖Dpart z‖ ^ (2 * q) + ‖Opart z‖ ^ (2 * q)) := fun z ↦ by
    rw [hsplit_z z]
    have h1 : ‖Dpart z + Opart z‖ ≤ 2 * max ‖Dpart z‖ ‖Opart z‖ := by
      have := norm_add_le (Dpart z) (Opart z)
      linarith [le_max_left ‖Dpart z‖ ‖Opart z‖, le_max_right ‖Dpart z‖ ‖Opart z‖]
    calc ‖Dpart z + Opart z‖ ^ (2 * q)
        ≤ (2 * max ‖Dpart z‖ ‖Opart z‖) ^ (2 * q) := pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = 2 ^ (2 * q) * (max ‖Dpart z‖ ‖Opart z‖) ^ (2 * q) := mul_pow _ _ _
      _ ≤ 2 ^ (2 * q) * (‖Dpart z‖ ^ (2 * q) + ‖Opart z‖ ^ (2 * q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total ‖Dpart z‖ ‖Opart z‖ with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (Dpart z)) (2 * q)]
          · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg (Opart z)) (2 * q)]
  have hD_int : Integrable (fun z ↦ ‖Dpart z‖ ^ (2 * q)) (Measure.pi νScaled) := by
    simpa only [hD_eq] using hdiag.1
  have hcomb_int_s : Integrable (fun z : {k : Fin N // k ≠ i} → ℝ ↦
      ‖(∑ k, ∑ l, R' k l * (z k : ℂ) * (z l : ℂ)) - ∑ k, R' k k‖ ^ (2 * q))
      (Measure.pi νScaled) := by
    have hcont : Continuous (fun z : {k : Fin N // k ≠ i} → ℝ ↦
        ‖(∑ k, ∑ l, R' k l * (z k : ℂ) * (z l : ℂ)) - ∑ k, R' k k‖ ^ (2 * q)) := by fun_prop
    refine ((hD_int.add hoffQ.1).const_mul (2 ^ (2 * q))).mono'
      hcont.measurable.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hpt_z z
  have hmap := measure_pi_map_comp (ν := νRow) (fun _ t ↦ Real.sqrt N * t) (fun _ ↦ hsc_meas)
  have hG_meas : Measurable (fun y : {k : Fin N // k ≠ i} → ℝ ↦ fun k ↦ Real.sqrt N * y k) :=
    Measurable.of_eval fun k ↦ hsc_meas.comp (measurable_pi_apply k)
  have hrew : ∀ y : {k : Fin N // k ≠ i} → ℝ,
      (∑ k, ∑ l, R' k l * ((Real.sqrt N * y k : ℝ) : ℂ) * ((Real.sqrt N * y l : ℝ) : ℂ)) -
          ∑ k, R' k k =
        (∑ k, ∑ l, R k l * (y k : ℂ) * (y l : ℂ)) - ((N : ℝ)⁻¹ : ℂ) * ∑ k, R k k := fun y ↦ by
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [R']
      have hsq : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = (N : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le]; norm_cast
      have hne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc (((N : ℝ)⁻¹ : ℂ) * R k l) * ((Real.sqrt N * y k : ℝ) : ℂ) *
              ((Real.sqrt N * y l : ℝ) : ℂ)
          = ((((N : ℂ)⁻¹ * (((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ))) * R k l) *
              (y k : ℂ)) * (y l : ℂ) := by push_cast; ring
        _ = R k l * (y k : ℂ) * (y l : ℂ) := by rw [hsq, inv_mul_cancel₀ hne, one_mul]
    · simp only [R', ← Finset.mul_sum]
  have hf_cont : Continuous (fun z : {k : Fin N // k ≠ i} → ℝ ↦
      ‖(∑ k, ∑ l, R' k l * (z k : ℂ) * (z l : ℂ)) - ∑ k, R' k k‖ ^ (2 * q)) := by fun_prop
  have hint_orig : Integrable (fun y : {k : Fin N // k ≠ i} → ℝ ↦
      ‖(∑ k, ∑ l, R k l * (y k : ℂ) * (y l : ℂ)) -
        ((N : ℝ)⁻¹ : ℂ) * ∑ k, R k k‖ ^ (2 * q)) (Measure.pi νRow) := by
    have h1 := hcomb_int_s
    rw [← hmap] at h1
    have h2 := (integrable_map_measure hf_cont.measurable.aestronglyMeasurable
      hG_meas.aemeasurable).mp h1
    simpa only [Function.comp_def, hrew] using h2
  refine ⟨hint_orig, ?_⟩
  have heq : ∫ y : {k : Fin N // k ≠ i} → ℝ,
        ‖(∑ k, ∑ l, R k l * (y k : ℂ) * (y l : ℂ)) -
          ((N : ℝ)⁻¹ : ℂ) * ∑ k, R k k‖ ^ (2 * q) ∂(Measure.pi νRow) =
      ∫ z : {k : Fin N // k ≠ i} → ℝ,
        ‖(∑ k, ∑ l, R' k l * (z k : ℂ) * (z l : ℂ)) - ∑ k, R' k k‖ ^ (2 * q)
        ∂(Measure.pi νScaled) := by
    rw [← hmap, integral_map hG_meas.aemeasurable hf_cont.measurable.aestronglyMeasurable]
    simp_rw [hrew]
  rw [heq]
  set S_tot : ℝ := ∑ k : {k : Fin N // k ≠ i}, ∑ l : {l : Fin N // l ≠ i}, ‖R' k l‖ ^ 2
  have hS_tot_eq : S_tot = (N : ℝ)⁻¹ ^ 2 *
      ∑ k : {k : Fin N // k ≠ i}, ∑ l : {l : Fin N // l ≠ i}, ‖R k l‖ ^ 2 := by
    dsimp only [S_tot, R']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hNpos.le, mul_pow]
  have hD_le : ∑ k : {k : Fin N // k ≠ i}, ‖R' k k‖ ^ 2 ≤ S_tot :=
    Finset.sum_le_sum fun k _ ↦
      Finset.single_le_sum (f := fun l : {l : Fin N // l ≠ i} ↦ ‖R' k l‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hO_le : ∑ k : {k : Fin N // k ≠ i}, ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2 ≤ S_tot :=
    Finset.sum_le_sum fun k _ ↦
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hD_Cnn : 0 ≤ diagQuadLDIConst q B₂ := by
    rw [diagQuadLDIConst_def]; exact (linearComplexLDIConst_pos q (by positivity)).le
  have hO_Cnn : 0 ≤ offDiagQuadLDIConst q B₂ :=
    (offDiagQuadLDIConst_pos q (by linarith)).le
  rw [← hS_tot_eq]
  calc ∫ z : {k : Fin N // k ≠ i} → ℝ,
        ‖(∑ k, ∑ l, R' k l * (z k : ℂ) * (z l : ℂ)) - ∑ k, R' k k‖ ^ (2 * q)
        ∂(Measure.pi νScaled)
      ≤ ∫ z : {k : Fin N // k ≠ i} → ℝ,
          2 ^ (2 * q) * (‖Dpart z‖ ^ (2 * q) + ‖Opart z‖ ^ (2 * q)) ∂(Measure.pi νScaled) :=
        integral_mono hcomb_int_s ((hD_int.add hoffQ.1).const_mul _) hpt_z
    _ = 2 ^ (2 * q) * ((∫ z, ‖Dpart z‖ ^ (2 * q) ∂(Measure.pi νScaled)) +
          (∫ z, ‖Opart z‖ ^ (2 * q) ∂(Measure.pi νScaled))) := by
        rw [integral_const_mul, integral_add hD_int hoffQ.1]
    _ ≤ 2 ^ (2 * q) * (diagQuadLDIConst q B₂ * (∑ k, ‖R' k k‖ ^ 2) ^ q +
          offDiagQuadLDIConst q B₂ * (∑ k, ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2) ^ q) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hoffQ.2) (by positivity)
        simpa only [hD_eq] using hdiag.2
    _ ≤ 2 ^ (2 * q) *
          (diagQuadLDIConst q B₂ * S_tot ^ q + offDiagQuadLDIConst q B₂ * S_tot ^ q) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hD_le q) hD_Cnn)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hO_le q) hO_Cnn)) (by positivity)
    _ = schurLDIConst q B₂ * S_tot ^ q := by rw [schurLDIConst_def]; ring

/-- **Rough operator norm bound** on `Measure.pi ν`: for every `N ≥ 1` and `q ≥ 1`,
`P(‖symmMatrixOfUpper N x‖ > N) ≤ μ (2 * q) / N ^ q`. -/
theorem measureReal_l2_opNorm_gt_le {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ) {q : ℕ} (hq : 1 ≤ q) :
    (Measure.pi ν).real {x | (N : ℝ) < ‖symmMatrixOfUpper N x‖} ≤
      μ (2 * q) / (N : ℝ) ^ q := by
  rw [isStandardRealWignerFamily_def] at hW
  rcases hW with ⟨hprob, _, _, _, hmom⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos
  let Z : (UpperTri N → ℝ) → ℝ := fun x ↦
    ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, |x (upperTriIdx i j)| ^ (2 * q)
  have hZ_nn : ∀ x, 0 ≤ Z x := fun x ↦ mul_nonneg (inv_nonneg.mpr hN2pos.le)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
  have hterm_int : ∀ i j : Fin N,
      Integrable (fun x : UpperTri N → ℝ ↦ |x (upperTriIdx i j)| ^ (2 * q)) (Measure.pi ν) := by
    intro i j
    have hmem := ((hmom (2 * q) (by omega)).2 (upperTriIdx i j)).1
    have hi1 : Integrable (fun t : ℝ ↦ |t| ^ (2 * q)) (ν (upperTriIdx i j)) := by
      simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow (by omega)
    exact (MeasureTheory.measurePreserving_eval ν (upperTriIdx i j)).integrable_comp_of_integrable
      hi1
  have hZ_int : Integrable Z (Measure.pi ν) :=
    Integrable.const_mul (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hterm_int i j) _
  have hsub : {x : UpperTri N → ℝ | (N : ℝ) < ‖symmMatrixOfUpper N x‖} ⊆
      {x : UpperTri N → ℝ | (1 : ℝ) ≤ Z x} := by
    intro x hx
    have hgt : (N : ℝ) < ‖symmMatrixOfUpper N x‖ := hx
    have hN2_lt : (N : ℝ) ^ 2 < ∑ i : Fin N, ∑ j : Fin N, (x (upperTriIdx i j)) ^ 2 := by
      have h1 : (N : ℝ) ^ 2 < ‖symmMatrixOfUpper N x‖ ^ 2 := by nlinarith
      have h2 := Matrix.l2_opNorm_sq_le_sum_sum_norm_sq (symmMatrixOfUpper N x)
      have h3 : ∑ i : Fin N, ∑ j : Fin N, ‖symmMatrixOfUpper N x i j‖ ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, (x (upperTriIdx i j)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [symmMatrixOfUpper_def, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith
    have havg_gt : 1 < ((N : ℝ) ^ 2)⁻¹ *
        ∑ p : Fin N × Fin N, (x (upperTriIdx p.1 p.2)) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have := mul_lt_mul_of_pos_left hN2_lt (inv_pos.mpr hN2pos)
      rwa [inv_mul_cancel₀ hN2pos.ne'] at this
    have hconv := (convexOn_pow (𝕜 := ℝ) q).map_sum_le
      (t := (Finset.univ : Finset (Fin N × Fin N)))
      (w := fun _ ↦ ((N : ℝ) ^ 2)⁻¹)
      (p := fun p : Fin N × Fin N ↦ (x (upperTriIdx p.1 p.2)) ^ 2)
      (fun _ _ ↦ inv_nonneg.mpr hN2pos.le)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [← sq, mul_inv_cancel₀ hN2pos.ne'])
      (fun _ _ ↦ Set.mem_Ici.mpr (sq_nonneg _))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    have hpow_gt : (1 : ℝ) ≤ (((N : ℝ) ^ 2)⁻¹ *
        ∑ p : Fin N × Fin N, (x (upperTriIdx p.1 p.2)) ^ 2) ^ q :=
      one_le_pow₀ havg_gt.le
    have hZ_eq : Z x = ((N : ℝ) ^ 2)⁻¹ *
        ∑ p : Fin N × Fin N, ((x (upperTriIdx p.1 p.2)) ^ 2) ^ q := by
      dsimp only [Z]
      rw [Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sq_abs, ← pow_mul]
    change (1 : ℝ) ≤ Z x
    rw [hZ_eq]
    exact hpow_gt.trans hconv
  have hmarkov : (Measure.pi ν).real {x | (1 : ℝ) ≤ Z x} ≤ ∫ x, Z x ∂(Measure.pi ν) := by
    have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hZ_nn) hZ_int 1
    simpa [Measure.real_def] using h
  have hint_Z : ∫ x, Z x ∂(Measure.pi ν) ≤ μ (2 * q) / (N : ℝ) ^ q := by
    dsimp only [Z]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hterm_int i j]
    have hterm : ∀ i j : Fin N,
        ∫ x : UpperTri N → ℝ, |x (upperTriIdx i j)| ^ (2 * q) ∂(Measure.pi ν) ≤
          μ (2 * q) / (N : ℝ) ^ q := fun i j ↦ by
      have heval : ∫ x : UpperTri N → ℝ, |x (upperTriIdx i j)| ^ (2 * q) ∂(Measure.pi ν) =
          ∫ t, |t| ^ (2 * q) ∂(ν (upperTriIdx i j)) := by
        have hmp := MeasureTheory.measurePreserving_eval ν (upperTriIdx i j)
        have hme : Measurable (Function.eval (upperTriIdx i j) : (UpperTri N → ℝ) → ℝ) :=
          measurable_pi_apply (upperTriIdx i j)
        have hfa : AEStronglyMeasurable (fun t : ℝ ↦ |t| ^ (2 * q))
            ((Measure.pi ν).map (Function.eval (upperTriIdx i j))) :=
          ((continuous_abs.pow (2 * q)).measurable :
            Measurable (fun t : ℝ ↦ |t| ^ (2 * q))).aestronglyMeasurable
        symm
        rw [← hmp.map_eq, integral_map hme.aemeasurable hfa]
      rw [heval]
      have hsc := ((hmom (2 * q) (by omega)).2 (upperTriIdx i j)).2
      have hpull : ∫ t, |Real.sqrt N * t| ^ (2 * q) ∂(ν (upperTriIdx i j)) =
          (N : ℝ) ^ q * ∫ t, |t| ^ (2 * q) ∂(ν (upperTriIdx i j)) := by
        have hpt : ∀ t : ℝ, |Real.sqrt N * t| ^ (2 * q) = (N : ℝ) ^ q * |t| ^ (2 * q) :=
          fun t ↦ by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, pow_mul,
              Real.sq_sqrt hNpos.le]
        simp_rw [hpt, integral_const_mul]
      rw [hpull] at hsc
      exact (le_div_iff₀' (pow_pos hNpos q)).mpr hsc
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∫ x, (∑ j : Fin N, |x (upperTriIdx i j)| ^ (2 * q))
            ∂(Measure.pi ν)
        = ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            ∫ x, |x (upperTriIdx i j)| ^ (2 * q) ∂(Measure.pi ν) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hterm_int i j
      _ ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _ : Fin N, ∑ _ : Fin N, (μ (2 * q) / (N : ℝ) ^ q) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j)
            (inv_nonneg.mpr hN2pos.le)
      _ = μ (2 * q) / (N : ℝ) ^ q := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNpos.ne']
  exact (measureReal_mono hsub).trans (hmarkov.trans hint_Z)

end ProbabilityTheory

end
end
