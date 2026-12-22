module

public import PaperLib.InformationTheory.Extractor.Basic

import PaperLib.Combinatorics.Polytope.CubeCover.BangEscape
import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Probabilistic Existence and Entropy-Loss Sharpness of Randomness Extractors

Foundational non-asymptotic existence theorems and zero-entropy-loss obstructions for seeded
randomness extractors on finite alphabets and bitstring domains:

1. **Hoeffding probabilistic existence**: using the product uniform measure on `α × β → γ`,
   Hoeffding's inequality
   (`PaperLib.ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_mem_Icc`), and
   flat-$K$-source reductions from `PaperLib.InformationTheory.Extractor.Basic`, we prove
   `exists_isWeakExtractor_of_exp_lt`, `exists_isAvgStrongExtractor_of_exp_lt`, and
   `exists_isStrongExtractor_of_exp_lt` (via `IsAvgStrongExtractor.isStrongExtractor`).
2. **Bitstring existence (`{0,1}^n' × {0,1}^d → {0,1}^m`)**: via `Real.choose_le_exp_mul_div_pow`,
   we derive exponential (`*_of_pow`), logarithmic (`*_of_logb`), and existential-seed
   (`exists_bitstring_*`) existence bounds for weak, average-case strong, and strong extractors.
3. **Zero-entropy-loss impossibility (`m = k`)**: averaging missed-element counts over all
   $K$-element subsets via discrete binomial convexity rules out `(k, ε)`-average-strong extractors
   for `K = |γ| ≥ 2`, `2 * K ≤ |α|`, `k ≤ log₂ K`, and `ε < 1 / 6` when `K ∣ |α|` (or `ε < 1 / 18`
   in general), and strong extractors for `ε < 1 / 12` (or `ε < 1 / 36`), plus bitstring and
   boundary (`n' = k = m`) sharpness witnesses.
4. **Concrete `[Nontrivial]` witnesses**: nontrivial finite-domain and bitstring instantiations.

## Main declarations

- `exists_isWeakExtractor_of_exp_lt`, `exists_isAvgStrongExtractor_of_exp_lt`,
  `exists_isStrongExtractor_of_exp_lt`.
- `exists_bitstring_isWeakExtractor_of_pow`, `exists_bitstring_isAvgStrongExtractor_of_pow`,
  `exists_bitstring_isStrongExtractor_of_pow`, `exists_bitstring_isWeakExtractor_of_logb`,
  `exists_bitstring_isAvgStrongExtractor_of_logb`, `exists_bitstring_isStrongExtractor_of_logb`,
  `exists_bitstring_isWeakExtractor`, `exists_bitstring_isAvgStrongExtractor`,
  `exists_bitstring_isStrongExtractor`, `exists_bitstring_isStrongExtractor_pow_seed`.
- `not_exists_isAvgStrongExtractor_of_dvd_eq_card`, `not_exists_isAvgStrongExtractor_eq_card`,
  `not_exists_isStrongExtractor_of_dvd_eq_card`, `not_exists_isStrongExtractor_eq_card`,
  `not_exists_bitstring_isAvgStrongExtractor_eq`, `not_exists_bitstring_isStrongExtractor_eq`,
  `isStrongExtractor_bitstring_fst_self`.
- `exists_nontrivial_weakExtractor_witness`, `exists_nontrivial_avgStrongExtractor_witness`,
  `exists_nontrivial_bitstring_strongExtractor_witness`,
  `exists_nontrivial_bitstring_strongExtractor_seed_witness`.

## References

* Swastik Kopparty, Vishvajeet N, *Extracting Mergers and Projections of Partitions*,
  arXiv:2306.16915 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Hoeffding probabilistic existence (`Vadhan Theorem 6.14`) -/

section ProbabilisticExistence

open MeasureTheory ProbabilityTheory

private lemma exists_good_function_of_hoeffding {α β γ ι : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] [DecidableEq γ] [Fintype ι]
    {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 ≤ ε) (T : ι → β → Finset γ)
    (hexp : 2 * ((Fintype.card α).choose K : ℝ) * (Fintype.card ι : ℝ) *
      Real.exp (-2 * (K : ℝ) * (Fintype.card β : ℝ) * ε ^ 2) < 1) :
    ∃ f : α × β → γ, ∀ (S : Finset α) (i : ι), S.card = K →
      |∑ xy ∈ S ×ˢ (Finset.univ : Finset β), (K * Fintype.card β : ℝ)⁻¹ *
        ((if f xy ∈ T i xy.2 then (1 : ℝ) else 0) -
          ((T i xy.2).card : ℝ) / (Fintype.card γ : ℝ))| ≤ ε := by
  classical
  let _ : MeasurableSpace γ := ⊤
  let _ : DiscreteMeasurableSpace γ := ⟨fun _ ↦ trivial⟩
  let ν : Measure γ := Measure.uniformOfFinset (Finset.univ : Finset γ)
  have inst_ν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOfFinset Finset.univ Finset.univ_nonempty
  let P : Measure (α × β → γ) := Measure.pi (fun _ : α × β ↦ ν)
  let bad : Finset α × ι → Set (α × β → γ) := fun p ↦
    {f : α × β → γ | ε < |∑ xy ∈ p.1 ×ˢ (Finset.univ : Finset β),
      (K * Fintype.card β : ℝ)⁻¹ * ((if f xy ∈ T p.2 xy.2 then (1 : ℝ) else 0) -
        ((T p.2 xy.2).card : ℝ) / (Fintype.card γ : ℝ))|}
  let idx := ((Finset.univ : Finset α).powersetCard K) ×ˢ (Finset.univ : Finset ι)
  have hprob_each : ∀ p ∈ idx, P.real (bad p) ≤
      2 * Real.exp (-2 * (K : ℝ) * (Fintype.card β : ℝ) * ε ^ 2) := by
    intro ⟨S, i⟩ hp
    have hScard : S.card = K := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    let g : (α × β) → γ → ℝ := fun xy z ↦ (K * Fintype.card β : ℝ)⁻¹ *
      ((if z ∈ T i xy.2 then (1 : ℝ) else 0) - ((T i xy.2).card : ℝ) / (Fintype.card γ : ℝ))
    let Z : (α × β) → (α × β → γ) → ℝ := fun xy f ↦ g xy (f xy)
    let a : (α × β) → ℝ := fun xy ↦
      (K * Fintype.card β : ℝ)⁻¹ * (-(((T i xy.2).card : ℝ) / (Fintype.card γ : ℝ)))
    let b : (α × β) → ℝ := fun xy ↦
      (K * Fintype.card β : ℝ)⁻¹ * (1 - ((T i xy.2).card : ℝ) / (Fintype.card γ : ℝ))
    have hindep : iIndepFun Z P := iIndepFun_pi (X := g) fun _ ↦ Measurable.of_discrete.aemeasurable
    have hmeas : ∀ xy ∈ S ×ˢ (Finset.univ : Finset β), AEMeasurable (Z xy) P := fun xy _ ↦ by
      have hZ_eq : Z xy = (g xy) ∘ (fun f ↦ f xy) := rfl
      rw [hZ_eq]; exact (Measurable.of_discrete.comp (measurable_pi_apply xy)).aemeasurable
    have hmean : ∀ xy ∈ S ×ˢ (Finset.univ : Finset β), ∫ f, Z xy f ∂P = 0 := fun xy _ ↦ by
      rw [show (fun f : α × β → γ ↦ Z xy f) = fun f ↦ g xy (f xy) from rfl,
        MeasureTheory.integral_comp_eval (Measurable.of_discrete.aestronglyMeasurable),
        MeasureTheory.integral_fintype (Integrable.of_finite)]
      have hν : ∀ z : γ, ν.real {z} = (Fintype.card γ : ℝ)⁻¹ := fun z ↦ by
        rw [Measure.real_def, Measure.uniformOfFinset_apply_singleton,
          ite_eq_left (Finset.mem_univ z), Finset.card_univ, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
      simp_rw [hν, smul_eq_mul, g, ← Finset.mul_sum]
      have hγ_ne : (Fintype.card γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hsum0 : ∑ z : γ, ((if z ∈ T i xy.2 then (1 : ℝ) else 0) -
          ((T i xy.2).card : ℝ) / (Fintype.card γ : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
        simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hγ_ne]
      simp [hsum0]
    have hbdd : ∀ xy ∈ S ×ˢ (Finset.univ : Finset β), ∀ᵐ f ∂P, Z xy f ∈ Set.Icc (a xy) (b xy) :=
      fun xy _ ↦ Filter.Eventually.of_forall fun f ↦ by
        have hinv : 0 ≤ (K * Fintype.card β : ℝ)⁻¹ := by positivity
        change g xy (f xy) ∈ Set.Icc (a xy) (b xy); dsimp only [g, a, b]
        split_ifs <;> exact ⟨mul_le_mul_of_nonneg_left (by linarith) hinv,
          mul_le_mul_of_nonneg_left (by linarith) hinv⟩
    have hhoef :=
      PaperLib.ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_mem_Icc
        hindep hmeas hmean hbdd hε
    have hdenom : ∑ xy ∈ S ×ˢ (Finset.univ : Finset β), (b xy - a xy) ^ 2 =
        (K * Fintype.card β : ℝ)⁻¹ := by
      have hterm : ∀ xy : α × β, (b xy - a xy) ^ 2 = ((K * Fintype.card β : ℝ)⁻¹) ^ 2 :=
        fun xy ↦ by dsimp only [a, b]; ring_nf
      simp_rw [hterm, Finset.sum_const, Finset.card_product, Finset.card_univ, hScard, nsmul_eq_mul,
        Nat.cast_mul]
      have hKβ_ne : (K : ℝ) * (Fintype.card β : ℝ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      field_simp [hKβ_ne]
    have hsub : bad (S, i) ⊆
        {f : α × β → γ | ε ≤ |∑ xy ∈ S ×ˢ (Finset.univ : Finset β), Z xy f|} :=
      fun f hf ↦ (show ε < |∑ xy ∈ S ×ˢ (Finset.univ : Finset β), Z xy f| from hf).le
    refine (measureReal_mono hsub).trans (hhoef.trans_eq ?_)
    rw [hdenom, div_inv_eq_mul]; congr 2; ring
  have hunion : P.real (⋃ p ∈ idx, bad p) < 1 := by
    have hbi : (⋃ p ∈ idx, bad p) = ⋃ p : idx, bad p.val := by ext f; simp
    calc P.real (⋃ p ∈ idx, bad p) = P.real (⋃ p : idx, bad p.val) := by rw [hbi]
      _ ≤ ∑ p : idx, P.real (bad p.val) := measureReal_iUnion_fintype_le _
      _ = ∑ p ∈ idx, P.real (bad p) := Finset.sum_attach idx (fun p ↦ P.real (bad p))
      _ ≤ ∑ _p ∈ idx, (2 * Real.exp (-2 * (K : ℝ) * (Fintype.card β : ℝ) * ε ^ 2)) :=
          Finset.sum_le_sum hprob_each
      _ = 2 * ((Fintype.card α).choose K : ℝ) * (Fintype.card ι : ℝ) *
            Real.exp (-2 * (K : ℝ) * (Fintype.card β : ℝ) * ε ^ 2) := by
          simp only [idx, Finset.sum_const, Finset.card_product, Finset.card_powersetCard,
            Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]; ring
      _ < 1 := hexp
  have hne_univ : (⋃ p ∈ idx, bad p) ≠ Set.univ := fun heq ↦ by
    rw [heq] at hunion
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, lt_self_iff_false] at hunion
  obtain ⟨f, hf⟩ : ∃ f : α × β → γ, f ∉ (⋃ p ∈ idx, bad p) := by
    by_contra hnone; push Not at hnone; exact hne_univ (Set.eq_univ_iff_forall.mpr hnone)
  refine ⟨f, fun S i hScard ↦ ?_⟩
  have hmem : (S, i) ∈ idx := Finset.mem_product.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, Finset.mem_univ i⟩
  exact not_lt.mp fun hbad ↦ hf (Set.mem_biUnion hmem hbad)

private lemma toReal_flatKSource_map {α γ : Type*} [Finite α] [DecidableEq γ] {K : ℕ}
    {S : Finset α} {q : PMF α} (hin : ∀ x ∈ S, q x = (K : ℝ≥0∞)⁻¹) (hout : ∀ x ∉ S, q x = 0)
    (g : α → γ) (z : γ) :
    (q.map g z).toReal = ∑ x ∈ S, if z = g x then (K : ℝ)⁻¹ else 0 := by
  classical
  let _ := Fintype.ofFinite α
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · have hterm : ∀ x : α, (if z = g x then q x else 0).toReal =
        if x ∈ S then (if z = g x then (K : ℝ)⁻¹ else 0) else 0 := fun x ↦ by
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx]; split_ifs
        · rw [hin x hx, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        · rfl
      · rw [ite_eq_right hx]; split_ifs <;> simp [hout x hx]
    refine (Finset.sum_congr rfl fun x _ ↦ by convert hterm x).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  · intro x _; split_ifs <;> [exact q.apply_ne_top x; exact ENNReal.zero_ne_top]

private lemma flatKSource_avg_map_sum_sub {α β γ : Type*}
    [Finite α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] [DecidableEq γ]
    {K : ℕ} (hK : 1 ≤ K) {S : Finset α} (hScard : S.card = K) {q : PMF α}
    (hin : ∀ x ∈ S, q x = (K : ℝ≥0∞)⁻¹) (hout : ∀ x ∉ S, q x = 0)
    (f : α × β → γ) (T : β → Finset γ) :
    (Fintype.card β : ℝ)⁻¹ * ∑ y : β, ∑ z ∈ T y,
        ((q.map (fun x ↦ f (x, y)) z).toReal - (PMF.uniformFintype γ z).toReal) =
      ∑ xy ∈ S ×ˢ (Finset.univ : Finset β), (K * Fintype.card β : ℝ)⁻¹ *
        ((if f xy ∈ T xy.2 then (1 : ℝ) else 0) - ((T xy.2).card : ℝ) / (Fintype.card γ : ℝ)) := by
  have hP : (Fintype.card β : ℝ)⁻¹ * ∑ y : β, ∑ z ∈ T y, (q.map (fun x ↦ f (x, y)) z).toReal =
      ∑ xy ∈ S ×ˢ (Finset.univ : Finset β),
        (K * Fintype.card β : ℝ)⁻¹ * (if f xy ∈ T xy.2 then (1 : ℝ) else 0) := by
    have hinner : ∀ y : β, ∑ z ∈ T y, (q.map (fun x ↦ f (x, y)) z).toReal =
        ∑ x ∈ S, (K : ℝ)⁻¹ * (if f (x, y) ∈ T y then (1 : ℝ) else 0) := fun y ↦ by
      simp_rw [toReal_flatKSource_map hin hout]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_ite_eq']; split_ifs <;> simp
    simp_rw [hinner, Finset.mul_sum, Finset.sum_product]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
      rw [mul_inv, mul_comm (K : ℝ)⁻¹ (Fintype.card β : ℝ)⁻¹, mul_assoc]
  have hQ : (Fintype.card β : ℝ)⁻¹ * ∑ y : β, ∑ z ∈ T y, (PMF.uniformFintype γ z).toReal =
      ∑ xy ∈ S ×ˢ (Finset.univ : Finset β),
        (K * Fintype.card β : ℝ)⁻¹ * (((T xy.2).card : ℝ) / (Fintype.card γ : ℝ)) := by
    rw [Finset.sum_product, Finset.sum_comm]
    simp_rw [Finset.sum_const, hScard, nsmul_eq_mul, PMF.uniformFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    field_simp [Nat.cast_ne_zero.mpr (by omega : K ≠ 0),
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card β ≠ 0)]
  simp_rw [Finset.sum_sub_distrib, mul_sub]
  rw [Finset.sum_sub_distrib, hP, hQ, ← Finset.sum_sub_distrib]

private lemma toReal_prod_uniform_map {α β γ : Type*} [Finite α] [Fintype β] [Nonempty β]
    (q : PMF α) (f : α × β → γ) (z : γ) :
    ((q.prod (PMF.uniformFintype β)).map f z).toReal =
      (Fintype.card β : ℝ)⁻¹ * ∑ y : β, (q.map (fun x ↦ f (x, y)) z).toReal := by
  classical
  let _ := Fintype.ofFinite α
  have h1 : ((q.prod (PMF.uniformFintype β)).map f z).toReal =
      ∑ xy : α × β, if z = f xy then (q xy.1).toReal * (Fintype.card β : ℝ)⁻¹ else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun xy _ ↦ ?_
      split_ifs <;> simp [PMF.prod_apply, PMF.uniformFintype_apply, ENNReal.toReal_mul]
    · intro xy _; split_ifs <;>
        [exact (q.prod (PMF.uniformFintype β)).apply_ne_top xy; exact ENNReal.zero_ne_top]
  have h2 : ∀ y : β, (q.map (fun x ↦ f (x, y)) z).toReal =
      ∑ x : α, if z = f (x, y) then (q x).toReal else 0 := fun y ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases h : z = f (x, y) <;> simp [h]
    · intro x _; split_ifs <;> [exact q.apply_ne_top x; exact ENNReal.zero_ne_top]
  rw [h1, Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring

private lemma flatKSource_prod_map_sum_sub {α β γ : Type*}
    [Finite α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] [DecidableEq γ]
    {K : ℕ} (hK : 1 ≤ K) {S : Finset α} (hScard : S.card = K) {q : PMF α}
    (hin : ∀ x ∈ S, q x = (K : ℝ≥0∞)⁻¹) (hout : ∀ x ∉ S, q x = 0)
    (f : α × β → γ) (T : Finset γ) :
    ∑ z ∈ T, ((((q.prod (PMF.uniformFintype β)).map f z).toReal) -
      (PMF.uniformFintype γ z).toReal) =
    ∑ xy ∈ S ×ˢ (Finset.univ : Finset β), (K * Fintype.card β : ℝ)⁻¹ *
      ((if f xy ∈ T then (1 : ℝ) else 0) - (T.card : ℝ) / (Fintype.card γ : ℝ)) := by
  have hQ : ∑ z ∈ T, (PMF.uniformFintype γ z).toReal =
      (Fintype.card β : ℝ)⁻¹ * ∑ _y : β, ∑ z ∈ T, (PMF.uniformFintype γ z).toReal := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  refine (Eq.trans ?_ (flatKSource_avg_map_sum_sub hK hScard hin hout f (fun _ ↦ T)))
  rw [Finset.sum_sub_distrib]; nth_rw 1 [hQ]; simp_rw [toReal_prod_uniform_map]
  rw [← Finset.mul_sum, Finset.sum_comm (s := T), ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.sum_sub_distrib]

/-- **Probabilistic existence of weak extractors**: on finite nonempty seed and output alphabets
`β, γ` and finite domain `α`, if `2 * choose |α| K * 2^|γ| * exp(-2 K |β| ε^2) < 1` (`1 ≤ K`,
`0 < ε`, `log₂ K ≤ k`), then there exists a `(k, ε)`-weak extractor `α → β → γ`. -/
theorem exists_isWeakExtractor_of_exp_lt {α β γ : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {K : ℕ} (hK : 1 ≤ K) {k ε : ℝ} (hk : Real.logb 2 K ≤ k) (hε : 0 < ε)
    (hexp : 2 * ((Fintype.card α).choose K : ℝ) * (2 : ℝ) ^ (Fintype.card γ) *
      Real.exp (-2 * (K : ℝ) * (Fintype.card β : ℝ) * ε ^ 2) < 1) :
    ∃ Ext : α → β → γ, IsWeakExtractor k ε Ext := by
  classical
  obtain ⟨f, hf⟩ := exists_good_function_of_hoeffding hK hε.le (fun (T₀ : Finset γ) (_ : β) ↦ T₀)
    (by simpa [Fintype.card_finset] using hexp)
  let Ext : α → β → γ := fun x y ↦ f (x, y)
  refine ⟨Ext, isWeakExtractor_of_forall_isFlatKSource hK hk fun q hq ↦ ?_⟩
  obtain ⟨S, hScard, _, hin, hout⟩ := isFlatKSource_iff.mp hq
  let P := (q.prod (PMF.uniformFintype β)).map (fun xy ↦ Ext xy.1 xy.2)
  let T₀ : Finset γ := Finset.univ.filter fun z ↦ (PMF.uniformFintype γ z).toReal ≤ (P z).toReal
  rw [Computability.statisticalDistance_eq_sum_pos P (PMF.uniformFintype γ)]
  refine (le_abs_self _).trans (le_trans (le_of_eq ?_) (hf S T₀ hScard))
  rw [flatKSource_prod_map_sum_sub hK hScard hin hout f T₀]

/-- **Probabilistic existence of average-case strong extractors**: if
`2 * choose |α| K * 2^(|β| * |γ|) * exp(-2 K |β| ε^2) < 1` (`1 ≤ K`, `0 < ε`, `log₂ K ≤ k`),
then there exists a `(k, ε)`-average-case strong extractor `α → β → γ`. -/
theorem exists_isAvgStrongExtractor_of_exp_lt {α β γ : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {K : ℕ} (hK : 1 ≤ K) {k ε : ℝ} (hk : Real.logb 2 K ≤ k) (hε : 0 < ε)
    (hexp : 2 * ((Fintype.card α).choose K : ℝ) *
      (2 : ℝ) ^ (Fintype.card β * Fintype.card γ) *
      Real.exp (-2 * (K : ℝ) * (Fintype.card β : ℝ) * ε ^ 2) < 1) :
    ∃ Ext : α → β → γ, IsAvgStrongExtractor k ε Ext := by
  classical
  obtain ⟨f, hf⟩ := exists_good_function_of_hoeffding hK hε.le (fun (T : β → Finset γ) ↦ T)
    (by simpa [Fintype.card_fun, Fintype.card_finset, ← pow_mul, mul_comm] using hexp)
  let Ext : α → β → γ := fun x y ↦ f (x, y)
  refine ⟨Ext, isAvgStrongExtractor_of_forall_isFlatKSource hK hk fun q hq ↦ ?_⟩
  obtain ⟨S, hScard, _, hin, hout⟩ := isFlatKSource_iff.mp hq
  rw [statisticalDistance_prod_map_eq_avg]
  let T : β → Finset γ := fun y ↦ Finset.univ.filter fun z ↦
    (PMF.uniformFintype γ z).toReal ≤ (q.map (fun x ↦ Ext x y) z).toReal
  rw [congrArg ((Fintype.card β : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun y _ ↦
    Computability.statisticalDistance_eq_sum_pos _ _),
    flatKSource_avg_map_sum_sub hK hScard hin hout f T]
  exact (le_abs_self _).trans (hf S T hScard)

/-- **Probabilistic existence of per-seed strong extractors**: if
`2 * choose |α| K * 2^(|β| * |γ|) * exp(-2 K |β| ε^4) < 1` (`1 ≤ K`, `0 < ε`, `log₂ K ≤ k`),
then there exists a `(k, ε)`-strong extractor `α → β → γ` via Markov's inequality applied to an
average-case strong `(k, ε^2)`-extractor. -/
theorem exists_isStrongExtractor_of_exp_lt {α β γ : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {K : ℕ} (hK : 1 ≤ K) {k ε : ℝ} (hk : Real.logb 2 K ≤ k) (hε : 0 < ε)
    (hexp : 2 * ((Fintype.card α).choose K : ℝ) *
      (2 : ℝ) ^ (Fintype.card β * Fintype.card γ) *
      Real.exp (-2 * (K : ℝ) * (Fintype.card β : ℝ) * ε ^ 4) < 1) :
    ∃ Ext : α → β → γ, IsStrongExtractor k ε Ext := by
  obtain ⟨Ext, hExt⟩ := exists_isAvgStrongExtractor_of_exp_lt hK hk (pow_pos hε 2)
    (by simpa [show (ε ^ 2) ^ 2 = ε ^ 4 by ring] using hexp)
  exact ⟨Ext, hExt.isStrongExtractor hε⟩

end ProbabilisticExistence

/-! ### Explicit bitstring existence corollaries (`{0,1}^n' × {0,1}^d → {0,1}^m`) -/

section BitstringExistence

private lemma bitstring_floor_rpow_bounds {k : ℝ} (hk0 : 0 ≤ k) :
    let K := Nat.floor ((2 : ℝ) ^ k)
    1 ≤ K ∧ (2 : ℝ) ^ (k - 1) < (K : ℝ) ∧ Real.logb 2 (K : ℝ) ≤ k := by
  intro K
  have hu1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := Real.one_le_rpow (by norm_num) hk0
  have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hu1)
  have hlt : (2 : ℝ) ^ (k - 1) < (K : ℝ) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
    rcases lt_or_ge ((2 : ℝ) ^ k) 2 with h2 | h2
    · have hKeq : K = 1 :=
        (Nat.floor_eq_iff (by positivity)).mpr ⟨by norm_num; exact hu1, by norm_num; exact h2⟩
      rw [hKeq, Nat.cast_one]; linarith
    · have hfl := Nat.lt_floor_add_one ((2 : ℝ) ^ k); linarith
  have hlog : Real.logb 2 (K : ℝ) ≤ k := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr hK1)]
    exact Nat.floor_le (by positivity)
  exact ⟨hK1, hlt, hlog⟩

private lemma bitstring_exp_lt_of_bound {n' d M : ℕ} {k ε : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ n')
    (hε : 0 < ε) (hd : ((n' : ℝ) - k + 3) / ε ^ 2 ≤ (2 : ℝ) ^ d)
    (hM : (M : ℝ) < (Nat.floor ((2 : ℝ) ^ k) : ℝ) * (2 : ℝ) ^ d * ε ^ 2) :
    2 * (((2 ^ n' : ℕ).choose (Nat.floor ((2 : ℝ) ^ k))) : ℝ) * (2 : ℝ) ^ M *
      Real.exp (-2 * (Nat.floor ((2 : ℝ) ^ k) : ℝ) * ((2 ^ d : ℕ) : ℝ) * ε ^ 2) < 1 := by
  set K := Nat.floor ((2 : ℝ) ^ k)
  obtain ⟨hK1, hlt, _⟩ := bitstring_floor_rpow_bounds hk0
  have hd_mul : ((n' : ℝ) - k + 3) ≤ (2 : ℝ) ^ d * ε ^ 2 := (div_le_iff₀ (pow_pos hε 2)).mp hd
  have hchoose : ((2 ^ n').choose K : ℝ) ≤
      Real.exp ((K : ℝ) * ((2 : ℝ) ^ d * ε ^ 2) * Real.log 2) := by
    have hnum : Real.exp 1 * ((2 ^ n' : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (n' : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact mul_le_mul (by norm_num; exact (lt_trans Real.exp_one_lt_three (by norm_num)).le)
        le_rfl (by positivity) (by norm_num)
    have hbase : Real.exp 1 * ((2 ^ n' : ℕ) : ℝ) / (K : ℝ) ≤ (2 : ℝ) ^ ((n' : ℝ) - k + 3) := by
      refine (div_le_div₀ (by positivity) hnum (by positivity) hlt.le).trans_eq ?_
      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_sub zero_lt_two]; congr 1; ring
    have hrpow : ((2 : ℝ) ^ ((n' : ℝ) - k + 3)) ^ K =
        Real.exp ((K : ℝ) * ((n' : ℝ) - k + 3) * Real.log 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Real.rpow_def_of_pos zero_lt_two]
      congr 1; ring
    have hmon := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd_mul (Nat.cast_nonneg K)) (Real.log_pos one_lt_two).le)
    exact (Real.choose_le_exp_mul_div_pow (2 ^ n') hK1).trans
      ((pow_le_pow_left₀ (by positivity) hbase K).trans (hrpow ▸ hmon))
  set X : ℝ := (K : ℝ) * (2 : ℝ) ^ d * ε ^ 2
  have h2M : (2 : ℝ) ^ M < Real.exp (X * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hM (Real.log_pos one_lt_two))
  have hX3 : (3 : ℝ) ≤ X := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ d * ε ^ 2 := by linarith
    nlinarith
  have hlt1 : 2 * (((2 ^ n' : ℕ).choose K) : ℝ) * (2 : ℝ) ^ M <
      Real.exp (Real.log 2) * Real.exp (X * Real.log 2) * Real.exp (X * Real.log 2) := by
    rw [Real.exp_log zero_lt_two]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by simpa [X, mul_assoc] using hchoose) (by norm_num)) (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left h2M (by positivity))
  have hprod : 2 * (((2 ^ n' : ℕ).choose K) : ℝ) * (2 : ℝ) ^ M *
      Real.exp (-2 * (K : ℝ) * ((2 ^ d : ℕ) : ℝ) * ε ^ 2) <
      Real.exp (Real.log 2 + 2 * X * Real.log 2 - 2 * X) := by
    rw [show ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d by push_cast; rfl,
      show -2 * (K : ℝ) * (2 : ℝ) ^ d * ε ^ 2 = -2 * X by dsimp [X]; ring]
    refine (mul_lt_mul_of_pos_right hlt1 (Real.exp_pos _)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp_neg : Real.log 2 + 2 * X * Real.log 2 - 2 * X < 0 := by
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num); nlinarith
  exact hprod.trans (Real.exp_lt_one_iff.mpr hexp_neg)

/-- **Bitstring weak extractor existence (`Nat`-exponent form)**: for `0 ≤ k ≤ n'`, `0 < ε`,
if `2 ^ d ≥ (n' - k + 3) / ε^2` and `2 ^ m ≤ 2^(k - 1) * 2^d * ε^2`, there exists a `(k, ε)`-weak
extractor `(Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_bitstring_isWeakExtractor_of_pow {n' d m : ℕ} {k ε : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ n') (hε : 0 < ε)
    (hd : ((n' : ℝ) - k + 3) / ε ^ 2 ≤ (2 : ℝ) ^ d)
    (hm : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ d * ε ^ 2) :
    ∃ Ext : (Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool), IsWeakExtractor k ε Ext := by
  set K := Nat.floor ((2 : ℝ) ^ k)
  obtain ⟨hK1, hlt, hlog⟩ := bitstring_floor_rpow_bounds hk0
  have hM : ((2 ^ m : ℕ) : ℝ) < (K : ℝ) * (2 : ℝ) ^ d * ε ^ 2 := by
    rw [show ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m by push_cast; rfl]
    exact hm.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt (by positivity))
      (pow_pos hε 2))
  refine exists_isWeakExtractor_of_exp_lt (K := K) hK1 hlog hε ?_
  simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
    bitstring_exp_lt_of_bound (M := 2 ^ m) hk0 hk hε hd hM

/-- **Bitstring average-case strong extractor existence (`Nat`-exponent form)**: for `0 ≤ k ≤ n'`,
`0 < ε`, if `2 ^ d ≥ (n' - k + 3) / ε^2` and `2 ^ m ≤ 2^(k - 1) * ε^2`, there exists a
`(k, ε)`-average-case strong extractor `(Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_bitstring_isAvgStrongExtractor_of_pow {n' d m : ℕ} {k ε : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ n') (hε : 0 < ε)
    (hd : ((n' : ℝ) - k + 3) / ε ^ 2 ≤ (2 : ℝ) ^ d)
    (hm : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (k - 1) * ε ^ 2) :
    ∃ Ext : (Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool), IsAvgStrongExtractor k ε Ext := by
  set K := Nat.floor ((2 : ℝ) ^ k)
  obtain ⟨hK1, hlt, hlog⟩ := bitstring_floor_rpow_bounds hk0
  have hM : ((2 ^ d * 2 ^ m : ℕ) : ℝ) < (K : ℝ) * (2 : ℝ) ^ d * ε ^ 2 := by
    rw [show ((2 ^ d * 2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ d * (2 : ℝ) ^ m by push_cast; rfl]
    have hlt' : (2 : ℝ) ^ (k - 1) * ε ^ 2 < (K : ℝ) * ε ^ 2 :=
      mul_lt_mul_of_pos_right hlt (pow_pos hε 2)
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_left hlt' (by positivity)).trans_eq (by ring))
  refine exists_isAvgStrongExtractor_of_exp_lt (K := K) hK1 hlog hε ?_
  simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
    bitstring_exp_lt_of_bound (M := 2 ^ d * 2 ^ m) hk0 hk hε hd hM

/-- **Bitstring strong extractor existence (`Nat`-exponent form)**: for `0 ≤ k ≤ n'`, `0 < ε`,
if `2 ^ d ≥ (n' - k + 3) / ε^4` and `2 ^ m ≤ 2^(k - 1) * ε^4`, there exists a `(k, ε)`-strong
extractor `(Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_bitstring_isStrongExtractor_of_pow {n' d m : ℕ} {k ε : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ n') (hε : 0 < ε)
    (hd : ((n' : ℝ) - k + 3) / ε ^ 4 ≤ (2 : ℝ) ^ d)
    (hm : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (k - 1) * ε ^ 4) :
    ∃ Ext : (Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool), IsStrongExtractor k ε Ext := by
  obtain ⟨Ext, hExt⟩ := exists_bitstring_isAvgStrongExtractor_of_pow hk0 hk (pow_pos hε 2)
    (by simpa [show (ε ^ 2) ^ 2 = ε ^ 4 by ring] using hd)
    (by simpa [show (ε ^ 2) ^ 2 = ε ^ 4 by ring] using hm)
  exact ⟨Ext, hExt.isStrongExtractor hε⟩

private lemma rpow_of_logb_seed_bound {n' d : ℕ} {k ε : ℝ} (hk : k ≤ n') (hε : 0 < ε)
    (hd : Real.logb 2 ((n' : ℝ) - k + 3) + 2 * Real.logb 2 (1 / ε) ≤ (d : ℝ)) :
    ((n' : ℝ) - k + 3) / ε ^ 2 ≤ (2 : ℝ) ^ d := by
  have hpos1 : (0 : ℝ) < (n' : ℝ) - k + 3 := by linarith
  have hlog : Real.logb 2 (((n' : ℝ) - k + 3) / ε ^ 2) ≤ (d : ℝ) := by
    have heq : Real.logb 2 (((n' : ℝ) - k + 3) / ε ^ 2) =
        Real.logb 2 ((n' : ℝ) - k + 3) + 2 * Real.logb 2 (1 / ε) := by
      rw [Real.logb_div hpos1.ne' (pow_pos hε 2).ne', Real.logb_pow, one_div, Real.logb_inv]; ring
    linarith
  have hrpow := (Real.logb_le_iff_le_rpow one_lt_two (div_pos hpos1 (pow_pos hε 2))).mp hlog
  simpa [Real.rpow_natCast] using hrpow

private lemma two_pow_le_rpow_mul_sq {m : ℕ} {x ε : ℝ} (hε : 0 < ε)
    (hm : (m : ℝ) ≤ x - 2 * Real.logb 2 (1 / ε)) :
    (2 : ℝ) ^ m ≤ (2 : ℝ) ^ x * ε ^ 2 := by
  have hlog : -2 * Real.logb 2 (1 / ε) = Real.logb 2 (ε ^ 2) := by
    rw [one_div, Real.logb_inv, neg_mul, mul_neg, neg_neg,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.logb_pow]
  have hle : (m : ℝ) ≤ x + Real.logb 2 (ε ^ 2) := by
    rw [← hlog]; exact hm.trans_eq (by ring)
  have hpow : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ (x + Real.logb 2 (ε ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  rw [Real.rpow_natCast, Real.rpow_add zero_lt_two,
    Real.rpow_logb zero_lt_two (by norm_num) (pow_pos hε 2)] at hpow
  exact hpow

/-- **Bitstring weak extractor existence (logarithmic form)**: for `0 ≤ k ≤ n'`, `0 < ε`,
`d ≥ log₂(n' - k + 3) + 2 log₂(1 / ε)`, and `m ≤ k + d - 2 log₂(1 / ε) - 1`, there exists a
`(k, ε)`-weak extractor `(Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_bitstring_isWeakExtractor_of_logb {n' d m : ℕ} {k ε : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ n') (hε : 0 < ε)
    (hd : Real.logb 2 ((n' : ℝ) - k + 3) + 2 * Real.logb 2 (1 / ε) ≤ (d : ℝ))
    (hm : (m : ℝ) ≤ k + (d : ℝ) - 2 * Real.logb 2 (1 / ε) - 1) :
    ∃ Ext : (Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool), IsWeakExtractor k ε Ext := by
  have hm_pow := two_pow_le_rpow_mul_sq hε (x := (k - 1) + (d : ℝ)) (hm.trans_eq (by ring))
  rw [Real.rpow_add zero_lt_two, Real.rpow_natCast] at hm_pow
  exact exists_bitstring_isWeakExtractor_of_pow hk0 hk hε (rpow_of_logb_seed_bound hk hε hd)
    (by simpa [mul_assoc] using hm_pow)

/-- **Bitstring average-case strong extractor existence (logarithmic form)**: for `0 ≤ k ≤ n'`,
`0 < ε`, `d ≥ log₂(n' - k + 3) + 2 log₂(1 / ε)`, and `m ≤ k - 2 log₂(1 / ε) - 1`, there exists
a `(k, ε)`-average-case strong extractor `(Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_bitstring_isAvgStrongExtractor_of_logb {n' d m : ℕ} {k ε : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ n') (hε : 0 < ε)
    (hd : Real.logb 2 ((n' : ℝ) - k + 3) + 2 * Real.logb 2 (1 / ε) ≤ (d : ℝ))
    (hm : (m : ℝ) ≤ k - 2 * Real.logb 2 (1 / ε) - 1) :
    ∃ Ext : (Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool), IsAvgStrongExtractor k ε Ext :=
  exists_bitstring_isAvgStrongExtractor_of_pow hk0 hk hε (rpow_of_logb_seed_bound hk hε hd)
    (two_pow_le_rpow_mul_sq hε (x := k - 1) (hm.trans_eq (by ring)))

/-- **Bitstring strong extractor existence (logarithmic form)**: for `0 ≤ k ≤ n'`, `0 < ε`,
`d ≥ log₂(n' - k + 3) + 4 log₂(1 / ε)`, and `m ≤ k - 4 log₂(1 / ε) - 1`, there exists a
`(k, ε)`-strong extractor `(Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_bitstring_isStrongExtractor_of_logb {n' d m : ℕ} {k ε : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ n') (hε : 0 < ε)
    (hd : Real.logb 2 ((n' : ℝ) - k + 3) + 4 * Real.logb 2 (1 / ε) ≤ (d : ℝ))
    (hm : (m : ℝ) ≤ k - 4 * Real.logb 2 (1 / ε) - 1) :
    ∃ Ext : (Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool), IsStrongExtractor k ε Ext := by
  have hlog : 4 * Real.logb 2 (1 / ε) = 2 * Real.logb 2 (1 / ε ^ 2) := by
    rw [show (1 : ℝ) / ε ^ 2 = (1 / ε) ^ (2 : ℕ) by ring, Real.logb_pow, Nat.cast_ofNat]; ring
  rw [hlog] at hd hm
  obtain ⟨Ext, hExt⟩ := exists_bitstring_isAvgStrongExtractor_of_logb hk0 hk (pow_pos hε 2) hd hm
  exact ⟨Ext, hExt.isStrongExtractor hε⟩

private lemma ceil_logb_seed_bounds {n' : ℕ} {k ε : ℝ} (hk : k ≤ n') (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let d := Nat.ceil (Real.logb 2 ((n' : ℝ) - k + 3) + 2 * Real.logb 2 (1 / ε))
    Real.logb 2 ((n' : ℝ) - k + 3) + 2 * Real.logb 2 (1 / ε) ≤ (d : ℝ) ∧
    (d : ℝ) ≤ Real.logb 2 ((n' : ℝ) - k + 1) + 2 * Real.logb 2 (1 / ε) + 3 ∧
    (2 : ℝ) ^ d < 2 * (((n' : ℝ) - k + 3) / ε ^ 2) := by
  intro d
  have h1_pos : (0 : ℝ) < (n' : ℝ) - k + 1 := by linarith
  have hlog_ge : 0 ≤ Real.logb 2 ((n' : ℝ) - k + 3) + 2 * Real.logb 2 (1 / ε) :=
    add_nonneg (Real.logb_nonneg one_lt_two (by linarith))
      (mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two ((one_le_div hε0).mpr hε1)))
  have hd_lt : (d : ℝ) < Real.logb 2 ((n' : ℝ) - k + 3) + 2 * Real.logb 2 (1 / ε) + 1 :=
    Nat.ceil_lt_add_one hlog_ge
  have hlog3 : Real.logb 2 ((n' : ℝ) - k + 3) ≤ Real.logb 2 ((n' : ℝ) - k + 1) + 2 := by
    have hmul : Real.logb 2 ((n' : ℝ) - k + 3) ≤ Real.logb 2 (4 * ((n' : ℝ) - k + 1)) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    rw [Real.logb_mul (by norm_num) h1_pos.ne', show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one] at hmul; linarith
  have h2d_lt : (2 : ℝ) ^ d < 2 * (((n' : ℝ) - k + 3) / ε ^ 2) := by
    have heq : Real.logb 2 ((n' : ℝ) - k + 3) + 2 * Real.logb 2 (1 / ε) + 1 =
        Real.logb 2 (2 * (((n' : ℝ) - k + 3) / ε ^ 2)) := by
      have hdiv_pos : (0 : ℝ) < ((n' : ℝ) - k + 3) / ε ^ 2 := div_pos (by linarith) (pow_pos hε0 2)
      rw [Real.logb_mul (by norm_num) hdiv_pos.ne', Real.logb_self_eq_one one_lt_two,
        Real.logb_div (by linarith) (pow_pos hε0 2).ne', Real.logb_pow, one_div,
        Real.logb_inv]; ring
    rw [heq, Real.lt_logb_iff_rpow_lt one_lt_two (by positivity), Real.rpow_natCast] at hd_lt
    exact hd_lt
  exact ⟨Nat.le_ceil _, by linarith, h2d_lt⟩

/-- **Explicit bitstring weak extractor existence**: for `0 ≤ k ≤ n'`, `0 < ε ≤ 1`, and
`m ≤ k + log₂(n' - k + 3) - 1` (in particular, any `m ≤ k`), there exists a seed length
`d ≤ log₂(n' - k + 1) + 2 log₂(1 / ε) + 3` and a `(k, ε)`-weak extractor
`(Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_bitstring_isWeakExtractor {n' m : ℕ} {k ε : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ n') (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm : (m : ℝ) ≤ k + Real.logb 2 ((n' : ℝ) - k + 3) - 1) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.logb 2 ((n' : ℝ) - k + 1) + 2 * Real.logb 2 (1 / ε) + 3 ∧
      ∃ Ext : (Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool), IsWeakExtractor k ε Ext := by
  let d := Nat.ceil (Real.logb 2 ((n' : ℝ) - k + 3) + 2 * Real.logb 2 (1 / ε))
  obtain ⟨hd_ge, hd_le, _⟩ := ceil_logb_seed_bounds hk hε0 hε1
  exact ⟨d, hd_le, exists_bitstring_isWeakExtractor_of_logb hk0 hk hε0 hd_ge (by linarith)⟩

/-- **Explicit bitstring average-case strong extractor existence**: for `0 ≤ k ≤ n'`, `0 < ε ≤ 1`,
and `m + 2 log₂(1 / ε) + 1 ≤ k`, there exists a seed length
`d ≤ log₂(n' - k + 1) + 2 log₂(1 / ε) + 3` and a `(k, ε)`-average-case strong extractor
`(Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_bitstring_isAvgStrongExtractor {n' m : ℕ} {k ε : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ n') (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm : (m : ℝ) + 2 * Real.logb 2 (1 / ε) + 1 ≤ k) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.logb 2 ((n' : ℝ) - k + 1) + 2 * Real.logb 2 (1 / ε) + 3 ∧
      ∃ Ext : (Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool), IsAvgStrongExtractor k ε Ext := by
  let d := Nat.ceil (Real.logb 2 ((n' : ℝ) - k + 3) + 2 * Real.logb 2 (1 / ε))
  obtain ⟨hd_ge, hd_le, _⟩ := ceil_logb_seed_bounds hk hε0 hε1
  exact ⟨d, hd_le, exists_bitstring_isAvgStrongExtractor_of_logb hk0 hk hε0 hd_ge (by linarith)⟩

/-- **Explicit bitstring strong extractor existence**: for `0 ≤ k ≤ n'`, `0 < ε ≤ 1`, and
`m + 4 log₂(1 / ε) + 1 ≤ k`, there exists a seed length
`d ≤ log₂(n' - k + 1) + 4 log₂(1 / ε) + 3` and a `(k, ε)`-strong extractor
`(Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_bitstring_isStrongExtractor {n' m : ℕ} {k ε : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ n') (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm : (m : ℝ) + 4 * Real.logb 2 (1 / ε) + 1 ≤ k) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.logb 2 ((n' : ℝ) - k + 1) + 4 * Real.logb 2 (1 / ε) + 3 ∧
      ∃ Ext : (Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool), IsStrongExtractor k ε Ext := by
  have hlog : 4 * Real.logb 2 (1 / ε) = 2 * Real.logb 2 (1 / ε ^ 2) := by
    rw [show (1 : ℝ) / ε ^ 2 = (1 / ε) ^ (2 : ℕ) by ring, Real.logb_pow, Nat.cast_ofNat]; ring
  rw [hlog] at hm ⊢
  obtain ⟨d, hd_le, Ext, hExt⟩ :=
    exists_bitstring_isAvgStrongExtractor hk0 hk (pow_pos hε0 2) (pow_le_one₀ hε0.le hε1) hm
  exact ⟨d, hd_le, Ext, hExt.isStrongExtractor hε0⟩

/-- **Explicit bitstring strong extractor existence (`Nat`-exponent seed bound)**: for `0 ≤ k ≤ n'`,
`0 < ε ≤ 1`, and `(2 : ℝ) ^ m ≤ (2 : ℝ) ^ (k - 1) * ε ^ 4`, there exists a seed length `d`
satisfying `((n' : ℝ) - k + 3) / ε ^ 4 ≤ (2 : ℝ) ^ d < 2 * (((n' : ℝ) - k + 3) / ε ^ 4)` and a
`(k, ε)`-strong extractor `(Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_bitstring_isStrongExtractor_pow_seed {n' m : ℕ} {k ε : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ n') (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (k - 1) * ε ^ 4) :
    ∃ d : ℕ, ((n' : ℝ) - k + 3) / ε ^ 4 ≤ (2 : ℝ) ^ d ∧
      (2 : ℝ) ^ d < 2 * (((n' : ℝ) - k + 3) / ε ^ 4) ∧
      ∃ Ext : (Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool), IsStrongExtractor k ε Ext := by
  let d := Nat.ceil (Real.logb 2 ((n' : ℝ) - k + 3) + 2 * Real.logb 2 (1 / ε ^ 2))
  obtain ⟨hd_ge, _, hd_pow⟩ := ceil_logb_seed_bounds hk (pow_pos hε0 2) (pow_le_one₀ hε0.le hε1)
  have hd_low := rpow_of_logb_seed_bound hk (pow_pos hε0 2) hd_ge
  have hε4 : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
  rw [hε4] at hd_low hd_pow
  exact ⟨d, hd_low, hd_pow, exists_bitstring_isStrongExtractor_of_pow hk0 hk hε0 hd_low hm⟩

end BitstringExistence

/-! ### Impossibility of zero-entropy-loss strong extractors (`m = k`) -/

section ZeroEntropyLossImpossibility

private lemma sum_eq_add_sub_of_eq_on_ne {γ : Type*} [Fintype γ] {g h : γ → ℕ} {a b : γ}
    (hne : a ≠ b) (hrest : ∀ z, z ≠ a → z ≠ b → g z = h z) :
    ∑ z : γ, g z + h a + h b = ∑ z : γ, h z + g a + g b := by
  classical
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) g hb_mem,
    ← Finset.add_sum_erase Finset.univ h (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) h hb_mem]
  have hsum_rest : ∑ z ∈ (Finset.univ.erase a).erase b, g z =
      ∑ z ∈ (Finset.univ.erase a).erase b, h z := Finset.sum_congr rfl fun z hz ↦
    hrest z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 (Finset.mem_erase.mp hz).1
  rw [hsum_rest]; omega

private lemma choose_add_one_add_choose_le {K x y : ℕ} (hK : 1 ≤ K) (hxy : x ≤ y) :
    (x + 1).choose K + y.choose K ≤ x.choose K + (y + 1).choose K := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [Nat.choose_succ_succ x K', Nat.choose_succ_succ y K']
  have hle : x.choose K' ≤ y.choose K' := Nat.choose_le_choose K' hxy; omega

private lemma exists_balanced_sum_choose_sub_le {γ : Type*} [Fintype γ] {K N : ℕ} (hK : 1 ≤ K)
    (f : γ → ℕ) (hf : ∑ z : γ, f z = N) :
    ∃ g : γ → ℕ, (∑ z : γ, g z = N) ∧ (∀ a b : γ, g a ≤ g b + 1) ∧
      ∑ z : γ, (N - g z).choose K ≤ ∑ z : γ, (N - f z).choose K := by
  classical
  have haux : ∀ W : ℕ, ∀ f : γ → ℕ, (∑ z : γ, f z = N) → (∑ z : γ, f z ^ 2 = W) →
      ∃ g : γ → ℕ, (∑ z : γ, g z = N) ∧ (∀ a b : γ, g a ≤ g b + 1) ∧
        ∑ z : γ, (N - g z).choose K ≤ ∑ z : γ, (N - f z).choose K := by
    intro W; induction W using Nat.strong_induction_on with
    | ind W ih =>
      intro f hf hW
      by_cases hbal : ∀ a b : γ, f a ≤ f b + 1
      · exact ⟨f, hf, hbal, le_rfl⟩
      · push Not at hbal; obtain ⟨a, b, hab⟩ := hbal
        have hne : a ≠ b := fun h ↦ by subst h; omega
        have ha1 : 1 ≤ f a := by omega
        have ha_le : f a ≤ N :=
          hf ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
        let f' : γ → ℕ := fun z ↦ if z = a then f a - 1 else if z = b then f b + 1 else f z
        have hf'_ne : ∀ z, z ≠ a → z ≠ b → f' z = f z := fun z hza hzb ↦ by simp [f', hza, hzb]
        have hsum_f' : ∑ z : γ, f' z = N := by
          have hs := sum_eq_add_sub_of_eq_on_ne (g := f') (h := f) hne hf'_ne
          rw [show f' a = f a - 1 by simp [f'], show f' b = f b + 1 by simp [f', hne.symm],
            hf] at hs; omega
        have hW_lt : ∑ z : γ, f' z ^ 2 < W := by
          have hs := sum_eq_add_sub_of_eq_on_ne (g := fun z ↦ f' z ^ 2) (h := fun z ↦ f z ^ 2)
            hne fun z hza hzb ↦ by rw [hf'_ne z hza hzb]
          have hsq : (f a - 1) ^ 2 + (f b + 1) ^ 2 < f a ^ 2 + f b ^ 2 := by zify [ha1]; nlinarith
          rw [show f' a ^ 2 = (f a - 1) ^ 2 by simp [f'],
            show f' b ^ 2 = (f b + 1) ^ 2 by simp [f', hne.symm], hW] at hs; omega
        have hchoose_le : ∑ z : γ, (N - f' z).choose K ≤ ∑ z : γ, (N - f z).choose K := by
          have hs := sum_eq_add_sub_of_eq_on_ne (g := fun z ↦ (N - f' z).choose K)
            (h := fun z ↦ (N - f z).choose K) hne fun z hza hzb ↦ by rw [hf'_ne z hza hzb]
          have hfa : (N - f' a).choose K = ((N - f a) + 1).choose K := by
            simp only [f', ↓reduceIte]; congr 1; omega
          have hfb : (N - f' b).choose K = (N - f b - 1).choose K := by
            simp only [f', ↓reduceIte, hne.symm]; rfl
          have hhb : (N - f b).choose K = ((N - f b - 1) + 1).choose K := by congr 1; omega
          have hpair := choose_add_one_add_choose_le hK (show N - f a ≤ N - f b - 1 by omega)
          rw [hfa, hfb] at hs; rw [hhb] at hs; omega
        obtain ⟨g, hg_sum, hg_bal, hg_le⟩ := ih _ hW_lt f' hsum_f' rfl
        exact ⟨g, hg_sum, hg_bal, hg_le.trans hchoose_le⟩
  exact haux (∑ z : γ, f z ^ 2) f hf rfl

private lemma choose_le_six_mul_choose_sub {K N q : ℕ} (hK : 2 ≤ K) (hq : 2 ≤ q)
    (hN : q * K ≤ N) : N.choose K ≤ 6 * (N - q).choose K := by
  have hprod : ((2 * K - 2).descFactorial K) * N.descFactorial K ≤
      ((2 * K).descFactorial K) * (N - q).descFactorial K := by
    simp_rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j hj ↦ ?_
    have hjK : j < K := Finset.mem_range.mp hj
    have hqK_ge : q + K ≤ q * K + 1 := by nlinarith
    have hq_le : q ≤ N := by nlinarith
    zify [show 2 ≤ 2 * K by omega, show j ≤ 2 * K - 2 by omega, show j ≤ N by omega,
      show j ≤ 2 * K by omega, hq_le, show j ≤ N - q by omega]; nlinarith
  have h2K_bound : (2 * K).descFactorial K ≤ 6 * (2 * K - 2).descFactorial K := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, K = m + 2 := ⟨K - 2, by omega⟩
    have h1 : 2 * K = (2 * K - 1) + 1 := by omega
    have h2 : 2 * K - 1 = (2 * K - 2) + 1 := by omega
    have hs1 : (2 * K).descFactorial (m + 2) = 2 * K * (2 * K - 1).descFactorial (m + 1) := by
      nth_rw 1 [h1]; rw [Nat.succ_descFactorial_succ, ← h1]
    have hs2 : (2 * K - 1).descFactorial (m + 1) = (2 * K - 1) * (2 * K - 2).descFactorial m := by
      nth_rw 1 [h2]; rw [Nat.succ_descFactorial_succ, ← h2]
    have hL : (2 * K).descFactorial K = (2 * K) * (2 * K - 1) * (2 * K - 2).descFactorial m := by
      conv_lhs => arg 2; rw [hm]
      rw [hs1, hs2]; ring
    have hR : (2 * K - 2).descFactorial K = (2 * K - 2).descFactorial m * (K - 1) * K := by
      conv_lhs => arg 2; rw [hm]
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ,
        show 2 * K - 2 - (m + 1) = K - 1 by omega, show 2 * K - 2 - m = K by omega]; ring
    rw [hL, hR]
    have hcoef : (2 * K) * (2 * K - 1) ≤ 6 * (K - 1) * K := by
      zify [show 1 ≤ 2 * K by omega, show 1 ≤ K by omega]; nlinarith
    exact (Nat.mul_le_mul_right _ hcoef).trans_eq (by ring)
  have hdesc : N.descFactorial K ≤ 6 * (N - q).descFactorial K :=
    Nat.le_of_mul_le_mul_left (hprod.trans ((Nat.mul_le_mul_right _ h2K_bound).trans_eq (by ring)))
      (Nat.descFactorial_pos.mpr (by omega))
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  exact Nat.le_of_mul_le_mul_left (by linarith [hdesc]) K.factorial_pos

private lemma choose_le_eighteen_mul_choose_sub_succ {K N : ℕ} (hK : 2 ≤ K) (hN : 2 * K ≤ N)
    (hndvd : ¬ K ∣ N) : N.choose K ≤ 18 * (N - (N / K + 1)).choose K := by
  set q := N / K; set r := N % K
  have hN_eq : N = q * K + r := by rw [mul_comm]; exact (Nat.div_add_mod N K).symm
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ hndvd (Nat.dvd_of_mod_eq_zero hr0)
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr hN
  have hNq_ge : 2 * K - 1 ≤ N - q := by
    have hlt : r < K := Nat.mod_lt N (by omega)
    zify [show 1 ≤ 2 * K by omega, show q ≤ N by nlinarith]; nlinarith
  have hstep1 := choose_le_six_mul_choose_sub hK hq2 (by omega : q * K ≤ N)
  have hM_succ : (N - (q + 1)) + 1 = N - q := by omega
  have hdesc : ((N - (q + 1)) + 1).descFactorial K ≤ 3 * (N - (q + 1)).descFactorial K := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    exact (Nat.mul_le_mul_right _ (by omega : (N - (q + 1)) + 1 ≤ 3 * (N - (q + 1) - K'))).trans_eq
      (by ring)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hstep2 : (N - q).choose K ≤ 3 * (N - (q + 1)).choose K := by
    rw [← hM_succ]; exact Nat.le_of_mul_le_mul_left (by linarith [hdesc]) K.factorial_pos
  omega

private lemma sum_choose_sub_ge {γ : Type*} [Fintype γ] {N C : ℕ} (hK : 2 ≤ Fintype.card γ)
    (hbound : ∀ f : γ → ℕ, (∑ z : γ, f z = N) → (∀ a b : γ, f a ≤ f b + 1) →
      ∀ z : γ, N.choose (Fintype.card γ) ≤ C * (N - f z).choose (Fintype.card γ))
    (f : γ → ℕ) (hf : ∑ z : γ, f z = N) :
    Fintype.card γ * N.choose (Fintype.card γ) ≤
      C * ∑ z : γ, (N - f z).choose (Fintype.card γ) := by
  obtain ⟨g, hg_sum, hg_bal, hg_le⟩ :=
    exists_balanced_sum_choose_sub_le (K := Fintype.card γ) (by omega) f hf
  calc Fintype.card γ * N.choose (Fintype.card γ)
      = ∑ _z : γ, N.choose (Fintype.card γ) := by simp [Finset.sum_const]
    _ ≤ ∑ z : γ, C * (N - g z).choose (Fintype.card γ) :=
        Finset.sum_le_sum fun z _ ↦ hbound g hg_sum hg_bal z
    _ = C * ∑ z : γ, (N - g z).choose (Fintype.card γ) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * ∑ z : γ, (N - f z).choose (Fintype.card γ) := Nat.mul_le_mul_left C hg_le

private lemma balanced_part_le_div_of_dvd {γ : Type*} [Fintype γ] {N : ℕ}
    (hdvd : Fintype.card γ ∣ N) {g : γ → ℕ} (hg_sum : ∑ z : γ, g z = N)
    (hg_bal : ∀ a b : γ, g a ≤ g b + 1) (z : γ) : g z ≤ N / Fintype.card γ := by
  by_contra! hgt
  have hsum_gt : N < ∑ b : γ, g b := calc
    N = Fintype.card γ * (N / Fintype.card γ) := (Nat.mul_div_cancel' hdvd).symm
    _ = ∑ _b : γ, (N / Fintype.card γ) := by simp [Finset.sum_const]
    _ < ∑ b : γ, g b :=
        Finset.sum_lt_sum (fun b _ ↦ by have := hg_bal z b; omega) ⟨z, Finset.mem_univ z, hgt⟩
  omega

private lemma balanced_part_le_div_add_one {γ : Type*} [Fintype γ] {N : ℕ}
    {g : γ → ℕ} (hg_sum : ∑ z : γ, g z = N) (hg_bal : ∀ a b : γ, g a ≤ g b + 1) (z : γ) :
    g z ≤ N / Fintype.card γ + 1 := by
  by_contra! hgt
  have hγ_pos : 0 < Fintype.card γ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [Fintype.card_eq_zero_iff] at h0; exact isEmptyElim z
  have hsum_gt : N < ∑ b : γ, g b := by
    have hmod := Nat.mod_lt N hγ_pos; have hdiv := Nat.div_add_mod N (Fintype.card γ)
    calc N < Fintype.card γ * (N / Fintype.card γ + 1) := by nlinarith
      _ = ∑ _b : γ, (N / Fintype.card γ + 1) := by simp [Finset.sum_const]
      _ ≤ ∑ b : γ, g b := Finset.sum_le_sum fun b _ ↦ by have := hg_bal z b; omega
  omega

private lemma abs_sum_sub_le_statisticalDistance {δ : Type*} [Fintype δ] (P Q : PMF δ)
    (T : Finset δ) :
    |∑ z ∈ T, (P z).toReal - ∑ z ∈ T, (Q z).toReal| ≤ Computability.statisticalDistance P Q := by
  classical
  let D : δ → PMF Bool := fun z ↦ PMF.pure (decide (z ∈ T))
  have hbind : ∀ R : PMF δ, (R.bind D true).toReal = ∑ z ∈ T, (R z).toReal := fun R ↦ by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · have hterm : ∀ z : δ, (R z * D z true).toReal = if z ∈ T then (R z).toReal else 0 :=
        fun z ↦ by by_cases hz : z ∈ T <;> simp [D, PMF.pure_apply, hz]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    · exact fun z _ ↦ ENNReal.mul_ne_top (R.apply_ne_top z) (PMF.apply_ne_top _ _)
  have h := Computability.distinguishing_advantage_le_statisticalDistance P Q D true
  rwa [hbind P, hbind Q] at h

private lemma sum_powersetCard_missed_eq {α γ : Type*} [Fintype α] [Fintype γ]
    (g : α → γ) (K : ℕ) :
    ∑ S ∈ (Finset.univ : Finset α).powersetCard K,
        (by classical exact (Finset.univ.filter fun z : γ ↦ ∀ x ∈ S, g x ≠ z).card) =
      ∑ z : γ, (Fintype.card α -
        (by classical exact (Finset.univ.filter fun x : α ↦ g x = z).card)).choose K := by
  classical
  let subsets := (Finset.univ : Finset α).powersetCard K
  have hcard_eq : ∀ S ∈ subsets, (Finset.univ.filter fun z : γ ↦ ∀ x ∈ S, g x ≠ z).card =
      ∑ z : γ, if S ∈ (Finset.univ.filter fun x : α ↦ g x ≠ z).powersetCard K then 1 else 0 := by
    intro S hS; rw [Finset.card_filter]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, (Finset.mem_powersetCard.mp hS).2, and_true]
  rw [Finset.sum_congr rfl hcard_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hfilt : subsets.filter (fun S ↦ S ∈ (Finset.univ.filter fun x : α ↦
      g x ≠ z).powersetCard K) = (Finset.univ.filter fun x : α ↦ g x ≠ z).powersetCard K := by
    ext S; simp only [subsets, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Finset.subset_univ _, h.2⟩, h⟩⟩
  rw [hfilt, Finset.card_powersetCard]; congr 1
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x : α ↦ g x = z)
  rw [Finset.card_univ] at hpart
  change (Finset.univ.filter fun x : α ↦ ¬ g x = z).card = _; omega

private lemma not_exists_isAvgStrongExtractor_of_const {α β γ : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (hK2 : 2 ≤ Fintype.card γ) (hN : 2 * Fintype.card γ ≤ Fintype.card α) {C : ℕ} (hC : 0 < C)
    (hsum_lb : ∀ f : γ → ℕ, (∑ z : γ, f z = Fintype.card α) →
      Fintype.card γ * (Fintype.card α).choose (Fintype.card γ) ≤
        C * ∑ z : γ, (Fintype.card α - f z).choose (Fintype.card γ))
    {k ε : ℝ} (hk : k ≤ Real.logb 2 (Fintype.card γ)) (hε : ε < 1 / (C : ℝ)) :
    ¬ ∃ Ext : α → β → γ, IsAvgStrongExtractor k ε Ext := by
  classical
  rintro ⟨Ext, hExt⟩
  set K := Fintype.card γ; set N := Fintype.card α
  have inst_α : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let subsets := (Finset.univ : Finset α).powersetCard K
  let qS : Finset α → PMF α := fun S ↦
    if hS : S.Nonempty then flatKSource S hS else PMF.uniformFintype α
  have hS_ne : ∀ S ∈ subsets, S.Nonempty := fun S hS ↦
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS).2]; omega)
  have hqS : ∀ (S : Finset α) (hS : S.Nonempty), qS S = flatKSource S hS := fun S hS ↦ by
    dsimp only [qS]; split_ifs; rfl
  have htot_ub : ∑ y : β, ∑ S ∈ subsets, Computability.statisticalDistance
      ((qS S).map (fun x ↦ Ext x y)) (PMF.uniformFintype γ) ≤
      ((N.choose K : ℝ) * (Fintype.card β : ℝ)) * ε := by
    have hS_sum : ∀ S ∈ subsets, ∑ y : β, Computability.statisticalDistance
        ((qS S).map (fun x ↦ Ext x y)) (PMF.uniformFintype γ) ≤ (Fintype.card β : ℝ) * ε := by
      intro S hS; have hne := hS_ne S hS
      have hp : IsKSource k (qS S) := by
        rw [hqS S hne]
        exact ((Finset.mem_powersetCard.mp hS).2 ▸
          isFlatKSource_flatKSource S hne).isKSource.mono hk
      have hflat := hExt (qS S) hp; rw [statisticalDistance_prod_map_eq_avg] at hflat
      have hβ_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      simpa [← mul_assoc, mul_inv_cancel₀ hβ_pos.ne'] using
        mul_le_mul_of_nonneg_left hflat hβ_pos.le
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum hS_sum).trans_eq (by
      simp [subsets, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]; ring)
  have hy_lb : ∀ y : β, (N.choose K : ℝ) / (C : ℝ) ≤ ∑ S ∈ subsets,
      Computability.statisticalDistance ((qS S).map (fun x ↦ Ext x y))
        (PMF.uniformFintype γ) := by
    intro y
    let A : Finset α → Finset γ := fun S ↦ Finset.univ.filter fun z : γ ↦ ∀ x ∈ S, Ext x y ≠ z
    have hS_lb : ∀ S ∈ subsets, ((A S).card : ℝ) / (K : ℝ) ≤
        Computability.statisticalDistance ((qS S).map (fun x ↦ Ext x y))
          (PMF.uniformFintype γ) := fun S hS ↦ by
      have hne := hS_ne S hS
      have hsumP : ∑ z ∈ A S, ((qS S).map (fun x ↦ Ext x y) z).toReal = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by
          rw [toReal_flatKSource_map (fun x hx ↦ by rw [hqS S hne,
              flatKSource_apply_of_mem hne hx, (Finset.mem_powersetCard.mp hS).2])
            (fun x hx ↦ by rw [hqS S hne, flatKSource_apply_of_notMem hne hx])]
          exact Finset.sum_eq_zero fun x hx ↦
            ite_eq_right (Ne.symm ((Finset.mem_filter.mp hz).2 x hx))
      have hsumQ : ∑ z ∈ A S, (PMF.uniformFintype γ z).toReal = ((A S).card : ℝ) / (K : ℝ) := by
        simp [PMF.uniformFintype_apply, K, div_eq_mul_inv]
      have hadv := abs_sum_sub_le_statisticalDistance
        ((qS S).map (fun x ↦ Ext x y)) (PMF.uniformFintype γ) (A S)
      rwa [hsumP, hsumQ, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hadv
    let c : γ → ℕ := fun z ↦ (Finset.univ.filter fun x : α ↦ Ext x y = z).card
    have hc_sum : ∑ z : γ, c z = N := by
      simpa only [Finset.card_univ] using (Finset.card_eq_sum_card_fiberwise
        (f := fun x ↦ Ext x y) (s := Finset.univ) (t := Finset.univ)
        fun x _ ↦ Finset.mem_univ _).symm
    have hlb_real : (N.choose K : ℝ) * (K : ℝ) / (C : ℝ) ≤ ∑ z : γ, ((N - c z).choose K : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hC)]
      exact_mod_cast (by linarith [hsum_lb c hc_sum] :
        N.choose K * K ≤ (∑ z : γ, (N - c z).choose K) * C)
    calc (N.choose K : ℝ) / (C : ℝ)
        = (K : ℝ)⁻¹ * ((N.choose K : ℝ) * (K : ℝ) / (C : ℝ)) := by
          field_simp [Nat.cast_ne_zero.mpr (by omega : K ≠ 0)]
      _ ≤ (K : ℝ)⁻¹ * ∑ z : γ, ((N - c z).choose K : ℝ) :=
          mul_le_mul_of_nonneg_left hlb_real (by positivity)
      _ = ∑ S ∈ subsets, ((A S).card : ℝ) / (K : ℝ) := by
          rw [show (∑ z : γ, ((N - c z).choose K : ℝ)) = ∑ S ∈ subsets, ((A S).card : ℝ) by
            exact_mod_cast (sum_powersetCard_missed_eq (fun x ↦ Ext x y) K).symm,
            Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by ring
      _ ≤ ∑ S ∈ subsets, Computability.statisticalDistance
            ((qS S).map (fun x ↦ Ext x y)) (PMF.uniformFintype γ) := Finset.sum_le_sum hS_lb
  have htot_lb : ((N.choose K : ℝ) * (Fintype.card β : ℝ)) * (1 / (C : ℝ)) ≤
      ∑ y : β, ∑ S ∈ subsets, Computability.statisticalDistance
        ((qS S).map (fun x ↦ Ext x y)) (PMF.uniformFintype γ) :=
    (by simp [Finset.sum_const, nsmul_eq_mul]; ring :
      ((N.choose K : ℝ) * (Fintype.card β : ℝ)) * (1 / (C : ℝ)) =
        ∑ _y : β, ((N.choose K : ℝ) / (C : ℝ))).trans_le (Finset.sum_le_sum fun y _ ↦ hy_lb y)
  linarith [le_of_mul_le_mul_left (htot_lb.trans htot_ub) (mul_pos (Nat.cast_pos.mpr
    (Nat.choose_pos (by omega : K ≤ N))) (Nat.cast_pos.mpr Fintype.card_pos))]

/-- **Zero-entropy-loss impossibility for average-case strong extractors (divisible domain)**:
when `K = Fintype.card γ ≥ 2`, `2 * K ≤ Fintype.card α`, and `K ∣ Fintype.card α`, no
`(k, ε)`-average-case strong extractor `α → β → γ` exists for `k ≤ log₂ K` and `ε < 1 / 6`. -/
theorem not_exists_isAvgStrongExtractor_of_dvd_eq_card {α β γ : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (hK2 : 2 ≤ Fintype.card γ) (hN : 2 * Fintype.card γ ≤ Fintype.card α)
    (hdvd : Fintype.card γ ∣ Fintype.card α) {k ε : ℝ}
    (hk : k ≤ Real.logb 2 (Fintype.card γ)) (hε : ε < 1 / 6) :
    ¬ ∃ Ext : α → β → γ, IsAvgStrongExtractor k ε Ext := by
  refine not_exists_isAvgStrongExtractor_of_const hK2 hN (C := 6) (by norm_num) ?_ hk
    (by norm_num; exact hε)
  intro f hf; refine sum_choose_sub_ge hK2 (fun g hg_sum hg_bal z ↦ ?_) f hf
  have hq2 : 2 ≤ Fintype.card α / Fintype.card γ :=
    (Nat.le_div_iff_mul_le Fintype.card_pos).mpr (by linarith)
  exact (choose_le_six_mul_choose_sub hK2 hq2 (Nat.div_mul_le_self _ _)).trans
    (Nat.mul_le_mul_left 6 (Nat.choose_le_choose _ (Nat.sub_le_sub_left
      (balanced_part_le_div_of_dvd hdvd hg_sum hg_bal z) _)))

/-- **Zero-entropy-loss impossibility for average-case strong extractors (general finite domain)**:
when `K = Fintype.card γ ≥ 2` and `2 * K ≤ Fintype.card α`, no `(k, ε)`-average-case strong
extractor `α → β → γ` exists for `k ≤ log₂ K` and `ε < 1 / 18`. -/
theorem not_exists_isAvgStrongExtractor_eq_card {α β γ : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (hK2 : 2 ≤ Fintype.card γ) (hN : 2 * Fintype.card γ ≤ Fintype.card α) {k ε : ℝ}
    (hk : k ≤ Real.logb 2 (Fintype.card γ)) (hε : ε < 1 / 18) :
    ¬ ∃ Ext : α → β → γ, IsAvgStrongExtractor k ε Ext := by
  by_cases hdvd : Fintype.card γ ∣ Fintype.card α
  · exact not_exists_isAvgStrongExtractor_of_dvd_eq_card hK2 hN hdvd hk (by linarith)
  · refine not_exists_isAvgStrongExtractor_of_const hK2 hN (C := 18) (by norm_num) ?_ hk
      (by norm_num; exact hε)
    intro f hf; refine sum_choose_sub_ge hK2 (fun g hg_sum hg_bal z ↦ ?_) f hf
    exact (choose_le_eighteen_mul_choose_sub_succ hK2 hN hdvd).trans
      (Nat.mul_le_mul_left 18 (Nat.choose_le_choose _
        (Nat.sub_le_sub_left (balanced_part_le_div_add_one hg_sum hg_bal z) _)))

private lemma not_exists_isStrongExtractor_of_not_avg {α β γ : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (hK_le : Fintype.card γ ≤ Fintype.card α) {k ε : ℝ} (hk : k ≤ Real.logb 2 (Fintype.card γ))
    (havg : 0 ≤ ε → ¬ ∃ Ext : α → β → γ, IsAvgStrongExtractor k (2 * ε) Ext) :
    ¬ ∃ Ext : α → β → γ, IsStrongExtractor k ε Ext := by
  rintro ⟨Ext, hExt⟩
  by_cases hε0 : 0 ≤ ε
  · exact havg hε0 ⟨Ext, hExt.isAvgStrongExtractor hε0⟩
  · obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α)) hK_le
    have hS : S.Nonempty := Finset.card_pos.mp (hScard.symm ▸ Fintype.card_pos)
    have hle := isStrongExtractor_iff_card_div.mp hExt (flatKSource S hS)
      (((hScard ▸ isFlatKSource_flatKSource S hS).isKSource).mono hk)
    linarith [show (0 : ℝ) ≤ ((Finset.univ.filter fun y : β ↦ ε < Computability.statisticalDistance
      ((flatKSource S hS).map (fun x ↦ Ext x y)) (PMF.uniformFintype γ)).card : ℝ) /
      (Fintype.card β : ℝ) by positivity]

/-- **Zero-entropy-loss impossibility for per-seed strong extractors (divisible domain)**:
when `K = Fintype.card γ ≥ 2`, `2 * K ≤ Fintype.card α`, and `K ∣ Fintype.card α`, no
`(k, ε)`-strong extractor `α → β → γ` exists for `k ≤ log₂ K` and `ε < 1 / 12`. -/
theorem not_exists_isStrongExtractor_of_dvd_eq_card {α β γ : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (hK2 : 2 ≤ Fintype.card γ) (hN : 2 * Fintype.card γ ≤ Fintype.card α)
    (hdvd : Fintype.card γ ∣ Fintype.card α) {k ε : ℝ}
    (hk : k ≤ Real.logb 2 (Fintype.card γ)) (hε : ε < 1 / 12) :
    ¬ ∃ Ext : α → β → γ, IsStrongExtractor k ε Ext :=
  not_exists_isStrongExtractor_of_not_avg (by omega) hk fun _ ↦
    not_exists_isAvgStrongExtractor_of_dvd_eq_card hK2 hN hdvd hk (by linarith)

/-- **Zero-entropy-loss impossibility for per-seed strong extractors (general finite domain)**:
when `K = Fintype.card γ ≥ 2` and `2 * K ≤ Fintype.card α`, no `(k, ε)`-strong extractor
`α → β → γ` exists for `k ≤ log₂ K` and `ε < 1 / 36`. -/
theorem not_exists_isStrongExtractor_eq_card {α β γ : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (hK2 : 2 ≤ Fintype.card γ) (hN : 2 * Fintype.card γ ≤ Fintype.card α) {k ε : ℝ}
    (hk : k ≤ Real.logb 2 (Fintype.card γ)) (hε : ε < 1 / 36) :
    ¬ ∃ Ext : α → β → γ, IsStrongExtractor k ε Ext :=
  not_exists_isStrongExtractor_of_not_avg (by omega) hk fun _ ↦
    not_exists_isAvgStrongExtractor_eq_card hK2 hN hk (by linarith)

private lemma bitstring_zero_loss_params {n' m : ℕ} (hm : 1 ≤ m) (hn : m + 1 ≤ n') {k : ℝ}
    (hk : k ≤ m) :
    2 ≤ Fintype.card (Fin m → Bool) ∧
    2 * Fintype.card (Fin m → Bool) ≤ Fintype.card (Fin n' → Bool) ∧
    Fintype.card (Fin m → Bool) ∣ Fintype.card (Fin n' → Bool) ∧
    k ≤ Real.logb 2 (Fintype.card (Fin m → Bool)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  refine ⟨le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm),
    (by ring : 2 * 2 ^ m = 2 ^ (m + 1)) ▸ Nat.pow_le_pow_right (by norm_num) hn,
    Nat.pow_dvd_pow 2 (by omega), ?_⟩
  rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)]

/-- **Bitstring zero-entropy-loss impossibility for average-case strong extractors**: for
`1 ≤ m`, `m + 1 ≤ n'`, `k ≤ m`, and `ε < 1 / 6`, no `(k, ε)`-average-case strong extractor
`(Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool)` exists, for any seed length `d`. -/
theorem not_exists_bitstring_isAvgStrongExtractor_eq {n' d m : ℕ} (hm : 1 ≤ m) (hn : m + 1 ≤ n')
    {k ε : ℝ} (hk : k ≤ m) (hε : ε < 1 / 6) :
    ¬ ∃ Ext : (Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool), IsAvgStrongExtractor k ε Ext :=
  let ⟨hK2, hN, hdvd, hk'⟩ := bitstring_zero_loss_params hm hn hk
  not_exists_isAvgStrongExtractor_of_dvd_eq_card hK2 hN hdvd hk' hε

/-- **Bitstring zero-entropy-loss impossibility for per-seed strong extractors**: for
`1 ≤ m`, `m + 1 ≤ n'`, `k ≤ m`, and `ε < 1 / 12`, no `(k, ε)`-strong extractor
`(Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool)` exists, for any seed length `d`. -/
theorem not_exists_bitstring_isStrongExtractor_eq {n' d m : ℕ} (hm : 1 ≤ m) (hn : m + 1 ≤ n')
    {k ε : ℝ} (hk : k ≤ m) (hε : ε < 1 / 12) :
    ¬ ∃ Ext : (Fin n' → Bool) → (Fin d → Bool) → (Fin m → Bool), IsStrongExtractor k ε Ext :=
  let ⟨hK2, hN, hdvd, hk'⟩ := bitstring_zero_loss_params hm hn hk
  not_exists_isStrongExtractor_of_dvd_eq_card hK2 hN hdvd hk' hε

/-- **Sharpness witness at `n' = k = m`**: when the source has full min-entropy `k = m` on
`Fin m → Bool`, the identity projection `Ext x _ := x` is a `(m, 0)`-strong extractor. -/
theorem isStrongExtractor_bitstring_fst_self (m d : ℕ) :
    IsStrongExtractor (m : ℝ) 0 (fun (x : Fin m → Bool) (_ : Fin d → Bool) ↦ x) := by
  classical
  rw [isStrongExtractor_iff_card_div]
  intro p hp
  have hp_eq : p = PMF.uniformFintype (Fin m → Bool) := by
    have hle : ∀ x : Fin m → Bool, (p x).toReal ≤ ((2 ^ m : ℕ) : ℝ)⁻¹ := fun x ↦ by
      have hx := hp x; rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hx; exact_mod_cast hx
    have hsum1 : ∑ x : Fin m → Bool, (p x).toReal =
        ∑ _x : Fin m → Bool, ((2 ^ m : ℕ) : ℝ)⁻¹ := by
      have hcoe : ∑ x : Fin m → Bool, p x = 1 := (tsum_fintype fun x ↦ p x).symm.trans p.tsum_coe
      rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), hcoe, ENNReal.toReal_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero m (by norm_num)))]
    have heq : ∀ x : Fin m → Bool, (p x).toReal = ((2 ^ m : ℕ) : ℝ)⁻¹ := fun x ↦ by
      by_contra hne
      linarith [Finset.sum_lt_sum (fun y _ ↦ hle y)
        ⟨x, Finset.mem_univ x, lt_of_le_of_ne (hle x) hne⟩]
    ext x
    rw [PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      ← ENNReal.ofReal_toReal (p.apply_ne_top x), heq x,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  have hfilt : (Finset.univ.filter fun _y : Fin d → Bool ↦
      (0 : ℝ) < Computability.statisticalDistance
        (p.map (fun x ↦ x)) (PMF.uniformFintype (Fin m → Bool))) = ∅ := by
    rw [show (fun x : Fin m → Bool ↦ x) = id from rfl, PMF.map_id]; ext y; simp [hp_eq]
  rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

end ZeroEntropyLossImpossibility

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

private lemma mul_exp_neg_lt_one_of_le_pow {C : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hC : C ≤ (2.7 : ℝ) ^ n) : C * Real.exp (-(n : ℝ)) < 1 := by
  have hpow : (2.7 : ℝ) ^ n < (Real.exp 1) ^ n :=
    pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by omega)
  rw [← Real.exp_natCast_mul, mul_one] at hpow
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos n)]; exact hC.trans_lt hpow

/-- Concrete `[Nontrivial]` witness instantiating `exists_isWeakExtractor_of_exp_lt` on
`α = Fin 4`, `β = Fin 4`, `γ = Bool`, `K = 2`, `k = 1`, `ε = 1 / 2`. -/
theorem exists_nontrivial_weakExtractor_witness :
    ∃ (α β γ : Type) (_ : Fintype α) (_ : Nontrivial α)
      (_ : Fintype β) (_ : Nontrivial β) (_ : Fintype γ) (_ : Nontrivial γ)
      (Ext : α → β → γ), IsWeakExtractor 1 (1 / 2) Ext := by
  have hexp : 2 * ((Fintype.card (Fin 4)).choose 2 : ℝ) * (2 : ℝ) ^ (Fintype.card Bool) *
      Real.exp (-2 * (2 : ℝ) * (Fintype.card (Fin 4) : ℝ) * (1 / 2 : ℝ) ^ 2) < 1 := by
    simp only [Fintype.card_fin, Fintype.card_bool]
    have h := mul_exp_neg_lt_one_of_le_pow (C := 48) (n := 4) (by omega) (by norm_num)
    norm_num [Nat.choose] at h ⊢; exact h
  obtain ⟨Ext, hExt⟩ := exists_isWeakExtractor_of_exp_lt (α := Fin 4) (β := Fin 4) (γ := Bool)
    (K := 2) (by norm_num) (by rw [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two])
    (by norm_num) hexp
  exact ⟨Fin 4, Fin 4, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Ext, hExt⟩

/-- Concrete `[Nontrivial]` witness instantiating `exists_isAvgStrongExtractor_of_exp_lt` on
`α = Fin 8`, `β = Fin 9`, `γ = Bool`, `K = 4`, `k = 2`, `ε = 1 / 2`. -/
theorem exists_nontrivial_avgStrongExtractor_witness :
    ∃ (α β γ : Type) (_ : Fintype α) (_ : Nontrivial α)
      (_ : Fintype β) (_ : Nontrivial β) (_ : Fintype γ) (_ : Nontrivial γ)
      (Ext : α → β → γ), IsAvgStrongExtractor 2 (1 / 2) Ext := by
  have hexp : 2 * ((Fintype.card (Fin 8)).choose 4 : ℝ) *
      (2 : ℝ) ^ (Fintype.card (Fin 9) * Fintype.card Bool) *
      Real.exp (-2 * (4 : ℝ) * (Fintype.card (Fin 9) : ℝ) * (1 / 2 : ℝ) ^ 2) < 1 := by
    simp only [Fintype.card_fin, Fintype.card_bool]
    have h := mul_exp_neg_lt_one_of_le_pow (C := 140 * (2 : ℝ) ^ 18) (n := 18)
      (by omega) (by norm_num)
    norm_num [show Nat.choose 8 4 = 70 by decide] at h ⊢; exact h
  have hk4 : Real.logb 2 (4 : ℕ) ≤ 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; norm_num
  obtain ⟨Ext, hExt⟩ := exists_isAvgStrongExtractor_of_exp_lt (α := Fin 8) (β := Fin 9)
    (γ := Bool) (K := 4) (by norm_num) hk4 (by norm_num) hexp
  exact ⟨Fin 8, Fin 9, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Ext, hExt⟩

/-- Concrete `[Nontrivial]` bitstring witness instantiating
`exists_bitstring_isStrongExtractor_of_pow` at `n' = 7`, `d = 6`, `m = 1`, `k = 6`, `ε = 1 / 2`. -/
theorem exists_nontrivial_bitstring_strongExtractor_witness :
    ∃ Ext : (Fin 7 → Bool) → (Fin 6 → Bool) → (Fin 1 → Bool), IsStrongExtractor 6 (1 / 2) Ext :=
  exists_bitstring_isStrongExtractor_of_pow (n' := 7) (d := 6) (m := 1) (k := 6) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete `[Nontrivial]` bitstring witness instantiating `exists_bitstring_isStrongExtractor` at
`n' = 7`, `m = 1`, `k = 6`, `ε = 1 / 2` with explicit seed-length bound `d ≤ 8`. -/
theorem exists_nontrivial_bitstring_strongExtractor_seed_witness :
    ∃ d : ℕ, (d : ℝ) ≤ 8 ∧ ∃ Ext : (Fin 7 → Bool) → (Fin d → Bool) → (Fin 1 → Bool),
      IsStrongExtractor 6 (1 / 2) Ext := by
  obtain ⟨d, hd, Ext, hExt⟩ := exists_bitstring_isStrongExtractor (n' := 7) (m := 1) (k := 6)
    (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [one_div, inv_inv, Real.logb_self_eq_one one_lt_two]; norm_num)
  exact ⟨d, hd.trans_eq
    (by simp only [one_div, inv_inv, Real.logb_self_eq_one one_lt_two]; norm_num), Ext, hExt⟩

end Witnesses

end InformationTheory

end
