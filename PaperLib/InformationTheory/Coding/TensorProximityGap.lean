/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Density
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.InformationTheory.Coding.FoldableCode

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensor-Structured Interleaved Proximity Gap and Uniform Hitting Bounds

Under standard Lean axioms, this module proves foundational coding-theoretic and probabilistic
lemmas used in tensor-code polynomial commitments, along with linear-code matrix encoding and
vector-packing helpers:

1. **Tensor-structured `eqVec` interleaved proximity gap (`tensor_eqVec_proximity_gap`,
   `tensor_eqVec_proximity_gap_pad`)**: for any linear code `C : Submodule F (Fin ℓ → F)` with
   `3 * e < minDist C`, if `U : Fin ℓ → Fin s → F` (`s ≤ 2 ^ μ`) lies at column-Hamming distance
   strictly greater than `e` from `interleavedLinear (Fin s) C`, then a uniformly random tensor
   combination `∑ i, eqVec z i * U · i` lands within distance `e` of `C` with probability at most
   `μ * (e + 1) / |F|`.
2. **Uniform hitting-set sample bounds (`uniform_miss_prob_le_exp`, `uniform_miss_prob_le`,
   `uniform_miss_prob_le_of_log`, `exists_sample_count_miss_prob_le`)**: `q` independent uniform
   draws miss a `p`-dense subset of `Fin ℓ` with probability at most `exp (-(p * q))`. For any
   `p > 0` and `B > 0`, this is at most `B` whenever `Real.log (1 / B) / p ≤ q`, and in particular
   whenever `1 / (p * B) ≤ q` (such as `q = ⌈1 / (p * B)⌉ + 1`).
3. **Linear-code matrix and generator helpers (`bilinearEval`, `rowEncode`, `generatorMatrix`,
   `encode_eq_sum_generatorMatrix`, `sum_mul_rowEncode`)**: bilinear matrix evaluation, row-wise
   linear encoding, and generator-matrix representation of `LinearEncodableCode`, together with
   square-matrix compatibility aliases (`tsBilinearEval`, `tsRowEncode`, `tsGenMat`, etc.).
4. **Batched vector-family packing (`tsNumVecs`, `tsNumEqs`, `tsPackVecs`, `tsIdxProx`,
   `tsIdxEval`, `tsIdxCol`)**: indexed packing of proximity, evaluation, and column-opening vector
   families for batched tensor-code commitments.

## Main results

* `PaperLib.Coding.tensor_eqVec_proximity_gap`,
  `PaperLib.Coding.tensor_eqVec_proximity_gap_pad`: tensor-structured interleaved proximity gap.
* `PaperLib.Coding.uniform_miss_prob_le_exp`, `PaperLib.Coding.uniform_miss_prob_le`,
  `PaperLib.Coding.uniform_miss_prob_le_of_log`,
  `PaperLib.Coding.exists_sample_count_miss_prob_le`: uniform hitting-set sample bounds.
* `PaperLib.Coding.encode_eq_sum_generatorMatrix`, `PaperLib.Coding.sum_mul_rowEncode`:
  generator-matrix expansion and linearity of row-wise encoding.

## References

* B. Bünz, B. Chen, H. Corrigan-Gibbs, and D. Boneh, *TensorSwitch: Linear-Time-Encodable
  Polynomial Commitments from Tensor Codes*, Advances in Cryptology – CRYPTO 2026, Lecture Notes in
  Computer Science, Springer, `doi:10.1007/978-3-032-35424-2_11`.
* S. Ames, C. Hazay, Y. Ishai, and M. Venkitasubramaniam, *Ligero: Lightweight sublinear arguments
  without a trusted setup*, Proceedings of CCS 2017, ACM, 2087–2104,
  `doi:10.1145/3133956.3134104`.

## Tags

proximity gap, tensor codes, interleaved codes, correlated agreement, sampling
-/

public section

open scoped BigOperators ENNReal

namespace PaperLib.Coding

universe u

/-! ### 0. Minimum Distance, Interleaved Linear Codes, and Uniform PMF Bounds -/

/-- Minimum Hamming distance of a block code `C ⊆ (ι → α)` as an element of `ℕ∞`. -/
@[expose] noncomputable def minDist {ι α : Type*} [Fintype ι] (C : Set (ι → α)) : ℕ∞ :=
  open scoped Classical in
  sInf {d : ℕ∞ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (hammingDist x y : ℕ∞) = d}

/-- Every pair of distinct codewords has Hamming distance at least `minDist C`. -/
theorem minDist_le_hammingDist {ι α : Type*} [Fintype ι] [DecidableEq α] {C : Set (ι → α)}
    {x y : ι → α} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    minDist C ≤ (hammingDist x y : ℕ∞) := by
  classical
  refine sInf_le ⟨x, hx, y, hy, hne, ?_⟩
  congr 1; exact congrArg Finset.card (by ext i; simp)

/-- `d < minDist C` iff every pair of distinct codewords has Hamming distance `> d`. -/
theorem natCast_lt_minDist_iff {ι α : Type*} [Fintype ι] [DecidableEq α] {C : Set (ι → α)}
    {d : ℕ} :
    (d : ℕ∞) < minDist C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d < hammingDist x y := by
  constructor
  · intro h x hx y hy hne
    exact Nat.cast_lt.mp (lt_of_lt_of_le h (minDist_le_hammingDist hx hy hne))
  · intro h
    classical
    rw [minDist, lt_sInf_iff]
    refine ⟨d + 1, by exact_mod_cast Nat.lt_succ_self d, ?_⟩
    rintro _ ⟨x, hx, y, hy, hne, rfl⟩
    have hhd := h x hx y hy hne
    have hcongr : @hammingDist ι (fun _ ↦ α) _ (fun _ ↦ Classical.decEq α) x y =
        hammingDist x y := congrArg Finset.card (by ext i; simp)
    rw [hcongr]
    exact_mod_cast Nat.succ_le_of_lt hhd

/-- `ι'`-interleaved linear code: column vectors `U : ι → ι' → M` whose every column lies in `C`. -/
@[expose] def interleavedLinear (ι' : Type*) {F ι M : Type*} [Semiring F] [AddCommMonoid M]
    [Module F M] (C : Submodule F (ι → M)) : Submodule F (ι → ι' → M) where
  carrier := {U | ∀ a : ι', (fun i ↦ U i a) ∈ C}
  add_mem' := fun hU hV a ↦ C.add_mem (hU a) (hV a)
  zero_mem' _ := C.zero_mem
  smul_mem' := fun c _ hU a ↦ C.smul_mem c (hU a)

/-- Membership characterization for `interleavedLinear`. -/
theorem mem_interleavedLinear {ι' F ι M : Type*} [Semiring F] [AddCommMonoid M] [Module F M]
    {C : Submodule F (ι → M)} {U : ι → ι' → M} :
    U ∈ interleavedLinear ι' C ↔ ∀ a : ι', (fun i ↦ U i a) ∈ C :=
  Iff.rfl

/-- Interleaving a linear code over any nonempty index type preserves its minimum distance. -/
theorem minDist_interleavedLinear {ι' F ι M : Type*} [Fintype ι] [Nonempty ι'] [Semiring F]
    [AddCommMonoid M] [Module F M] (C : Submodule F (ι → M)) :
    minDist (interleavedLinear ι' C : Set (ι → ι' → M)) = minDist (C : Set (ι → M)) := by
  classical
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨x, hx, y, hy, hne, rfl⟩
    let U : ι → ι' → M := fun i _ ↦ x i
    let V : ι → ι' → M := fun i _ ↦ y i
    have hU : U ∈ interleavedLinear ι' C := fun _ ↦ hx
    have hV : V ∈ interleavedLinear ι' C := fun _ ↦ hy
    obtain ⟨a₀⟩ := ‹Nonempty ι'›
    have hUV : U ≠ V := fun h ↦ hne (funext fun i ↦ congrFun (congrFun h i) a₀)
    have hhd : hammingDist U V = hammingDist x y := by
      unfold hammingDist
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_iff_not, U, V]
      exact ⟨fun h ↦ congrFun h a₀, fun h ↦ funext fun _ ↦ h⟩
    exact hhd ▸ minDist_le_hammingDist hU hV hUV
  · refine le_sInf ?_
    rintro _ ⟨U, hU, V, hV, hne, rfl⟩
    have hex : ∃ a : ι', (fun i ↦ U i a) ≠ (fun i ↦ V i a) := by
      by_contra h
      push Not at h
      exact hne (funext fun i ↦ funext fun a ↦ congrFun (h a) i)
    obtain ⟨a, ha⟩ := hex
    have hle : hammingDist (fun i ↦ U i a) (fun i ↦ V i a) ≤ hammingDist U V := by
      refine Finset.card_le_card fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, fun hEq ↦ hi.2 (congrFun hEq a)⟩
    exact (minDist_le_hammingDist (hU a) (hV a) ha).trans (Nat.cast_le.mpr hle)

/-- Linear combination of columns contracts Hamming distance. -/
theorem hammingDist_sum_smul_le {ι ι' F M : Type*} [Fintype ι] [Fintype ι'] [Semiring F]
    [AddCommMonoid M] [Module F M] [DecidableEq M] (η : ι' → F) (U V : ι → ι' → M) :
    hammingDist (fun i ↦ ∑ a : ι', η a • U i a) (fun i ↦ ∑ a : ι', η a • V i a) ≤
      hammingDist U V := by
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ _, fun hEq ↦ hi.2 (by dsimp only; rw [hEq])⟩

/-- Uniform probability mass function on a nonempty finite type `α`. -/
@[expose] noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) <| by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)

private lemma uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ a

private lemma toOuterMeasure_uniformOfFintype_finset {α : Type*} [Fintype α] [Nonempty α]
    (A : Finset α) :
    (uniformPMF α).toOuterMeasure (A : Set α) =
      (A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum : ∑ x : α, (A : Set α).indicator (uniformPMF α) x =
      ∑ x ∈ A, (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [Set.indicator_of_mem hx, uniformPMF_apply]
    · intro x _ hx
      simp [Set.indicator_of_notMem hx]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Uniform-PMF outer-measure bound from finset density. -/
theorem toOuterMeasure_uniformOfFintype_le_of_dens_le {α : Type*} [Fintype α] [Nonempty α]
    (S : Set α) (A : Finset α) (hSA : S ⊆ (A : Set α)) {p : ℝ} (hdens : (A.dens : ℝ) ≤ p) :
    (uniformPMF α).toOuterMeasure S ≤ ENNReal.ofReal p := by
  calc (uniformPMF α).toOuterMeasure S
      ≤ (uniformPMF α).toOuterMeasure (A : Set α) := ((uniformPMF α).toOuterMeasure).mono hSA
    _ = (A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := toOuterMeasure_uniformOfFintype_finset A
    _ = ENNReal.ofReal (A.dens : ℝ) := by
        rw [Finset.dens_eq_card_div_card]
        push_cast
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hdens

/-- Uniform-PMF outer-measure bound from a cross-multiplied cardinality inequality. -/
theorem toOuterMeasure_uniformOfFintype_le_div {α : Type*} [Fintype α] [Nonempty α]
    {P : α → Prop} [DecidablePred P] {k m : ℕ} (hm : 0 < m)
    (h : m * (Finset.univ.filter P).card ≤ k * Fintype.card α) :
    (uniformPMF α).toOuterMeasure {x | P x} ≤ (k : ℝ≥0∞) / (m : ℝ≥0∞) := by
  have hset : ({x : α | P x} : Set α) = ((Finset.univ.filter P : Finset α) : Set α) := by
    ext x; simp
  rw [hset, toOuterMeasure_uniformOfFintype_finset]
  have hα : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [ENNReal.div_le_iff_le_mul (Or.inl hα) (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.div_eq_inv_mul, mul_comm ((m : ℝ≥0∞)⁻¹), mul_assoc, mul_comm ((m : ℝ≥0∞)⁻¹),
    ← mul_assoc, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl (ENNReal.natCast_ne_top _))]
  have hcast : ((Finset.univ.filter P).card : ℝ≥0∞) * (m : ℝ≥0∞) ≤
      (k : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞) := by
    rw [mul_comm]; exact_mod_cast h
  exact hcast

private lemma uniformPMF_toOuterMeasure_le_one {α : Type*} [Fintype α] [Nonempty α] (S : Set α) :
    (uniformPMF α).toOuterMeasure S ≤ 1 := by
  calc (uniformPMF α).toOuterMeasure S
      ≤ (uniformPMF α).toOuterMeasure ((Finset.univ : Finset α) : Set α) :=
        ((uniformPMF α).toOuterMeasure).mono (by simp)
    _ = (Fintype.card α : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
        simpa using toOuterMeasure_uniformOfFintype_finset (Finset.univ : Finset α)
    _ = 1 := ENNReal.div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)

/-- Law of total probability / conditioning bound for `uniformPMF` across `γ ≃ α × β`. -/
theorem toOuterMeasure_uniformOfFintype_cond_le {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (e : γ ≃ α × β)
    (G : α → Prop) (P : γ → Prop) {p_top p_bot : ℝ≥0∞}
    (htop : (uniformPMF α).toOuterMeasure {a | ¬ G a} ≤ p_top)
    (hbot : ∀ a, G a → (uniformPMF β).toOuterMeasure {b | P (e.symm (a, b))} ≤ p_bot) :
    (uniformPMF γ).toOuterMeasure {c | P c} ≤ p_top + p_bot := by
  classical
  have hcard : (Fintype.card γ : ℝ≥0∞) = (Fintype.card α : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have hα0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have heq : ∑ c : γ, ({c | P c} : Set γ).indicator (uniformPMF γ) c =
      ∑ a : α, (Fintype.card α : ℝ≥0∞)⁻¹ *
        ((uniformPMF β).toOuterMeasure {b | P (e.symm (a, b))}) := by
    rw [Fintype.sum_equiv e _ (fun p : α × β ↦
        ({c | P c} : Set γ).indicator (uniformPMF γ) (e.symm p)) (fun c ↦ by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hmem : P (e.symm (a, b))
    · rw [Set.indicator_of_mem (show e.symm (a, b) ∈ {c | P c} from hmem),
        Set.indicator_of_mem (show b ∈ {b | P (e.symm (a, b))} from hmem),
        uniformPMF_apply, uniformPMF_apply, hcard,
        ENNReal.mul_inv (Or.inl hα0) (Or.inl (ENNReal.natCast_ne_top _))]
    · rw [Set.indicator_of_notMem (show e.symm (a, b) ∉ {c | P c} from hmem),
        Set.indicator_of_notMem (show b ∉ {b | P (e.symm (a, b))} from hmem), mul_zero]
  rw [heq]
  calc ∑ a : α, (Fintype.card α : ℝ≥0∞)⁻¹ *
          ((uniformPMF β).toOuterMeasure {b | P (e.symm (a, b))})
      ≤ ∑ a : α, (Fintype.card α : ℝ≥0∞)⁻¹ *
          ((if G a then (0 : ℝ≥0∞) else 1) + p_bot) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases hG : G a
        · simp only [hG, ↓reduceIte, zero_add]; exact hbot a hG
        · simp only [hG, ↓reduceIte]
          exact (uniformPMF_toOuterMeasure_le_one _).trans le_self_add
    _ = (∑ a : α, (Fintype.card α : ℝ≥0∞)⁻¹ * (if G a then (0 : ℝ≥0∞) else 1)) +
          (∑ _a : α, (Fintype.card α : ℝ≥0∞)⁻¹ * p_bot) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ p_top + p_bot := by
        refine add_le_add ?_ ?_
        · have h1 : (∑ a : α, (Fintype.card α : ℝ≥0∞)⁻¹ * (if G a then (0 : ℝ≥0∞) else 1)) =
              (uniformPMF α).toOuterMeasure {a | ¬ G a} := by
            rw [PMF.toOuterMeasure_apply, tsum_fintype]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases hG : G a
            · simp [hG]
            · simp [hG, uniformPMF_apply]
          exact h1 ▸ htop
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel hα0 (ENNReal.natCast_ne_top _), one_mul]

/-! ### 1. Tensor-Structured `eqVec` Interleaved Proximity Gap and Sampling Bound -/

private lemma exists_correlatedAgreement_module {F ι M : Type*} [Field F] [Fintype ι]
    [AddCommGroup M] [Module F M] [DecidableEq M] {C : Submodule F (ι → M)} {e : ℕ}
    (hmin : 3 * (e : ℕ∞) < minDist (C : Set (ι → M)))
    (u₀ u₁ : ι → M) (S : Finset F) (hS : e + 1 < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ C, hammingDist (u₀ + z • u₁) c ≤ e) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v₀ ∈ C, ∃ v₁ ∈ C, ∀ i ∈ D', u₀ i = v₀ i ∧ u₁ i = v₁ i := by
  classical
  obtain ⟨z₀, hz₀, z₁, hz₁, hz_ne⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  obtain ⟨c₀, hc₀, hd₀⟩ := hclose z₀ hz₀
  obtain ⟨c₁, hc₁, hd₁⟩ := hclose z₁ hz₁
  have hsub_ne : z₁ - z₀ ≠ 0 := sub_ne_zero.2 hz_ne.symm
  let v₁ : ι → M := (z₁ - z₀)⁻¹ • (c₁ - c₀)
  let v₀ : ι → M := c₀ - z₀ • v₁
  have hv₁ : v₁ ∈ C := C.smul_mem _ (C.sub_mem hc₁ hc₀)
  have hv₀ : v₀ ∈ C := C.sub_mem hc₀ (C.smul_mem _ hv₁)
  have hv_z₀ : v₀ + z₀ • v₁ = c₀ := sub_add_cancel c₀ (z₀ • v₁)
  have hv_z₁ : v₀ + z₁ • v₁ = c₁ := by
    have h1 : (z₁ - z₀) • v₁ = c₁ - c₀ := by
      dsimp only [v₁]
      rw [smul_smul, mul_inv_cancel₀ hsub_ne, one_smul]
    calc v₀ + z₁ • v₁ = c₀ + (z₁ - z₀) • v₁ := by
          rw [sub_smul]; dsimp only [v₀]; abel
      _ = c₀ + (c₁ - c₀) := by rw [h1]
      _ = c₁ := add_sub_cancel c₀ c₁
  let η₀ : ι → M := u₀ - v₀
  let η₁ : ι → M := u₁ - v₁
  let B : Finset ι := Finset.univ.filter fun i ↦ η₀ i ≠ 0 ∨ η₁ i ≠ 0
  have hdiff (z : F) (i : ι) : (u₀ + z • u₁) i - (v₀ + z • v₁) i = η₀ i + z • η₁ i := by
    simp only [η₀, η₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub]
    abel
  have hnot_mem {i : ι} {za zb : F} (hne : za ≠ zb) (ha : η₀ i + za • η₁ i = 0)
      (hb : η₀ i + zb • η₁ i = 0) : i ∉ B := by
    have hdiff_smul : (za - zb) • η₁ i = 0 := by
      rw [sub_smul]
      have h1 : (η₀ i + za • η₁ i) - (η₀ i + zb • η₁ i) = 0 := by rw [ha, hb, sub_self]
      simpa only [add_sub_add_left_eq_sub] using h1
    have hη₁ : η₁ i = 0 := (smul_eq_zero.mp hdiff_smul).resolve_left (sub_ne_zero.2 hne)
    have hη₀ : η₀ i = 0 := by simpa only [hη₁, smul_zero, add_zero] using ha
    simp [B, hη₀, hη₁]
  have hB_sub : B ⊆ (Finset.univ.filter fun i ↦ (u₀ + z₀ • u₁) i ≠ c₀ i) ∪
      (Finset.univ.filter fun i ↦ (u₀ + z₁ • u₁) i ≠ c₁ i) := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra! hboth
    exact hnot_mem hz_ne (by rw [← hdiff, hv_z₀, hboth.1, sub_self])
      (by rw [← hdiff, hv_z₁, hboth.2, sub_self]) hi
  have hB_le : B.card ≤ 2 * e := by
    have hcard := (Finset.card_le_card hB_sub).trans (Finset.card_union_le _ _)
    change B.card ≤ hammingDist (u₀ + z₀ • u₁) c₀ + hammingDist (u₀ + z₁ • u₁) c₁ at hcard
    omega
  have hdist_v (z : F) (hz : z ∈ S) : hammingDist (u₀ + z • u₁) (v₀ + z • v₁) ≤ e := by
    obtain ⟨cz, hcz, hdz⟩ := hclose z hz
    have hle_B : hammingDist (u₀ + z • u₁) (v₀ + z • v₁) ≤ B.card := by
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hi ⊢
      by_contra! h0
      exact hi (by rw [← sub_eq_zero, hdiff z i, h0.1, h0.2, smul_zero, add_zero])
    have htri := hammingDist_triangle cz (u₀ + z • u₁) (v₀ + z • v₁)
    rw [hammingDist_comm cz (u₀ + z • u₁)] at htri
    have hceq : cz = v₀ + z • v₁ := by
      by_contra hne
      exact hmin.not_ge
        ((minDist_le_hammingDist hcz (C.add_mem hv₀ (C.smul_mem z hv₁)) hne).trans
          (by exact_mod_cast (by omega : hammingDist cz (v₀ + z • v₁) ≤ 3 * e)))
    rwa [← hceq]
  have hzero_ge (z : F) (hz : z ∈ S) :
      B.card - e ≤ (B.filter fun i ↦ η₀ i + z • η₁ i = 0).card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := B) (fun i ↦ η₀ i + z • η₁ i = 0)
    have hle : (B.filter fun i ↦ ¬ (η₀ i + z • η₁ i = 0)).card ≤
        hammingDist (u₀ + z • u₁) (v₀ + z • v₁) :=
      Finset.card_le_card fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, fun h ↦
        (Finset.mem_filter.1 hi).2 (by rw [← hdiff z i, h, sub_self])⟩
    have := hdist_v z hz
    omega
  have hroot_le (i : ι) (hi : i ∈ B) :
      (S.filter fun z ↦ η₀ i + z • η₁ i = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun za hza zb hzb ↦ of_not_not fun hne ↦
      hnot_mem hne (Finset.mem_filter.1 hza).2 (Finset.mem_filter.1 hzb).2 hi
  have hsum_bound : S.card * (B.card - e) ≤ B.card := by
    have h1 := Finset.card_nsmul_le_sum S _ _ hzero_ge
    have h2 := Finset.sum_le_card_nsmul B _ 1 hroot_le
    simp only [smul_eq_mul, mul_one, Finset.card_filter] at h1 h2
    exact h1.trans (Finset.sum_comm.trans_le h2)
  have hB_le_e : B.card ≤ e := by
    by_contra! hgt
    have hpos : 1 ≤ B.card - e := Nat.sub_pos_of_lt hgt
    nlinarith only [hS, hsum_bound, hpos, Nat.sub_add_cancel hgt.le]
  refine ⟨Bᶜ, by rw [Finset.card_compl]; omega, v₀, hv₀, v₁, hv₁, fun i hi ↦ ?_⟩
  simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_or, ne_eq,
    not_not] at hi
  exact ⟨sub_eq_zero.1 hi.1, sub_eq_zero.1 hi.2⟩

/-- **Unique-decoding correlated-agreement proximity gap for arbitrary linear combinations**:
for any linear code `C : Submodule F (ι → F)` with `3 * e < minDist C`, if `U : ι → Fin r → F`
has column-Hamming distance strictly greater than `e` from `interleavedLinear (Fin r) C`, then
over uniform `η : Fin r → F`, the linear combination `j ↦ ∑ a, η a • U j a` lands within
Hamming distance `e` of `C` with probability at most `(e + 1) / |F|`. -/
theorem toOuterMeasure_sum_smul_close_le_of_three_mul_lt_minDist {F : Type u} [Field F] [Fintype F]
    [DecidableEq F] {ι : Type*} [Fintype ι] {r e : ℕ}
    {C : Submodule F (ι → F)} (hmin : 3 * (e : ℕ∞) < minDist (C : Set (ι → F)))
    {U : ι → Fin r → F} (hfar : ∀ V ∈ interleavedLinear (Fin r) C, e < hammingDist U V) :
    (uniformPMF (Fin r → F)).toOuterMeasure
      {η | ∃ cw ∈ C, hammingDist (fun j ↦ ∑ a : Fin r, η a • U j a) cw ≤ e} ≤
      ((e + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  have hFpos : 0 < Fintype.card F := Fintype.card_pos
  by_cases hFsmall : Fintype.card F ≤ e + 1
  · calc (uniformPMF (Fin r → F)).toOuterMeasure _
        ≤ 1 := uniformPMF_toOuterMeasure_le_one _
      _ = (Fintype.card F : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
          (ENNReal.div_self (Nat.cast_ne_zero.mpr hFpos.ne') (ENNReal.natCast_ne_top _)).symm
      _ ≤ ((e + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
          ENNReal.div_le_div_right (Nat.cast_le.mpr hFsmall) _
  · push Not at hFsmall
    let comb (η : Fin r → F) : ι → F := fun j ↦ ∑ a : Fin r, η a • U j a
    let Bad (η : Fin r → F) : Prop := ∃ cw ∈ C, hammingDist (comb η) cw ≤ e
    refine toOuterMeasure_uniformOfFintype_le_div hFpos ?_
    by_contra hgt
    push Not at hgt
    have hall : ∀ x : Fin r → F, Bad x := by
      intro x
      by_cases hx0 : x = 0
      · refine ⟨0, C.zero_mem, ?_⟩
        have hc0 : comb x = 0 := funext fun j ↦ by simp [comb, hx0]
        simp [hc0]
      · have hex : ∃ a₀ : Fin r, x a₀ ≠ 0 := by
          by_contra hall0; push Not at hall0; exact hx0 (funext hall0)
        obtain ⟨a₀, ha₀⟩ := hex
        let H := {y : Fin r → F // y a₀ = 0}
        let lineE : H × F ≃ (Fin r → F) :=
          { toFun := fun p ↦ p.1.val + p.2 • x
            invFun := fun w ↦
              (⟨w - (w a₀ / x a₀) • x, by simp [div_mul_cancel₀ _ ha₀]⟩, w a₀ / x a₀)
            left_inv := fun ⟨⟨y, hy⟩, z⟩ ↦ by
              have hz : (y + z • x) a₀ / x a₀ = z := by
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy, zero_add]
                exact mul_div_cancel_right₀ z ha₀
              refine Prod.ext (Subtype.ext ?_) hz
              dsimp only; rw [hz, add_sub_cancel_right]
            right_inv := fun w ↦ by dsimp only; exact sub_add_cancel w _ }
        have hcard_eq : (Finset.univ.filter Bad).card =
            ∑ y : H, (Finset.univ.filter fun z : F ↦ Bad (y.val + z • x)).card := by
          rw [← Fintype.card_subtype]
          have hbij : Fintype.card {w : Fin r → F // Bad w} =
              Fintype.card (Σ y : H, {z : F // Bad (y.val + z • x)}) :=
            Fintype.card_congr
              { toFun := fun ⟨w, hw⟩ ↦ ⟨(lineE.symm w).1, ⟨(lineE.symm w).2, by
                  have h1 : (lineE.symm w).1.val + (lineE.symm w).2 • x = w :=
                    lineE.apply_symm_apply w
                  rwa [h1]⟩⟩
                invFun := fun ⟨y, ⟨z, hz⟩⟩ ↦ ⟨lineE (y, z), hz⟩
                left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (lineE.apply_symm_apply w)
                right_inv := fun ⟨y, ⟨z, hz⟩⟩ ↦ by
                  have h1 : lineE.symm (lineE (y, z)) = (y, z) := lineE.symm_apply_apply (y, z)
                  have hy' : (lineE.symm (lineE (y, z))).1 = y := congrArg Prod.fst h1
                  have hz' : (lineE.symm (lineE (y, z))).2 = z := congrArg Prod.snd h1
                  dsimp only
                  refine Sigma.ext hy' ?_
                  have : ∀ {y₁ : H} (hyy : y₁ = y) {z₁ : F} (hzz : z₁ = z)
                      (hp : Bad (y₁.val + z₁ • x)),
                      (⟨z₁, hp⟩ : {w : F // Bad (y₁.val + w • x)}) ≍
                      (⟨z, hz⟩ : {w : F // Bad (y.val + w • x)}) := by
                    rintro _ rfl _ rfl _; rfl
                  exact this hy' hz' _ }
          rw [hbij, Fintype.card_sigma]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [Fintype.card_subtype]
        have hHcard : Fintype.card (Fin r → F) = Fintype.card H * Fintype.card F := by
          rw [← Fintype.card_congr lineE, Fintype.card_prod]
        have hsum_gt : (e + 1) * Fintype.card H <
            ∑ y : H, (Finset.univ.filter fun z : F ↦ Bad (y.val + z • x)).card := by
          rw [← hcard_eq]
          rw [hHcard, ← mul_assoc, mul_comm _ (Fintype.card F)] at hgt
          exact Nat.lt_of_mul_lt_mul_left hgt
        have hex_y : ∃ y : H, e + 1 < (Finset.univ.filter fun z : F ↦ Bad (y.val + z • x)).card :=
          by
          by_contra hle; push Not at hle
          have hle_sum : ∑ y : H, (Finset.univ.filter fun z : F ↦ Bad (y.val + z • x)).card ≤
              (e + 1) * Fintype.card H := by
            calc _ ≤ ∑ _y : H, (e + 1) := Finset.sum_le_sum fun y _ ↦ hle y
              _ = (e + 1) * Fintype.card H := by simp [mul_comm]
          omega
        obtain ⟨y, hy⟩ := hex_y
        have hcomb_lin (w₁ w₂ : Fin r → F) (z : F) :
            comb (w₁ + z • w₂) = comb w₁ + z • comb w₂ :=
          funext fun j ↦ by
            simp only [comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
              Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring
        obtain ⟨D', hD', _, _, v₁, hv₁, hag⟩ := exists_correlatedAgreement_module hmin
          (comb y.val) (comb x) (Finset.univ.filter fun z : F ↦ Bad (y.val + z • x)) hy
          (fun z hz ↦ by
            have hmem : Bad (y.val + z • x) := (Finset.mem_filter.mp hz).2
            rw [← hcomb_lin]; exact hmem)
        refine ⟨v₁, hv₁, ?_⟩
        have hsub : (Finset.univ.filter fun j : ι ↦ comb x j ≠ v₁ j) ⊆ D'ᶜ := fun j hj ↦
          Finset.mem_compl.mpr fun hmem ↦ (Finset.mem_filter.mp hj).2 (hag j hmem).2
        have hcompl : D'ᶜ.card ≤ e := by have := Finset.card_add_card_compl D'; omega
        exact (Finset.card_le_card hsub).trans hcompl
    choose v hv_mem hv_dist using hall
    have huniq {c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (h : hammingDist c₁ c₂ ≤ 3 * e) :
        c₁ = c₂ := by
      by_contra hne
      have hlt : 3 * e < hammingDist c₁ c₂ :=
        (natCast_lt_minDist_iff.mp (by simpa [Nat.cast_mul] using hmin)) c₁ hc₁ c₂ hc₂ hne
      omega
    have hv_add (x y : Fin r → F) : v (x + y) = v x + v y := by
      refine huniq (hv_mem (x + y)) (C.add_mem (hv_mem x) (hv_mem y)) ?_
      have hcadd : comb (x + y) = comb x + comb y := funext fun j ↦ by
        simp [comb, add_mul, Finset.sum_add_distrib]
      have h1 : hammingDist (comb x + comb y) (v x + v y) ≤
          hammingDist (comb x) (v x) + hammingDist (comb y) (v y) := by
        have hsub : (Finset.univ.filter fun j : ι ↦ comb x j + comb y j ≠ v x j + v y j) ⊆
            (Finset.univ.filter fun j : ι ↦ comb x j ≠ v x j) ∪
            (Finset.univ.filter fun j : ι ↦ comb y j ≠ v y j) := fun j hj ↦ by
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_contra hboth; push Not at hboth
          exact (Finset.mem_filter.mp hj).2 (congrArg₂ (· + ·) (hboth.1 (Finset.mem_univ j))
            (hboth.2 (Finset.mem_univ j)))
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have htri := hammingDist_triangle (v (x + y)) (comb (x + y)) (v x + v y)
      rw [hammingDist_comm (v (x + y)) (comb (x + y))] at htri
      have h2 : hammingDist (comb (x + y)) (v x + v y) ≤
          hammingDist (comb x) (v x) + hammingDist (comb y) (v y) := hcadd ▸ h1
      have := hv_dist (x + y); have := hv_dist x; have := hv_dist y; omega
    have hv_smul (z : F) (x : Fin r → F) : v (z • x) = z • v x := by
      refine huniq (hv_mem (z • x)) (C.smul_mem z (hv_mem x)) ?_
      have hcsmul : comb (z • x) = z • comb x := funext fun j ↦ by
        simp only [comb, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      have h1 : hammingDist (z • comb x) (z • v x) ≤ hammingDist (comb x) (v x) :=
        Finset.card_le_card fun j hj ↦ by
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, fun hEq ↦ hj.2 (by simp [hEq])⟩
      have htri := hammingDist_triangle (v (z • x)) (comb (z • x)) (z • v x)
      rw [hammingDist_comm (v (z • x)) (comb (z • x))] at htri
      have h2 : hammingDist (comb (z • x)) (z • v x) ≤ hammingDist (comb x) (v x) := hcsmul ▸ h1
      have := hv_dist (z • x); have := hv_dist x; omega
    have hv_zero : v 0 = 0 := by
      have h := hv_smul 0 0; simpa using h
    have hv_sum : ∀ (S : Finset (Fin r)) (f : Fin r → Fin r → F),
        v (∑ a ∈ S, f a) = ∑ a ∈ S, v (f a) := fun S f ↦ by
      induction S using Finset.induction_on with
      | empty => simpa using hv_zero
      | insert a s ha ih => rw [Finset.sum_insert ha, hv_add, ih, Finset.sum_insert ha]
    let V : ι → Fin r → F := fun j a ↦ v (Pi.single a 1) j
    have hV_mem : V ∈ interleavedLinear (Fin r) C := fun a ↦ hv_mem (Pi.single a 1)
    have hv_eq (x : Fin r → F) : v x = fun j ↦ ∑ a : Fin r, x a • V j a := by
      have hx_rep : x = ∑ a : Fin r, x a • Pi.single a (1 : F) := funext fun b ↦ by
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx_rep, hv_sum]
      funext j; simp [V, Finset.sum_apply, hv_smul]
    have hUV : e + 1 ≤ hammingDist U V := hfar V hV_mem
    have hupper : ∑ x : Fin r → F, hammingDist (comb x) (v x) ≤ e * Fintype.card (Fin r → F) := by
      calc _ ≤ ∑ _x : Fin r → F, e := Finset.sum_le_sum fun x _ ↦ hv_dist x
        _ = e * Fintype.card (Fin r → F) := by simp [mul_comm]
    have hlower_coord : ∀ j : ι, U j ≠ V j →
        (Fintype.card F - 1) * Fintype.card (Fin r → F) ≤
          Fintype.card F * (Finset.univ.filter fun x : Fin r → F ↦ comb x j ≠ v x j).card := by
      intro j hj
      have hex : ∃ a₀ : Fin r, U j a₀ ≠ V j a₀ := by
        by_contra hall0; push Not at hall0; exact hj (funext hall0)
      obtain ⟨a₀, ha₀⟩ := hex
      let restE : (Fin r → F) ≃ F × ({a : Fin r // a ≠ a₀} → F) :=
        { toFun := fun x ↦ (x a₀, fun a ↦ x a.val)
          invFun := fun p a ↦ if ha : a = a₀ then p.1 else p.2 ⟨a, ha⟩
          left_inv := fun x ↦ by funext a; by_cases ha : a = a₀ <;> simp [ha]
          right_inv := fun ⟨z, f⟩ ↦ Prod.ext (by simp) (funext fun a ↦ by simp [a.property]) }
      have hcnt_zero : (Finset.univ.filter fun x : Fin r → F ↦ comb x j = v x j).card ≤
          Fintype.card ({a : Fin r // a ≠ a₀} → F) := by
        rw [← Fintype.card_subtype]
        have hbij : Fintype.card {x : Fin r → F // comb x j = v x j} =
            Fintype.card (Σ f : {a : Fin r // a ≠ a₀} → F,
              {z : F // comb (restE.symm (z, f)) j = v (restE.symm (z, f)) j}) :=
          Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ ↦ ⟨fun a ↦ x a.val, ⟨x a₀, by
                have hinv : restE.symm (x a₀, fun a ↦ x a.val) = x := restE.left_inv x
                simpa [hinv] using hx⟩⟩
              invFun := fun ⟨f, ⟨z, hz⟩⟩ ↦ ⟨restE.symm (z, f), hz⟩
              left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (restE.left_inv x)
              right_inv := fun ⟨f, ⟨z, hz⟩⟩ ↦ by
                have h1 : restE (restE.symm (z, f)) = (z, f) := restE.apply_symm_apply (z, f)
                have hf : (fun a : {a : Fin r // a ≠ a₀} ↦ restE.symm (z, f) a.val) = f :=
                  congrArg Prod.snd h1
                have hz' : restE.symm (z, f) a₀ = z := congrArg Prod.fst h1
                dsimp only
                refine Sigma.ext hf ?_
                have : ∀ {f' : {a : Fin r // a ≠ a₀} → F} (hff : f' = f) {z' : F} (hzz : z' = z)
                    (hp : comb (restE.symm (z', f')) j = v (restE.symm (z', f')) j),
                    (⟨z', hp⟩ : {w : F // comb (restE.symm (w, f')) j =
                      v (restE.symm (w, f')) j}) ≍
                    (⟨z, hz⟩ : {w : F // comb (restE.symm (w, f)) j =
                      v (restE.symm (w, f)) j}) := by
                  rintro _ rfl _ rfl _; rfl
                exact this hf hz' _ }
        rw [hbij, Fintype.card_sigma]
        calc _ ≤ ∑ _f : {a : Fin r // a ≠ a₀} → F, 1 := Finset.sum_le_sum fun f _ ↦ by
              rw [Fintype.card_subtype]
              refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
              have h1 := (Finset.mem_filter.mp hz₁).2
              have h2 := (Finset.mem_filter.mp hz₂).2
              rw [hv_eq] at h1 h2
              have hdiff : ∑ a : Fin r,
                  (restE.symm (z₁, f) a - restE.symm (z₂, f) a) * (U j a - V j a) = 0 := by
                simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
                simp only [comb, smul_eq_mul] at h1 h2
                rw [h1, h2]; ring
              rw [Finset.sum_eq_single a₀] at hdiff
              · exact sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [restE] using hdiff)).resolve_right
                  (sub_ne_zero.mpr ha₀))
              · intro a _ hne; simp [restE, hne]
              · intro h; exact absurd (Finset.mem_univ a₀) h
          _ = Fintype.card ({a : Fin r // a ≠ a₀} → F) := by simp
      have hcompl : (Finset.univ.filter fun x : Fin r → F ↦ comb x j = v x j).card +
          (Finset.univ.filter fun x : Fin r → F ↦ comb x j ≠ v x j).card =
          Fintype.card (Fin r → F) := by
        have h1 := Finset.card_add_card_compl
          (Finset.univ.filter fun x : Fin r → F ↦ comb x j = v x j)
        have h2 : (Finset.univ.filter fun x : Fin r → F ↦ comb x j = v x j)ᶜ =
            Finset.univ.filter fun x : Fin r → F ↦ comb x j ≠ v x j := by
          ext x; simp
        rwa [h2] at h1
      have hprod : Fintype.card (Fin r → F) =
          Fintype.card F * Fintype.card ({a : Fin r // a ≠ a₀} → F) := by
        rw [Fintype.card_congr restE, Fintype.card_prod]
      have hmul_le := Nat.mul_le_mul_left (Fintype.card F) hcnt_zero
      rw [← hprod] at hmul_le
      have hge : Fintype.card F * (Finset.univ.filter fun x : Fin r → F ↦ comb x j ≠ v x j).card ≥
          Fintype.card F * Fintype.card (Fin r → F) - Fintype.card (Fin r → F) := by
        have htot :
            Fintype.card F * (Finset.univ.filter fun x : Fin r → F ↦ comb x j = v x j).card +
            Fintype.card F * (Finset.univ.filter fun x : Fin r → F ↦ comb x j ≠ v x j).card =
            Fintype.card F * Fintype.card (Fin r → F) := by
          rw [← Nat.mul_add, hcompl]
        omega
      rw [Nat.sub_mul, one_mul]
      exact hge
    have hswap : ∑ x : Fin r → F, hammingDist (comb x) (v x) =
        ∑ j : ι, (Finset.univ.filter fun x : Fin r → F ↦ comb x j ≠ v x j).card := by
      simp_rw [hammingDist, Finset.card_filter]
      rw [Finset.sum_comm]
    have htotal : hammingDist U V * ((Fintype.card F - 1) * Fintype.card (Fin r → F)) ≤
        Fintype.card F * (e * Fintype.card (Fin r → F)) := by
      calc hammingDist U V * ((Fintype.card F - 1) * Fintype.card (Fin r → F))
          = ∑ _j ∈ Finset.univ.filter (fun j : ι ↦ U j ≠ V j),
              (Fintype.card F - 1) * Fintype.card (Fin r → F) := by
            simp [hammingDist]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : ι ↦ U j ≠ V j),
              Fintype.card F * (Finset.univ.filter fun x : Fin r → F ↦ comb x j ≠ v x j).card :=
            Finset.sum_le_sum fun j hj ↦ hlower_coord j (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : ι,
              Fintype.card F * (Finset.univ.filter fun x : Fin r → F ↦ comb x j ≠ v x j).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = Fintype.card F * ∑ x : Fin r → F, hammingDist (comb x) (v x) := by
            rw [← Finset.mul_sum, ← hswap]
        _ ≤ Fintype.card F * (e * Fintype.card (Fin r → F)) :=
            Nat.mul_le_mul_left _ hupper
    have hpos_pow : 0 < Fintype.card (Fin r → F) := Fintype.card_pos
    have hstep1 : hammingDist U V * (Fintype.card F - 1) * Fintype.card (Fin r → F) ≤
        Fintype.card F * e * Fintype.card (Fin r → F) := by
      simpa only [Nat.mul_assoc] using htotal
    have hstep2 : hammingDist U V * (Fintype.card F - 1) ≤ Fintype.card F * e :=
      Nat.le_of_mul_le_mul_right hstep1 hpos_pow
    have hstep3 : (e + 1) * (Fintype.card F - 1) ≤ Fintype.card F * e :=
      (Nat.mul_le_mul_right _ hUV).trans hstep2
    have hcontra : (e + 1) * Fintype.card F ≤ Fintype.card F * e + (e + 1) := by
      have : (e + 1) * (Fintype.card F - 1) + (e + 1) = (e + 1) * Fintype.card F := by
        rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_right _ hFpos
      omega
    have hcontra2 : Fintype.card F ≤ e + 1 := by
      have : (e + 1) * Fintype.card F = Fintype.card F * e + Fintype.card F := by ring
      omega
    omega

/-- **Tensor-structured `eqVec` interleaved proximity gap**: for any linear code
`C : Submodule F (Fin ℓ → F)` with `3 * e < minDist C`, if `U : Fin ℓ → Fin (2 ^ μ) → F` has
column-Hamming distance strictly greater than `e` from `interleavedLinear (Fin (2 ^ μ)) C`, then
over uniform `z : Fin μ → F`, the linear combination `j ↦ ∑ i, eqVec z i * U j i` lands within
Hamming distance `e` of `C` with probability at most `(μ * (e + 1)) / |F|`. -/
theorem tensor_eqVec_proximity_gap {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {ℓ e : ℕ} {C : Submodule F (Fin ℓ → F)}
    (hmin : 3 * (e : ℕ∞) < minDist (C : Set (Fin ℓ → F))) :
    ∀ {μ : ℕ} (U : Fin ℓ → Fin (2 ^ μ) → F),
      (∀ V ∈ interleavedLinear (Fin (2 ^ μ)) C, e < hammingDist U V) →
      (uniformPMF (Fin μ → F)).toOuterMeasure
        {z | ∃ cw ∈ C, hammingDist (fun j ↦ ∑ i : Fin (2 ^ μ), eqVec z i * U j i) cw ≤ e} ≤
        ((μ * (e + 1) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
  | 0, U, hfar => by
    have hemp : {z : Fin 0 → F |
        ∃ cw ∈ C, hammingDist (fun j ↦ ∑ i : Fin (2 ^ 0), eqVec z i * U j i) cw ≤ e} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
      intro cw hcw
      let V : Fin ℓ → Fin (2 ^ 0) → F := fun j _ ↦ cw j
      have hV : V ∈ interleavedLinear (Fin (2 ^ 0)) C :=
        mem_interleavedLinear.mpr fun _ ↦ hcw
      have hhd : hammingDist U V =
          hammingDist (fun j ↦ ∑ i : Fin (2 ^ 0), eqVec z i * U j i) cw := by
        unfold hammingDist
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, ne_eq, not_iff_not]
        constructor
        · intro h
          have h0 := congrFun h 0
          simpa using h0
        · intro h
          funext i
          have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
          subst hi
          simpa using h
      rw [← hhd]
      exact hfar V hV
    rw [hemp]
    simp
  | μ + 1, U, hfar => by
    classical
    let UL : Fin ℓ → Fin (2 ^ μ) → F := fun j i ↦ splitLeft (U j) i
    let UR : Fin ℓ → Fin (2 ^ μ) → F := fun j i ↦ splitRight (U j) i
    let Cinter := interleavedLinear (Fin (2 ^ μ)) C
    have hmin_inter : 3 * (e : ℕ∞) <
        minDist (Cinter : Set (Fin ℓ → Fin (2 ^ μ) → F)) := by
      have : Nonempty (Fin (2 ^ μ)) := ⟨⟨0, by positivity⟩⟩
      simpa only [Cinter, minDist_interleavedLinear] using hmin
    let Bad0 (z₀ : F) : Prop :=
      ∃ V ∈ Cinter, hammingDist (UL + z₀ • (UR - UL)) V ≤ e
    let S : Finset F := Finset.univ.filter fun z₀ : F ↦ Bad0 z₀
    have hBad0_card : S.card ≤ e + 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨D', hD'_card, V₀, hV₀, V₁, hV₁, hag⟩ :=
        exists_correlatedAgreement_module hmin_inter UL (UR - UL)
          S hgt (fun z₀ hz₀ ↦ (Finset.mem_filter.mp hz₀).2)
      let Vfull : Fin ℓ → Fin (2 ^ (μ + 1)) → F := fun j ↦ joinHalves (V₀ j) ((V₀ + V₁) j)
      have hV₀' := mem_interleavedLinear.mp hV₀
      have hV01' := mem_interleavedLinear.mp (Cinter.add_mem hV₀ hV₁)
      have hVfull_mem : Vfull ∈ interleavedLinear (Fin (2 ^ (μ + 1))) C := by
        refine mem_interleavedLinear.mpr fun i ↦ ?_
        by_cases hi : i.val < 2 ^ μ
        · have heq : (fun j ↦ Vfull j i) = fun j ↦ V₀ j ⟨i.val, hi⟩ := by
            funext j; simp [Vfull, hi]
          rw [heq]; exact hV₀' ⟨i.val, hi⟩
        · have heq : (fun j ↦ Vfull j i) = fun j ↦ (V₀ + V₁) j
              ⟨i.val - 2 ^ μ, by have := pow_succ 2 μ; have := i.isLt; omega⟩ := by
            funext j; simp [Vfull, hi]
          rw [heq]; exact hV01' _
      have hsub : (Finset.univ.filter fun j : Fin ℓ ↦ U j ≠ Vfull j) ⊆ D'ᶜ := by
        intro j hj
        rw [Finset.mem_compl]
        intro hmem
        obtain ⟨h0, h1⟩ := hag j hmem
        have hUR_eq : UR j = (V₀ + V₁) j := by
          have hsum : UL j + (UR - UL) j = (V₀ + V₁) j := by rw [Pi.add_apply, h0, h1]
          simpa [Pi.sub_apply] using hsum
        have hUj : U j = Vfull j := by
          rw [← joinHalves_split (U j)]
          change joinHalves (UL j) (UR j) = joinHalves (V₀ j) ((V₀ + V₁) j)
          rw [h0, hUR_eq]
        exact (Finset.mem_filter.mp hj).2 hUj
      have hhd_le : hammingDist U Vfull ≤ e := by
        have hcompl : D'ᶜ.card ≤ e := by
          have := Finset.card_add_card_compl D'
          simp only [Fintype.card_fin] at this hD'_card
          omega
        exact (Finset.card_le_card hsub).trans hcompl
      exact Nat.not_lt.mpr hhd_le (hfar Vfull hVfull_mem)
    have hBad0_prob : (uniformPMF F).toOuterMeasure {z₀ | Bad0 z₀} ≤
        ((e + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      refine toOuterMeasure_uniformOfFintype_le_div
        (Fintype.card_pos (α := F)) ?_
      simpa [mul_comm] using Nat.mul_le_mul_left (Fintype.card F) hBad0_card
    let splitE : (Fin (μ + 1) → F) ≃ F × (Fin μ → F) :=
      { toFun := fun z ↦ (z 0, z ∘ Fin.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun z ↦ by funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨z0, zr⟩ ↦ by ext <;> simp }
    refine (toOuterMeasure_uniformOfFintype_cond_le splitE
      (fun z₀ ↦ ¬ Bad0 z₀) _
      (p_top := ((e + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
      (p_bot := ((μ * (e + 1) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ?_ ?_).trans ?_
    · simpa only [not_not] using hBad0_prob
    · intro z₀ hgood0
      have hfar0 : ∀ V ∈ Cinter, e < hammingDist (UL + z₀ • (UR - UL)) V := by
        intro V hV
        by_contra hle
        exact hgood0 ⟨V, hV, Nat.le_of_not_lt hle⟩
      have ih := tensor_eqVec_proximity_gap hmin (UL + z₀ • (UR - UL)) hfar0
      have hEqSet : {zr : Fin μ → F | ∃ cw ∈ C,
          hammingDist (fun j ↦ ∑ i : Fin (2 ^ (μ + 1)),
            eqVec (splitE.symm (z₀, zr)) i * U j i) cw ≤ e} =
          {zr : Fin μ → F | ∃ cw ∈ C,
            hammingDist (fun j ↦ ∑ i : Fin (2 ^ μ),
              eqVec zr i * (UL + z₀ • (UR - UL)) j i) cw ≤ e} := by
        ext zr
        have hfun : (fun j ↦ ∑ i : Fin (2 ^ (μ + 1)),
            eqVec (Fin.cons z₀ zr) i * U j i) =
            fun j ↦ ∑ i : Fin (2 ^ μ), eqVec zr i * (UL + z₀ • (UR - UL)) j i := by
          funext j
          have h1 : (∑ i : Fin (2 ^ (μ + 1)), eqVec (Fin.cons z₀ zr) i * U j i) =
              mleEval (U j) (Fin.cons z₀ zr) := by
            rw [mleEval_eq_sum]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          have h2 : (∑ i : Fin (2 ^ μ), eqVec zr i * (UL + z₀ • (UR - UL)) j i) =
              mleEval (foldMsg z₀ (U j)) zr := by
            rw [mleEval_eq_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [UL, UR, foldMsg_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
              smul_eq_mul]
            ring
          rw [h1, h2, mleEval_succ]
          have hcons : Fin.cons z₀ zr ∘ Fin.succ = zr := by funext k; simp
          rw [Fin.cons_zero, hcons]
        simp only [Set.mem_ofPred_eq, splitE, Equiv.coe_fn_symm_mk, hfun]
      rw [hEqSet]
      exact ih
    · rw [← ENNReal.add_div, ← Nat.cast_add]
      refine le_of_eq ?_
      congr 2
      ring

/-- Zero-padded corollary of `tensor_eqVec_proximity_gap` for arbitrary `s ≤ 2 ^ μ` rows. -/
theorem tensor_eqVec_proximity_gap_pad {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {ℓ s μ e : ℕ} (hs : s ≤ 2 ^ μ) {C : Submodule F (Fin ℓ → F)}
    (hmin : 3 * (e : ℕ∞) < minDist (C : Set (Fin ℓ → F)))
    (U : Fin ℓ → Fin s → F)
    (hfar : ∀ V ∈ interleavedLinear (Fin s) C, e < hammingDist U V) :
    (uniformPMF (Fin μ → F)).toOuterMeasure
      {z | ∃ cw ∈ C, hammingDist (fun j ↦
        ∑ i : Fin s, eqVec z ⟨i.val, lt_of_lt_of_le i.isLt hs⟩ * U j i) cw ≤ e} ≤
      ((μ * (e + 1) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  let Upad : Fin ℓ → Fin (2 ^ μ) → F := fun j i ↦
    if hi : i.val < s then U j ⟨i.val, hi⟩ else 0
  have hfarPad : ∀ V ∈ interleavedLinear (Fin (2 ^ μ)) C, e < hammingDist Upad V := by
    intro V hV
    let Vres : Fin ℓ → Fin s → F := fun j i ↦ V j ⟨i.val, lt_of_lt_of_le i.isLt hs⟩
    have hVres : Vres ∈ interleavedLinear (Fin s) C :=
      mem_interleavedLinear.mpr fun i ↦
        (mem_interleavedLinear.mp hV) ⟨i.val, lt_of_lt_of_le i.isLt hs⟩
    have hle : hammingDist U Vres ≤ hammingDist Upad V := by
      refine Finset.card_le_card fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, fun hEq ↦ hj.2 (funext fun i ↦ ?_)⟩
      have hi := congrFun hEq ⟨i.val, lt_of_lt_of_le i.isLt hs⟩
      simpa [Upad, Vres, i.isLt] using hi
    exact lt_of_lt_of_le (hfar Vres hVres) hle
  have hsum_eq : ∀ (z : Fin μ → F) (j : Fin ℓ),
      (∑ i : Fin (2 ^ μ), eqVec z i * Upad j i) =
        ∑ i : Fin s, eqVec z ⟨i.val, lt_of_lt_of_le i.isLt hs⟩ * U j i := by
    intro z j
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin (2 ^ μ) ↦ i.val < s)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val (n := s)) h))
        (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hs⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        (fun i hi ↦ by
          have hlt := (Finset.mem_filter.mp hi).2
          simp [Upad, hlt])
    · intro i _ hi
      have hnot : ¬ i.val < s := by simpa using hi
      simp [Upad, hnot]
  simpa only [hsum_eq] using tensor_eqVec_proximity_gap hmin Upad hfarPad

/-- **Exponential uniform hitting-set bound**: for any `p : ℝ`, `q : ℕ`, `ℓ ≥ 1`, and
`S : Finset (Fin ℓ)` with `p * ℓ ≤ S.card`, `q` independent uniform samples all miss `S` with
probability at most `exp (-(p * q))`. -/
theorem uniform_miss_prob_le_exp (p : ℝ) (q : ℕ) {ℓ : ℕ} [NeZero ℓ] (S : Finset (Fin ℓ))
    (hcard : p * (ℓ : ℝ) ≤ (S.card : ℝ)) :
    (uniformPMF (Fin q → Fin ℓ)).toOuterMeasure {J | ∀ r : Fin q, J r ∉ S} ≤
      ENNReal.ofReal (Real.exp (-(p * (q : ℝ)))) := by
  classical
  have hℓ : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne ℓ)
  let missFinset : Finset (Fin q → Fin ℓ) := Fintype.piFinset fun _ : Fin q ↦ Sᶜ
  have hsub : {J : Fin q → Fin ℓ | ∀ r : Fin q, J r ∉ S} ⊆ (missFinset : Set (Fin q → Fin ℓ)) := by
    intro J hJ
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro r
    exact Finset.mem_compl.mpr (hJ r)
  have hdens_le : (missFinset.dens : ℝ) ≤ Real.exp (-(p * (q : ℝ))) := by
    have hdens_eq : (missFinset.dens : ℝ) = (Sᶜ.card : ℝ) ^ q / (ℓ : ℝ) ^ q := by
      simp [Finset.dens_eq_card_div_card, missFinset]
    rw [hdens_eq, ← div_pow]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    have hcompl_le : (Sᶜ.card : ℝ) ≤ (1 - p) * (ℓ : ℝ) := by
      have hadd_nat : S.card + Sᶜ.card = ℓ := by
        simp [Fintype.card_fin]
      have hadd : (S.card : ℝ) + (Sᶜ.card : ℝ) = (ℓ : ℝ) := by exact_mod_cast hadd_nat
      linarith
    have hratio_le : (Sᶜ.card : ℝ) / (ℓ : ℝ) ≤ Real.exp (-p) := by
      calc (Sᶜ.card : ℝ) / (ℓ : ℝ) ≤ ((1 - p) * (ℓ : ℝ)) / (ℓ : ℝ) :=
            div_le_div_of_nonneg_right hcompl_le hℓ_pos.le
        _ = 1 - p := by field_simp [hℓ_pos.ne']
        _ ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have hratio_nn : 0 ≤ (Sᶜ.card : ℝ) / (ℓ : ℝ) := by positivity
    calc ((Sᶜ.card : ℝ) / (ℓ : ℝ)) ^ q
        ≤ (Real.exp (-p)) ^ q := pow_le_pow_left₀ hratio_nn hratio_le q
      _ = Real.exp (-(p * (q : ℝ))) := by rw [← Real.exp_natCast_mul]; ring_nf
  exact toOuterMeasure_uniformOfFintype_le_of_dens_le _ missFinset
    hsub hdens_le

/-- **Explicit uniform hitting-set sample bound**: for any `p > 0`, `B > 0`, and `q : ℕ` with
`1 / (p * B) ≤ q`, for every `ℓ ≥ 1` and every `S : Finset (Fin ℓ)` with `p * ℓ ≤ S.card`, `q`
independent uniform samples all miss `S` with probability at most `B`. In particular, this holds
for `q = ⌈1 / (p * B)⌉` and `q = ⌈1 / (p * B)⌉ + 1`. -/
theorem uniform_miss_prob_le {p B : ℝ} (hp : 0 < p) (hB : 0 < B) {q : ℕ}
    (hq : 1 / (p * B) ≤ (q : ℝ)) {ℓ : ℕ} [NeZero ℓ] (S : Finset (Fin ℓ))
    (hcard : p * (ℓ : ℝ) ≤ (S.card : ℝ)) :
    (uniformPMF (Fin q → Fin ℓ)).toOuterMeasure {J | ∀ r : Fin q, J r ∉ S} ≤
      ENNReal.ofReal B := by
  have hpq : 1 / B ≤ p * (q : ℝ) := by
    have h1 : 1 / (p * B) * p ≤ (q : ℝ) * p := mul_le_mul_of_nonneg_right hq hp.le
    have h2 : 1 / (p * B) * p = 1 / B := by field_simp [hp.ne', hB.ne']
    linarith
  have hexp : Real.exp (-(p * (q : ℝ))) ≤ B := by
    calc Real.exp (-(p * (q : ℝ)))
        = (Real.exp (p * (q : ℝ)))⁻¹ := Real.exp_neg _
      _ ≤ (1 + p * (q : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (p * (q : ℝ))])
      _ ≤ B := by
          rw [inv_le_comm₀ (by positivity) hB]
          have : 1 / B = B⁻¹ := one_div B
          linarith
  exact (uniform_miss_prob_le_exp p q S hcard).trans (ENNReal.ofReal_le_ofReal hexp)

/-- **Logarithmic uniform hitting-set sample bound**: for any `p > 0`, `B > 0`, and `q : ℕ` with
`Real.log (1 / B) / p ≤ q`, for every `ℓ ≥ 1` and every `S : Finset (Fin ℓ)` with
`p * ℓ ≤ S.card`, `q` independent uniform samples all miss `S` with probability at most `B`. -/
theorem uniform_miss_prob_le_of_log {p B : ℝ} (hp : 0 < p) (hB : 0 < B) {q : ℕ}
    (hq : Real.log (1 / B) / p ≤ (q : ℝ)) {ℓ : ℕ} [NeZero ℓ] (S : Finset (Fin ℓ))
    (hcard : p * (ℓ : ℝ) ≤ (S.card : ℝ)) :
    (uniformPMF (Fin q → Fin ℓ)).toOuterMeasure {J | ∀ r : Fin q, J r ∉ S} ≤
      ENNReal.ofReal B := by
  have hpq : Real.log (1 / B) ≤ p * (q : ℝ) := by
    have h1 : p * (Real.log (1 / B) / p) ≤ p * (q : ℝ) := mul_le_mul_of_nonneg_left hq hp.le
    have h2 : p * (Real.log (1 / B) / p) = Real.log (1 / B) := mul_div_cancel₀ _ hp.ne'
    linarith
  have hexp : Real.exp (-(p * (q : ℝ))) ≤ B := by
    calc Real.exp (-(p * (q : ℝ)))
        ≤ Real.exp (-Real.log (1 / B)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (1 / B)))⁻¹ := Real.exp_neg _
      _ = (1 / B)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = B := by rw [one_div, inv_inv]
  exact (uniform_miss_prob_le_exp p q S hcard).trans (ENNReal.ofReal_le_ofReal hexp)

/-- **Independent uniform hitting-set sample bound (existential form)**: for any `p > 0` and
`B > 0`, there exists `q ≥ 1` (witnessed by `q = ⌈1 / (p * B)⌉ + 1`) such that for every `ℓ ≥ 1`
and every `S : Finset (Fin ℓ)` with `p * ℓ ≤ S.card`, `q` independent uniform samples all miss `S`
with probability at most `B`. See `uniform_miss_prob_le` and `uniform_miss_prob_le_of_log` for
explicit bounds in terms of `q`. -/
theorem exists_sample_count_miss_prob_le {p B : ℝ} (hp : 0 < p) (hB : 0 < B) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ {ℓ : ℕ} [NeZero ℓ] (S : Finset (Fin ℓ)),
      p * (ℓ : ℝ) ≤ (S.card : ℝ) →
      (uniformPMF (Fin q → Fin ℓ)).toOuterMeasure {J | ∀ r : Fin q, J r ∉ S} ≤
        ENNReal.ofReal B := by
  refine ⟨Nat.ceil (1 / (p * B)) + 1, by omega, fun {ℓ} _ S hcard ↦ ?_⟩
  refine uniform_miss_prob_le hp hB ?_ S hcard
  have hceil : 1 / (p * B) ≤ (Nat.ceil (1 / (p * B)) : ℝ) := Nat.le_ceil _
  rw [Nat.cast_add, Nat.cast_one]
  linarith

/-! ### 2. Linear-Code Matrix, Row-Encoding, and Generator-Matrix Helpers -/

/-- Bilinear evaluation `∑ i j, a i * W (i, j) * b j` of an `s₁ × s₂` matrix
`W : Fin (s₁ * s₂) → F`. -/
@[expose]
def bilinearEval {F : Type u} [CommRing F] {s₁ s₂ : ℕ}
    (W : Fin (s₁ * s₂) → F) (a : Fin s₁ → F) (b : Fin s₂ → F) : F :=
  ∑ i : Fin s₁, ∑ j : Fin s₂, a i * W (finProdFinEquiv (i, j)) * b j

/-- Row-encoded matrix `U_j(i) = E₀.encode (W_{i, *}) j` for an `s₁ × s₂` matrix `W`. -/
def rowEncode {F : Type u} [CommRing F] {s₁ s₂ ℓ : ℕ} (E₀ : LinearEncodableCode F s₂ ℓ)
    (W : Fin (s₁ * s₂) → F) (j : Fin ℓ) (i : Fin s₁) : F :=
  E₀.encode (fun c ↦ W (finProdFinEquiv (i, c))) j

/-- Generator-matrix entry `G i k = E₀.encode (Pi.single k 1) i` of a linear encodable code. -/
def generatorMatrix {F : Type u} [CommRing F] {s ℓ : ℕ}
    (E₀ : LinearEncodableCode F s ℓ) (i : Fin ℓ) (k : Fin s) : F :=
  E₀.encode (Pi.single k 1) i

/-- Every codeword coordinate `E₀.encode u i` equals the inner product
`∑ k, generatorMatrix E₀ i k * u k`. -/
theorem encode_eq_sum_generatorMatrix {F : Type u} [CommRing F] {s ℓ : ℕ}
    (E₀ : LinearEncodableCode F s ℓ) (u : Fin s → F) (i : Fin ℓ) :
    E₀.encode u i = ∑ k : Fin s, generatorMatrix E₀ i k * u k := by
  have hu : u = ∑ k : Fin s, u k • Pi.single k (1 : F) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, generatorMatrix]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Linearity of `rowEncode`: combining rows of `rowEncode E₀ W j` with `a` equals
`E₀.encode (fun c ↦ ∑ r, a r * W (r, c)) j`. -/
theorem sum_mul_rowEncode {F : Type u} [CommRing F] {s₁ s₂ ℓ : ℕ} (E₀ : LinearEncodableCode F s₂ ℓ)
    (W : Fin (s₁ * s₂) → F) (a : Fin s₁ → F) (j : Fin ℓ) :
    (∑ r : Fin s₁, a r * rowEncode E₀ W j r) =
      E₀.encode (fun c ↦ ∑ r : Fin s₁, a r * W (finProdFinEquiv (r, c))) j := by
  have hsum : (fun c ↦ ∑ r : Fin s₁, a r * W (finProdFinEquiv (r, c))) =
      ∑ r : Fin s₁, a r • (fun c ↦ W (finProdFinEquiv (r, c))) := by
    funext c; simp [Finset.sum_apply]
  rw [hsum, map_sum]
  simp [Finset.sum_apply, map_smul, rowEncode]

/-- Bilinear evaluation `∑ i j, a i * W (i, j) * b j` of an `s × s` matrix `W : Fin (s * s) → F`.
Square-matrix specialization of `bilinearEval`. -/
@[expose]
def tsBilinearEval {F : Type u} [CommRing F] {s : ℕ}
    (W : Fin (s * s) → F) (a b : Fin s → F) : F :=
  ∑ i : Fin s, ∑ j : Fin s, a i * W (finProdFinEquiv (i, j)) * b j

/-- Sum formula for `tsBilinearEval`. -/
theorem tsBilinearEval_eq {F : Type u} [CommRing F] {s : ℕ}
    (W : Fin (s * s) → F) (a b : Fin s → F) :
    tsBilinearEval W a b =
      ∑ i : Fin s, ∑ j : Fin s, a i * W (finProdFinEquiv (i, j)) * b j := rfl

/-- Row-encoded matrix `U_j(i) = E₀.encode (W_{i, *}) j` for an `s × s` matrix `W`.
Square-matrix specialization of `rowEncode`. -/
def tsRowEncode {F : Type u} [CommRing F] {s ℓ : ℕ} (E₀ : LinearEncodableCode F s ℓ)
    (W : Fin (s * s) → F) (j : Fin ℓ) (i : Fin s) : F :=
  E₀.encode (fun c ↦ W (finProdFinEquiv (i, c))) j

/-- Entry `(i, j)` of `(E₀.tensor E₀).encode W` equals `E₀.encode (tsRowEncode E₀ W j) i`. -/
theorem tensor_encode_entry {F : Type u} [CommRing F] {s ℓ : ℕ} (E₀ : LinearEncodableCode F s ℓ)
    (W : Fin (s * s) → F) (i j : Fin ℓ) :
    (E₀.tensor E₀).encode W (finProdFinEquiv (i, j)) = E₀.encode (tsRowEncode E₀ W j) i :=
  E₀.tensor_encode_apply E₀ W i j

/-- Generator-matrix entry `G i k = E₀.encode (Pi.single k 1) i`.
Compatibility alias for `generatorMatrix`. -/
def tsGenMat {F : Type u} [CommRing F] {s ℓ : ℕ}
    (E₀ : LinearEncodableCode F s ℓ) (i : Fin ℓ) (k : Fin s) : F :=
  E₀.encode (Pi.single k 1) i

/-- Every coordinate `E₀.encode u i` equals the inner product `∑ k, tsGenMat E₀ i k * u k`.
Compatibility alias for `encode_eq_sum_generatorMatrix`. -/
theorem encode_eq_sum_tsGenMat {F : Type u} [CommRing F] {s ℓ : ℕ}
    (E₀ : LinearEncodableCode F s ℓ) (u : Fin s → F) (i : Fin ℓ) :
    E₀.encode u i = ∑ k : Fin s, tsGenMat E₀ i k * u k :=
  encode_eq_sum_generatorMatrix E₀ u i

/-- Linearity of `tsRowEncode`: combining rows of `tsRowEncode E₀ W j` with `a` equals
`E₀.encode (fun c ↦ ∑ r, a r * W (r, c)) j`.
Square-matrix specialization of `sum_mul_rowEncode`. -/
theorem sum_mul_tsRowEncode {F : Type u} [CommRing F] {s ℓ : ℕ} (E₀ : LinearEncodableCode F s ℓ)
    (W : Fin (s * s) → F) (a : Fin s → F) (j : Fin ℓ) :
    (∑ r : Fin s, a r * tsRowEncode E₀ W j r) =
      E₀.encode (fun c ↦ ∑ r : Fin s, a r * W (finProdFinEquiv (r, c))) j :=
  sum_mul_rowEncode E₀ W a j

/-! ### 3. Batched Tensor-Code Vector-Family Packing -/

/-- Total number of BaseFold-committed `s`-vectors in batched TensorSwitch:
`M_cnt` proximity combinations + `E_cnt` evaluation combinations + `M_cnt * qCol` columns. -/
@[expose]
def tsNumVecs (M_cnt E_cnt qCol : ℕ) : ℕ :=
  M_cnt + E_cnt + M_cnt * qCol

/-- Total number of linear equations checked in batched TensorSwitch. -/
@[expose]
def tsNumEqs (M_cnt E_cnt qCol qRow : ℕ) : ℕ :=
  E_cnt + M_cnt * qCol + E_cnt * qCol + M_cnt * qCol * qRow

/-- Pack `(uProx, uEval, cCol)` into a single `Fin (tsNumVecs M_cnt E_cnt qCol)` family. -/
@[expose]
def tsPackVecs {α : Type*} {M_cnt E_cnt qCol : ℕ}
    (uProx : Fin M_cnt → α) (uEval : Fin E_cnt → α) (cCol : Fin M_cnt → Fin qCol → α) :
    Fin (tsNumVecs M_cnt E_cnt qCol) → α :=
  fun idx ↦
    if h1 : idx.val < M_cnt then
      uProx ⟨idx.val, h1⟩
    else if h2 : idx.val - M_cnt < E_cnt then
      uEval ⟨idx.val - M_cnt, h2⟩
    else
      let off := idx.val - (M_cnt + E_cnt)
      have hq : 0 < qCol := by
        by_contra h0
        have hq0 : qCol = 0 := by omega
        have := idx.isLt
        simp [tsNumVecs, hq0] at this; omega
      have hm : off / qCol < M_cnt := by
        have := idx.isLt; dsimp only [tsNumVecs] at this
        exact (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
      cCol ⟨off / qCol, hm⟩ ⟨off % qCol, Nat.mod_lt _ hq⟩

/-- Index of `uProx m` inside `Fin (tsNumVecs M_cnt E_cnt qCol)`. -/
@[expose]
def tsIdxProx {M_cnt E_cnt qCol : ℕ} (m : Fin M_cnt) : Fin (tsNumVecs M_cnt E_cnt qCol) :=
  ⟨m.val, by dsimp [tsNumVecs]; omega⟩

/-- Index of `uEval p` inside `Fin (tsNumVecs M_cnt E_cnt qCol)`. -/
@[expose]
def tsIdxEval {M_cnt E_cnt qCol : ℕ} (p : Fin E_cnt) : Fin (tsNumVecs M_cnt E_cnt qCol) :=
  ⟨M_cnt + p.val, by dsimp [tsNumVecs]; omega⟩

/-- Index of `cCol m r` inside `Fin (tsNumVecs M_cnt E_cnt qCol)`. -/
@[expose]
def tsIdxCol {M_cnt E_cnt qCol : ℕ} (m : Fin M_cnt) (r : Fin qCol) :
    Fin (tsNumVecs M_cnt E_cnt qCol) :=
  ⟨M_cnt + E_cnt + (m.val * qCol + r.val), by
    dsimp [tsNumVecs]
    have h1 : m.val * qCol + r.val < M_cnt * qCol := by
      have hm : m.val + 1 ≤ M_cnt := m.isLt
      have hr : r.val < qCol := r.isLt
      nlinarith
    omega⟩

/-- Explicit sum formula for `tsNumVecs`. -/
theorem tsNumVecs_eq (M_cnt E_cnt qCol : ℕ) :
    tsNumVecs M_cnt E_cnt qCol = M_cnt + E_cnt + M_cnt * qCol := rfl

/-- Explicit sum formula for `tsNumEqs`. -/
theorem tsNumEqs_eq (M_cnt E_cnt qCol qRow : ℕ) :
    tsNumEqs M_cnt E_cnt qCol qRow =
      E_cnt + M_cnt * qCol + E_cnt * qCol + M_cnt * qCol * qRow := rfl

/-- Coordinate characterization of `tsPackVecs`. -/
theorem tsPackVecs_apply {α : Type*} {M_cnt E_cnt qCol : ℕ}
    (uProx : Fin M_cnt → α) (uEval : Fin E_cnt → α) (cCol : Fin M_cnt → Fin qCol → α)
    (idx : Fin (tsNumVecs M_cnt E_cnt qCol)) :
    tsPackVecs uProx uEval cCol idx =
      if h1 : idx.val < M_cnt then
        uProx ⟨idx.val, h1⟩
      else if h2 : idx.val - M_cnt < E_cnt then
        uEval ⟨idx.val - M_cnt, h2⟩
      else
        let off := idx.val - (M_cnt + E_cnt)
        have hq : 0 < qCol := by
          by_contra h0
          have hq0 : qCol = 0 := by omega
          have := idx.isLt
          simp [tsNumVecs, hq0] at this; omega
        have hm : off / qCol < M_cnt := by
          have := idx.isLt; dsimp only [tsNumVecs] at this
          exact (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
        cCol ⟨off / qCol, hm⟩ ⟨off % qCol, Nat.mod_lt _ hq⟩ := rfl

/-- Coordinate value of `tsIdxProx m`. -/
@[simp]
theorem tsIdxProx_val {M_cnt E_cnt qCol : ℕ} (m : Fin M_cnt) :
    (tsIdxProx (E_cnt := E_cnt) (qCol := qCol) m).val = m.val := rfl

/-- Coordinate value of `tsIdxEval p`. -/
@[simp]
theorem tsIdxEval_val {M_cnt E_cnt qCol : ℕ} (p : Fin E_cnt) :
    (tsIdxEval (M_cnt := M_cnt) (qCol := qCol) p).val = M_cnt + p.val := rfl

/-- Coordinate value of `tsIdxCol m r`. -/
@[simp]
theorem tsIdxCol_val {M_cnt E_cnt qCol : ℕ} (m : Fin M_cnt) (r : Fin qCol) :
    (tsIdxCol (E_cnt := E_cnt) m r).val = M_cnt + E_cnt + (m.val * qCol + r.val) := rfl

/-- Evaluating `tsPackVecs` at a proximity index `tsIdxProx m` recovers `uProx m`. -/
@[simp]
theorem tsPackVecs_prox {α : Type*} {M_cnt E_cnt qCol : ℕ}
    (uProx : Fin M_cnt → α) (uEval : Fin E_cnt → α) (cCol : Fin M_cnt → Fin qCol → α)
    (m : Fin M_cnt) :
    tsPackVecs uProx uEval cCol (tsIdxProx m) = uProx m := by
  simp [tsPackVecs, tsIdxProx, m.isLt]

/-- Evaluating `tsPackVecs` at an evaluation index `tsIdxEval p` recovers `uEval p`. -/
@[simp]
theorem tsPackVecs_eval {α : Type*} {M_cnt E_cnt qCol : ℕ}
    (uProx : Fin M_cnt → α) (uEval : Fin E_cnt → α) (cCol : Fin M_cnt → Fin qCol → α)
    (p : Fin E_cnt) :
    tsPackVecs uProx uEval cCol (tsIdxEval p) = uEval p := by
  have h1 : ¬ M_cnt + p.val < M_cnt := by omega
  simp [tsPackVecs, tsIdxEval, h1, p.isLt]

/-- Evaluating `tsPackVecs` at a column index `tsIdxCol m r` recovers `cCol m r`. -/
@[simp]
theorem tsPackVecs_col {α : Type*} {M_cnt E_cnt qCol : ℕ}
    (uProx : Fin M_cnt → α) (uEval : Fin E_cnt → α) (cCol : Fin M_cnt → Fin qCol → α)
    (m : Fin M_cnt) (r : Fin qCol) :
    tsPackVecs uProx uEval cCol (tsIdxCol m r) = cCol m r := by
  have h1 : ¬ M_cnt + E_cnt + (m.val * qCol + r.val) < M_cnt := by omega
  have h2 : ¬ M_cnt + E_cnt + (m.val * qCol + r.val) - M_cnt < E_cnt := by omega
  have hq : 0 < qCol := Nat.pos_of_ne_zero (by have := r.isLt; omega)
  have hdiv : (m.val * qCol + r.val) / qCol = m.val := by
    rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, add_zero]
  have hmod : (m.val * qCol + r.val) % qCol = r.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  simp only [tsPackVecs, tsIdxCol, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
  congr 1 <;> ext <;> [exact hdiv; exact hmod]

end PaperLib.Coding
