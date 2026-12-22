module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonLoebColoring
public import PaperLib.Combinatorics.Hypergraph.HypergraphonLoebSpace
public import PaperLib.Combinatorics.HypergraphRegularity.ProductRemoval
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent Uniform Random Variables on Loeb Ultraproduct Spaces

This module constructs, for every nonempty coordinate subset `S : Finset (Fin k)` and every
countable family `𝒞 : ℕ → Set (LoebSpace n k)` of internal sets on `S` (assuming `n m → ∞`), a
`loebSub n k S`-measurable uniform random variable `W : LoebSpace n k → ℝ` independent of
`loebLower n k S ⊔ MeasurableSpace.generateFrom (Set.range 𝒞)`.

Building on `HypergraphonLoebColoring.exists_good_coloring`, we choose the maximal admissible bit
depth `dOf m → ∞` along `n m → ∞` and assemble the dyadic binary expansion `W` from the resulting
internal bit events, proving `unitIntervalMeasure` distribution and `Indep` via the π-λ theorem.

## Main declarations

* `UniformHypergraphon.exists_indep_uniform_loeb`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti.UniformHypergraph
open scoped Topology ENNReal

namespace UniformHypergraphon

open PaperLib.UniformHypergraphon

/-! ### Dyadic prefix encoding for binary expansions -/

private def prefixVal (r : ℕ) (v : Fin r → Bool) : ℕ :=
  ∑ j : Fin r, if v j then 2 ^ (r - 1 - j.val) else 0

private lemma prefixVal_succ (r : ℕ) (v : Fin (r + 1) → Bool) :
    prefixVal (r + 1) v = (if v 0 then 2 ^ r else 0) + prefixVal r (fun j ↦ v j.succ) := by
  dsimp only [prefixVal]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : r - j.succ.val = r - 1 - j.val := by simp only [Fin.val_succ]; omega
  rw [heq]

private lemma prefixVal_lt (r : ℕ) (v : Fin r → Bool) : prefixVal r v < 2 ^ r := by
  induction r with
  | zero => simp [prefixVal]
  | succ r ih =>
    rw [prefixVal_succ]
    have h := ih (fun j ↦ v j.succ)
    cases v 0 <;> simp [pow_succ'] <;> omega

private lemma prefixVal_injective (r : ℕ) : Function.Injective (prefixVal r) := by
  induction r with
  | zero =>
    intro v₁ v₂ _
    ext j
    exact Fin.elim0 j
  | succ r ih =>
    intro v₁ v₂ hEq
    rw [prefixVal_succ, prefixVal_succ] at hEq
    have h1 := prefixVal_lt r (fun j ↦ v₁ j.succ)
    have h2 := prefixVal_lt r (fun j ↦ v₂ j.succ)
    have h0 : v₁ 0 = v₂ 0 := by
      cases hv1 : v₁ 0 <;> cases hv2 : v₂ 0 <;> simp [hv1, hv2] at hEq ⊢ <;> omega
    have htail : prefixVal r (fun j ↦ v₁ j.succ) = prefixVal r (fun j ↦ v₂ j.succ) := by
      rw [h0] at hEq; omega
    have hsucc : (fun j : Fin r ↦ v₁ j.succ) = (fun j : Fin r ↦ v₂ j.succ) := ih htail
    ext j
    refine Fin.cases h0 (fun j' ↦ congrFun hsucc j') j

private lemma card_filter_prefixVal_lt (r a : ℕ) (ha : a ≤ 2 ^ r) :
    #(Finset.univ.filter fun v : Fin r → Bool ↦ prefixVal r v < a) = a := by
  have himg_eq : Finset.univ.image (prefixVal r) = Finset.range (2 ^ r) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
      exact Finset.mem_range.mpr (prefixVal_lt r v)
    · rw [Finset.card_image_of_injective _ (prefixVal_injective r), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Finset.card_range]
  have hbij : #(Finset.univ.filter fun v : Fin r → Bool ↦ prefixVal r v < a) =
      #(Finset.range a) := by
    refine Finset.card_bij (fun v _ ↦ prefixVal r v) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ hEq
      exact prefixVal_injective r hEq
    · intro y hy
      have hy2 : y ∈ Finset.range (2 ^ r) :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hy) ha)
      rw [← himg_eq] at hy2
      rcases Finset.mem_image.mp hy2 with ⟨v, _, rfl⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_range.mp hy⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma sum_prefix_pow_two_inv (r : ℕ) (v : Fin r → Bool) :
    (∑ j : Fin r, if v j then (2⁻¹ : ℝ) ^ (j.val + 1) else 0) =
      (prefixVal r v : ℝ) / (2 : ℝ) ^ r := by
  dsimp only [prefixVal]
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases v j
  · simp
  · simp only [↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    have hsplit : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 1 - j.val) * (2 : ℝ) ^ (j.val + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit, inv_pow, div_mul_eq_div_div, div_self (by positivity), one_div]

private lemma measurable_of_tendsto_real {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, Measurable (f n))
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : Measurable g :=
  measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hlim)

private lemma binaryExpansion_indep_of_cyl_indep {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) (𝒞 : ℕ → Set (LoebSpace n k)) (h𝒞_amb : ∀ j, MeasurableSet (𝒞 j))
    (p2 : Set (Set (LoebSpace n k))) (hp2_pi : IsPiSystem p2) (hp2_univ : Set.univ ∈ p2)
    (hp2_gen : loebLower n k S ⊔ MeasurableSpace.generateFrom (Set.range 𝒞) =
      MeasurableSpace.generateFrom p2)
    (bitSet : ℕ → Set (LoebSpace n k))
    (hbit_meas : ∀ j, MeasurableSet[loebSub n k S] (bitSet j))
    (hcyl_indep : ∀ M ∈ p2, ∀ (r : ℕ) (v : Fin r → Bool),
      loebMeasure n hn k (M ∩ ⋂ j : Fin r, if v j then bitSet j.val else (bitSet j.val)ᶜ) =
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ r) * loebMeasure n hn k M) :
    ∃ W : LoebSpace n k → ℝ,
      Measurable[loebSub n k S] W ∧
      (loebMeasure n hn k).map W = unitIntervalMeasure ∧
      Indep (MeasurableSpace.comap W inferInstance)
        (loebLower n k S ⊔ MeasurableSpace.generateFrom (Set.range 𝒞))
        (loebMeasure n hn k) := by
  classical
  have hm2 : loebLower n k S ⊔ MeasurableSpace.generateFrom (Set.range 𝒞) ≤
      (inferInstance : MeasurableSpace (LoebSpace n k)) :=
    sup_le (loebLower_le n k S) (MeasurableSpace.generateFrom_le (by
      rintro _ ⟨j, rfl⟩; exact h𝒞_amb j))
  let cyl : ∀ r : ℕ, (Fin r → Bool) → Set (LoebSpace n k) := fun r v ↦
    ⋂ j : Fin r, if v j then bitSet j.val else (bitSet j.val)ᶜ
  let bitTerm : LoebSpace n k → ℕ → ℝ := fun x j ↦
    @ite _ (x ∈ bitSet j) (Classical.propDecidable _) ((2 : ℝ)⁻¹ ^ (j + 1)) 0
  have hbitTerm_summable : ∀ x, Summable (bitTerm x) := fun x ↦ by
    have hg : Summable fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ (j + 1) := by
      simpa only [pow_succ'] using
        (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left
          ((2 : ℝ)⁻¹)
    exact hg.of_nonneg_of_le
      (fun j ↦ by dsimp only [bitTerm]; split_ifs <;> positivity)
      (fun j ↦ by dsimp only [bitTerm]; by_cases h : x ∈ bitSet j <;> simp [h])
  let W : LoebSpace n k → ℝ := fun x ↦ ∑' j : ℕ, bitTerm x j
  have hW_meas : Measurable[loebSub n k S] W := by
    let part : ℕ → LoebSpace n k → ℝ := fun N x ↦ ∑ j ∈ Finset.range N, bitTerm x j
    have hpart_meas : ∀ N, Measurable[loebSub n k S] (part N) := fun N ↦ by
      refine Finset.measurable_sum (Finset.range N) fun j _ ↦ ?_
      have hEq : (fun x ↦ bitTerm x j) =
          (bitSet j).indicator (fun _ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) := by
        ext x; dsimp only [bitTerm]; by_cases h : x ∈ bitSet j <;> simp [h]
      rw [hEq]
      exact (@measurable_const ℝ (LoebSpace n k) _ (loebSub n k S) _).indicator (hbit_meas j)
    exact @measurable_of_tendsto_real (LoebSpace n k) (loebSub n k S) part W hpart_meas
      fun x ↦ (hbitTerm_summable x).hasSum.tendsto_sum_nat
  have hW_amb : Measurable W := hW_meas.mono (loebSub_le n k S) le_rfl
  have hW_bdd : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    refine ⟨tsum_nonneg fun j ↦ by dsimp only [bitTerm]; split_ifs <;> positivity, ?_⟩
    have hg : Summable fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1) := by
      simpa only [pow_succ'] using
        (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left
          ((2 : ℝ)⁻¹)
    calc W x ≤ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) :=
          (hbitTerm_summable x).tsum_le_tsum
            (fun j ↦ by dsimp only [bitTerm]; by_cases h : x ∈ bitSet j <;> simp [h]) hg
      _ = (2 : ℝ)⁻¹ * ∑' j : ℕ, (2 : ℝ)⁻¹ ^ j := by
          simp_rw [pow_succ']; exact tsum_mul_left
      _ = 1 := by
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  let allOnesTail : ℕ → Set (LoebSpace n k) := fun r ↦ ⋂ i : ℕ, bitSet (r + i)
  have hallOnes_zero : ∀ r : ℕ, loebMeasure n hn k (allOnesTail r) = 0 := fun r ↦ by
    have hle : ∀ m : ℕ, loebMeasure n hn k (allOnesTail r) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) := by
      intro m
      let goodV : Finset (Fin (r + m) → Bool) :=
        Finset.univ.filter fun v ↦ ∀ i : Fin m, v ⟨r + i.val, by omega⟩ = true
      have hcard_goodV : #goodV = 2 ^ r := by
        let e : {v : Fin (r + m) → Bool // ∀ i : Fin m, v ⟨r + i.val, by omega⟩ = true} ≃
            (Fin r → Bool) :=
          { toFun := fun v j ↦ v.val ⟨j.val, by omega⟩
            invFun := fun g ↦
              ⟨fun i ↦ if hi : i.val < r then g ⟨i.val, hi⟩ else true, fun i ↦ by
                have hnot : ¬ (r + i.val < r) := by omega
                simp [hnot]⟩
            left_inv := fun ⟨v, hv⟩ ↦ by
              ext i
              by_cases hi : i.val < r
              · simp [hi]
              · simp only [hi, ↓reduceDIte]
                exact (hv ⟨i.val - r, by omega⟩).symm.trans (by congr 1; ext; dsimp only; omega)
            right_inv := fun g ↦ by ext j; simp [j.isLt] }
        rw [show #goodV = Fintype.card
            {v : Fin (r + m) → Bool // ∀ i : Fin m, v ⟨r + i.val, by omega⟩ = true} from
            (Fintype.card_subtype _).symm,
          Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hsub : allOnesTail r ⊆ ⋃ v ∈ goodV, cyl (r + m) v := by
        intro x hx
        let vx : Fin (r + m) → Bool := fun j ↦ decide (x ∈ bitSet j.val)
        refine Set.mem_iUnion₂.mpr ⟨vx, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
          simp [vx, Set.mem_iInter.mp hx i.val]
        · refine Set.mem_iInter.mpr fun j ↦ ?_
          by_cases hj : x ∈ bitSet j.val <;> simp [vx, hj]
      calc loebMeasure n hn k (allOnesTail r)
          ≤ loebMeasure n hn k (⋃ v ∈ goodV, cyl (r + m) v) := measure_mono hsub
        _ ≤ ∑ v ∈ goodV, loebMeasure n hn k (cyl (r + m) v) := measure_biUnion_finset_le _ _
        _ = ∑ _v ∈ goodV, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (r + m)) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have h := hcyl_indep Set.univ hp2_univ (r + m) v
            simpa [measure_univ] using h
        _ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) := by
            rw [Finset.sum_const, hcard_goodV, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_pow,
              Nat.cast_ofNat, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num),
              one_pow, one_mul]
    have hreal0 : (loebMeasure n hn k (allOnesTail r)).toReal ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle m)
      rw [ENNReal.toReal_ofReal (by positivity)] at h1
      linarith
    exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hreal0 ENNReal.toReal_nonneg)
      |>.resolve_right (measure_ne_top _ _)
  have hdyadic : ∀ M ∈ p2, ∀ (r a : ℕ), a ≤ 2 ^ r →
      loebMeasure n hn k (M ∩ W ⁻¹' Set.Iio ((a : ℝ) / (2 : ℝ) ^ r)) =
        ENNReal.ofReal ((a : ℝ) / (2 : ℝ) ^ r) * loebMeasure n hn k M := by
    intro M hM r a ha
    let goodV : Finset (Fin r → Bool) := Finset.univ.filter fun v ↦ prefixVal r v < a
    let Slt : Set (LoebSpace n k) := ⋃ v ∈ goodV, cyl r v
    have hsplitW : ∀ x, W x =
        (prefixVal r (fun j : Fin r ↦ decide (x ∈ bitSet j.val)) : ℝ) / (2 : ℝ) ^ r +
          ∑' i : ℕ, bitTerm x (i + r) := fun x ↦ by
      have hs := (hbitTerm_summable x).sum_add_tsum_nat_add r
      have hhead : ∑ j ∈ Finset.range r, bitTerm x j =
          (prefixVal r (fun j : Fin r ↦ decide (x ∈ bitSet j.val)) : ℝ) / (2 : ℝ) ^ r := by
        rw [← sum_prefix_pow_two_inv, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : x ∈ bitSet j.val <;> simp [bitTerm, hj]
      change ∑' j : ℕ, bitTerm x j = _
      rw [← hs, hhead]
    have htail_lt : ∀ x, x ∉ allOnesTail r → ∑' i : ℕ, bitTerm x (i + r) < (2⁻¹ : ℝ) ^ r := by
      intro x hx
      have hex : ∃ i₀ : ℕ, x ∉ bitSet (r + i₀) := by
        by_contra hall; push Not at hall
        exact hx (Set.mem_iInter.mpr hall)
      rcases hex with ⟨i₀, hi₀⟩
      have hg : Summable fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + r + 1) := by
        have h := (summable_geometric_of_lt_one (by positivity)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left ((2 : ℝ)⁻¹ ^ (r + 1))
        refine h.congr fun i ↦ ?_
        rw [← pow_add]; congr 1; omega
      have hstrict : ∑' i : ℕ, bitTerm x (i + r) < ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + r + 1) := by
        refine ((hbitTerm_summable x).comp_injective (add_left_injective r)).tsum_lt_tsum
          (i := i₀) (fun i ↦ by
            dsimp only [bitTerm]; by_cases h : x ∈ bitSet (i + r) <;> simp [h]) ?_ hg
        have hnot : x ∉ bitSet (i₀ + r) := by rwa [add_comm]
        simp only [bitTerm, hnot, ↓reduceIte]
        positivity
      have heq : ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + r + 1) = (2 : ℝ)⁻¹ ^ r := by
        calc ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + r + 1)
            = (2 : ℝ)⁻¹ ^ (r + 1) * ∑' i : ℕ, (2 : ℝ)⁻¹ ^ i := by
              rw [← tsum_mul_left]
              exact tsum_congr fun i ↦ by rw [← pow_add]; congr 1; omega
          _ = (2 : ℝ)⁻¹ ^ r := by
              rw [tsum_geometric_of_lt_one (by positivity) (by norm_num), pow_succ]; ring
      linarith
    have hsub1 : M ∩ W ⁻¹' Set.Iio ((a : ℝ) / (2 : ℝ) ^ r) ⊆ M ∩ Slt := by
      rintro x ⟨hxM, hxW⟩
      refine ⟨hxM, ?_⟩
      let vx : Fin r → Bool := fun j ↦ decide (x ∈ bitSet j.val)
      have htail_nn : 0 ≤ ∑' i : ℕ, bitTerm x (i + r) :=
        tsum_nonneg fun i ↦ by dsimp only [bitTerm]; split_ifs <;> positivity
      have hlt_real : (prefixVal r vx : ℝ) / (2 : ℝ) ^ r < (a : ℝ) / (2 : ℝ) ^ r := by
        have := hsplitW x
        have : W x < (a : ℝ) / (2 : ℝ) ^ r := hxW
        linarith
      have hlt_nat : prefixVal r vx < a := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
        have hlt_r : (prefixVal r vx : ℝ) < (a : ℝ) :=
          (div_lt_div_iff_of_pos_right hpos).mp hlt_real
        exact_mod_cast hlt_r
      refine Set.mem_iUnion₂.mpr ⟨vx, Finset.mem_filter.mpr ⟨Finset.mem_univ vx, hlt_nat⟩, ?_⟩
      refine Set.mem_iInter.mpr fun j ↦ ?_
      by_cases hj : x ∈ bitSet j.val <;> simp [vx, hj]
    have hsub2 : (M ∩ Slt) \ allOnesTail r ⊆ M ∩ W ⁻¹' Set.Iio ((a : ℝ) / (2 : ℝ) ^ r) := by
      rintro x ⟨⟨hxM, hxS⟩, hxnot⟩
      refine ⟨hxM, ?_⟩
      rcases Set.mem_iUnion₂.mp hxS with ⟨v, hv, hxcyl⟩
      have hvx : (fun j : Fin r ↦ decide (x ∈ bitSet j.val)) = v := by
        ext j
        have hj := Set.mem_iInter.mp hxcyl j
        cases hvj : v j
        · simp only [hvj, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hj
          simp [hj]
        · simp only [hvj, ↓reduceIte] at hj
          simp [hj]
      have hlt_nat : prefixVal r v < a := (Finset.mem_filter.mp hv).2
      have hle_real : ((prefixVal r v : ℝ) + 1) / (2 : ℝ) ^ r ≤ (a : ℝ) / (2 : ℝ) ^ r := by
        have h1 : (prefixVal r v : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_nat
        exact div_le_div_of_nonneg_right h1 (by positivity)
      have htail := htail_lt x hxnot
      change W x < (a : ℝ) / (2 : ℝ) ^ r
      rw [hsplitW x, hvx]
      rw [inv_pow, ← one_div] at htail
      linarith [add_div (prefixVal r v : ℝ) 1 ((2 : ℝ) ^ r)]
    have hmeas_eq : loebMeasure n hn k (M ∩ W ⁻¹' Set.Iio ((a : ℝ) / (2 : ℝ) ^ r)) =
        loebMeasure n hn k (M ∩ Slt) := by
      refine le_antisymm (measure_mono hsub1) ?_
      calc loebMeasure n hn k (M ∩ Slt)
          ≤ loebMeasure n hn k ((M ∩ Slt) \ allOnesTail r) +
              loebMeasure n hn k (allOnesTail r) := by
            calc loebMeasure n hn k (M ∩ Slt)
                ≤ loebMeasure n hn k (((M ∩ Slt) \ allOnesTail r) ∪ allOnesTail r) :=
                  measure_mono fun x hx ↦ by
                    by_cases h : x ∈ allOnesTail r
                    · exact Or.inr h
                    · exact Or.inl ⟨hx, h⟩
              _ ≤ _ := measure_union_le _ _
        _ = loebMeasure n hn k ((M ∩ Slt) \ allOnesTail r) := by rw [hallOnes_zero r, add_zero]
        _ ≤ loebMeasure n hn k (M ∩ W ⁻¹' Set.Iio ((a : ℝ) / (2 : ℝ) ^ r)) := measure_mono hsub2
    rw [hmeas_eq]
    have hinter_eq : M ∩ Slt = ⋃ v ∈ goodV, (M ∩ cyl r v) := by
      ext x; simp [Slt]
    have hdisj : Set.PairwiseDisjoint (goodV : Set (Fin r → Bool)) (fun v ↦ M ∩ cyl r v) := by
      intro v₁ _ v₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      apply hne
      ext j
      have h1 := Set.mem_iInter.mp hx1.2 j
      have h2 := Set.mem_iInter.mp hx2.2 j
      cases hv1 : v₁ j <;> cases hv2 : v₂ j
      · rfl
      · simp only [hv1, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at h1
        simp only [hv2, ↓reduceIte] at h2
        exact (h1 h2).elim
      · simp only [hv1, ↓reduceIte] at h1
        simp only [hv2, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at h2
        exact (h2 h1).elim
      · rfl
    have hM_amb : MeasurableSet M :=
      hm2 M (hp2_gen ▸ MeasurableSpace.measurableSet_generateFrom hM)
    have hcyl_amb : ∀ v : Fin r → Bool, MeasurableSet (cyl r v) := fun v ↦
      MeasurableSet.iInter fun j ↦ by
        cases v j
        · exact (loebSub_le n k S _ (hbit_meas j.val)).compl
        · exact loebSub_le n k S _ (hbit_meas j.val)
    rw [hinter_eq, measure_biUnion_finset hdisj (fun v _ ↦ hM_amb.inter (hcyl_amb v))]
    calc ∑ v ∈ goodV, loebMeasure n hn k (M ∩ cyl r v)
        = ∑ _v ∈ goodV, (ENNReal.ofReal ((2⁻¹ : ℝ) ^ r) * loebMeasure n hn k M) :=
          Finset.sum_congr rfl fun v _ ↦ hcyl_indep M hM r v
      _ = (#goodV : ℝ≥0∞) * (ENNReal.ofReal ((2⁻¹ : ℝ) ^ r) * loebMeasure n hn k M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((a : ℝ) / (2 : ℝ) ^ r) * loebMeasure n hn k M := by
          rw [card_filter_prefixVal_lt r a ha, ← mul_assoc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg a), inv_pow, ← div_eq_mul_inv]
  have hIio_all : ∀ M ∈ p2, ∀ t : ℝ,
      loebMeasure n hn k (M ∩ W ⁻¹' Set.Iio t) =
        unitIntervalMeasure (Set.Iio t) * loebMeasure n hn k M := by
    intro M hM t
    by_cases ht0 : t ≤ 0
    · have h0 : unitIntervalMeasure (Set.Iio t) = 0 := by
        rw [unitIntervalMeasure_Iio (ht0.trans zero_le_one), ENNReal.ofReal_of_nonpos ht0]
      rw [h0, zero_mul]
      have hemp : M ∩ W ⁻¹' Set.Iio t = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro _
        exact not_lt.mpr (ht0.trans (hW_bdd x).1)
      rw [hemp, measure_empty]
    · push Not at ht0
      by_cases ht1 : t ≤ 1
      · rw [unitIntervalMeasure_Iio ht1]
        have hreal : (loebMeasure n hn k).real (M ∩ W ⁻¹' Set.Iio t) =
            t * (loebMeasure n hn k).real M := by
          refine le_antisymm ?_ ?_
          · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
            let a : ℕ := min (2 ^ r) (⌊(2 : ℝ) ^ r * t⌋₊ + 1)
            have ha_le : a ≤ 2 ^ r := min_le_left _ _
            have ht_le_q : t ≤ (a : ℝ) / (2 : ℝ) ^ r := by
              have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
              rw [le_div_iff₀ hpos]
              by_cases hcap : ⌊(2 : ℝ) ^ r * t⌋₊ + 1 ≤ 2 ^ r
              · have ha_eq : a = ⌊(2 : ℝ) ^ r * t⌋₊ + 1 := min_eq_right hcap
                rw [ha_eq]
                push_cast
                rw [mul_comm]
                exact (Nat.lt_floor_add_one _).le
              · have ha_eq : a = 2 ^ r := min_eq_left (le_of_not_ge hcap)
                rw [ha_eq, Nat.cast_pow, Nat.cast_ofNat]
                nlinarith
            have hq_le : (a : ℝ) / (2 : ℝ) ^ r ≤ t + (2⁻¹ : ℝ) ^ r := by
              have ha_le2 : (a : ℝ) ≤ (⌊(2 : ℝ) ^ r * t⌋₊ : ℝ) + 1 := by
                have hnat : a ≤ ⌊(2 : ℝ) ^ r * t⌋₊ + 1 := min_le_right _ _
                exact_mod_cast hnat
              have hfl : (⌊(2 : ℝ) ^ r * t⌋₊ : ℝ) ≤ (2 : ℝ) ^ r * t := Nat.floor_le (by positivity)
              have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
              rw [div_le_iff₀ hpos, add_mul, inv_pow, inv_mul_cancel₀ hpos.ne']
              linarith
            have hmono := ENNReal.toReal_mono (measure_ne_top (loebMeasure n hn k) _)
              (measure_mono (Set.inter_subset_inter_right M
                (Set.preimage_mono (f := W) (Set.Iio_subset_Iio ht_le_q))))
            rw [hdyadic M hM r a ha_le, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (by positivity), ← Measure.real_def,
              ← Measure.real_def] at hmono
            have hM1 : (loebMeasure n hn k).real M ≤ 1 := by
              rw [Measure.real_def]
              have hle1 : loebMeasure n hn k M ≤ 1 :=
                (measure_mono (Set.subset_univ M)).trans_eq measure_univ
              simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1
            have hM0 : 0 ≤ (loebMeasure n hn k).real M := by
              rw [Measure.real_def]; exact ENNReal.toReal_nonneg
            nlinarith
          · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
            let a : ℕ := ⌊(2 : ℝ) ^ r * t⌋₊
            have ha_le : a ≤ 2 ^ r := by
              have h1 : (2 : ℝ) ^ r * t ≤ ((2 ^ r : ℕ) : ℝ) := by
                rw [Nat.cast_pow, Nat.cast_ofNat]
                nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity]
              exact Nat.floor_le_of_le h1
            have hq_le_t : (a : ℝ) / (2 : ℝ) ^ r ≤ t := by
              have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
              rw [div_le_iff₀ hpos]
              have := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ r * t)
              linarith
            have ht_le_q : t - (2⁻¹ : ℝ) ^ r ≤ (a : ℝ) / (2 : ℝ) ^ r := by
              have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
              rw [le_div_iff₀ hpos, sub_mul, inv_pow, inv_mul_cancel₀ hpos.ne']
              have := Nat.lt_floor_add_one ((2 : ℝ) ^ r * t)
              linarith
            have hmono := ENNReal.toReal_mono (measure_ne_top (loebMeasure n hn k) _)
              (measure_mono (Set.inter_subset_inter_right M
                (Set.preimage_mono (f := W) (Set.Iio_subset_Iio hq_le_t))))
            rw [hdyadic M hM r a ha_le, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (by positivity), ← Measure.real_def,
              ← Measure.real_def] at hmono
            have hM1 : (loebMeasure n hn k).real M ≤ 1 := by
              rw [Measure.real_def]
              have hle1 : loebMeasure n hn k M ≤ 1 :=
                (measure_mono (Set.subset_univ M)).trans_eq measure_univ
              simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1
            have hM0 : 0 ≤ (loebMeasure n hn k).real M := by
              rw [Measure.real_def]; exact ENNReal.toReal_nonneg
            nlinarith
        have htr : (loebMeasure n hn k (M ∩ W ⁻¹' Set.Iio t)).toReal =
            (ENNReal.ofReal t * loebMeasure n hn k M).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0.le,
            ← Measure.real_def, ← Measure.real_def]
          exact hreal
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp htr
      · push Not at ht1
        have hI1 : unitIntervalMeasure (Set.Iio t) = 1 := by
          have hle : unitIntervalMeasure (Set.Iio 1) ≤ unitIntervalMeasure (Set.Iio t) :=
            measure_mono (Set.Iio_subset_Iio ht1.le)
          rw [unitIntervalMeasure_Iio le_rfl, ENNReal.ofReal_one] at hle
          exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hle
        rw [hI1, one_mul]
        have hsub : M ⊆ W ⁻¹' Set.Iio t := fun x _ ↦ lt_of_le_of_lt (hW_bdd x).2 ht1
        rw [Set.inter_eq_left.mpr hsub]
  have hW_dist : (loebMeasure n hn k).map W = unitIntervalMeasure := by
    refine ext_of_generate_finite (Set.range Set.Iio)
      ((BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iio ℝ))
      isPiSystem_Iio ?_ ?_
    · rintro _ ⟨t, rfl⟩
      rw [Measure.map_apply hW_amb measurableSet_Iio]
      simpa [measure_univ] using hIio_all Set.univ hp2_univ t
    · rw [Measure.map_apply hW_amb MeasurableSet.univ, Set.preimage_univ,
        measure_univ, measure_univ]
  have hW_indep : Indep (MeasurableSpace.comap W inferInstance)
      (loebLower n k S ⊔ MeasurableSpace.generateFrom (Set.range 𝒞)) (loebMeasure n hn k) := by
    have hgenW : MeasurableSpace.comap W inferInstance =
        MeasurableSpace.generateFrom ((fun s ↦ W ⁻¹' s) '' Set.range Set.Iio) := by
      rw [← MeasurableSpace.comap_generateFrom, ← borel_eq_generateFrom_Iio ℝ,
        ← BorelSpace.measurable_eq (α := ℝ)]
    have hpiW : IsPiSystem ((fun s ↦ W ⁻¹' s) '' Set.range Set.Iio) :=
      isPiSystem_Iio.comap W
    refine IndepSets.indep (m1 := MeasurableSpace.comap W inferInstance)
      (m2 := loebLower n k S ⊔ MeasurableSpace.generateFrom (Set.range 𝒞))
      hW_amb.comap_le hm2 hpiW hp2_pi hgenW hp2_gen ?_
    rw [IndepSets_iff]
    rintro _ M ⟨_, ⟨t, rfl⟩, rfl⟩ hM
    rw [Set.inter_comm, hIio_all M hM t, ← hW_dist, Measure.map_apply hW_amb measurableSet_Iio]
  exact ⟨W, hW_meas, hW_dist, hW_indep⟩

/-! ### Main existence theorem for independent uniform noise on Loeb spaces -/

/-- **Independent Uniform Noise on Loeb Ultraproduct Spaces**: whenever `n m → ∞` and `S` is a
nonempty coordinate set, for any countable family `𝒞` of internal sets on `S` there exists a
`loebSub n k S`-measurable random variable `W : LoebSpace n k → ℝ` distributed according to
`unitIntervalMeasure` and independent of
`loebLower n k S ⊔ MeasurableSpace.generateFrom (Set.range 𝒞)`. -/
theorem exists_indep_uniform_loeb {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty)
    (𝒞 : ℕ → Set (LoebSpace n k)) (h𝒞 : ∀ j, 𝒞 j ∈ internalAlgebra n k S) :
    ∃ W : LoebSpace n k → ℝ,
      Measurable[loebSub n k S] W ∧
      (loebMeasure n hn k).map W = unitIntervalMeasure ∧
      Indep (MeasurableSpace.comap W inferInstance)
        (loebLower n k S ⊔ MeasurableSpace.generateFrom (Set.range 𝒞))
        (loebMeasure n hn k) := by
  classical
  choose C hC using fun j ↦ mem_internalAlgebra_iff.mp (h𝒞 j)
  let cand : ℕ → Finset ℕ := fun m ↦
    (Finset.range (m + 1)).filter fun d ↦ noiseThresh #S d ≤ n m
  let dOf : ℕ → ℕ := fun m ↦
    if h : (cand m).Nonempty then (cand m).max' h else 0
  have hdOf_grow : ∀ d : ℕ, ∀ᶠ m in atTop,
      d ≤ dOf m ∧ noiseThresh #S (dOf m) ≤ n m := fun d ↦ by
    have hev : ∀ᶠ m in atTop, noiseThresh #S d ≤ n m :=
      hgrow.eventually (Filter.eventually_ge_atTop (noiseThresh #S d))
    filter_upwards [hev, Filter.eventually_ge_atTop d] with m hm hmd
    have hd_mem : d ∈ cand m :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmd), hm⟩
    have hne : (cand m).Nonempty := ⟨d, hd_mem⟩
    have hmax_mem := Finset.max'_mem (cand m) hne
    refine ⟨?_, ?_⟩
    · simp only [dOf, hne, ↓reduceDIte]
      exact Finset.le_max' (cand m) d hd_mem
    · simp only [dOf, hne, ↓reduceDIte]
      exact (Finset.mem_filter.mp hmax_mem).2
  have hχ_ex : ∀ m : ℕ, ∃ χ : (S → Fin (n m)) → Fin (dOf m) → Bool,
      noiseThresh #S (dOf m) ≤ n m →
      ∀ (v : Fin (dOf m) → Bool) (I : Finset (Fin (dOf m)))
        (B : ∀ T : S.ssubsets, Finset (T.val → Fin (n m))),
        let A : Finset (S → Fin (n m)) := Finset.univ.filter fun u ↦
          (∀ T : S.ssubsets,
            (fun i : T.val ↦ u ⟨i.val,
                (Finset.mem_ssubsets.mp T.property).subset i.property⟩) ∈ B T) ∧
          (∀ j ∈ I, u ∈ C j.val m)
        |(#(A.filter fun u ↦ χ u = v) : ℝ) - (2⁻¹ : ℝ) ^ (dOf m) * (#A : ℝ)| <
          (1 / (((dOf m : ℝ) + 1) * (2 : ℝ) ^ (dOf m))) * (n m : ℝ) ^ #S := fun m ↦ by
    by_cases hthr : noiseThresh #S (dOf m) ≤ n m
    · obtain ⟨χ, hχ⟩ := exists_good_coloring hS (hn m) hthr (fun j : Fin (dOf m) ↦ C j.val m)
      exact ⟨χ, fun _ ↦ hχ⟩
    · exact ⟨fun _ _ ↦ false, fun h ↦ (hthr h).elim⟩
  choose χ hχ using hχ_ex
  let bitFin : ℕ → ∀ m, Finset (S → Fin (n m)) := fun j m ↦
    if h : j < dOf m then Finset.univ.filter fun u ↦ χ m u ⟨j, h⟩ = true else ∅
  let bitSet : ℕ → Set (LoebSpace n k) := fun j ↦ internalSet S (bitFin j)
  have hbit_meas : ∀ j, MeasurableSet[loebSub n k S] (bitSet j) := fun j ↦
    measurableSet_loebSub_internalSet S (bitFin j)
  let cyl : ∀ r : ℕ, (Fin r → Bool) → Set (LoebSpace n k) := fun r v ↦
    ⋂ j : Fin r, if v j then bitSet j.val else (bitSet j.val)ᶜ
  have hcyl_int : ∀ (r : ℕ) (v : Fin r → Bool),
      cyl r v = internalSet S (fun m ↦
        if h : r ≤ dOf m then
          Finset.univ.filter fun u ↦ ∀ j : Fin r, χ m u ⟨j.val, lt_of_lt_of_le j.isLt h⟩ = v j
        else ∅) := fun r v ↦ by
    have hstep : ∀ j : Fin r,
        (if v j then bitSet j.val else (bitSet j.val)ᶜ) =
          internalSet S (fun m ↦ if v j then bitFin j.val m else (bitFin j.val m)ᶜ) := fun j ↦ by
      cases v j <;> simp [bitSet]
    have heq1 : cyl r v = ⋂ j ∈ (Finset.univ : Finset (Fin r)),
        internalSet S (fun m ↦ if v j then bitFin j.val m else (bitFin j.val m)ᶜ) := by
      dsimp only [cyl]
      ext x
      simp only [Set.mem_iInter, Finset.mem_univ, true_implies]
      refine forall_congr' fun j ↦ ?_
      rw [hstep j]
    rw [heq1, internalSet_biInter, internalSet_eq_iff hn]
    filter_upwards [freeUltrafilter_le_atTop (hdOf_grow r)] with m ⟨hrd, _⟩
    ext u
    simp only [hrd, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun j ↦ ?_
    have hj : j.val < dOf m := lt_of_lt_of_le j.isLt hrd
    cases hv : v j
    · simp [bitFin, hj]
    · simp [bitFin, hj]
  let p2 : Set (Set (LoebSpace n k)) :=
    {M | ∃ (B : (T : S.ssubsets) → ∀ m, Finset (T.val → Fin (n m))) (I : Finset ℕ),
      M = (⋂ T : S.ssubsets, internalSet T.val (B T)) ∩ (⋂ j ∈ I, 𝒞 j)}
  have hp2_pi : IsPiSystem p2 := by
    rintro _ ⟨B₁, I₁, rfl⟩ _ ⟨B₂, I₂, rfl⟩ _
    refine ⟨fun T m ↦ B₁ T m ∩ B₂ T m, I₁ ∪ I₂, ?_⟩
    simp_rw [← internalSet_inter]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
    refine ⟨fun ⟨⟨hB1, hI1⟩, ⟨hB2, hI2⟩⟩ ↦ ⟨fun T ↦ ⟨hB1 T, hB2 T⟩, fun j hj ↦ ?_⟩,
      fun ⟨hB, hI⟩ ↦ ⟨⟨fun T ↦ (hB T).1, fun j hj ↦ hI j (Or.inl hj)⟩,
        ⟨fun T ↦ (hB T).2, fun j hj ↦ hI j (Or.inr hj)⟩⟩⟩
    rcases hj with h1 | h2
    · exact hI1 j h1
    · exact hI2 j h2
  have hp2_univ : (Set.univ : Set (LoebSpace n k)) ∈ p2 := by
    refine ⟨fun _ _ ↦ Finset.univ, ∅, ?_⟩
    ext x; simp
  have hp2_gen : loebLower n k S ⊔ MeasurableSpace.generateFrom (Set.range 𝒞) =
      MeasurableSpace.generateFrom p2 := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · rw [loebLower_eq]
        refine iSup₂_le fun T₀ hT₀ ↦ ?_
        rw [loebSub_eq]
        refine MeasurableSpace.generateFrom_le fun E hE ↦ ?_
        rcases mem_internalAlgebra_iff.mp hE with ⟨D, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ?_
        refine ⟨fun T ↦ if h : T.val = T₀ then h ▸ D else fun _ ↦ Finset.univ, ∅, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.notMem_empty, IsEmpty.forall_iff,
          implies_true, and_true]
        refine ⟨fun hx T ↦ ?_, fun hx ↦ by simpa using hx ⟨T₀, hT₀⟩⟩
        by_cases hT : T.val = T₀
        · rcases T with ⟨T1, hT1⟩; dsimp only at hT; subst hT; simpa using hx
        · simp [hT]
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨j₀, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ⟨fun _ _ ↦ Finset.univ, {j₀}, ?_⟩
        ext x; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨B, I, rfl⟩
      refine MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.iInter fun T ↦ ?_
        have hle : loebSub n k T.val ≤
            loebLower n k S ⊔ MeasurableSpace.generateFrom (Set.range 𝒞) :=
          (loebSub_le_loebLower (Finset.mem_ssubsets.mp T.property)).trans le_sup_left
        exact hle _ (measurableSet_loebSub_internalSet T.val (B T))
      · refine MeasurableSet.biInter (Finset.countable_toSet I) fun j _ ↦ ?_
        exact (le_sup_right : MeasurableSpace.generateFrom (Set.range 𝒞) ≤ _) _
          (MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩)
  have hcyl_indep : ∀ M ∈ p2, ∀ (r : ℕ) (v : Fin r → Bool),
      loebMeasure n hn k (M ∩ cyl r v) =
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ r) * loebMeasure n hn k M := by
    rintro _ ⟨B, I, rfl⟩ r v
    let Mset := (⋂ T : S.ssubsets, internalSet T.val (B T)) ∩ (⋂ j ∈ I, 𝒞 j)
    let Mfin : ∀ m, Finset (S → Fin (n m)) := fun m ↦ Finset.univ.filter fun u ↦
      (∀ T : S.ssubsets,
        (fun i : T.val ↦ u ⟨i.val,
            (Finset.mem_ssubsets.mp T.property).subset i.property⟩) ∈ B T m) ∧
      (∀ j ∈ I, u ∈ C j m)
    have hM_int : Mset = internalSet S Mfin := by
      obtain ⟨D₁, hD₁_eq, hD₁_mem⟩ :=
        biInter_internalSet_eq_sub (Finset.univ : Finset S.ssubsets) S (fun T ↦ T.val)
          (fun T _ ↦ (Finset.mem_ssubsets.mp T.property).subset) B
      have hB_eq : (⋂ T : S.ssubsets, internalSet T.val (B T)) = internalSet S D₁ := by
        simpa using hD₁_eq
      have hI_eq : (⋂ j ∈ I, 𝒞 j) =
          internalSet S (fun m ↦ Finset.univ.filter fun u ↦ ∀ j ∈ I, u ∈ C j m) := by
        simp_rw [hC]
        rw [internalSet_biInter]
      dsimp only [Mset]
      rw [hB_eq, hI_eq, internalSet_inter]
      congr 1
      ext m u
      simp only [Finset.mem_inter, hD₁_mem, Finset.mem_univ, forall_const, Finset.mem_filter,
        true_and, Mfin]
    let d₀ : ℕ := max r (I.sup id + 1)
    let cylFin : ∀ m, Finset (S → Fin (n m)) := fun m ↦
      if h : r ≤ dOf m then
        Finset.univ.filter fun u ↦ ∀ j : Fin r, χ m u ⟨j.val, lt_of_lt_of_le j.isLt h⟩ = v j
      else ∅
    have hreal_eq : (loebMeasure n hn k).real (Mset ∩ cyl r v) =
        (2⁻¹ : ℝ) ^ r * (loebMeasure n hn k).real Mset := by
      rw [hM_int, hcyl_int r v, internalSet_inter, loebMeasure_real_internalSet,
        loebMeasure_real_internalSet]
      have hdiff_le : ∀ᶠ m in (freeUltrafilter : Filter ℕ),
          |(#(Mfin m ∩ cylFin m) : ℝ) / (n m : ℝ) ^ #S -
            (2⁻¹ : ℝ) ^ r * ((#(Mfin m) : ℝ) / (n m : ℝ) ^ #S)| ≤
            1 / ((dOf m : ℝ) + 1) := by
        filter_upwards [freeUltrafilter_le_atTop (hdOf_grow d₀)] with m ⟨hd₀, hthr⟩
        have hrd : r ≤ dOf m := (le_max_left _ _).trans hd₀
        have hI_lt : ∀ j ∈ I, j < dOf m := fun j hj ↦
          lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
            ((le_max_right _ _).trans hd₀)
        let I' : Finset (Fin (dOf m)) :=
          Finset.univ.filter fun j : Fin (dOf m) ↦ j.val ∈ I
        have hMfin_eq : Mfin m = Finset.univ.filter fun u : S → Fin (n m) ↦
            (∀ T : S.ssubsets,
              (fun i : T.val ↦ u ⟨i.val,
                  (Finset.mem_ssubsets.mp T.property).subset i.property⟩) ∈ B T m) ∧
            (∀ j ∈ I', u ∈ C j.val m) := by
          ext u
          simp only [Mfin, Finset.mem_filter, Finset.mem_univ, true_and, I']
          refine and_congr_right fun _ ↦ ⟨fun h j hj ↦ h j.val hj, fun h j hj ↦
            h ⟨j, hI_lt j hj⟩ hj⟩
        let Exts : Finset (Fin (dOf m) → Bool) :=
          Finset.univ.filter fun w ↦ ∀ j : Fin r, w ⟨j.val, lt_of_lt_of_le j.isLt hrd⟩ = v j
        have hExts_card : #Exts = 2 ^ (dOf m - r) := by
          let e : {w : Fin (dOf m) → Bool //
              ∀ j : Fin r, w ⟨j.val, lt_of_lt_of_le j.isLt hrd⟩ = v j} ≃
              (Fin (dOf m - r) → Bool) :=
            { toFun := fun w j ↦ w.val ⟨r + j.val, by omega⟩
              invFun := fun g ↦
                ⟨fun i ↦ if hi : i.val < r then v ⟨i.val, hi⟩ else g ⟨i.val - r, by omega⟩,
                  fun j ↦ by simp [j.isLt]⟩
              left_inv := fun ⟨w, hw⟩ ↦ by
                ext i
                by_cases hi : i.val < r
                · simpa [hi] using (hw ⟨i.val, hi⟩).symm
                · simp only [hi, ↓reduceDIte]
                  congr 1; ext; dsimp only; omega
              right_inv := fun g ↦ by
                ext j
                have hnot : ¬ (r + j.val < r) := by omega
                simp only [hnot, ↓reduceDIte]
                congr 1; ext; dsimp only; omega }
          have h1 : #Exts = Fintype.card
              {w : Fin (dOf m) → Bool //
                ∀ j : Fin r, w ⟨j.val, lt_of_lt_of_le j.isLt hrd⟩ = v j} := by
            rw [Fintype.card_subtype]
          rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        have hpart : Mfin m ∩ cylFin m =
            Exts.biUnion fun w ↦ (Mfin m).filter fun u ↦ χ m u = w := by
          ext u
          simp only [Finset.mem_inter, cylFin, hrd, ↓reduceDIte, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_biUnion, Exts]
          constructor
          · rintro ⟨huM, huc⟩
            exact ⟨χ m u, huc, huM, rfl⟩
          · rintro ⟨w, hw, huM, rfl⟩
            exact ⟨huM, hw⟩
        have hpw_disj : Set.PairwiseDisjoint (Exts : Set (Fin (dOf m) → Bool))
            (fun w ↦ (Mfin m).filter fun u ↦ χ m u = w) := by
          intro w₁ _ w₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro u h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hcard_sum : (#(Mfin m ∩ cylFin m) : ℝ) =
            ∑ w ∈ Exts, (#((Mfin m).filter fun u ↦ χ m u = w) : ℝ) := by
          rw [hpart, Finset.card_biUnion hpw_disj, Nat.cast_sum]
        have hpow_id : (#Exts : ℝ) * (2⁻¹ : ℝ) ^ (dOf m) = (2⁻¹ : ℝ) ^ r := by
          rw [hExts_card, Nat.cast_pow, Nat.cast_ofNat]
          have hsplit : (2⁻¹ : ℝ) ^ (dOf m) = (2⁻¹ : ℝ) ^ (dOf m - r) * (2⁻¹ : ℝ) ^ r := by
            rw [← pow_add, Nat.sub_add_cancel hrd]
          rw [hsplit, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
        have hsum_err : |(#(Mfin m ∩ cylFin m) : ℝ) - (2⁻¹ : ℝ) ^ r * (#(Mfin m) : ℝ)| ≤
            (1 / ((dOf m : ℝ) + 1)) * (n m : ℝ) ^ #S := by
          have hrew : (#(Mfin m ∩ cylFin m) : ℝ) - (2⁻¹ : ℝ) ^ r * (#(Mfin m) : ℝ) =
              ∑ w ∈ Exts, ((#((Mfin m).filter fun u ↦ χ m u = w) : ℝ) -
                (2⁻¹ : ℝ) ^ (dOf m) * (#(Mfin m) : ℝ)) := by
            rw [hcard_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
              hpow_id]
          rw [hrew]
          calc |∑ w ∈ Exts, ((#((Mfin m).filter fun u ↦ χ m u = w) : ℝ) -
                  (2⁻¹ : ℝ) ^ (dOf m) * (#(Mfin m) : ℝ))|
              ≤ ∑ w ∈ Exts, |(#((Mfin m).filter fun u ↦ χ m u = w) : ℝ) -
                  (2⁻¹ : ℝ) ^ (dOf m) * (#(Mfin m) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _w ∈ Exts, ((1 / (((dOf m : ℝ) + 1) * (2 : ℝ) ^ (dOf m))) *
                  (n m : ℝ) ^ #S) := by
                refine Finset.sum_le_sum fun w _ ↦ ?_
                have hgood := hχ m hthr w I' (fun T ↦ B T m)
                rw [← hMfin_eq] at hgood
                exact hgood.le
            _ = (#Exts : ℝ) * (2⁻¹ : ℝ) ^ (dOf m) *
                  ((1 / ((dOf m : ℝ) + 1)) * (n m : ℝ) ^ #S) := by
                rw [Finset.sum_const, nsmul_eq_mul, inv_pow, one_div, one_div, mul_inv]
                ring
            _ = (2⁻¹ : ℝ) ^ r * ((1 / ((dOf m : ℝ) + 1)) * (n m : ℝ) ^ #S) := by
                rw [hpow_id]
            _ ≤ 1 * ((1 / ((dOf m : ℝ) + 1)) * (n m : ℝ) ^ #S) := by
                have hle1 : (2⁻¹ : ℝ) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
                have hnn : 0 ≤ (1 / ((dOf m : ℝ) + 1)) * (n m : ℝ) ^ #S := by positivity
                nlinarith
            _ = (1 / ((dOf m : ℝ) + 1)) * (n m : ℝ) ^ #S := one_mul _
        have hpos : (0 : ℝ) < (n m : ℝ) ^ #S := by have := hn m; positivity
        rw [show (#(Mfin m ∩ cylFin m) : ℝ) / (n m : ℝ) ^ #S -
              (2⁻¹ : ℝ) ^ r * ((#(Mfin m) : ℝ) / (n m : ℝ) ^ #S) =
            ((#(Mfin m ∩ cylFin m) : ℝ) - (2⁻¹ : ℝ) ^ r * (#(Mfin m) : ℝ)) /
              (n m : ℝ) ^ #S by ring,
          abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        exact hsum_err
      have hdOf_tend : Tendsto (fun m ↦ (1 : ℝ) / ((dOf m : ℝ) + 1))
          (freeUltrafilter : Filter ℕ) (𝓝 0) := by
        have htop : Tendsto (fun m ↦ (1 : ℝ) / ((dOf m : ℝ) + 1)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hdOf_grow N)
          refine ⟨M, fun m hm ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
          have hle : (N : ℝ) + 1 ≤ (dOf m : ℝ) + 1 :=
            by exact_mod_cast Nat.succ_le_succ (hM m hm).1
          exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hle).trans_lt hN
        exact htop.mono_left freeUltrafilter_le_atTop
      have h1 := (tendsto_ultraLim_of_bdd (Eventually.of_forall fun m ↦
        density_mem_Icc (hn m) S (Mfin m ∩ cylFin m))).1
      have h2 := ((tendsto_ultraLim_of_bdd (Eventually.of_forall fun m ↦
        density_mem_Icc (hn m) S (Mfin m))).1).const_mul ((2⁻¹ : ℝ) ^ r)
      have hsub_tend : Tendsto (fun m ↦ (#(Mfin m ∩ cylFin m) : ℝ) / (n m : ℝ) ^ #S -
          (2⁻¹ : ℝ) ^ r * ((#(Mfin m) : ℝ) / (n m : ℝ) ^ #S)) (freeUltrafilter : Filter ℕ)
          (𝓝 0) :=
        squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hdiff_le) hdOf_tend
      have hsub_eq := tendsto_nhds_unique (h1.sub h2) hsub_tend
      linarith
    have htr : (loebMeasure n hn k (Mset ∩ cyl r v)).toReal =
        (ENNReal.ofReal ((2⁻¹ : ℝ) ^ r) * loebMeasure n hn k Mset).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ← Measure.real_def, ← Measure.real_def]
      exact hreal_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp htr
  have h𝒞_amb : ∀ j, MeasurableSet (𝒞 j) := fun j ↦ by
    rw [hC j]
    exact loebSub_le n k S _ (measurableSet_loebSub_internalSet S (C j))
  exact binaryExpansion_indep_of_cyl_indep hn S 𝒞 h𝒞_amb p2 hp2_pi hp2_univ hp2_gen
    bitSet hbit_meas hcyl_indep

end UniformHypergraphon
