module

public import PaperLib.Probability.KacRiceOneDim.SecondMoment

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Kac–Rice Factorial Second-Moment and Variance Formulas

Reusable foundations under standard Lean axioms for the global factorial second-moment and variance
one-dimensional Kac–Rice theorems for centered `C²` Gaussian processes on compact intervals,
publicly re-exporting `PaperLib.Probability.KacRiceOneDim.SecondMoment` (and transitively
`PaperLib.Probability.KacRiceOneDim.FirstMoment`):
1. **Unconditional Tonelli factorial second moment (`lintegral_ncard_zeroSet_mul_sub_one_Icc_eq`)**:
   via monotone dyadic off-diagonal exhaustion combining deterministic zero-pair stabilization with
   Step A (`lintegral_ncard_zeroSet_mul_Icc_disjoint_eq`), valid without assuming prior
   integrability of `kacRiceDensity2`.
2. **`L²` integrability, Bochner factorial second moment, and variance**:
   under `IntegrableOn (Function.uncurry (kacRiceDensity2 r)) (Set.Icc a b ×ˢ Set.Icc a b) volume`,
   establishes `MemLp ... 2 P` (`memLp_two_ncard_zeroSet_Icc`), the iterated-integral factorial
   second-moment formula (`integral_ncard_zeroSet_sq_sub_Icc_eq`), and the Kac–Rice variance
   formula (`variance_ncard_zeroSet_Icc_eq`).
3. **4D random cubic polynomial witness (`exists_variance_ncard_zeroSet_cubic_witness`)**:
   concrete `[Nontrivial]` Gaussian polynomial witness `Y t ω = ω₀ + ω₁ t + ω₂ t² + ω₃ t³` on
   `[0, 1]` satisfying every 1-jet, 2-jet `PosDef`, and `IntegrableOn` hypothesis.

## Main declarations

- `ProbabilityTheory`: `lintegral_ncard_zeroSet_mul_sub_one_Icc_eq`, `memLp_two_ncard_zeroSet_Icc`,
  `integral_ncard_zeroSet_sq_sub_Icc_eq`, `variance_ncard_zeroSet_Icc_eq`,
  `exists_variance_ncard_zeroSet_cubic_witness`

## References

* Louis Gass, *Variance of the number of zeros of dependent Gaussian trigonometric polynomials*,
  arXiv:2103.08002 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix Polynomial

namespace ProbabilityTheory

/-! ### Step B: Monotone Dyadic Off-Diagonal Exhaustion -/

private def dyadicSep (j k : ℕ) : Prop := j + 2 ≤ k ∨ k + 2 ≤ j

private instance instDecidableDyadicSep (j k : ℕ) : Decidable (dyadicSep j k) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def dyadicSubZeroCount (a b : ℝ) (p j : ℕ) (f : ℝ → ℝ) : ℕ :=
  Set.ncard {t ∈ Set.Icc (dyadicGridPoint a b p j) (dyadicGridPoint a b p (j + 1)) | f t = 0}

private def dyadicOffDiagPairs (a b : ℝ) (p : ℕ) (f : ℝ → ℝ) : ℕ :=
  ∑ j ∈ Finset.range (2 ^ p), ∑ k ∈ Finset.range (2 ^ p),
    if dyadicSep j k then dyadicSubZeroCount a b p j f * dyadicSubZeroCount a b p k f else 0

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ m ∈ Finset.range (2 * n), g m = ∑ j ∈ Finset.range n, (g (2 * j) + g (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

private lemma dyadicSubZeroCount_split {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hZ_fin : {t ∈ Set.Icc a b | f t = 0}.Finite)
    (hgrid : ∀ p k, k ≤ 2 ^ p → f (dyadicGridPoint a b p k) ≠ 0) (p : ℕ) {j : ℕ}
    (hj : j < 2 ^ p) :
    dyadicSubZeroCount a b p j f =
      dyadicSubZeroCount a b (p + 1) (2 * j) f + dyadicSubZeroCount a b (p + 1) (2 * j + 1) f := by
  let t₀ := dyadicGridPoint a b (p + 1) (2 * j)
  let t₁ := dyadicGridPoint a b (p + 1) (2 * j + 1)
  let t₂ := dyadicGridPoint a b (p + 1) (2 * j + 1 + 1)
  have ht₀ : t₀ = dyadicGridPoint a b p j := dyadicGridPoint_succ_two_mul a b p j
  have ht₂ : t₂ = dyadicGridPoint a b p (j + 1) := by
    change dyadicGridPoint a b (p + 1) (2 * j + 1 + 1) = _
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
    exact dyadicGridPoint_succ_two_mul a b p (j + 1)
  have ht₀₁ : t₀ ≤ t₁ := (dyadicGridPoint_strictMono hab (p + 1) (by omega)).le
  have ht₁₂ : t₁ ≤ t₂ := (dyadicGridPoint_strictMono hab (p + 1) (by omega)).le
  let S₀ := {t ∈ Set.Icc t₀ t₁ | f t = 0}
  let S₁ := {t ∈ Set.Icc t₁ t₂ | f t = 0}
  have hS₀_fin : S₀.Finite := hZ_fin.subset fun t ht ↦ ⟨⟨(dyadicGridPoint_mem_Icc hab.le (p + 1)
    (by omega)).1.trans ht.1.1, ht.1.2.trans (dyadicGridPoint_mem_Icc hab.le (p + 1)
      (by omega)).2⟩, ht.2⟩
  have hS₁_fin : S₁.Finite := hZ_fin.subset fun t ht ↦ ⟨⟨(dyadicGridPoint_mem_Icc hab.le (p + 1)
    (by omega)).1.trans ht.1.1, ht.1.2.trans (dyadicGridPoint_mem_Icc hab.le (p + 1)
      (by omega)).2⟩, ht.2⟩
  have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.2 fun t ht0 ht1 ↦ by
    have heq : dyadicGridPoint a b (p + 1) (2 * j + 1) = t := by linarith [ht0.1.2, ht1.1.1]
    exact hgrid (p + 1) (2 * j + 1) (by omega) (by rw [heq]; exact ht0.2)
  have hunion : {t ∈ Set.Icc (dyadicGridPoint a b p j) (dyadicGridPoint a b p (j + 1)) | f t = 0} =
      S₀ ∪ S₁ := by
    rw [← ht₀, ← ht₂, ← Set.Icc_union_Icc_eq_Icc ht₀₁ ht₁₂]
    ext t; simp [S₀, S₁, or_and_right]
  dsimp only [dyadicSubZeroCount]
  rw [hunion, Set.ncard_union_eq hdisj hS₀_fin hS₁_fin]

private lemma dyadicOffDiagPairs_mono {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hndz : ∀ t ∈ Set.Icc a b, f t = 0 → deriv f t ≠ 0)
    (hgrid : ∀ p k, k ≤ 2 ^ p → f (dyadicGridPoint a b p k) ≠ 0) :
    Monotone (fun p ↦ dyadicOffDiagPairs a b p f) := by
  have hZ_fin : {t ∈ Set.Icc a b | f t = 0}.Finite :=
    finite_zeroSet_of_no_double_zero hf_cont hndz
  refine monotone_nat_of_le_succ fun p ↦ ?_
  dsimp only [dyadicOffDiagPairs]
  rw [show 2 ^ (p + 1) = 2 * 2 ^ p by ring, sum_range_two_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_lt := Finset.mem_range.1 hj
  have h1 := dyadicSubZeroCount_split hab hZ_fin hgrid p hj_lt
  rw [← Finset.sum_add_distrib, sum_range_two_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_lt := Finset.mem_range.1 hk
  have h2 := dyadicSubZeroCount_split hab hZ_fin hgrid p hk_lt
  by_cases hsep : dyadicSep j k
  · have hs00 : dyadicSep (2 * j) (2 * k) := by dsimp [dyadicSep] at hsep ⊢; omega
    have hs01 : dyadicSep (2 * j) (2 * k + 1) := by dsimp [dyadicSep] at hsep ⊢; omega
    have hs10 : dyadicSep (2 * j + 1) (2 * k) := by dsimp [dyadicSep] at hsep ⊢; omega
    have hs11 : dyadicSep (2 * j + 1) (2 * k + 1) := by dsimp [dyadicSep] at hsep ⊢; omega
    simp only [hsep, hs00, hs01, hs10, hs11, ↓reduceIte, h1, h2]
    linarith
  · simp only [hsep, ↓reduceIte]; exact Nat.zero_le _

private lemma sum_dyadicSubZeroCount_eq {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hZ_fin : {t ∈ Set.Icc a b | f t = 0}.Finite)
    (hgrid : ∀ p k, k ≤ 2 ^ p → f (dyadicGridPoint a b p k) ≠ 0) (p : ℕ) :
    ∑ j ∈ Finset.range (2 ^ p), dyadicSubZeroCount a b p j f =
      Set.ncard {t ∈ Set.Icc a b | f t = 0} := by
  induction p with
  | zero =>
    rw [pow_zero, Finset.sum_range_one, dyadicSubZeroCount, dyadicGridPoint_zero,
      show (0 : ℕ) + 1 = 2 ^ 0 from rfl, dyadicGridPoint_pow_two]
  | succ p ih =>
    rw [show 2 ^ (p + 1) = 2 * 2 ^ p by ring, sum_range_two_mul, ← ih]
    exact Finset.sum_congr rfl fun j hj ↦
      (dyadicSubZeroCount_split hab hZ_fin hgrid p (Finset.mem_range.1 hj)).symm

private lemma eventually_dyadicOffDiagPairs_eq {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hndz : ∀ t ∈ Set.Icc a b, f t = 0 → deriv f t ≠ 0)
    (hgrid : ∀ p k, k ≤ 2 ^ p → f (dyadicGridPoint a b p k) ≠ 0) :
    ∃ p₀, ∀ p ≥ p₀, dyadicOffDiagPairs a b p f =
      Set.ncard {t ∈ Set.Icc a b | f t = 0} *
        (Set.ncard {t ∈ Set.Icc a b | f t = 0} - 1) := by
  let Z := {t ∈ Set.Icc a b | f t = 0}
  have hZ_fin : Z.Finite := finite_zeroSet_of_no_double_zero hf_cont hndz
  let S := hZ_fin.toFinset
  let T := ((S ×ˢ S).filter fun x ↦ x.1 ≠ x.2).image fun x ↦ |x.1 - x.2|
  by_cases hT : T.Nonempty
  · let δ_sep : ℝ := T.min' hT
    have hδ_pos : 0 < δ_sep := (Finset.lt_min'_iff T _).2 fun d hd ↦ by
      rcases Finset.mem_image.1 hd with ⟨⟨u, v⟩, huv, rfl⟩
      exact abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 huv).2)
    have hsep_z : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → δ_sep ≤ |u - v| := fun u hu v hv huv ↦
      Finset.min'_le T |u - v| (Finset.mem_image.2 ⟨(u, v),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hZ_fin.mem_toFinset.2 hu,
          hZ_fin.mem_toFinset.2 hv⟩, huv⟩, rfl⟩)
    obtain ⟨p₀, hp₀⟩ := exists_pow_lt_of_lt_one
      (div_pos (div_pos hδ_pos (by norm_num : (0 : ℝ) < 3)) (sub_pos.2 hab))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨p₀, fun p hp ↦ ?_⟩
    let step := (b - a) / (2 ^ p : ℝ)
    have hstep_lt : step < δ_sep / 3 := by
      have hba : 0 < b - a := sub_pos.2 hab
      have hpow : (2 ^ p₀ : ℝ) ≤ (2 ^ p : ℝ) :=
        by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hp
      have hle := div_le_div_of_nonneg_left hba.le (by positivity : (0 : ℝ) < 2 ^ p₀) hpow
      have hm := (mul_lt_mul_of_pos_left hp₀ hba).trans_eq (mul_div_cancel₀ (δ_sep / 3) hba.ne')
      exact hle.trans_lt (by simpa [one_div_pow, div_eq_mul_inv] using hm)
    have hle_one : ∀ j < 2 ^ p, dyadicSubZeroCount a b p j f ≤ 1 := fun j hj ↦ by
      by_contra hgt
      obtain ⟨⟨u, hu, v, hv, huv⟩, _⟩ :=
        Set.one_lt_ncard_iff_nontrivial_and_finite.1 (Nat.lt_of_not_ge hgt)
      have huZ : u ∈ Z := ⟨Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab.le p (by omega)).1
        (dyadicGridPoint_mem_Icc hab.le p (by omega)).2 hu.1, hu.2⟩
      have hvZ : v ∈ Z := ⟨Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab.le p (by omega)).1
        (dyadicGridPoint_mem_Icc hab.le p (by omega)).2 hv.1, hv.2⟩
      have hdist : |u - v| ≤ step := abs_le.2
        ⟨by linarith [hu.1.1, hv.1.2, dyadicGridPoint_sub a b p j],
         by linarith [hu.1.2, hv.1.1, dyadicGridPoint_sub a b p j]⟩
      linarith [hsep_z u huZ v hvZ huv]
    have hadj_zero : ∀ j < 2 ^ p, ∀ k < 2 ^ p, j ≠ k → ¬ dyadicSep j k →
        dyadicSubZeroCount a b p j f * dyadicSubZeroCount a b p k f = 0 := by
      intro j hj k hk hne hnot
      by_contra hmul_ne
      obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (mul_ne_zero_iff.1 hmul_ne).1
      obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (mul_ne_zero_iff.1 hmul_ne).2
      have huZ : u ∈ Z := ⟨Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab.le p (by omega)).1
        (dyadicGridPoint_mem_Icc hab.le p (by omega)).2 hu.1, hu.2⟩
      have hvZ : v ∈ Z := ⟨Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab.le p (by omega)).1
        (dyadicGridPoint_mem_Icc hab.le p (by omega)).2 hv.1, hv.2⟩
      have huv_ne : u ≠ v := fun heq ↦ by
        subst heq
        rcases (by dsimp [dyadicSep] at hnot; omega : k = j + 1 ∨ j = k + 1) with rfl | rfl
        · have hpt : dyadicGridPoint a b p (j + 1) = u := by linarith [hu.1.2, hv.1.1]
          exact hgrid p (j + 1) (by omega) (by rw [hpt]; exact hu.2)
        · have hpt : dyadicGridPoint a b p (k + 1) = u := by linarith [hv.1.2, hu.1.1]
          exact hgrid p (k + 1) (by omega) (by rw [hpt]; exact hu.2)
      have hdist : |u - v| ≤ 2 * step := by
        dsimp only [step]
        have hstep_pos : 0 < (b - a) / (2 ^ p : ℝ) := div_pos (sub_pos.2 hab) (by positivity)
        rcases (by dsimp [dyadicSep] at hnot; omega : k = j + 1 ∨ j = k + 1) with rfl | rfl
        · exact abs_le.2
            ⟨by linarith [hu.1.1, hv.1.2, dyadicGridPoint_sub a b p j,
                dyadicGridPoint_sub a b p (j + 1)],
             by linarith [hu.1.2, hv.1.1, hstep_pos]⟩
        · exact abs_le.2
            ⟨by linarith [hu.1.1, hv.1.2, hstep_pos],
             by linarith [hu.1.2, hv.1.1, dyadicGridPoint_sub a b p k,
                dyadicGridPoint_sub a b p (k + 1)]⟩
      linarith [hsep_z u huZ v hvZ huv_ne]
    have hsq : Set.ncard Z * Set.ncard Z = Set.ncard Z + dyadicOffDiagPairs a b p f := by
      rw [← sum_dyadicSubZeroCount_eq hab hZ_fin hgrid p, Finset.sum_mul_sum, dyadicOffDiagPairs]
      have hrow : ∀ j ∈ Finset.range (2 ^ p),
          ∑ k ∈ Finset.range (2 ^ p),
              dyadicSubZeroCount a b p j f * dyadicSubZeroCount a b p k f =
            dyadicSubZeroCount a b p j f +
              ∑ k ∈ Finset.range (2 ^ p),
                if dyadicSep j k then dyadicSubZeroCount a b p j f * dyadicSubZeroCount a b p k f
                else 0 := fun j hj ↦ by
        have hj_lt := Finset.mem_range.1 hj
        have hdiag_j : dyadicSubZeroCount a b p j f * dyadicSubZeroCount a b p j f =
            dyadicSubZeroCount a b p j f := by
          have := hle_one j hj_lt; interval_cases dyadicSubZeroCount a b p j f <;> rfl
        rw [← Finset.add_sum_erase _ _ hj, hdiag_j]
        congr 1
        rw [← Finset.add_sum_erase (Finset.range (2 ^ p)) _ hj]
        have hns_jj : ¬ dyadicSep j j := by dsimp [dyadicSep]; omega
        simp only [hns_jj, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_ne := (Finset.mem_erase.1 hk).1
        have hk_lt := Finset.mem_range.1 (Finset.mem_erase.1 hk).2
        by_cases hs : dyadicSep j k
        · simp [hs]
        · simp [hs, hadj_zero j hj_lt k hk_lt hk_ne.symm hs]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
    have hmul_sub : Set.ncard Z * (Set.ncard Z - 1) + Set.ncard Z = Set.ncard Z * Set.ncard Z := by
      cases Set.ncard Z with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    dsimp only [Z] at hsq hmul_sub
    linarith
  · refine ⟨0, fun p _ ↦ ?_⟩
    have hZ_le_one : Set.ncard Z ≤ 1 := by
      by_contra hgt
      obtain ⟨⟨u, hu, v, hv, huv⟩, _⟩ :=
        Set.one_lt_ncard_iff_nontrivial_and_finite.1 (Nat.lt_of_not_ge hgt)
      exact hT ⟨|u - v|, Finset.mem_image.2 ⟨(u, v),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hZ_fin.mem_toFinset.2 hu,
          hZ_fin.mem_toFinset.2 hv⟩, huv⟩, rfl⟩⟩
    have hrhs : Set.ncard Z * (Set.ncard Z - 1) = 0 := by
      interval_cases Set.ncard Z <;> rfl
    dsimp only [Z] at hrhs
    rw [hrhs, dyadicOffDiagPairs]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    by_cases hs : dyadicSep j k
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hs h]
      by_contra hmul_ne
      obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (mul_ne_zero_iff.1 hmul_ne).1
      obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (mul_ne_zero_iff.1 hmul_ne).2
      have huZ : u ∈ Z := ⟨Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab.le p
        (by linarith [Finset.mem_range.1 hj])).1 (dyadicGridPoint_mem_Icc hab.le p
        (by linarith [Finset.mem_range.1 hj])).2 hu.1, hu.2⟩
      have hvZ : v ∈ Z := ⟨Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab.le p
        (by linarith [Finset.mem_range.1 hk])).1 (dyadicGridPoint_mem_Icc hab.le p
        (by linarith [Finset.mem_range.1 hk])).2 hv.1, hv.2⟩
      have huv_ne : u ≠ v := by
        rcases hs with hjk | hkj
        · have hlt := dyadicGridPoint_strictMono hab p (show j + 1 < k by omega)
          linarith [hu.1.2, hv.1.1]
        · have hlt := dyadicGridPoint_strictMono hab p (show k + 1 < j by omega)
          linarith [hv.1.2, hu.1.1]
      exact hT ⟨|u - v|, Finset.mem_image.2 ⟨(u, v),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hZ_fin.mem_toFinset.2 huZ,
          hZ_fin.mem_toFinset.2 hvZ⟩, huv_ne⟩, rfl⟩⟩
    · simp [hs]

private def dyadicOffDiagIdx (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 ^ p) ×ˢ Finset.range (2 ^ p)).filter fun x ↦ dyadicSep x.1 x.2

private def dyadicRectIoc (a b : ℝ) (p : ℕ) (x : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Set.Ioc (dyadicGridPoint a b p x.1) (dyadicGridPoint a b p (x.1 + 1)) ×ˢ
    Set.Ioc (dyadicGridPoint a b p x.2) (dyadicGridPoint a b p (x.2 + 1))

private def dyadicOffDiagUnion (a b : ℝ) (p : ℕ) : Set (ℝ × ℝ) :=
  ⋃ x ∈ dyadicOffDiagIdx p, dyadicRectIoc a b p x

private lemma dyadicOffDiagUnion_props {a b : ℝ} (hab : a < b) :
    (∀ p, MeasurableSet (dyadicOffDiagUnion a b p)) ∧
      Monotone (dyadicOffDiagUnion a b) ∧
      (⋃ p : ℕ, dyadicOffDiagUnion a b p) = (Set.Ioc a b ×ˢ Set.Ioc a b) \ {x | x.1 = x.2} := by
  have hmeas : ∀ p, MeasurableSet (dyadicOffDiagUnion a b p) := fun p ↦
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc
  have h1d_split : ∀ p k, Set.Ioc (dyadicGridPoint a b p k) (dyadicGridPoint a b p (k + 1)) =
      Set.Ioc (dyadicGridPoint a b (p + 1) (2 * k)) (dyadicGridPoint a b (p + 1) (2 * k + 1)) ∪
        Set.Ioc (dyadicGridPoint a b (p + 1) (2 * k + 1))
          (dyadicGridPoint a b (p + 1) (2 * k + 1 + 1)) := fun p k ↦ by
    have h0 := dyadicGridPoint_succ_two_mul a b p k
    have h2 : dyadicGridPoint a b (p + 1) (2 * k + 1 + 1) = dyadicGridPoint a b p (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      exact dyadicGridPoint_succ_two_mul a b p (k + 1)
    rw [← h0, ← h2]
    exact (Set.Ioc_union_Ioc_eq_Ioc (dyadicGridPoint_strictMono hab (p + 1) (by omega)).le
      (dyadicGridPoint_strictMono hab (p + 1) (by omega)).le).symm
  have hmono : Monotone (dyadicOffDiagUnion a b) := monotone_nat_of_le_succ fun p y hy ↦ by
    rcases Set.mem_iUnion₂.1 hy with ⟨⟨j, k⟩, hjk, hs, ht⟩
    have hj_lt : j < 2 ^ p :=
      Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjk).1).1
    have hk_lt : k < 2 ^ p :=
      Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjk).1).2
    have hsep : dyadicSep j k := (Finset.mem_filter.1 hjk).2
    dsimp only [dyadicRectIoc] at hs ht
    rw [h1d_split p j] at hs; rw [h1d_split p k] at ht
    rcases hs with hs0 | hs1 <;> rcases ht with ht0 | ht1
    · exact Set.mem_iUnion₂.2 ⟨(2 * j, 2 * k), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (by rw [pow_succ]; omega),
         Finset.mem_range.2 (by rw [pow_succ]; omega)⟩,
        by dsimp [dyadicSep] at hsep ⊢; omega⟩, hs0, ht0⟩
    · exact Set.mem_iUnion₂.2 ⟨(2 * j, 2 * k + 1), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (by rw [pow_succ]; omega),
         Finset.mem_range.2 (by rw [pow_succ]; omega)⟩,
        by dsimp [dyadicSep] at hsep ⊢; omega⟩, hs0, ht1⟩
    · exact Set.mem_iUnion₂.2 ⟨(2 * j + 1, 2 * k), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (by rw [pow_succ]; omega),
         Finset.mem_range.2 (by rw [pow_succ]; omega)⟩,
        by dsimp [dyadicSep] at hsep ⊢; omega⟩, hs1, ht0⟩
    · exact Set.mem_iUnion₂.2 ⟨(2 * j + 1, 2 * k + 1), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (by rw [pow_succ]; omega),
         Finset.mem_range.2 (by rw [pow_succ]; omega)⟩,
        by dsimp [dyadicSep] at hsep ⊢; omega⟩, hs1, ht1⟩
  refine ⟨hmeas, hmono, Set.Subset.antisymm ?_ ?_⟩
  · refine Set.iUnion_subset fun p ↦ Set.iUnion₂_subset fun ⟨j, k⟩ hjk y ⟨hs, ht⟩ ↦ ?_
    have hj_lt : j < 2 ^ p :=
      Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjk).1).1
    have hk_lt : k < 2 ^ p :=
      Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjk).1).2
    have hsep : dyadicSep j k := (Finset.mem_filter.1 hjk).2
    refine ⟨⟨⟨lt_of_le_of_lt (dyadicGridPoint_mem_Icc hab.le p (by omega)).1 hs.1,
      hs.2.trans (dyadicGridPoint_mem_Icc hab.le p (by omega)).2⟩,
      ⟨lt_of_le_of_lt (dyadicGridPoint_mem_Icc hab.le p (by omega)).1 ht.1,
      ht.2.trans (dyadicGridPoint_mem_Icc hab.le p (by omega)).2⟩⟩, fun hst ↦ ?_⟩
    change y.1 = y.2 at hst
    rcases hsep with hjk2 | hkj2
    · have hlt := (dyadicGridPoint_strictMono hab p).monotone (show j + 1 ≤ k by omega)
      linarith [hs.2, ht.1]
    · have hlt := (dyadicGridPoint_strictMono hab p).monotone (show k + 1 ≤ j by omega)
      linarith [ht.2, hs.1]
  · rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hne⟩
    change s ≠ t at hne
    have hdiff_pos : 0 < |s - t| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
    obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (div_pos hdiff_pos (sub_pos.2 hab))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hstep_lt : (b - a) / (2 ^ p : ℝ) < |s - t| / 2 := by
      have hba : 0 < b - a := sub_pos.2 hab
      simpa [one_div_pow, div_eq_mul_inv] using
        (mul_lt_mul_of_pos_left hp hba).trans_eq (mul_div_cancel₀ (|s - t| / 2) hba.ne')
    have h1d_cov : ∀ u ∈ Set.Ioc a b, ∃ j < 2 ^ p,
        u ∈ Set.Ioc (dyadicGridPoint a b p j) (dyadicGridPoint a b p (j + 1)) := fun u hu ↦ by
      have hcov : ∀ n : ℕ, u ∈ Set.Ioc (dyadicGridPoint a b p 0) (dyadicGridPoint a b p n) →
          ∃ j < n, u ∈ Set.Ioc (dyadicGridPoint a b p j) (dyadicGridPoint a b p (j + 1)) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [← Set.Ioc_union_Ioc_eq_Ioc
            ((dyadicGridPoint_strictMono hab p).monotone (Nat.zero_le n))
            (dyadicGridPoint_strictMono hab p (Nat.lt_succ_self n)).le]
          rintro (h1 | h2)
          · obtain ⟨j, hj, hju⟩ := ih h1; exact ⟨j, Nat.lt_succ_of_lt hj, hju⟩
          · exact ⟨n, Nat.lt_succ_self n, h2⟩
      exact hcov (2 ^ p) (by rwa [dyadicGridPoint_zero, dyadicGridPoint_pow_two])
    obtain ⟨j, hj, hs_j⟩ := h1d_cov s hs
    obtain ⟨k, hk, ht_k⟩ := h1d_cov t ht
    have hsep : dyadicSep j k := by
      by_contra hnot
      have hjk_le : j ≤ k + 1 ∧ k ≤ j + 1 := by dsimp [dyadicSep] at hnot; omega
      have hle1 : dyadicGridPoint a b p j ≤ dyadicGridPoint a b p (k + 1) :=
        (dyadicGridPoint_strictMono hab p).monotone hjk_le.1
      have hle2 : dyadicGridPoint a b p k ≤ dyadicGridPoint a b p (j + 1) :=
        (dyadicGridPoint_strictMono hab p).monotone hjk_le.2
      have hbound : |s - t| ≤ 2 * ((b - a) / (2 ^ p : ℝ)) := abs_le.2
        ⟨by linarith [hs_j.1, ht_k.2, hle2, dyadicGridPoint_sub a b p j,
            dyadicGridPoint_sub a b p k],
         by linarith [hs_j.2, ht_k.1, hle1, dyadicGridPoint_sub a b p j,
            dyadicGridPoint_sub a b p k]⟩
      linarith
    exact Set.mem_iUnion.2 ⟨p, Set.mem_iUnion₂.2 ⟨(j, k),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hj, Finset.mem_range.2 hk⟩,
        hsep⟩, hs_j, ht_k⟩⟩

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℝ → Ω → ℝ}
  {r : ℝ → ℝ → ℝ} {U : Set ℝ}

private lemma lintegral_dyadicOffDiagPairs_eq {a b : ℝ} (hab_lt : a < b)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 2 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (p : ℕ) :
    ∫⁻ ω, (dyadicOffDiagPairs a b p (Y · ω) : ℝ≥0∞) ∂P =
      ∫⁻ x in dyadicOffDiagUnion a b p, ENNReal.ofReal (kacRiceDensity2 r x.1 x.2) := by
  have hab := hab_lt.le
  have hsub_meas : ∀ j < 2 ^ p, AEMeasurable (fun ω ↦ dyadicSubZeroCount a b p j (Y · ω)) P :=
    fun j hj ↦ aemeasurable_ncard_zeroSet_Icc
      (dyadicGridPoint_strictMono hab_lt p (Nat.lt_succ_self j)).le hY hmean hr hU
      ((Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab p (by omega)).1
        (dyadicGridPoint_mem_Icc hab p (by omega)).2).trans hab_U) hpath hcov_reg
      fun s hs ↦ hdet s (Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab p (by omega)).1
        (dyadicGridPoint_mem_Icc hab p (by omega)).2 hs)
  have hdisj_rect : Set.PairwiseDisjoint (↑(dyadicOffDiagIdx p) : Set (ℕ × ℕ))
      (dyadicRectIoc a b p) := by
    rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ hne
    change Disjoint (dyadicRectIoc a b p (j₁, k₁)) (dyadicRectIoc a b p (j₂, k₂))
    rw [dyadicRectIoc, dyadicRectIoc, Set.disjoint_prod]
    by_cases hj : j₁ = j₂
    · subst hj; right; rw [Set.disjoint_iff]; rintro t ⟨ht1, ht2⟩
      rcases lt_or_gt_of_ne (fun hk ↦ hne (Prod.ext rfl hk)) with hlt | hgt
      · linarith [ht1.2, ht2.1, (dyadicGridPoint_strictMono hab_lt p).monotone hlt]
      · linarith [ht2.2, ht1.1, (dyadicGridPoint_strictMono hab_lt p).monotone hgt]
    · left; rw [Set.disjoint_iff]; rintro s ⟨hs1, hs2⟩
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · linarith [hs1.2, hs2.1, (dyadicGridPoint_strictMono hab_lt p).monotone hlt]
      · linarith [hs2.2, hs1.1, (dyadicGridPoint_strictMono hab_lt p).monotone hgt]
  rw [dyadicOffDiagUnion, lintegral_biUnion_finset hdisj_rect
    (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc)]
  have hsum_A : ∫⁻ ω, (dyadicOffDiagPairs a b p (Y · ω) : ℝ≥0∞) ∂P =
      ∑ x ∈ dyadicOffDiagIdx p,
        ∫⁻ ω, ((dyadicSubZeroCount a b p x.1 (Y · ω) *
          dyadicSubZeroCount a b p x.2 (Y · ω) : ℕ) : ℝ≥0∞) ∂P := by
    have hpt : ∀ ω, (dyadicOffDiagPairs a b p (Y · ω) : ℝ≥0∞) = ∑ x ∈ dyadicOffDiagIdx p,
        ((dyadicSubZeroCount a b p x.1 (Y · ω) *
          dyadicSubZeroCount a b p x.2 (Y · ω) : ℕ) : ℝ≥0∞) := fun ω ↦ by
      simp only [dyadicOffDiagPairs, dyadicOffDiagIdx, Finset.sum_filter,
        Finset.sum_product, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hpt]
    exact lintegral_finsetSum' _ fun x hx ↦
      (by fun_prop : Measurable fun n : ℕ ↦ (n : ℝ≥0∞)).comp_aemeasurable
        ((hsub_meas x.1
          (Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1)).mul
         (hsub_meas x.2
          (Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).2)))
  rw [hsum_A]
  refine Finset.sum_congr rfl fun ⟨j, k⟩ hjk ↦ ?_
  have hj_lt : j < 2 ^ p :=
    Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjk).1).1
  have hk_lt : k < 2 ^ p :=
    Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjk).1).2
  have hsep : dyadicSep j k := (Finset.mem_filter.1 hjk).2
  have hdisj_Icc : Disjoint (Set.Icc (dyadicGridPoint a b p j) (dyadicGridPoint a b p (j + 1)))
      (Set.Icc (dyadicGridPoint a b p k) (dyadicGridPoint a b p (k + 1))) := by
    rw [Set.disjoint_iff]; rintro u ⟨hu1, hu2⟩
    rcases hsep with hjk2 | hkj2
    · have hlt := dyadicGridPoint_strictMono hab_lt p (show j + 1 < k by omega)
      linarith [hu1.2, hu2.1]
    · have hlt := dyadicGridPoint_strictMono hab_lt p (show k + 1 < j by omega)
      linarith [hu2.2, hu1.1]
  have hstepA := lintegral_ncard_zeroSet_mul_Icc_disjoint_eq
    (dyadicGridPoint_mem_Icc hab p (by omega)).1
    (dyadicGridPoint_strictMono hab_lt p (Nat.lt_succ_self j)).le
    (dyadicGridPoint_mem_Icc hab p (by omega)).2
    (dyadicGridPoint_mem_Icc hab p (by omega)).1
    (dyadicGridPoint_strictMono hab_lt p (Nat.lt_succ_self k)).le
    (dyadicGridPoint_mem_Icc hab p (by omega)).2
    hdisj_Icc hY hmean hr hU hab_U hpath hcov_reg hdet hpos
  have hrest_eq : (volume : Measure (ℝ × ℝ)).restrict (dyadicRectIoc a b p (j, k)) =
      volume.restrict (Set.Icc (dyadicGridPoint a b p j) (dyadicGridPoint a b p (j + 1)) ×ˢ
        Set.Icc (dyadicGridPoint a b p k) (dyadicGridPoint a b p (k + 1))) := by
    rw [dyadicRectIoc, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      restrict_Ioc_eq_restrict_Icc, restrict_Ioc_eq_restrict_Icc]
  rw [hrest_eq]
  simpa only [dyadicSubZeroCount] using hstepA

/-- **Step B (Unconditional factorial second-moment 1D Kac–Rice Tonelli identity)**: for a centered
`C²` Gaussian process `Y` on an open neighborhood `U ⊇ [a, b]` (`a ≤ b`) with nondegenerate 1-jets
`0 < det (kacCovPair r s)` on `[a, b]` and positive-definite 2-jets `(kacCovQuad r s t).PosDef` for
all `s ≠ t` in `[a, b]`, the `ℝ≥0∞` expectation of `Z(ω) * (Z(ω) - 1)` equals the Lebesgue integral
of `kacRiceDensity2 r` over `[a, b] ×ˢ [a, b]`, without assuming prior integrability of
`kacRiceDensity2`. -/
theorem lintegral_ncard_zeroSet_mul_sub_one_Icc_eq {a b : ℝ} (hab : a ≤ b)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 2 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    ∫⁻ ω, ((Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} *
        (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} - 1) : ℕ) : ℝ≥0∞) ∂P =
      ∫⁻ x in Set.Icc a b ×ˢ Set.Icc a b, ENNReal.ofReal (kacRiceDensity2 r x.1 x.2) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hae := ae_no_double_zero_and_ne_zero_countable_Icc le_rfl hY hmean hr hU hab_U hpath
      hcov_reg hdet (Set.countable_singleton a) (by simp)
    have hlhs : ∫⁻ ω, ((Set.ncard {t ∈ Set.Icc a a | Y t ω = 0} *
        (Set.ncard {t ∈ Set.Icc a a | Y t ω = 0} - 1) : ℕ) : ℝ≥0∞) ∂P = 0 := by
      rw [lintegral_congr_ae (hae.mono fun ω hω ↦ ?_), lintegral_zero]
      have hemp : {t ∈ Set.Icc a a | Y t ω = 0} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ hω.2 t (by simpa using ht.1) ht.2
      rw [hemp, Set.ncard_empty, zero_mul, Nat.cast_zero]
    have hvol0 : volume (Set.Icc a a ×ˢ Set.Icc a a : Set (ℝ × ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Set.Icc_self, Real.volume_singleton, zero_mul]
    rw [hlhs, Measure.restrict_eq_zero.2 hvol0, lintegral_zero_measure]
  let D : Set ℝ := ⋃ p : ℕ, (fun k ↦ dyadicGridPoint a b p k) '' {k | k ≤ 2 ^ p}
  have hD_cnt : D.Countable :=
    Set.countable_iUnion fun p ↦ ((Set.finite_le_nat (2 ^ p)).countable).image _
  have hD_sub : D ⊆ Set.Icc a b := Set.iUnion_subset fun p ↦ by
    rintro _ ⟨k, hk, rfl⟩; exact dyadicGridPoint_mem_Icc hab p hk
  have hae := ae_no_double_zero_and_ne_zero_countable_Icc hab hY hmean hr hU hab_U hpath
    hcov_reg hdet hD_cnt hD_sub
  let A_seq : ℕ → Ω → ℝ≥0∞ := fun p ω ↦ (dyadicOffDiagPairs a b p (Y · ω) : ℝ≥0∞)
  have hsub_meas : ∀ p, ∀ j < 2 ^ p, AEMeasurable (fun ω ↦ dyadicSubZeroCount a b p j (Y · ω)) P :=
    fun p j hj ↦ aemeasurable_ncard_zeroSet_Icc
      (dyadicGridPoint_strictMono hab_lt p (Nat.lt_succ_self j)).le hY hmean hr hU
      ((Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab p (by omega)).1
        (dyadicGridPoint_mem_Icc hab p (by omega)).2).trans hab_U) hpath hcov_reg
      fun s hs ↦ hdet s (Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab p (by omega)).1
        (dyadicGridPoint_mem_Icc hab p (by omega)).2 hs)
  have hA_meas : ∀ p, AEMeasurable (A_seq p) P := fun p ↦ by
    refine (by fun_prop : Measurable fun n : ℕ ↦ (n : ℝ≥0∞)).comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun j hj ↦ Finset.aemeasurable_fun_sum _ fun k hk ↦ ?_)
    by_cases hs : dyadicSep j k
    · simp only [hs, ↓reduceIte]
      exact (hsub_meas p j (Finset.mem_range.1 hj)).mul (hsub_meas p k (Finset.mem_range.1 hk))
    · simp only [hs, ↓reduceIte]; exact aemeasurable_const
  have hA_mono : ∀ᵐ ω ∂P, Monotone fun p ↦ A_seq p ω := hae.mono fun ω ⟨hndz, hgrid⟩ ↦
    fun p q hpq ↦ Nat.cast_le.2 (dyadicOffDiagPairs_mono hab_lt
      ((hpath ω).continuousOn.mono hab_U) hndz
      (fun m k hk ↦ hgrid _ (Set.mem_iUnion.2 ⟨m, k, hk, rfl⟩)) hpq)
  have hA_tend : ∀ᵐ ω ∂P, Tendsto (fun p ↦ A_seq p ω) atTop
      (𝓝 ((Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} *
        (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} - 1) : ℕ) : ℝ≥0∞)) :=
    hae.mono fun ω ⟨hndz, hgrid⟩ ↦ by
      obtain ⟨p₀, hp₀⟩ := eventually_dyadicOffDiagPairs_eq hab_lt
        ((hpath ω).continuousOn.mono hab_U) hndz
        (fun m k hk ↦ hgrid _ (Set.mem_iUnion.2 ⟨m, k, hk, rfl⟩))
      exact tendsto_const_nhds.congr'
        (eventually_atTop.2 ⟨p₀, fun p hp ↦ by simp [A_seq, hp₀ p hp]⟩)
  have hmct_lhs := lintegral_tendsto_of_tendsto_of_monotone hA_meas hA_mono hA_tend
  let g_enn : ℝ × ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (kacRiceDensity2 r x.1 x.2)
  obtain ⟨hU_meas, hU_mono, hU_eq⟩ := dyadicOffDiagUnion_props hab_lt
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  let K_box : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
  have hK_meas : MeasurableSet K_box := measurableSet_Icc.prod measurableSet_Icc
  have hg_aemeas : AEMeasurable g_enn (volume.restrict K_box) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aestronglyMeasurable_kacRiceDensity2_Icc hU hab_U hr_symm hcov_reg hpos).aemeasurable
  have hind_meas : ∀ p, AEMeasurable ((dyadicOffDiagUnion a b p).indicator g_enn) volume :=
    fun p ↦ by
    have hsub_K : dyadicOffDiagUnion a b p ⊆ K_box := by
      refine (Set.subset_iUnion (dyadicOffDiagUnion a b) p).trans ?_
      rw [hU_eq]
      exact Set.sdiff_subset.trans (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have h_eq : (dyadicOffDiagUnion a b p).indicator g_enn =
        K_box.indicator ((dyadicOffDiagUnion a b p).indicator g_enn) := by
      ext x
      by_cases hx : x ∈ dyadicOffDiagUnion a b p
      · rw [Set.indicator_of_mem (hsub_K hx)]
      · by_cases hK : x ∈ K_box
        · rw [Set.indicator_of_mem hK]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hK]
    rw [h_eq]
    exact (aemeasurable_indicator_iff hK_meas).2 (hg_aemeas.indicator (hU_meas p))
  have hind_mono : ∀ᵐ x ∂volume, Monotone fun p ↦ (dyadicOffDiagUnion a b p).indicator g_enn x :=
    Eventually.of_forall fun x _ _ hpq ↦
      Set.indicator_le_indicator_of_subset (hU_mono hpq) zero_le x
  have hind_tend : ∀ᵐ x ∂volume, Tendsto (fun p ↦ (dyadicOffDiagUnion a b p).indicator g_enn x)
      atTop (𝓝 ((⋃ p, dyadicOffDiagUnion a b p).indicator g_enn x)) :=
    Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ ⋃ p, dyadicOffDiagUnion a b p
      · rcases Set.mem_iUnion.1 hx with ⟨p₀, hp₀⟩
        rw [Set.indicator_of_mem hx]
        exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨p₀, fun p hp ↦
          (Set.indicator_of_mem (hU_mono hp hp₀) g_enn).symm⟩)
      · rw [Set.indicator_of_notMem hx]
        exact tendsto_const_nhds.congr fun p ↦
          (Set.indicator_of_notMem (fun hp ↦ hx (Set.mem_iUnion.2 ⟨p, hp⟩)) g_enn).symm
  have hmct_rhs := lintegral_tendsto_of_tendsto_of_monotone hind_meas hind_mono hind_tend
  simp_rw [lintegral_indicator (hU_meas _)] at hmct_rhs
  rw [lintegral_indicator (MeasurableSet.iUnion hU_meas)] at hmct_rhs
  have hunion_eq : ∫⁻ x in ⋃ p, dyadicOffDiagUnion a b p, g_enn x = ∫⁻ x in K_box, g_enn x := by
    rw [hU_eq]
    let Ioc_box : Set (ℝ × ℝ) := Set.Ioc a b ×ˢ Set.Ioc a b
    have hIoc_meas : MeasurableSet Ioc_box := measurableSet_Ioc.prod measurableSet_Ioc
    have hdiag_meas : MeasurableSet ({x : ℝ × ℝ | x.1 = x.2}) :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    rw [← lintegral_indicator (hIoc_meas.diff hdiag_meas)]
    have hpt : (Ioc_box \ {x : ℝ × ℝ | x.1 = x.2}).indicator g_enn =
        Ioc_box.indicator g_enn := by
      ext ⟨s, t⟩
      by_cases hst : s = t
      · subst hst
        have hnot : (s, s) ∉ Ioc_box \ {x : ℝ × ℝ | x.1 = x.2} := fun h ↦ h.2 rfl
        rw [Set.indicator_of_notMem hnot]
        by_cases hm : (s, s) ∈ Ioc_box
        · rw [Set.indicator_of_mem hm]; simp [g_enn]
        · rw [Set.indicator_of_notMem hm]
      · by_cases hm : (s, t) ∈ Ioc_box
        · have hmem_diff : (s, t) ∈ Ioc_box \ {x : ℝ × ℝ | x.1 = x.2} := ⟨hm, hst⟩
          rw [Set.indicator_of_mem hmem_diff, Set.indicator_of_mem hm]
        · have hnot_diff : (s, t) ∉ Ioc_box \ {x : ℝ × ℝ | x.1 = x.2} := fun h ↦ hm h.1
          rw [Set.indicator_of_notMem hnot_diff, Set.indicator_of_notMem hm]
    have hrest_box : (volume : Measure (ℝ × ℝ)).restrict Ioc_box = volume.restrict K_box := by
      dsimp only [Ioc_box, K_box]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
        restrict_Ioc_eq_restrict_Icc]
    rw [hpt, lintegral_indicator hIoc_meas, hrest_box]
  rw [hunion_eq] at hmct_rhs
  exact tendsto_nhds_unique hmct_lhs (hmct_rhs.congr fun p ↦
    (lintegral_dyadicOffDiagPairs_eq hab_lt hY hmean hr hU hab_U hpath hcov_reg hdet hpos p).symm)

/-! ### Bochner Second-Moment and Variance 1D Kac–Rice Formulas -/

private lemma nat_cast_sq_eq_mul_sub_one_add (n : ℕ) :
    (n : ℝ) ^ 2 = ((n * (n - 1) : ℕ) : ℝ) + (n : ℝ) := by
  cases n with
  | zero => simp
  | succ m => push_cast; ring

/-- **`L²` integrability of the zero count**: if in addition `kacRiceDensity2 r` is Lebesgue
integrable on `[a, b] ×ˢ [a, b]`, then `ω ↦ (Set.ncard {t ∈ [a, b] | Y t ω = 0} : ℝ)` belongs to
`MemLp ... 2 P`. -/
theorem memLp_two_ncard_zeroSet_Icc {a b : ℝ} (hab : a ≤ b) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 2 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (kacRiceDensity2 r))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    MemLp (fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ)) 2 P := by
  have hZ_meas : AEMeasurable (fun ω ↦ Set.ncard {t ∈ Set.Icc a b | Y t ω = 0}) P :=
    aemeasurable_ncard_zeroSet_Icc hab hY hmean hr hU hab_U hpath hcov_reg hdet
  have hZ_aesm : AEStronglyMeasurable
      (fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ)) P :=
    ((by fun_prop : Measurable fun n : ℕ ↦ (n : ℝ)).comp_aemeasurable hZ_meas).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hZ_aesm]
  have hZ1_int := integrable_ncard_zeroSet_Icc hab hY hmean hr hU hab_U hpath hcov_reg hdet
  have hZ2_int : Integrable (fun ω ↦ ((Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} *
      (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} - 1) : ℕ) : ℝ)) P := by
    refine ⟨((by fun_prop : Measurable fun n : ℕ ↦ ((n * (n - 1) : ℕ) : ℝ)).comp_aemeasurable
      hZ_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [show ∀ n : ℕ, ‖(n : ℝ)‖ₑ = (n : ℝ≥0∞) from fun _ ↦ by simp]
    rw [lintegral_ncard_zeroSet_mul_sub_one_Icc_eq hab hY hmean hr hU hab_U hpath hcov_reg hdet
      hpos]
    have hfin := hint₂.2
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    refine (lintegral_congr fun x ↦ ?_).trans_lt hfin
    exact (Real.eNorm_eq_ofReal (kacRiceDensity2_nonneg r x.1 x.2)).symm
  exact (hZ2_int.add hZ1_int).congr (Eventually.of_forall fun ω ↦
    (nat_cast_sq_eq_mul_sub_one_add _).symm)

/-- **Factorial second-moment 1D Kac–Rice theorem**: under `IntegrableOn` of `kacRiceDensity2 r` on
`[a, b] ×ˢ [a, b]`,
`∫ ω, (Z(ω)² - Z(ω)) ∂P = ∫ s in a..b, ∫ t in a..b, kacRiceDensity2 r s t`. -/
theorem integral_ncard_zeroSet_sq_sub_Icc_eq {a b : ℝ} (hab : a ≤ b) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 2 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (kacRiceDensity2 r))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    ∫ ω, ((Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ) ^ 2 -
        Set.ncard {t ∈ Set.Icc a b | Y t ω = 0}) ∂P =
      ∫ s in a..b, ∫ t in a..b, kacRiceDensity2 r s t := by
  let Z₂ : Ω → ℝ := fun ω ↦ ((Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} *
    (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} - 1) : ℕ) : ℝ)
  have hpt : ∀ ω, (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ) ^ 2 -
      Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} = Z₂ ω := fun ω ↦ by
    linarith [nat_cast_sq_eq_mul_sub_one_add (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0})]
  simp_rw [hpt]
  have hmem2 := memLp_two_ncard_zeroSet_Icc hab hY hmean hr hU hab_U hpath hcov_reg hdet hpos hint₂
  have hZ1_int := integrable_ncard_zeroSet_Icc hab hY hmean hr hU hab_U hpath hcov_reg hdet
  have hZ2_int : Integrable Z₂ P :=
    (((memLp_two_iff_integrable_sq hmem2.aestronglyMeasurable).1 hmem2).sub hZ1_int).congr
      (Eventually.of_forall hpt)
  have hofReal : ENNReal.ofReal (∫ ω, Z₂ ω ∂P) = ENNReal.ofReal
      (∫ x in Set.Icc a b ×ˢ Set.Icc a b, Function.uncurry (kacRiceDensity2 r) x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hZ2_int
        (Eventually.of_forall fun ω ↦ by dsimp only [Z₂]; exact Nat.cast_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint₂
        (Eventually.of_forall fun x : ℝ × ℝ ↦ kacRiceDensity2_nonneg r x.1 x.2)]
    dsimp only [Function.uncurry]
    rw [← lintegral_ncard_zeroSet_mul_sub_one_Icc_eq hab hY hmean hr hU hab_U hpath hcov_reg hdet
      hpos]
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_natCast _
  have hbox_eq : ∫ ω, Z₂ ω ∂P =
      ∫ x in Set.Icc a b ×ˢ Set.Icc a b, Function.uncurry (kacRiceDensity2 r) x := by
    have hc := congrArg ENNReal.toReal hofReal
    have hnn1 : 0 ≤ ∫ ω, Z₂ ω ∂P :=
      integral_nonneg fun ω ↦ by dsimp only [Z₂]; exact Nat.cast_nonneg _
    have hnn2 : 0 ≤ ∫ x in Set.Icc a b ×ˢ Set.Icc a b, Function.uncurry (kacRiceDensity2 r) x :=
      integral_nonneg fun x : ℝ × ℝ ↦ kacRiceDensity2_nonneg r x.1 x.2
    rwa [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] at hc
  rw [hbox_eq]
  have hmeas_prod : (volume : Measure (ℝ × ℝ)).restrict (Set.Icc a b ×ˢ Set.Icc a b) =
      (volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint_prod : Integrable (Function.uncurry (kacRiceDensity2 r))
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) := by
    rwa [IntegrableOn, hmeas_prod] at hint₂
  rw [hmeas_prod, integral_prod _ hint_prod]
  simp_rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc, Function.uncurry]

/-- **Variance 1D Kac–Rice theorem**: under `IntegrableOn` of `kacRiceDensity2 r` on
`[a, b] ×ˢ [a, b]`, the variance of the zero count on `[a, b]` equals
`(∫ s in a..b, ∫ t in a..b, (kacRiceDensity2 r s t - kacRiceDensity1 r s * kacRiceDensity1 r t)) +
  ∫ s in a..b, kacRiceDensity1 r s`. -/
theorem variance_ncard_zeroSet_Icc_eq {a b : ℝ} (hab : a ≤ b) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 2 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (kacRiceDensity2 r))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ); P] =
      (∫ s in a..b, ∫ t in a..b,
        (kacRiceDensity2 r s t - kacRiceDensity1 r s * kacRiceDensity1 r t)) +
      ∫ s in a..b, kacRiceDensity1 r s := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ)
  have hmem2 := memLp_two_ncard_zeroSet_Icc hab hY hmean hr hU hab_U hpath hcov_reg hdet hpos hint₂
  have hZ1_int : Integrable Z P :=
    integrable_ncard_zeroSet_Icc hab hY hmean hr hU hab_U hpath hcov_reg hdet
  have hZsq_int : Integrable (fun ω ↦ Z ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hmem2.aestronglyMeasurable).1 hmem2
  have hsub_int : Integrable (fun ω ↦ Z ω ^ 2 - Z ω) P := hZsq_int.sub hZ1_int
  have hsq_split : ∫ ω, Z ω ^ 2 ∂P = ∫ ω, (Z ω ^ 2 - Z ω) ∂P + ∫ ω, Z ω ∂P := by
    rw [← integral_add hsub_int hZ1_int]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
  rw [variance_eq_sub hmem2]
  change ∫ ω, Z ω ^ 2 ∂P - (∫ ω, Z ω ∂P) ^ 2 = _
  rw [hsq_split,
    integral_ncard_zeroSet_sq_sub_Icc_eq hab hY hmean hr hU hab_U hpath hcov_reg hdet hpos hint₂,
    integral_ncard_zeroSet_Icc_eq hab hY hmean hr hU hab_U hpath hcov_reg hdet]
  let μ_ab : Measure ℝ := volume.restrict (Set.Icc a b)
  have hmeas_prod : (volume : Measure (ℝ × ℝ)).restrict (Set.Icc a b ×ˢ Set.Icc a b) =
      μ_ab.prod μ_ab := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint_k2 : Integrable (Function.uncurry (kacRiceDensity2 r)) (μ_ab.prod μ_ab) := by
    rwa [IntegrableOn, hmeas_prod] at hint₂
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  have hr_pos : ∀ s ∈ Set.Icc a b, 0 < r s s := fun s hs ↦ by
    have hnn : 0 ≤ r s s := by rw [hr s s]; exact integral_nonneg fun _ ↦ mul_self_nonneg _
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hd := hdet s hs
    rw [det_kacCovPair, ← h0, zero_mul, zero_sub] at hd; linarith [sq_nonneg (r10 r s s)]
  have hint_k1 : Integrable (kacRiceDensity1 r) μ_ab :=
    (continuousOn_kacRiceDensity1 hU hab_U hr_symm hcov_reg hr_pos hdet).1.integrableOn_compact
      isCompact_Icc
  have hint_prod_k1 : Integrable (fun p : ℝ × ℝ ↦ kacRiceDensity1 r p.1 * kacRiceDensity1 r p.2)
      (μ_ab.prod μ_ab) := by
    simpa using hint_k1.smul_prod hint_k1
  simp_rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc]
  change (∫ s, ∫ t, kacRiceDensity2 r s t ∂μ_ab ∂μ_ab) + (∫ s, kacRiceDensity1 r s ∂μ_ab) -
      (∫ s, kacRiceDensity1 r s ∂μ_ab) ^ 2 =
    (∫ s, ∫ t, (kacRiceDensity2 r s t - kacRiceDensity1 r s * kacRiceDensity1 r t) ∂μ_ab ∂μ_ab) +
      ∫ s, kacRiceDensity1 r s ∂μ_ab
  have hprod_sq : (∫ s, kacRiceDensity1 r s ∂μ_ab) ^ 2 =
      ∫ s, ∫ t, kacRiceDensity1 r s * kacRiceDensity1 r t ∂μ_ab ∂μ_ab := by
    rw [sq, ← integral_prod_mul (μ := μ_ab) (ν := μ_ab), integral_prod _ hint_prod_k1]
  have hsub_iter := integral_integral_sub (μ := μ_ab) (ν := μ_ab)
    (f := Function.uncurry (kacRiceDensity2 r))
    (g := fun p : ℝ × ℝ ↦ kacRiceDensity1 r p.1 * kacRiceDensity1 r p.2) hint_k2 hint_prod_k1
  dsimp only [Function.uncurry] at hsub_iter
  linarith [hprod_sq, hsub_iter]

end Moments

/-! ### Non-Vacuity Witness: 4D Random Cubic Polynomial on `[0, 1]` -/

private def cubicCovKernel (s t : ℝ) : ℝ :=
  1 + s * t + (s * t) ^ 2 + (s * t) ^ 3

private lemma cubicCovKernel_jets :
    (∀ s, (kacCovPair cubicCovKernel s).det = 1 + 4 * s ^ 2 + 10 * s ^ 4 + 4 * s ^ 6 + s ^ 8) ∧
      (∀ s t : ℝ, s ≠ t → (kacCovQuad cubicCovKernel s t).PosDef) := by
  have hr01 : ∀ s t, r01 cubicCovKernel s t = s + 2 * s ^ 2 * t + 3 * s ^ 3 * t ^ 2 := fun s t ↦ by
    have hd : HasDerivAt (fun v ↦ 1 + s * v + (s * v) ^ 2 + (s * v) ^ 3)
        (s + 2 * s ^ 2 * t + 3 * s ^ 3 * t ^ 2) t := by
      have h1 : HasDerivAt (fun v : ℝ ↦ 1 + s * v) (0 + s * 1) t :=
        HasDerivAt.add (hasDerivAt_const t (1 : ℝ)) (HasDerivAt.const_mul s (hasDerivAt_id t))
      have h2 : HasDerivAt (fun v : ℝ ↦ s ^ 2 * v ^ 2) (s ^ 2 * (2 * t ^ (2 - 1))) t :=
        HasDerivAt.const_mul (s ^ 2) (hasDerivAt_pow 2 t)
      have h3 : HasDerivAt (fun v : ℝ ↦ s ^ 3 * v ^ 3) (s ^ 3 * (3 * t ^ (3 - 1))) t :=
        HasDerivAt.const_mul (s ^ 3) (hasDerivAt_pow 3 t)
      have hsum := HasDerivAt.add (HasDerivAt.add h1 h2) h3
      convert hsum using 1
      · ext v; simp only [Pi.add_apply]; ring
      · norm_num; ring
    rw [r01_def]; exact hd.deriv
  have hr10 : ∀ s t, r10 cubicCovKernel s t = t + 2 * s * t ^ 2 + 3 * s ^ 2 * t ^ 3 := fun s t ↦ by
    have heq : (fun u ↦ cubicCovKernel u t) = fun u ↦ cubicCovKernel t u := by
      ext u; dsimp [cubicCovKernel]; ring
    rw [r10_def, heq, ← r01_def, hr01]; ring
  have hr11 : ∀ s t, r11 cubicCovKernel s t = 1 + 4 * s * t + 9 * s ^ 2 * t ^ 2 := fun s t ↦ by
    have hd : HasDerivAt (fun u ↦ u + 2 * u ^ 2 * t + 3 * u ^ 3 * t ^ 2)
        (1 + 4 * s * t + 9 * s ^ 2 * t ^ 2) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u) 1 s := hasDerivAt_id s
      have h2 : HasDerivAt (fun u : ℝ ↦ (2 * t) * u ^ 2) ((2 * t) * (2 * s ^ (2 - 1))) s :=
        HasDerivAt.const_mul (2 * t) (hasDerivAt_pow 2 s)
      have h3 : HasDerivAt (fun u : ℝ ↦ (3 * t ^ 2) * u ^ 3)
          ((3 * t ^ 2) * (3 * s ^ (3 - 1))) s :=
        HasDerivAt.const_mul (3 * t ^ 2) (hasDerivAt_pow 3 s)
      have hsum := HasDerivAt.add (HasDerivAt.add h1 h2) h3
      convert hsum using 1
      · ext u; simp only [Pi.add_apply]; ring
      · norm_num; ring
    rw [r11_def]; simp_rw [← r01_def, hr01]; exact hd.deriv
  refine ⟨fun s ↦ by rw [det_kacCovPair, hr10, hr11]; dsimp [cubicCovKernel]; ring,
    fun s t hst ↦ ?_⟩
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 4) ℝ := Matrix.of fun α ↦
    match α with
    | Sum.inl 0 => ![1, s, s ^ 2, s ^ 3]
    | Sum.inl 1 => ![1, t, t ^ 2, t ^ 3]
    | Sum.inr 0 => ![0, 1, 2 * s, 3 * s ^ 2]
    | Sum.inr 1 => ![0, 1, 2 * t, 3 * t ^ 2]
  have hQ : kacCovQuad cubicCovKernel s t = A * Aᵀ := by
    ext α β
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    rcases α with i | i <;> rcases β with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [kacCovQuad_def, kacCovBlock11_def, kacCovBlock12_def, kacCovBlock22_def,
        A, cubicCovKernel, hr01, hr11] <;> ring
  rw [hQ]
  have hHerm : (A * Aᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  change 0 < v ⬝ᵥ (A * Aᵀ) *ᵥ v
  have hnorm : v ⬝ᵥ (A * Aᵀ) *ᵥ v = (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hnorm]
  have hu_ne : Aᵀ *ᵥ v ≠ 0 := fun hu0 ↦ hv <| by
    have htest : ∀ c : Fin 4 → ℝ, (A *ᵥ c) ⬝ᵥ v = 0 := fun c ↦ by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu0,
        zero_dotProduct]
    have hts : t - s ≠ 0 := sub_ne_zero.2 hst.symm
    have hr0 : v (Sum.inr 0) = 0 := by
      have h' : (t - s) ^ 2 * v (Sum.inr 0) =
          (A *ᵥ ![-s * t ^ 2, t ^ 2 + 2 * s * t, -(2 * t + s), 1]) ⬝ᵥ v := by
        simp only [A, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [htest] at h'
      exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hts)
    have hr1 : v (Sum.inr 1) = 0 := by
      have h' : (t - s) ^ 2 * v (Sum.inr 1) =
          (A *ᵥ ![-t * s ^ 2, s ^ 2 + 2 * t * s, -(2 * s + t), 1]) ⬝ᵥ v := by
        simp only [A, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [htest] at h'
      exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hts)
    have hl0 : v (Sum.inl 0) = 0 := by
      have h' : (s - t) * v (Sum.inl 0) = (A *ᵥ ![-t, 1, 0, 0]) ⬝ᵥ v := by
        simp only [A, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hr0, hr1]
        ring
      rw [htest] at h'
      exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hst)
    have hl1 : v (Sum.inl 1) = 0 := by
      have h' : (t - s) * v (Sum.inl 1) = (A *ᵥ ![-s, 1, 0, 0]) ⬝ᵥ v := by
        simp only [A, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hr0, hr1]
        ring
      rw [htest] at h'
      exact (mul_eq_zero.1 h').resolve_left hts
    ext (i | j)
    · fin_cases i
      · exact hl0
      · exact hl1
    · fin_cases j
      · exact hr0
      · exact hr1
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu_ne
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_self_pos.2 hk⟩

/-- Concrete `[Nontrivial]` non-vacuity witness for `variance_ncard_zeroSet_Icc_eq` and
`integral_ncard_zeroSet_sq_sub_Icc_eq`: the 4D centered Gaussian cubic polynomial
`Y t ω = ω₀ + ω₁ t + ω₂ t² + ω₃ t³` under `stdGaussian (EuclideanSpace ℝ (Fin 4))` on `[0, 1]`
satisfies all smoothness, 1-jet nondegeneracy, off-diagonal 2-jet positive-definiteness, and
`IntegrableOn` hypotheses, with strictly positive expected zero count on `[0, 1]`. -/
theorem exists_variance_ncard_zeroSet_cubic_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (Y : ℝ → Ω → ℝ)
      (r : ℝ → ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsGaussianProcess Y P ∧ (∀ t, ∫ ω, Y t ω ∂P = 0) ∧
        (∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (kacCovPair r s).det) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≠ t → (kacCovQuad r s t).PosDef) ∧
        IntegrableOn (Function.uncurry (kacRiceDensity2 r))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
        0 < (∫ ω, (Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 0} : ℝ) ∂P) ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 0} : ℝ); P] =
          (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
            (kacRiceDensity2 r s t - kacRiceDensity1 r s * kacRiceDensity1 r t)) +
          ∫ s in (0 : ℝ)..1, kacRiceDensity1 r s := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ WithLp.toLp 2 ![1, t, t ^ 2, t ^ 3]
  let Y : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ := fun t ω ↦ ⟪φ t, ω⟫
  obtain ⟨hgp, hmean, hinner⟩ := isGaussianProcess_inner_stdGaussian φ
  have hr : ∀ s t, cubicCovKernel s t =
      ∫ ω, Y s ω * Y t ω ∂stdGaussian (EuclideanSpace ℝ (Fin 4)) := fun s t ↦ by
    rw [← hinner s t]
    simp only [φ, PiLp.inner_apply, Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply,
      conj_trivial, cubicCovKernel]
    ring
  obtain ⟨hdet_eq, hpos⟩ := cubicCovKernel_jets
  have hdet : ∀ s, 0 < (kacCovPair cubicCovKernel s).det := fun s ↦ by
    rw [hdet_eq s]; positivity
  have hpath : ∀ ω : EuclideanSpace ℝ (Fin 4), ContDiffOn ℝ 2 (Y · ω) Set.univ := fun ω ↦ by
    have heq : (Y · ω) = fun t ↦ ω 0 + ω 1 * t + ω 2 * t ^ 2 + ω 3 * t ^ 3 := by
      ext t
      simp only [Y, φ, PiLp.inner_apply, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply,
        conj_trivial]
      exact (by ring : ω.ofLp 0 * 1 + ω.ofLp 1 * t + ω.ofLp 2 * t ^ 2 + ω.ofLp 3 * t ^ 3 =
        ω 0 + ω 1 * t + ω 2 * t ^ 2 + ω 3 * t ^ 3)
    rw [heq]; exact ContDiff.contDiffOn (by fun_prop)
  have hcov_reg : ContDiffOn ℝ 2 (Function.uncurry cubicCovKernel) (Set.univ ×ˢ Set.univ) := by
    have heq : Function.uncurry cubicCovKernel =
        fun p : ℝ × ℝ ↦ 1 + p.1 * p.2 + (p.1 * p.2) ^ 2 + (p.1 * p.2) ^ 3 := by
      ext ⟨s, t⟩; rfl
    rw [heq]; exact ContDiff.contDiffOn (by fun_prop)
  have hr_symm : ∀ s t, cubicCovKernel s t = cubicCovKernel t s := fun s t ↦ by
    dsimp [cubicCovKernel]; ring
  have hint₂ : IntegrableOn (Function.uncurry (kacRiceDensity2 cubicCovKernel))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume := by
    refine ⟨aestronglyMeasurable_kacRiceDensity2_Icc isOpen_univ (Set.subset_univ _) hr_symm
      hcov_reg (fun s _ t _ hst ↦ hpos s t hst), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have henorm : ∫⁻ x in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ‖Function.uncurry (kacRiceDensity2 cubicCovKernel) x‖ₑ =
        ∫⁻ x in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal (kacRiceDensity2 cubicCovKernel x.1 x.2) :=
      lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (kacRiceDensity2_nonneg cubicCovKernel x.1 x.2)
    rw [henorm, ← lintegral_ncard_zeroSet_mul_sub_one_Icc_eq zero_le_one hgp hmean hr isOpen_univ
      (Set.subset_univ _) hpath hcov_reg (fun s _ ↦ hdet s) (fun s _ t _ hst ↦ hpos s t hst)]
    have hae0 := ae_no_double_zero_and_ne_zero_countable_Icc zero_le_one hgp hmean hr isOpen_univ
      (Set.subset_univ _) hpath hcov_reg (fun s _ ↦ hdet s) (Set.countable_singleton 0) (by simp)
    have hae_le : ∀ᵐ ω ∂stdGaussian (EuclideanSpace ℝ (Fin 4)),
        ((Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 0} *
          (Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 0} - 1) : ℕ) : ℝ≥0∞) ≤ 6 :=
      hae0.mono fun ω ⟨_, h0⟩ ↦ by
        have hY0 : Y 0 ω ≠ 0 := h0 0 (Set.mem_singleton 0)
        let P_ω : ℝ[X] := Polynomial.C (ω 0) + Polynomial.C (ω 1) * Polynomial.X +
          Polynomial.C (ω 2) * Polynomial.X ^ 2 + Polynomial.C (ω 3) * Polynomial.X ^ 3
        have heval : ∀ t, Polynomial.eval t P_ω = Y t ω := fun t ↦ by
          simp only [P_ω, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, Y, φ, PiLp.inner_apply, Fin.sum_univ_four,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, RCLike.inner_apply, conj_trivial]
          exact (by ring : ω 0 + ω 1 * t + ω 2 * t ^ 2 + ω 3 * t ^ 3 =
            ω.ofLp 0 * 1 + ω.ofLp 1 * t + ω.ofLp 2 * t ^ 2 + ω.ofLp 3 * t ^ 3)
        have hP_ne : P_ω ≠ 0 := fun hp0 ↦ hY0 (by rw [← heval 0, hp0, Polynomial.eval_zero])
        have hdeg : P_ω.natDegree ≤ 3 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
            (Polynomial.natDegree_C_mul_X_pow_le (ω 3) 3))
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
            ((Polynomial.natDegree_C_mul_X_pow_le (ω 2) 2).trans (by norm_num)))
          exact (Polynomial.natDegree_add_le _ _).trans (max_le
            (by rw [Polynomial.natDegree_C]; norm_num)
            ((Polynomial.natDegree_C_mul_le (ω 1) Polynomial.X).trans
              (Polynomial.natDegree_X_le.trans (by norm_num))))
        have hsub_roots : {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 0} ⊆ (P_ω.roots.toFinset : Set ℝ) :=
          fun t ht ↦ Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP_ne).2
            (by rw [Polynomial.IsRoot.def, heval]; exact ht.2))
        have hncard_le : Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 0} ≤ 3 :=
          (Set.ncard_le_ncard hsub_roots P_ω.roots.toFinset.finite_toSet).trans
            (by rw [Set.ncard_coe_finset]
                exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P_ω).trans hdeg))
        have h6 : Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 0} *
            (Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 0} - 1) ≤ 6 := by
          interval_cases Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 0} <;> omega
        exact_mod_cast h6
    exact (lintegral_mono_ae hae_le).trans_lt (by simp)
  have hexp_pos : 0 < ∫ ω, (Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 0} : ℝ)
      ∂stdGaussian (EuclideanSpace ℝ (Fin 4)) := by
    rw [integral_ncard_zeroSet_Icc_eq zero_le_one hgp hmean hr isOpen_univ (Set.subset_univ _)
      hpath hcov_reg (fun s _ ↦ hdet s)]
    have hr_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < cubicCovKernel s s := fun s _ ↦ by
      have hss : cubicCovKernel s s = 1 + s ^ 2 + s ^ 4 + s ^ 6 := by dsimp [cubicCovKernel]; ring
      rw [hss]; positivity
    have hlo : ∀ s ∈ Set.Icc (0 : ℝ) 1, (4 * Real.pi)⁻¹ ≤ kacRiceDensity1 cubicCovKernel s :=
      fun s hs ↦ by
        rw [kacRiceDensity1_eq (hr_pos s hs) (hdet s)]
        have hd1 : 1 ≤ √((kacCovPair cubicCovKernel s).det) := by
          rw [Real.one_le_sqrt, hdet_eq s]
          have hnn : 0 ≤ 4 * s ^ 2 + 10 * s ^ 4 + 4 * s ^ 6 + s ^ 8 := by positivity
          linarith
        have hrs4 : cubicCovKernel s s ≤ 4 := by
          have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
          have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs.1 hs.2
          have hs6 : s ^ 6 ≤ 1 := pow_le_one₀ hs.1 hs.2
          have hss : cubicCovKernel s s = 1 + s ^ 2 + s ^ 4 + s ^ 6 := by
            dsimp [cubicCovKernel]; ring
          linarith
        calc (4 * Real.pi)⁻¹ = 1 / (Real.pi * 4) := by ring
          _ ≤ √((kacCovPair cubicCovKernel s).det) / (Real.pi * cubicCovKernel s s) :=
              div_le_div₀ (Real.sqrt_nonneg _) hd1 (mul_pos Real.pi_pos (hr_pos s hs))
                (mul_le_mul_of_nonneg_left hrs4 Real.pi_pos.le)
    have hcont := (continuousOn_kacRiceDensity1 isOpen_univ (Set.subset_univ _) hr_symm hcov_reg
      hr_pos (fun s _ ↦ hdet s)).1
    have hle_int := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      intervalIntegrable_const (hcont.intervalIntegrable_of_Icc zero_le_one) hlo
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle_int
    exact lt_of_lt_of_le (by positivity) hle_int
  exact ⟨EuclideanSpace ℝ (Fin 4), inferInstance, inferInstance,
    stdGaussian (EuclideanSpace ℝ (Fin 4)), Y, cubicCovKernel, inferInstance, hgp, hmean, hr,
    fun s _ ↦ hdet s, fun s _ t _ hst ↦ hpos s t hst, hint₂, hexp_pos,
    variance_ncard_zeroSet_Icc_eq zero_le_one hgp hmean hr isOpen_univ (Set.subset_univ _) hpath
      hcov_reg (fun s _ ↦ hdet s) (fun s _ t _ hst ↦ hpos s t hst) hint₂⟩

end ProbabilityTheory

end
