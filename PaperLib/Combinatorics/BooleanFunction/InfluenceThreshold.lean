module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import PaperLib.Probability.Percolation.PivotalRusso

import PaperLib.Combinatorics.BooleanFunction.FriedgutJunta
import PaperLib.Combinatorics.BooleanFunction.KklInequality
import PaperLib.Combinatorics.BooleanFunction.Poincare
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The BKKKL $p$-Biased Coordinate-Influence Inequality

Complete proof under standard Lean axioms of the Bourgain–Kahn–Kalai–Katznelson–Linial (BKKKL)
coordinate-influence inequality for arbitrary $p$-biased product measures on finite Boolean cubes
and finite-set families:

1. **Dyadic binary-slice lift and BKKKL inequality** (`BooleanFunction.pBiasedTotalInf_ge_bkkkl`):
   lifting dyadic $p = r / 2^K \in (0, 1/2]$ to uniform $K$-bit blocks reduces BKKKL to the uniform
   KKL inequality (`BooleanFunction.pBiasedTotalInf_ge_kkl_half` in `KklInequality`), bounding the
   lifted total influence by $(4 p + 2 p \log_2(1 / p))\,I_p(\mathcal{F}) \le 4\,I_p(\mathcal{F})$
   while preserving coordinate influence upper bounds ($2 p J \le J$). Polynomial continuity
   extends the bound to $(0, 1/2]$, complement duality $A \mapsto X \setminus A$ extends it to
   $[1/2, 1)$, and Dirac degeneration covers $p \in \{0, 1\}$, yielding for all $p \in [0, 1]$ and
   $J > 0$:
   $$I_p(\mathcal{F}) \ge \frac{1}{16}\,\mathrm{Var}_p(\mathcal{F})\,\log(1 / J).$$
2. **Bridge to `ProbabilityTheory.bernoulliHomMeasure` and `totalInfluence`**
   (`BooleanFunction.boolSupportFamily`,
   `BooleanFunction.bernoulliHomMeasure_real_eq_pBiasedMeasure`,
   `BooleanFunction.coordInfluence_const_eq_pBiasedCoordInf_of_isUpperSet`,
   `BooleanFunction.totalInfluence_const_eq_pBiasedTotalInf_of_isUpperSet`,
   `BooleanFunction.totalInfluence_const_ge_bkkkl_of_isUpperSet`,
   `BooleanFunction.totalInfluence_const_ge_bkkkl_max_of_isUpperSet`): transports BKKKL directly
   to monotone events under `ProbabilityTheory.bernoulliHomMeasure`.
3. **Non-vacuity witness** (`BooleanFunction.exists_bkkkl_witness_fin_two`): explicit $p = 1/3$
   2-bit disjunction witness with strictly positive variance and coordinate influences.

## Main declarations

- `BooleanFunction.pBiasedTotalInf_ge_bkkkl`: $p$-biased BKKKL inequality for all $p \in [0, 1]$
  with constant $1/16$.
- `BooleanFunction.boolSupportFamily`, `BooleanFunction.bernoulliHomMeasure_real_eq_pBiasedMeasure`,
  `BooleanFunction.coordInfluence_const_eq_pBiasedCoordInf_of_isUpperSet`,
  `BooleanFunction.totalInfluence_const_eq_pBiasedTotalInf_of_isUpperSet`: `Finset ι` / `ι → Bool`
  bridges.
- `BooleanFunction.totalInfluence_const_ge_bkkkl_of_isUpperSet`,
  `BooleanFunction.totalInfluence_const_ge_bkkkl_max_of_isUpperSet`: BKKKL for increasing events
  under `ProbabilityTheory.bernoulliHomMeasure`.
- `BooleanFunction.exists_bkkkl_witness_fin_two`: non-vacuity witness on `Fin 2`.

## References

* Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, *A min-max random game on a graph that is not
  a tree*, arXiv:2409.02660 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

/-! ### Dyadic Binary-Slice Lift and BKKKL Inequality -/

section BKKKL

private def binVal (K : ℕ) (S : Finset (Fin K)) : ℕ :=
  ∑ b : Fin K, if b ∈ S then 2 ^ b.val else 0

private lemma binVal_lt (K : ℕ) (S : Finset (Fin K)) : binVal K S < 2 ^ K := by
  have hSub : binVal K S ≤ ∑ b : Fin K, 2 ^ b.val :=
    Finset.sum_le_sum fun b _ ↦ by split_ifs; exacts [le_rfl, Nat.zero_le _]
  have hAll : ∀ m : ℕ, ∑ b : Fin m, 2 ^ b.val = 2 ^ m - 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc]
      rw [ih]
      have hPos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      rw [pow_succ']
      omega
  have hAllK := hAll K
  have hPos : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
  omega

private lemma binVal_inj (K : ℕ) : Function.Injective (binVal K) := by
  induction K with
  | zero => intro S₁ S₂ _; exact Subsingleton.elim S₁ S₂
  | succ n ih =>
    intro S₁ S₂ hEq
    let res : Finset (Fin (n + 1)) → Finset (Fin n) := fun S ↦
      Finset.univ.filter fun b : Fin n ↦ b.castSucc ∈ S
    have hSplit : ∀ S : Finset (Fin (n + 1)),
        binVal (n + 1) S = binVal n (res S) + if Fin.last n ∈ S then 2 ^ n else 0 := fun S ↦ by
      rw [binVal, Fin.sum_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc]
      congr 1
      rw [binVal]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [res]
    rw [hSplit S₁, hSplit S₂] at hEq
    have h1 := binVal_lt n (res S₁)
    have h2 := binVal_lt n (res S₂)
    have hLast : Fin.last n ∈ S₁ ↔ Fin.last n ∈ S₂ := by
      by_cases hL1 : Fin.last n ∈ S₁ <;> by_cases hL2 : Fin.last n ∈ S₂
      · exact ⟨fun _ ↦ hL2, fun _ ↦ hL1⟩
      · simp only [hL1, hL2, ↓reduceIte] at hEq; omega
      · simp only [hL1, hL2, ↓reduceIte] at hEq; omega
      · exact ⟨fun h ↦ absurd h hL1, fun h ↦ absurd h hL2⟩
    have hResEq : binVal n (res S₁) = binVal n (res S₂) := by
      by_cases hL1 : Fin.last n ∈ S₁
      · have hL2 := hLast.mp hL1
        simp only [hL1, hL2, ↓reduceIte] at hEq; omega
      · have hL2 := mt hLast.mpr hL1
        simp only [hL1, hL2, ↓reduceIte] at hEq; exact hEq
    have hRes := ih hResEq
    ext x
    induction x using Fin.lastCases with
    | last => exact hLast
    | cast b => simpa [res] using Finset.ext_iff.mp hRes b

private def binValEquiv (K : ℕ) : Finset (Fin K) ≃ Fin (2 ^ K) :=
  Equiv.ofBijective (fun S ↦ ⟨binVal K S, binVal_lt K S⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun S₁ S₂ h ↦
        binVal_inj K (by simpa [Fin.ext_iff] using h), by simp⟩)

private lemma card_binVal_lt {K r : ℕ} (hr : r ≤ 2 ^ K) :
    (Finset.univ.filter fun S : Finset (Fin K) ↦ binVal K S < r).card = r := by
  have hImg : (Finset.univ.filter fun S : Finset (Fin K) ↦ binVal K S < r).image
      (binValEquiv K) = Finset.univ.filter fun m : Fin (2 ^ K) ↦ m.val < r := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨S, hS, hEq⟩ ↦ hEq ▸ hS, fun hm ↦ ⟨(binValEquiv K).symm m, ?_, by simp⟩⟩
    have hApp : (binValEquiv K ((binValEquiv K).symm m)).val < r := by
      simpa using hm
    exact hApp
  rw [← Finset.card_image_of_injective _ (binValEquiv K).injective, hImg]
  have hMap : (Finset.univ.filter fun m : Fin (2 ^ K) ↦ m.val < r).image Fin.val =
      Finset.range r := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨m, hm, hk⟩ ↦ hk ▸ hm, fun hk ↦ ⟨⟨k, lt_of_lt_of_le hk hr⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hMap, Finset.card_range]

private lemma binVal_insert {K : ℕ} {b : Fin K} {S : Finset (Fin K)} (hb : b ∉ S) :
    binVal K (insert b S) = binVal K S + 2 ^ b.val := by
  simp only [binVal, Finset.mem_insert]
  rw [show (∑ c : Fin K, if c = b ∨ c ∈ S then 2 ^ c.val else 0) =
      ∑ c : Fin K, ((if c ∈ S then 2 ^ c.val else 0) + if c = b then 2 ^ c.val else 0) from
    Finset.sum_congr rfl fun c _ ↦ by
      by_cases hc : c = b
      · subst hc; simp [hb]
      · simp [hc],
    Finset.sum_add_distrib]
  simp

private def sliceFlipSet (K r : ℕ) (b : Fin K) : Finset (Finset (Fin K)) :=
  Finset.univ.filter fun S : Finset (Fin K) ↦
    (decide (binVal K (insert b S) < r)) ≠ (decide (binVal K (S.erase b) < r))

private lemma card_sliceFlipSet_le (K r : ℕ) (b : Fin K) :
    (sliceFlipSet K r b).card ≤ 2 * min r (2 ^ b.val) := by
  let A0 := (sliceFlipSet K r b).filter (b ∉ ·)
  let A1 := (sliceFlipSet K r b).filter (b ∈ ·)
  have hPart : sliceFlipSet K r b = A0 ∪ A1 := by
    ext S; simp [A0, A1]; tauto
  have hDisj : Disjoint A0 A1 := Finset.disjoint_left.mpr fun S h0 h1 ↦
    (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  have hCardEq : A1.card = A0.card := by
    refine Finset.card_bij (fun S _ ↦ S.erase b) (fun S hS ↦ ?_) (fun S₁ h₁ S₂ h₂ hEq ↦ ?_)
      (fun S hS ↦ ?_)
    · have hSf := (Finset.mem_filter.mp hS).1
      have hbS := (Finset.mem_filter.mp hS).2
      simp only [A0, Finset.mem_filter, sliceFlipSet, Finset.mem_univ, true_and] at hSf ⊢
      refine ⟨?_, Finset.notMem_erase b S⟩
      rw [Finset.insert_erase hbS, Finset.erase_idem]
      rwa [Finset.insert_eq_of_mem hbS] at hSf
    · exact Finset.insert_erase (Finset.mem_filter.mp h₁).2 ▸
        Finset.insert_erase (Finset.mem_filter.mp h₂).2 ▸ congrArg (insert b) hEq
    · have hSf := (Finset.mem_filter.mp hS).1
      have hbS := (Finset.mem_filter.mp hS).2
      refine ⟨insert b S, ?_, Finset.erase_insert hbS⟩
      simp only [A1, Finset.mem_filter, sliceFlipSet, Finset.mem_univ, true_and] at hSf ⊢
      refine ⟨?_, Finset.mem_insert_self b S⟩
      rw [Finset.insert_idem, Finset.erase_insert hbS]
      rwa [Finset.erase_eq_of_notMem hbS] at hSf
  have hA0Sub : A0 ⊆ Finset.univ.filter fun S : Finset (Fin K) ↦
      r ≤ binVal K S + 2 ^ b.val ∧ binVal K S < r := by
    intro S hS
    have hSf := (Finset.mem_filter.mp hS).1
    have hbS := (Finset.mem_filter.mp hS).2
    simp only [sliceFlipSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.erase_eq_of_notMem hbS, binVal_insert hbS] at hSf ⊢
    by_cases hbin : binVal K S < r
    · simp only [hbin, decide_true, ne_eq, decide_eq_true_eq] at hSf
      exact ⟨Nat.le_of_not_lt hSf, hbin⟩
    · simp only [hbin, decide_false, ne_eq, decide_eq_false_iff_not, not_not] at hSf
      exact absurd (lt_of_le_of_lt (Nat.le_add_right _ _) hSf) hbin
  have hImgSub1 : A0.image (binVal K) ⊆ Finset.range r := by
    intro m hm
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (Finset.mem_filter.mp (hA0Sub hS)).2.2
  have hImgSub2 : A0.image (binVal K) ⊆ Finset.Ico (r - 2 ^ b.val) r := by
    intro m hm
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hm
    have hB := (Finset.mem_filter.mp (hA0Sub hS)).2
    exact Finset.mem_Ico.mpr ⟨by omega, hB.2⟩
  have hLe1 : A0.card ≤ r := by
    rw [← Finset.card_image_of_injective A0 (binVal_inj K)]
    exact (Finset.card_le_card hImgSub1).trans_eq (Finset.card_range r)
  have hLe2 : A0.card ≤ 2 ^ b.val := by
    rw [← Finset.card_image_of_injective A0 (binVal_inj K)]
    refine (Finset.card_le_card hImgSub2).trans ?_
    rw [Nat.card_Ico]
    by_cases hr2 : 2 ^ b.val ≤ r
    · rw [Nat.sub_sub_self hr2]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hr2), Nat.sub_zero]
      exact Nat.le_of_not_le hr2
  rw [hPart, Finset.card_union_of_disjoint hDisj, hCardEq]
  have hMin : A0.card ≤ min r (2 ^ b.val) := le_min hLe1 hLe2
  omega

private lemma sum_geom_two_pow_lt (n : ℕ) :
    ∑ c ∈ Finset.range n, 2 * 2 ^ c = 2 * (2 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hPm : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    rw [pow_succ']
    omega

private lemma sum_card_sliceFlipSet_le {K r : ℕ} (hr1 : 1 ≤ r) (hrK : 2 * r ≤ 2 ^ K) :
    (∑ b : Fin K, (sliceFlipSet K r b).card : ℝ) ≤ 4 * (r : ℝ) * (2 ^ K : ℝ) / (2 ^ K : ℝ) +
      (2 * r : ℝ) * (Real.log ((2 ^ K : ℝ) / r) / Real.log 2) := by
  have hKPos : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0; omega
  have hExists : ∃ b0 : ℕ, b0 < K ∧ r ≤ 2 ^ b0 ∧ ∀ c < b0, 2 ^ c < r := by
    let S := (Finset.range K).filter fun c ↦ r ≤ 2 ^ c
    have hLastMem : K - 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by
        have hPow : 2 ^ K = 2 * 2 ^ (K - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hKPos, pow_succ']
        omega⟩
    refine ⟨S.min' ⟨K - 1, hLastMem⟩, ?_, ?_, ?_⟩
    · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S ⟨K - 1, hLastMem⟩)).1
    · exact (Finset.mem_filter.mp (Finset.min'_mem S ⟨K - 1, hLastMem⟩)).2
    · intro c hc
      by_contra hLe; push Not at hLe
      have hMem : c ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_trans hc
          (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S ⟨K - 1, hLastMem⟩)).1)),
         hLe⟩
      exact absurd (Finset.min'_le S c hMem) (not_le_of_gt hc)
  obtain ⟨b0, hb0Lt, hb0Ge, hb0Min⟩ := hExists
  have hSumSplit : ∑ b : Fin K, (sliceFlipSet K r b).card ≤
      (∑ b ∈ Finset.univ.filter (fun b : Fin K ↦ b.val < b0), 2 * 2 ^ b.val) +
        ∑ _b ∈ Finset.univ.filter (fun b : Fin K ↦ b0 ≤ b.val), 2 * r := by
    calc ∑ b : Fin K, (sliceFlipSet K r b).card
        ≤ ∑ b : Fin K, 2 * min r (2 ^ b.val) :=
          Finset.sum_le_sum fun b _ ↦ card_sliceFlipSet_le K r b
      _ = (∑ b ∈ Finset.univ.filter (fun b : Fin K ↦ b.val < b0), 2 * min r (2 ^ b.val)) +
          ∑ b ∈ Finset.univ.filter (fun b : Fin K ↦ b0 ≤ b.val), 2 * min r (2 ^ b.val) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin K ↦ b.val < b0)]
          congr 2; ext b; simp [not_lt]
      _ ≤ (∑ b ∈ Finset.univ.filter (fun b : Fin K ↦ b.val < b0), 2 * 2 ^ b.val) +
          ∑ _b ∈ Finset.univ.filter (fun b : Fin K ↦ b0 ≤ b.val), 2 * r := by
          refine add_le_add (Finset.sum_le_sum fun b _ ↦ Nat.mul_le_mul_left 2 (min_le_right _ _))
            (Finset.sum_le_sum fun b _ ↦ Nat.mul_le_mul_left 2 (min_le_left _ _))
  have hPart1 : ∑ b ∈ Finset.univ.filter (fun b : Fin K ↦ b.val < b0), 2 * 2 ^ b.val ≤ 4 * r := by
    have hMap :
        (Finset.univ.filter fun b : Fin K ↦ b.val < b0).image Fin.val = Finset.range b0 := by
      ext c
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨b, hb, hc⟩ ↦ hc ▸ hb, fun hc ↦ ⟨⟨c, lt_trans hc hb0Lt⟩, hc, rfl⟩⟩
    have hEq : ∑ b ∈ Finset.univ.filter (fun b : Fin K ↦ b.val < b0), 2 * 2 ^ b.val =
        ∑ c ∈ Finset.range b0, 2 * 2 ^ c := by
      rw [← hMap, Finset.sum_image (fun x _ y _ h ↦ Fin.val_injective h)]
    rw [hEq, sum_geom_two_pow_lt]
    cases b0 with
    | zero => simp
    | succ m =>
      have hm := hb0Min m (Nat.lt_succ_self m)
      rw [pow_succ']
      omega
  have hPart2Card : (Finset.univ.filter fun b : Fin K ↦ b0 ≤ b.val).card = K - b0 := by
    have hMap : (Finset.univ.filter fun b : Fin K ↦ b0 ≤ b.val).image Fin.val =
        Finset.Ico b0 K := by
      ext c
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨b, hb, hc⟩ ↦ hc ▸ ⟨hb, b.isLt⟩, fun ⟨hc1, hc2⟩ ↦ ⟨⟨c, hc2⟩, hc1, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hMap, Nat.card_Ico]
  have hKb0 : ((K - b0 : ℕ) : ℝ) ≤ Real.log ((2 ^ K : ℝ) / r) / Real.log 2 := by
    have hrPos : (0 : ℝ) < r := by positivity
    have hPowEq : (2 : ℝ) ^ (K - b0) * 2 ^ b0 = 2 ^ K := by
      rw [← pow_add, Nat.sub_add_cancel hb0Lt.le]
    have h2b0 : (r : ℝ) ≤ 2 ^ b0 := by exact_mod_cast hb0Ge
    have hPowLe : (2 : ℝ) ^ (K - b0) ≤ (2 ^ K : ℝ) / r := by
      rw [le_div_iff₀ hrPos]
      calc (2 : ℝ) ^ (K - b0) * r ≤ (2 : ℝ) ^ (K - b0) * 2 ^ b0 := by gcongr
        _ = 2 ^ K := hPowEq
    have hLog := Real.log_le_log (by positivity) hPowLe
    rw [Real.log_pow] at hLog
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hLog
  have hNatCast : (∑ b : Fin K, (sliceFlipSet K r b).card : ℝ) ≤
      4 * (r : ℝ) + ((K - b0 : ℕ) : ℝ) * (2 * (r : ℝ)) := by
    have hSum2 : ∑ _b ∈ Finset.univ.filter (fun b : Fin K ↦ b0 ≤ b.val), 2 * r =
        (K - b0) * (2 * r) := by
      rw [Finset.sum_const, hPart2Card, smul_eq_mul]
    have hLeNat : ∑ b : Fin K, (sliceFlipSet K r b).card ≤ 4 * r + (K - b0) * (2 * r) :=
      hSumSplit.trans (Nat.add_le_add hPart1 hSum2.le)
    exact_mod_cast hLeNat
  have h2KNe : (2 ^ K : ℝ) ≠ 0 := by positivity
  calc (∑ b : Fin K, (sliceFlipSet K r b).card : ℝ)
      ≤ 4 * (r : ℝ) + ((K - b0 : ℕ) : ℝ) * (2 * (r : ℝ)) := hNatCast
    _ ≤ 4 * (r : ℝ) * (2 ^ K : ℝ) / (2 ^ K : ℝ) +
          (2 * r : ℝ) * (Real.log ((2 ^ K : ℝ) / r) / Real.log 2) := by
        rw [mul_div_cancel_right₀ _ h2KNe]
        nlinarith [show (0 : ℝ) ≤ 2 * (r : ℝ) by positivity]

private lemma sum_card_sliceFlipSet_div_le {K r : ℕ} (hr1 : 1 ≤ r) (hrK : 2 * r ≤ 2 ^ K) :
    (∑ b : Fin K, ((sliceFlipSet K r b).card : ℝ) / (2 ^ K : ℝ)) ≤ 4 := by
  set p : ℝ := (r : ℝ) / 2 ^ K
  have hpPos : 0 < p := by positivity
  have hpHalf : p ≤ 1 / 2 := by
    dsimp [p]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by simpa [mul_comm, one_mul] using hrK)
  have hSum : (∑ b : Fin K, ((sliceFlipSet K r b).card : ℝ) / (2 ^ K : ℝ)) =
      (∑ b : Fin K, (sliceFlipSet K r b).card : ℝ) / 2 ^ K := by
    rw [Finset.sum_div]
  have hBound := sum_card_sliceFlipSet_le hr1 hrK
  have hDiv := div_le_div_of_nonneg_right hBound (show (0 : ℝ) ≤ 2 ^ K by positivity)
  have h2KPos : (0 : ℝ) < 2 ^ K := by positivity
  have hRewrite : (4 * (r : ℝ) * 2 ^ K / 2 ^ K +
      2 * (r : ℝ) * (Real.log ((2 ^ K : ℝ) / r) / Real.log 2)) / 2 ^ K =
      4 * p + 2 * (p * Real.log (1 / p)) / Real.log 2 := by
    have hInvEq : (1 : ℝ) / p = (2 ^ K : ℝ) / r := by dsimp [p]; rw [one_div_div]
    rw [hInvEq]
    dsimp [p]
    field_simp [h2KPos.ne']
  have hLogLe : p * Real.log (1 / p) ≤ Real.exp (-1) := by
    have hXPos : 0 < 1 / (p * Real.exp 1) := by positivity
    have hIn : Real.log (1 / (p * Real.exp 1)) ≤ 1 / (p * Real.exp 1) - 1 :=
      Real.log_le_sub_one_of_pos hXPos
    have hLogEq : Real.log (1 / (p * Real.exp 1)) = Real.log (1 / p) - 1 := by
      rw [show 1 / (p * Real.exp 1) = (1 / p) / Real.exp 1 by ring,
        Real.log_div (one_div_pos.mpr hpPos).ne' (Real.exp_pos 1).ne', Real.log_exp]
    have h1 : Real.log (1 / p) ≤ 1 / (p * Real.exp 1) := by linarith
    have h2 : p * Real.log (1 / p) ≤ p * (1 / (p * Real.exp 1)) :=
      mul_le_mul_of_nonneg_left h1 hpPos.le
    rw [Real.exp_neg]
    calc p * Real.log (1 / p) ≤ p * (1 / (p * Real.exp 1)) := h2
      _ = (Real.exp 1)⁻¹ := by field_simp [hpPos.ne', (Real.exp_pos 1).ne']
  have hExp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hLog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hRatio : 2 * (p * Real.log (1 / p)) / Real.log 2 ≤ 2 := by
    have hExpInv : Real.exp (-1) ≤ (2.7 : ℝ)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) hExp1.le
    have hNum : 2 * (p * Real.log (1 / p)) ≤ 2 * (2.7 : ℝ)⁻¹ := by linarith
    calc 2 * (p * Real.log (1 / p)) / Real.log 2
        ≤ (2 * (2.7 : ℝ)⁻¹) / 0.69 :=
          div_le_div₀ (by norm_num) hNum (by norm_num) hLog2.le
      _ ≤ 2 := by norm_num
  rw [hSum]
  linarith [hDiv.trans_eq hRewrite]

private def blockFiber {X : Type*} [DecidableEq X] {K : ℕ}
    (x : X) (B : Finset (X × Fin K)) : Finset (Fin K) :=
  Finset.univ.filter fun b : Fin K ↦ (x, b) ∈ B

private def sliceMap {X : Type*} [DecidableEq X] [Fintype X] (K r : ℕ)
    (B : Finset (X × Fin K)) : Finset X :=
  Finset.univ.filter fun x : X ↦ binVal K (blockFiber x B) < r

private def sliceFamily {X : Type*} [DecidableEq X] [Fintype X] (K r : ℕ)
    (ℱ : Set (Finset X)) : Set (Finset (X × Fin K)) :=
  {B | sliceMap K r B ∈ ℱ}

private def slicePointEmb {X : Type*} (x : X) (K : ℕ) : Fin K ↪ X × Fin K :=
  ⟨fun b ↦ (x, b), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

private lemma slicePointEmb_apply {X : Type*} (x : X) (K : ℕ) (b : Fin K) :
    slicePointEmb x K b = (x, b) := rfl

private def sliceSplitEquiv {X : Type*} [DecidableEq X] {K : ℕ} {x : X} {s : Finset X}
    (hx : x ∉ s) :
    {B : Finset (X × Fin K) // B ⊆ insert x s ×ˢ (Finset.univ : Finset (Fin K))} ≃
      {B₁ : Finset (X × Fin K) // B₁ ⊆ s ×ˢ (Finset.univ : Finset (Fin K))} ×
        Finset (Fin K) where
  toFun B := (⟨B.val ∩ (s ×ˢ Finset.univ), Finset.inter_subset_right⟩, blockFiber x B.val)
  invFun q :=
    ⟨q.1.val ∪ q.2.map (slicePointEmb x K), by
      intro ⟨y, b⟩ hy
      rcases Finset.mem_union.mp hy with h1 | h2
      · have hyIn := Finset.mem_product.mp (q.1.property h1)
        exact Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem hyIn.1, hyIn.2⟩
      · obtain ⟨c, _, hc⟩ := Finset.mem_map.mp h2
        rw [slicePointEmb_apply] at hc
        have hxEq : x = y := (Prod.ext_iff.mp hc).1
        subst hxEq
        simp⟩
  left_inv B := by
    apply Subtype.ext; ext ⟨y, b⟩
    have hB := B.property
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_product, Finset.mem_univ, and_true,
      true_and, Finset.mem_map, slicePointEmb_apply, blockFiber, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, _⟩ | ⟨c, hc, rfl, rfl⟩)
      · exact h1
      · exact hc
    · intro hy
      rcases Finset.mem_insert.mp (Finset.mem_product.mp (hB hy)).1 with rfl | hys
      · exact Or.inr ⟨b, hy, rfl, rfl⟩
      · exact Or.inl ⟨hy, hys⟩
  right_inv q := by
    rcases q with ⟨⟨B₁, hB₁⟩, T⟩
    apply Prod.ext
    · apply Subtype.ext
      ext ⟨y, b⟩
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_map, slicePointEmb_apply,
        Finset.mem_product, Finset.mem_univ, and_true, Prod.mk.injEq]
      constructor
      · rintro ⟨h1 | ⟨c, _, rfl, _⟩, hys⟩
        · exact h1
        · exact absurd hys hx
      · intro h1; exact ⟨Or.inl h1, (Finset.mem_product.mp (hB₁ h1)).1⟩
    · ext b
      simp only [blockFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, slicePointEmb_apply, Prod.mk.injEq]
      constructor
      · rintro (h1 | ⟨c, hc, _, rfl⟩)
        · exact absurd (Finset.mem_product.mp (hB₁ h1)).1 hx
        · exact hc
      · intro hT; exact Or.inr ⟨_, hT, rfl⟩

private lemma pBiasedLocalWeight_half {Y : Type*} [DecidableEq Y] (V B : Finset Y) :
    pBiasedLocalWeight (1 / 2 : ℝ) V B = (1 / 2 : ℝ) ^ V.card := by
  rw [pBiasedLocalWeight_def]
  calc (∏ y ∈ V, if y ∈ B then (1 / 2 : ℝ) else 1 - 1 / 2)
      = ∏ _y ∈ V, (1 / 2 : ℝ) := Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> norm_num
    _ = (1 / 2 : ℝ) ^ V.card := Finset.prod_const _

private lemma pBiasedLocalExpect_sliceMap {X : Type*} [DecidableEq X] [Fintype X]
    {K r : ℕ} (hr : r ≤ 2 ^ K) (U : Finset X) :
    ∀ F : Finset X → ℝ,
      pBiasedLocalExpect (1 / 2 : ℝ) (U ×ˢ (Finset.univ : Finset (Fin K)))
          (fun B ↦ F (sliceMap K r B ∩ U)) =
        pBiasedLocalExpect ((r : ℝ) / 2 ^ K) U F := by
  induction U using Finset.induction_on with
  | empty => intro F; simp [Finset.empty_product]
  | @insert x s hx ih =>
    intro F
    have hCardIns : ((insert x s) ×ˢ (Finset.univ : Finset (Fin K))).card =
        (s ×ˢ (Finset.univ : Finset (Fin K))).card + K := by
      rw [Finset.card_product, Finset.card_insert_of_notMem hx, Finset.card_univ, Fintype.card_fin,
        Finset.card_product, Finset.card_univ, Fintype.card_fin, add_mul, one_mul]
    let emb : {B : Finset (X × Fin K) // B ⊆ insert x s ×ˢ Finset.univ} ≃
        {B₁ : Finset (X × Fin K) // B₁ ⊆ s ×ˢ Finset.univ} × Finset (Fin K) :=
      sliceSplitEquiv hx
    rw [pBiasedLocalExpect_def]
    have hSumSub :
        (∑ B ∈ ((insert x s) ×ˢ (Finset.univ : Finset (Fin K))).powerset,
            pBiasedLocalWeight (1 / 2 : ℝ) ((insert x s) ×ˢ Finset.univ) B *
              F (sliceMap K r B ∩ insert x s)) =
          ∑ B₁ ∈ (s ×ˢ (Finset.univ : Finset (Fin K))).powerset,
            pBiasedLocalWeight (1 / 2 : ℝ) (s ×ˢ Finset.univ) B₁ *
              ((1 / 2 : ℝ) ^ K * ∑ T : Finset (Fin K),
                F (sliceMap K r (B₁ ∪ T.map (slicePointEmb x K)) ∩ insert x s)) := by
      rw [Finset.sum_subtype ((insert x s) ×ˢ (Finset.univ : Finset (Fin K))).powerset
        (fun _ ↦ Finset.mem_powerset)
        (fun B ↦ pBiasedLocalWeight (1 / 2 : ℝ) ((insert x s) ×ˢ Finset.univ) B *
          F (sliceMap K r B ∩ insert x s))]
      rw [Fintype.sum_equiv emb _ (fun q ↦
        (1 / 2 : ℝ) ^ ((s ×ˢ (Finset.univ : Finset (Fin K))).card + K) *
          F (sliceMap K r (q.1.val ∪ q.2.map (slicePointEmb x K)) ∩ insert x s)) ?_]
      · rw [Fintype.sum_prod_type, Finset.sum_subtype (s ×ˢ (Finset.univ : Finset (Fin K))).powerset
          (fun _ ↦ Finset.mem_powerset) (fun B₁ ↦ pBiasedLocalWeight (1 / 2 : ℝ) (s ×ˢ Finset.univ)
            B₁ * ((1 / 2 : ℝ) ^ K * ∑ T : Finset (Fin K),
              F (sliceMap K r (B₁ ∪ T.map (slicePointEmb x K)) ∩ insert x s)))]
        refine Finset.sum_congr rfl fun B₁ _ ↦ ?_
        rw [pBiasedLocalWeight_half, pow_add, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        ring
      · intro B
        rw [pBiasedLocalWeight_half, hCardIns]
        change _ = (1 / 2 : ℝ) ^ ((s ×ˢ Finset.univ).card + K) *
          F (sliceMap K r (emb.symm (emb B)).val ∩ insert x s)
        rw [Equiv.symm_apply_apply]
    rw [hSumSub]
    have hInner : ∀ B₁ ∈ (s ×ˢ (Finset.univ : Finset (Fin K))).powerset,
        (1 / 2 : ℝ) ^ K * ∑ T : Finset (Fin K),
            F (sliceMap K r (B₁ ∪ T.map (slicePointEmb x K)) ∩ insert x s) =
          (1 - (r : ℝ) / 2 ^ K) * F (sliceMap K r B₁ ∩ s) +
            ((r : ℝ) / 2 ^ K) * F (insert x (sliceMap K r B₁ ∩ s)) := fun B₁ hB₁ ↦ by
      have hB₁Sub := Finset.mem_powerset.mp hB₁
      have hSliceEq : ∀ T : Finset (Fin K),
          sliceMap K r (B₁ ∪ T.map (slicePointEmb x K)) ∩ insert x s =
            if binVal K T < r then insert x (sliceMap K r B₁ ∩ s)
            else sliceMap K r B₁ ∩ s := fun T ↦ by
        have hFibX : blockFiber x (B₁ ∪ T.map (slicePointEmb x K)) = T := by
          ext b
          simp only [blockFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, slicePointEmb_apply, Prod.mk.injEq]
          constructor
          · rintro (h1 | ⟨c, hc, _, rfl⟩)
            · exact absurd (Finset.mem_product.mp (hB₁Sub h1)).1 hx
            · exact hc
          · intro hT; exact Or.inr ⟨b, hT, rfl⟩
        have hFibNe : ∀ y ∈ s,
            blockFiber y (B₁ ∪ T.map (slicePointEmb x K)) = blockFiber y B₁ := fun y hy ↦ by
          ext b
          simp only [blockFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, slicePointEmb_apply, Prod.mk.injEq]
          exact ⟨fun h ↦ h.resolve_right fun ⟨_, _, hxy, _⟩ ↦ hx (hxy ▸ hy), fun h ↦ Or.inl h⟩
        ext y
        by_cases hbin : binVal K T < r <;>
          simp only [hbin, ↓reduceIte, Finset.mem_inter, sliceMap, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_insert]
        · constructor
          · rintro ⟨hyBin, rfl | hys⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨by rwa [← hFibNe y hys], hys⟩
          · rintro (rfl | ⟨hyBin, hys⟩)
            · exact ⟨by rwa [hFibX], Or.inl rfl⟩
            · exact ⟨by rwa [hFibNe y hys], Or.inr hys⟩
        · constructor
          · rintro ⟨hyBin, rfl | hys⟩
            · exact absurd (by rwa [hFibX] at hyBin) hbin
            · exact ⟨by rwa [← hFibNe y hys], hys⟩
          · rintro ⟨hyBin, hys⟩
            exact ⟨by rwa [hFibNe y hys], Or.inr hys⟩
      rw [Finset.sum_congr rfl fun T _ ↦ by rw [hSliceEq T]]
      let pPred : Finset (Fin K) → Prop := fun T ↦ binVal K T < r
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ pPred]
      have hC1 : (Finset.univ.filter pPred).card = r := card_binVal_lt hr
      have hC2 : (Finset.univ.filter fun T ↦ ¬pPred T).card = 2 ^ K - r := by
        have hTot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Finset (Fin K)))) (p := pPred)
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, hC1] at hTot
        omega
      have hSum1 : (∑ T ∈ Finset.univ.filter pPred,
            F (if binVal K T < r then insert x (sliceMap K r B₁ ∩ s)
              else sliceMap K r B₁ ∩ s)) =
          (r : ℝ) * F (insert x (sliceMap K r B₁ ∩ s)) := by
        calc (∑ T ∈ Finset.univ.filter pPred,
              F (if binVal K T < r then insert x (sliceMap K r B₁ ∩ s)
                else sliceMap K r B₁ ∩ s))
            = ∑ _T ∈ Finset.univ.filter pPred, F (insert x (sliceMap K r B₁ ∩ s)) :=
              Finset.sum_congr rfl fun T hT ↦ by
                have hP : binVal K T < r := (Finset.mem_filter.mp hT).2
                simp [hP]
          _ = (r : ℝ) * F (insert x (sliceMap K r B₁ ∩ s)) := by
              rw [Finset.sum_const, hC1, nsmul_eq_mul]
      have hSum2 : (∑ T ∈ Finset.univ.filter (fun T ↦ ¬pPred T),
            F (if binVal K T < r then insert x (sliceMap K r B₁ ∩ s)
              else sliceMap K r B₁ ∩ s)) =
          ((2 ^ K - r : ℕ) : ℝ) * F (sliceMap K r B₁ ∩ s) := by
        calc (∑ T ∈ Finset.univ.filter (fun T ↦ ¬pPred T),
              F (if binVal K T < r then insert x (sliceMap K r B₁ ∩ s)
                else sliceMap K r B₁ ∩ s))
            = ∑ _T ∈ Finset.univ.filter (fun T ↦ ¬pPred T), F (sliceMap K r B₁ ∩ s) :=
              Finset.sum_congr rfl fun T hT ↦ by
                have hNP : ¬binVal K T < r := (Finset.mem_filter.mp hT).2
                simp [hNP]
          _ = ((2 ^ K - r : ℕ) : ℝ) * F (sliceMap K r B₁ ∩ s) := by
              rw [Finset.sum_const, hC2, nsmul_eq_mul]
      rw [hSum1, hSum2, Nat.cast_sub hr]
      push_cast
      have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
      rw [one_div, inv_pow]
      field_simp [h2K]
      ring
    rw [Finset.sum_congr rfl fun B₁ hB₁ ↦ by rw [hInner B₁ hB₁]]
    have hDist : (∑ B₁ ∈ (s ×ˢ (Finset.univ : Finset (Fin K))).powerset,
          pBiasedLocalWeight (1 / 2 : ℝ) (s ×ˢ Finset.univ) B₁ *
            ((1 - (r : ℝ) / 2 ^ K) * F (sliceMap K r B₁ ∩ s) +
              ((r : ℝ) / 2 ^ K) * F (insert x (sliceMap K r B₁ ∩ s)))) =
        (1 - (r : ℝ) / 2 ^ K) *
          pBiasedLocalExpect (1 / 2 : ℝ) (s ×ˢ Finset.univ) (fun B₁ ↦ F (sliceMap K r B₁ ∩ s)) +
        ((r : ℝ) / 2 ^ K) *
          pBiasedLocalExpect (1 / 2 : ℝ) (s ×ˢ Finset.univ)
            (fun B₁ ↦ F (insert x (sliceMap K r B₁ ∩ s))) := by
      simp only [pBiasedLocalExpect_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B₁ _ ↦ by ring
    rw [hDist, ih F, ih (fun A ↦ F (insert x A)), pBiasedLocalExpect_insert _ hx F]

private lemma pBiasedMeasure_sliceFamily {X : Type*} [DecidableEq X] [Fintype X]
    {K r : ℕ} (hr : r ≤ 2 ^ K) (ℱ : Set (Finset X)) :
    pBiasedMeasure (1 / 2 : ℝ) (sliceFamily K r ℱ) = pBiasedMeasure ((r : ℝ) / 2 ^ K) ℱ := by
  classical
  rw [← pBiasedLocalExpect_univ_indicator, ← pBiasedLocalExpect_univ_indicator]
  have hU := pBiasedLocalExpect_sliceMap hr (Finset.univ : Finset X)
    (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0)
  rw [Finset.univ_product_univ] at hU
  rw [← hU]
  refine pBiasedLocalExpect_congr fun B _ ↦ ?_
  by_cases hB : sliceMap K r B ∈ ℱ <;> simp [sliceFamily, hB]

private lemma pBiasedCoordInf_sliceFamily {X : Type*} [DecidableEq X] [Fintype X]
    {K r : ℕ} (hr : r ≤ 2 ^ K) (x₀ : X) (b₀ : Fin K) (ℱ : Set (Finset X)) :
    pBiasedCoordInf (1 / 2 : ℝ) (x₀, b₀) (sliceFamily K r ℱ) =
      ((sliceFlipSet K r b₀).card : ℝ) / 2 ^ K * pBiasedCoordInf ((r : ℝ) / 2 ^ K) x₀ ℱ := by
  classical
  set U : Finset X := (Finset.univ : Finset X).erase x₀
  have hx₀U : x₀ ∉ U := Finset.notMem_erase x₀ Finset.univ
  let univEquiv : Finset (X × Fin K) ≃
      {B : Finset (X × Fin K) // B ⊆ insert x₀ U ×ˢ (Finset.univ : Finset (Fin K))} :=
    { toFun := fun B ↦
        ⟨B, by rw [Finset.insert_erase (Finset.mem_univ x₀)]; exact Finset.subset_univ B⟩
      invFun := fun B ↦ B.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let fullEquiv := univEquiv.trans ((sliceSplitEquiv hx₀U).trans (Equiv.prodComm _ _))
  have hCardUniv : Fintype.card (X × Fin K) = K + (U ×ˢ (Finset.univ : Finset (Fin K))).card := by
    rw [Fintype.card_prod, Fintype.card_fin, Finset.card_product, Finset.card_univ,
      Fintype.card_fin,
      show U.card = Fintype.card X - 1 from Finset.card_erase_of_mem (Finset.mem_univ x₀)]
    have hXPos : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
    have : Fintype.card X = 1 + (Fintype.card X - 1) := by omega
    conv_lhs => rw [this, add_mul, one_mul]
  let P : Finset (X × Fin K) → ℝ := fun B ↦
    if (insert (x₀, b₀) B ∈ sliceFamily K r ℱ) ≠ (B.erase (x₀, b₀) ∈ sliceFamily K r ℱ) then 1
    else 0
  have hPInd : ∀ (T : Finset (Fin K)) (B₂ : Finset (X × Fin K)),
      B₂ ⊆ U ×ˢ (Finset.univ : Finset (Fin K)) →
      P (B₂ ∪ T.map (slicePointEmb x₀ K)) =
        (if T ∈ sliceFlipSet K r b₀ then (1 : ℝ) else 0) *
          (if (insert x₀ (sliceMap K r B₂ ∩ U) ∈ ℱ) ≠
              ((sliceMap K r B₂ ∩ U).erase x₀ ∈ ℱ) then 1 else 0) := by
    intro T B₂ hB₂
    have hx₀NotB₂ : ∀ b : Fin K, (x₀, b) ∉ B₂ := fun b hMem ↦
      hx₀U (Finset.mem_product.mp (hB₂ hMem)).1
    have hFibIns : blockFiber x₀ (insert (x₀, b₀) (B₂ ∪ T.map (slicePointEmb x₀ K))) =
        insert b₀ T := by
      ext b
      simp only [blockFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union, Finset.mem_map, slicePointEmb_apply, Prod.mk.injEq]
      constructor
      · rintro (rfl | h2 | ⟨c, hc, rfl⟩)
        · exact Or.inl rfl
        · exact absurd h2 (hx₀NotB₂ b)
        · exact Or.inr hc
      · rintro (rfl | hbT)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨b, hbT, rfl⟩)
    have hFibEr : blockFiber x₀ ((B₂ ∪ T.map (slicePointEmb x₀ K)).erase (x₀, b₀)) =
        T.erase b₀ := by
      ext b
      simp only [blockFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_union, Finset.mem_map, slicePointEmb_apply, ne_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, h2 | ⟨c, hc, rfl⟩⟩
        · exact absurd h2 (hx₀NotB₂ b)
        · exact ⟨hne, hc⟩
      · rintro ⟨hne, hbT⟩
        exact ⟨hne, Or.inr ⟨b, hbT, rfl⟩⟩
    have hFibNe : ∀ y, y ≠ x₀ → ∀ (W : Finset (X × Fin K)),
        (∀ b : Fin K, (y, b) ∈ W ↔ (y, b) ∈ B₂) → blockFiber y W = blockFiber y B₂ := by
      intro y _ W hW
      ext b; simp [blockFiber, hW b]
    have hSliceIns : sliceMap K r (insert (x₀, b₀) (B₂ ∪ T.map (slicePointEmb x₀ K))) =
        if binVal K (insert b₀ T) < r then insert x₀ (sliceMap K r B₂ ∩ U)
        else (sliceMap K r B₂ ∩ U).erase x₀ := by
      ext y
      by_cases hy : y = x₀
      · subst hy
        by_cases hbin : binVal K (insert b₀ T) < r <;> simp [sliceMap, hFibIns, hbin, hx₀U]
      · have hyU : y ∈ U := Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
        have hEq : blockFiber y (insert (x₀, b₀) (B₂ ∪ T.map (slicePointEmb x₀ K))) =
            blockFiber y B₂ := by
          apply hFibNe y hy; intro b
          simp [Finset.mem_insert, Finset.mem_union, Finset.mem_map, slicePointEmb_apply,
            hy, Ne.symm hy]
        by_cases hbin : binVal K (insert b₀ T) < r <;>
          simp [sliceMap, hEq, hy, hyU, hbin]
    have hSliceEr : sliceMap K r ((B₂ ∪ T.map (slicePointEmb x₀ K)).erase (x₀, b₀)) =
        if binVal K (T.erase b₀) < r then insert x₀ (sliceMap K r B₂ ∩ U)
        else (sliceMap K r B₂ ∩ U).erase x₀ := by
      ext y
      by_cases hy : y = x₀
      · subst hy
        by_cases hbin : binVal K (T.erase b₀) < r <;> simp [sliceMap, hFibEr, hbin, hx₀U]
      · have hyU : y ∈ U := Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
        have hEq : blockFiber y ((B₂ ∪ T.map (slicePointEmb x₀ K)).erase (x₀, b₀)) =
            blockFiber y B₂ := by
          apply hFibNe y hy; intro b
          simp [Finset.mem_erase, Finset.mem_union, Finset.mem_map, slicePointEmb_apply,
            hy, Ne.symm hy]
        by_cases hbin : binVal K (T.erase b₀) < r <;>
          simp [sliceMap, hEq, hy, hyU, hbin]
    simp only [P, sliceFamily, Set.mem_ofPred_eq, hSliceIns, hSliceEr, sliceFlipSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : binVal K (insert b₀ T) < r <;> by_cases h2 : binVal K (T.erase b₀) < r <;>
      simp [h1, h2]
    · simp [iff_comm]
  have hRHS : pBiasedLocalExpect ((r : ℝ) / 2 ^ K) U
      (fun A ↦ if (insert x₀ A ∈ ℱ) ≠ (A.erase x₀ ∈ ℱ) then (1 : ℝ) else 0) =
      pBiasedCoordInf ((r : ℝ) / 2 ^ K) x₀ ℱ := by
    set g : Finset X → ℝ := fun A ↦
      if (insert x₀ A ∈ ℱ) ≠ (A.erase x₀ ∈ ℱ) then (1 : ℝ) else 0
    have hgIns : ∀ A, g (insert x₀ A) = g A := fun A ↦ by
      simp [g, Finset.erase_insert_eq_erase]
    have hUnivIns : insert x₀ U = Finset.univ := Finset.insert_erase (Finset.mem_univ x₀)
    have hExpect : pBiasedLocalExpect ((r : ℝ) / 2 ^ K) Finset.univ g =
        pBiasedLocalExpect ((r : ℝ) / 2 ^ K) U g := by
      rw [← hUnivIns, pBiasedLocalExpect_insert _ hx₀U g]
      rw [pBiasedLocalExpect_congr (fun A _ ↦ hgIns A)]
      ring
    rw [← hExpect, pBiasedCoordInf_def, ← pBiasedLocalExpect_univ_indicator]
    rfl
  rw [pBiasedCoordInf_def, ← pBiasedLocalExpect_univ_indicator]
  change pBiasedLocalExpect (1 / 2 : ℝ) Finset.univ P = _
  rw [pBiasedLocalExpect_univ]
  rw [Fintype.sum_equiv fullEquiv _ (fun q ↦
    (1 / 2 : ℝ) ^ K * (pBiasedLocalWeight (1 / 2 : ℝ) (U ×ˢ Finset.univ) q.2.val *
      P (q.2.val ∪ q.1.map (slicePointEmb x₀ K)))) ?_]
  · rw [Fintype.sum_prod_type]
    have hFact : (∑ T : Finset (Fin K), ∑ B₂ : {B₂ : Finset (X × Fin K) // B₂ ⊆ U ×ˢ Finset.univ},
          (1 / 2 : ℝ) ^ K * (pBiasedLocalWeight (1 / 2 : ℝ) (U ×ˢ Finset.univ) B₂.val *
            P (B₂.val ∪ T.map (slicePointEmb x₀ K)))) =
        (∑ T : Finset (Fin K), if T ∈ sliceFlipSet K r b₀ then (1 / 2 : ℝ) ^ K else 0) *
          (∑ B₂ : {B₂ : Finset (X × Fin K) // B₂ ⊆ U ×ˢ Finset.univ},
            pBiasedLocalWeight (1 / 2 : ℝ) (U ×ˢ Finset.univ) B₂.val *
              if (insert x₀ (sliceMap K r B₂.val ∩ U) ∈ ℱ) ≠
                  ((sliceMap K r B₂.val ∩ U).erase x₀ ∈ ℱ) then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B₂ _ ↦ ?_
      rw [hPInd T B₂.val B₂.property]
      by_cases hT : T ∈ sliceFlipSet K r b₀ <;> simp [hT]
    rw [hFact]
    have hS1 : (∑ T : Finset (Fin K),
        if T ∈ sliceFlipSet K r b₀ then (1 / 2 : ℝ) ^ K else 0) =
        ((sliceFlipSet K r b₀).card : ℝ) / 2 ^ K := by
      rw [← Finset.sum_filter, Finset.sum_const,
        show (Finset.univ.filter (· ∈ sliceFlipSet K r b₀)) = sliceFlipSet K r b₀ by ext T; simp,
        nsmul_eq_mul, one_div, inv_pow, div_eq_mul_inv]
    have hS2 : (∑ B₂ : {B₂ : Finset (X × Fin K) // B₂ ⊆ U ×ˢ Finset.univ},
        pBiasedLocalWeight (1 / 2 : ℝ) (U ×ˢ Finset.univ) B₂.val *
          if (insert x₀ (sliceMap K r B₂.val ∩ U) ∈ ℱ) ≠
              ((sliceMap K r B₂.val ∩ U).erase x₀ ∈ ℱ) then (1 : ℝ) else 0) =
        pBiasedCoordInf ((r : ℝ) / 2 ^ K) x₀ ℱ := by
      rw [← hRHS, ← pBiasedLocalExpect_sliceMap hr U
          (fun A ↦ if (insert x₀ A ∈ ℱ) ≠ (A.erase x₀ ∈ ℱ) then (1 : ℝ) else 0),
        pBiasedLocalExpect_def]
      convert (Finset.sum_subtype (U ×ˢ (Finset.univ : Finset (Fin K))).powerset
        (fun _ ↦ Finset.mem_powerset)
        (fun A ↦ pBiasedLocalWeight (1 / 2 : ℝ) (U ×ˢ Finset.univ) A *
          if (insert x₀ (sliceMap K r A ∩ U) ∈ ℱ) ≠
              ((sliceMap K r A ∩ U).erase x₀ ∈ ℱ) then (1 : ℝ) else 0)).symm
    rw [hS1, hS2]
  · intro B
    have hW1 : pBiasedWeight (1 / 2 : ℝ) B =
        (1 / 2 : ℝ) ^ K * pBiasedLocalWeight (1 / 2 : ℝ) (U ×ˢ Finset.univ)
          (fullEquiv B).2.val := by
      rw [← pBiasedLocalWeight_univ, pBiasedLocalWeight_half, pBiasedLocalWeight_half,
        Finset.card_univ, hCardUniv, pow_add]
    rw [hW1]
    change _ = (1 / 2 : ℝ) ^ K * (pBiasedLocalWeight (1 / 2 : ℝ) (U ×ˢ Finset.univ)
      (fullEquiv B).2.val * P (fullEquiv.symm (fullEquiv B)))
    rw [Equiv.symm_apply_apply, mul_assoc]

private lemma pBiasedTotalInf_ge_bkkkl_dyadic {X : Type*} [Fintype X] {K r : ℕ}
    (hr1 : 1 ≤ r) (hrK : 2 * r ≤ 2 ^ K) (ℱ : Set (Finset X))
    {J : ℝ} (hJ : 0 < J) (hInf : ∀ x : X, pBiasedCoordInf ((r : ℝ) / 2 ^ K) x ℱ ≤ J) :
    (1 / 16 : ℝ) * (pBiasedMeasure ((r : ℝ) / 2 ^ K) ℱ *
        (1 - pBiasedMeasure ((r : ℝ) / 2 ^ K) ℱ)) * Real.log (1 / J) ≤
      pBiasedTotalInf ((r : ℝ) / 2 ^ K) ℱ := by
  classical
  have hr2K : r ≤ 2 ^ K := by omega
  set p : ℝ := (r : ℝ) / 2 ^ K
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
    dsimp [p]; rw [div_le_one (by positivity)]; exact_mod_cast hr2K⟩
  have hCoordBound : ∀ xb : X × Fin K,
      pBiasedCoordInf (1 / 2 : ℝ) xb (sliceFamily K r ℱ) ≤ J := fun ⟨x, b⟩ ↦ by
    rw [pBiasedCoordInf_sliceFamily hr2K x b ℱ]
    have hRatioLe : ((sliceFlipSet K r b).card : ℝ) / 2 ^ K ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hCardLe : (sliceFlipSet K r b).card ≤ 2 ^ K :=
        (card_sliceFlipSet_le K r b).trans ((Nat.mul_le_mul_left 2 (min_le_left _ _)).trans hrK)
      exact_mod_cast hCardLe
    calc ((sliceFlipSet K r b).card : ℝ) / 2 ^ K * pBiasedCoordInf p x ℱ
        ≤ 1 * pBiasedCoordInf p x ℱ :=
          mul_le_mul_of_nonneg_right hRatioLe (pBiasedCoordInf_nonneg hpIcc x ℱ)
      _ = pBiasedCoordInf p x ℱ := one_mul _
      _ ≤ J := hInf x
  have hKKL := pBiasedTotalInf_ge_kkl_half (sliceFamily K r ℱ) hJ hCoordBound
  rw [pBiasedMeasure_sliceFamily hr2K ℱ] at hKKL
  have hTotLe : pBiasedTotalInf (1 / 2 : ℝ) (sliceFamily K r ℱ) ≤ 4 * pBiasedTotalInf p ℱ := by
    rw [pBiasedTotalInf_def, Fintype.sum_prod_type]
    have hEq : (∑ x : X, ∑ b : Fin K, pBiasedCoordInf (1 / 2 : ℝ) (x, b) (sliceFamily K r ℱ)) =
        ∑ x : X, (∑ b : Fin K, ((sliceFlipSet K r b).card : ℝ) / 2 ^ K) *
          pBiasedCoordInf p x ℱ := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ pBiasedCoordInf_sliceFamily hr2K x b ℱ
    rw [hEq, pBiasedTotalInf_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (sum_card_sliceFlipSet_div_le hr1 hrK)
      (pBiasedCoordInf_nonneg hpIcc x ℱ)
  linarith

private lemma continuous_pBiasedCoordInf {X : Type*} [Fintype X] (x : X) (ℱ : Set (Finset X)) :
    Continuous (fun p : ℝ ↦ pBiasedCoordInf p x ℱ) := by
  classical
  have hEq : (fun p : ℝ ↦ pBiasedCoordInf p x ℱ) =
      fun p : ℝ ↦ pBiasedMeasure p {A : Finset X | (insert x A ∈ ℱ) ≠ (A.erase x ∈ ℱ)} :=
    funext fun p ↦ pBiasedCoordInf_def p x ℱ
  rw [hEq]
  exact continuous_pBiasedMeasure _

private lemma continuous_pBiasedTotalInf {X : Type*} [Fintype X] (ℱ : Set (Finset X)) :
    Continuous (fun p : ℝ ↦ pBiasedTotalInf p ℱ) :=
  continuous_finsetSum Finset.univ fun x _ ↦ continuous_pBiasedCoordInf x ℱ

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert x s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsn
    · simpa using hf x (Finset.mem_singleton_self x)
    · have hEq : (fun a ↦ (insert x s).sup' hs (fun i ↦ f i a)) =
          fun a ↦ max (f x a) (s.sup' hsn (fun i ↦ f i a)) := by
        ext a; exact Finset.sup'_insert hsn _
      rw [hEq]
      exact (hf x (Finset.mem_insert_self x s)).max
        (ih hsn fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma pBiasedTotalInf_ge_bkkkl_Ioc {X : Type*} [Fintype X] {p : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ℱ : Set (Finset X))
    {J : ℝ} (hJ : 0 < J) (hInf : ∀ x : X, pBiasedCoordInf p x ℱ ≤ J) :
    (1 / 16 : ℝ) * (pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ)) * Real.log (1 / J) ≤
      pBiasedTotalInf p ℱ := by
  classical
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.trans (by norm_num)⟩
  have hVarNN : 0 ≤ pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ) :=
    mul_nonneg (pBiasedMeasure_nonneg hpIcc ℱ) (sub_nonneg.mpr (pBiasedMeasure_le_one hpIcc ℱ))
  by_cases hZeroInf : pBiasedTotalInf p ℱ = 0
  · have hPoinc := pBiasedMeasure_mul_one_sub_le_pBiasedTotalInf hpIcc ℱ
    rw [hZeroInf, mul_zero] at hPoinc
    have hVarZero : pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ) = 0 := le_antisymm hPoinc hVarNN
    rw [hVarZero, hZeroInf]
    simp
  · have hExPos : ∃ x₀ : X, 0 < pBiasedCoordInf p x₀ ℱ := by
      by_contra hAll
      push Not at hAll
      have hSumZero : pBiasedTotalInf p ℱ ≤ 0 := by
        rw [pBiasedTotalInf_def]
        exact Finset.sum_nonpos fun x _ ↦ hAll x
      exact hZeroInf (le_antisymm hSumZero (pBiasedTotalInf_nonneg hpIcc ℱ))
    obtain ⟨x₀, _⟩ := hExPos
    let M : ℝ → ℝ := fun q ↦
      Finset.univ.sup' ⟨x₀, Finset.mem_univ x₀⟩ (fun x ↦ pBiasedCoordInf q x ℱ)
    have hMPos : 0 < M p := by
      have hLe : pBiasedCoordInf p x₀ ℱ ≤ M p := Finset.le_sup' (fun x ↦ pBiasedCoordInf p x ℱ)
        (Finset.mem_univ x₀)
      linarith
    have hMLeJ : M p ≤ J := Finset.sup'_le _ _ fun x _ ↦ hInf x
    have hContM : Continuous M :=
      continuous_finset_sup' ⟨x₀, Finset.mem_univ x₀⟩ fun x _ ↦ continuous_pBiasedCoordInf x ℱ
    let rSeq : ℕ → ℕ := fun n ↦ Nat.floor ((2 : ℝ) ^ (n + 1) * p)
    let qSeq : ℕ → ℝ := fun n ↦ (rSeq n : ℝ) / 2 ^ (n + 1)
    have hTendQ : Filter.Tendsto qSeq Filter.atTop (nhds p) := by
      have hLow : ∀ n : ℕ, p - (1 / 2 : ℝ) ^ (n + 1) ≤ qSeq n := fun n ↦ by
        have h1 : (2 : ℝ) ^ (n + 1) * p - 1 < (rSeq n : ℝ) := by
          simpa [rSeq] using Nat.sub_one_lt_floor ((2 : ℝ) ^ (n + 1) * p)
        have h2Pos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
        dsimp only [qSeq]
        rw [le_div_iff₀ h2Pos, sub_mul, one_div, inv_pow, inv_mul_cancel₀ h2Pos.ne']
        linarith
      have hUp : ∀ n : ℕ, qSeq n ≤ p := fun n ↦ by
        have h2Pos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
        dsimp only [qSeq]
        rw [div_le_iff₀ h2Pos]
        simpa [rSeq, mul_comm] using
          Nat.floor_le (mul_nonneg (by positivity) hp.1.le)
      have hLimLow :
          Filter.Tendsto (fun n : ℕ ↦ p - (1 / 2 : ℝ) ^ (n + 1)) Filter.atTop (nhds p) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (1 / 2 : ℝ) < 1)).comp (Filter.tendsto_add_atTop_nat 1))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLimLow tendsto_const_nhds hLow hUp
    have hEvPosM : ∀ᶠ n in Filter.atTop, 0 < M (qSeq n) :=
      (hContM.continuousAt.tendsto.comp hTendQ).eventually (lt_mem_nhds hMPos)
    have hEvOneLe : ∀ᶠ n in Filter.atTop, 1 ≤ rSeq n := by
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hp.1 (by norm_num : (1 / 2 : ℝ) < 1)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn ↦ Nat.le_floor ?_⟩
      have hPowLe : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hLt : (1 / 2 : ℝ) ^ (n + 1) < p := hPowLe.trans_lt hN
      have h2Pos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
      calc ((1 : ℕ) : ℝ) = (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) := by
            rw [Nat.cast_one, one_div, inv_pow, mul_inv_cancel₀ h2Pos.ne']
        _ ≤ (2 : ℝ) ^ (n + 1) * p := mul_le_mul_of_nonneg_left hLt.le h2Pos.le
    have hEvBound : ∀ᶠ n in Filter.atTop,
        (1 / 16 : ℝ) * (pBiasedMeasure (qSeq n) ℱ * (1 - pBiasedMeasure (qSeq n) ℱ)) *
            Real.log (1 / M (qSeq n)) ≤
          pBiasedTotalInf (qSeq n) ℱ := by
      filter_upwards [hEvPosM, hEvOneLe] with n hnM hnR
      have hrK : 2 * rSeq n ≤ 2 ^ (n + 1) := by
        have hFloor : (rSeq n : ℝ) ≤ (2 : ℝ) ^ (n + 1) * p :=
          Nat.floor_le (mul_nonneg (by positivity) hp.1.le)
        have hReal : (2 * rSeq n : ℝ) ≤ 2 ^ (n + 1) := by
          calc (2 * rSeq n : ℝ) ≤ 2 * ((2 : ℝ) ^ (n + 1) * p) := by linarith
            _ ≤ 2 * ((2 : ℝ) ^ (n + 1) * (1 / 2)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hp.2 (by positivity)) (by norm_num)
            _ = (2 : ℝ) ^ (n + 1) := by ring
        exact_mod_cast hReal
      exact pBiasedTotalInf_ge_bkkkl_dyadic hnR hrK ℱ hnM
        fun x ↦ Finset.le_sup' (fun y ↦ pBiasedCoordInf (qSeq n) y ℱ) (Finset.mem_univ x)
    have hTendLHS : Filter.Tendsto
        (fun n ↦ (1 / 16 : ℝ) * (pBiasedMeasure (qSeq n) ℱ * (1 - pBiasedMeasure (qSeq n) ℱ)) *
          Real.log (1 / M (qSeq n)))
        Filter.atTop
        (nhds ((1 / 16 : ℝ) * (pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ)) *
          Real.log (1 / M p))) := by
      have hMeas := (continuous_pBiasedMeasure ℱ).continuousAt.tendsto.comp hTendQ
      have hM := hContM.continuousAt.tendsto.comp hTendQ
      have hLog : Filter.Tendsto (fun n ↦ Real.log (1 / M (qSeq n))) Filter.atTop
          (nhds (Real.log (1 / M p))) :=
        (Real.continuousAt_log (one_div_pos.mpr hMPos).ne').tendsto.comp
          (tendsto_const_nhds.div hM hMPos.ne')
      exact ((tendsto_const_nhds.mul (hMeas.mul (tendsto_const_nhds.sub hMeas))).mul hLog)
    have hTendRHS : Filter.Tendsto (fun n ↦ pBiasedTotalInf (qSeq n) ℱ) Filter.atTop
        (nhds (pBiasedTotalInf p ℱ)) :=
      (continuous_pBiasedTotalInf ℱ).continuousAt.tendsto.comp hTendQ
    have hLim := le_of_tendsto_of_tendsto hTendLHS hTendRHS hEvBound
    have hLogMono : Real.log (1 / J) ≤ Real.log (1 / M p) :=
      Real.log_le_log (one_div_pos.mpr hJ) (one_div_le_one_div_of_le hMPos hMLeJ)
    calc (1 / 16 : ℝ) * (pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ)) * Real.log (1 / J)
        ≤ (1 / 16 : ℝ) * (pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ)) * Real.log (1 / M p) := by
          gcongr
      _ ≤ pBiasedTotalInf p ℱ := hLim

private lemma pBiasedMeasure_dual_compl {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (ℱ : Set (Finset X)) :
    pBiasedMeasure (1 - p) {A : Finset X | Aᶜ ∈ ℱ} = pBiasedMeasure p ℱ := by
  classical
  rw [pBiasedMeasure_def, pBiasedMeasure_def]
  let complEquiv : Finset X ≃ Finset X :=
    ⟨compl, compl, compl_compl, compl_compl⟩
  refine Fintype.sum_equiv complEquiv _ _ fun A ↦ ?_
  have hW : pBiasedWeight (1 - p) A = pBiasedWeight p Aᶜ := by
    rw [pBiasedWeight_def, pBiasedWeight_def, Finset.card_compl,
      Nat.sub_sub_self (Finset.card_le_univ A), sub_sub_cancel, mul_comm]
  dsimp only [complEquiv]
  by_cases hA : Aᶜ ∈ ℱ <;> simp [hA, hW]

private lemma pBiasedCoordInf_dual_compl {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (x : X) (ℱ : Set (Finset X)) :
    pBiasedCoordInf (1 - p) x {A : Finset X | Aᶜ ∈ ℱ} = pBiasedCoordInf p x ℱ := by
  classical
  rw [pBiasedCoordInf_def, pBiasedCoordInf_def, ← pBiasedMeasure_dual_compl p]
  congr 1
  ext A
  simp only [Set.mem_ofPred_eq, ne_eq, eq_iff_iff]
  have h1 : (insert x A)ᶜ = Aᶜ.erase x := by
    ext y; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]; tauto
  have h2 : (A.erase x)ᶜ = insert x Aᶜ := by
    ext y; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]; tauto
  rw [h1, h2]
  tauto

/-- **BKKKL $p$-biased total-influence inequality**: for any finite ground type $X$, any family
$\mathcal{F} \subseteq \mathcal{P}(X)$, any $p \in [0, 1]$, and any upper bound $J > 0$ on every
coordinate influence $\mathrm{Inf}_x^{(p)}(\mathcal{F})$,
$$\frac{1}{16}\,\mathrm{Var}_p(\mathcal{F})\,\log(1 / J) \le I_p(\mathcal{F}).$$ -/
theorem pBiasedTotalInf_ge_bkkkl {X : Type*} [Fintype X] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ℱ : Set (Finset X))
    {J : ℝ} (hJ : 0 < J) (hInf : ∀ x : X, pBiasedCoordInf p x ℱ ≤ J) :
    (1 / 16 : ℝ) * (pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ)) * Real.log (1 / J) ≤
      pBiasedTotalInf p ℱ := by
  classical
  rcases hp.1.eq_or_lt with rfl | hp0
  · have hMeas : pBiasedMeasure 0 ℱ = 0 ∨ pBiasedMeasure 0 ℱ = 1 := by
      rw [pBiasedMeasure_zero]; split_ifs <;> simp
    rcases hMeas with h0 | h1
    · simp [h0, pBiasedTotalInf_nonneg (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) ℱ]
    · simp [h1, pBiasedTotalInf_nonneg (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) ℱ]
  rcases hp.2.eq_or_lt with rfl | hp1
  · have hMeas : pBiasedMeasure 1 ℱ = 0 ∨ pBiasedMeasure 1 ℱ = 1 := by
      rw [pBiasedMeasure_one]; split_ifs <;> simp
    rcases hMeas with h0 | h1
    · simp [h0, pBiasedTotalInf_nonneg (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) ℱ]
    · simp [h1, pBiasedTotalInf_nonneg (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) ℱ]
  by_cases hpHalf : p ≤ 1 / 2
  · exact pBiasedTotalInf_ge_bkkkl_Ioc ⟨hp0, hpHalf⟩ ℱ hJ hInf
  · push Not at hpHalf
    let ℱ' : Set (Finset X) := {A : Finset X | Aᶜ ∈ ℱ}
    have h1p : 1 - p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨sub_pos.mpr hp1, by linarith⟩
    have hInf' : ∀ x : X, pBiasedCoordInf (1 - p) x ℱ' ≤ J := fun x ↦ by
      rw [pBiasedCoordInf_dual_compl]; exact hInf x
    have hB := pBiasedTotalInf_ge_bkkkl_Ioc h1p ℱ' hJ hInf'
    rw [pBiasedMeasure_dual_compl] at hB
    have hTot : pBiasedTotalInf (1 - p) ℱ' = pBiasedTotalInf p ℱ := by
      simp only [pBiasedTotalInf_def]
      exact Finset.sum_congr rfl fun x _ ↦ pBiasedCoordInf_dual_compl p x ℱ
    rwa [hTot] at hB

end BKKKL

/-! ### Bridge to `ProbabilityTheory.bernoulliHomMeasure` and `totalInfluence` -/

section ProbabilityBridge

/-- The image of a Boolean configuration event $A \subseteq (\iota \to \mathrm{Bool})$ in
$\mathcal{P}(\iota)$ via `BooleanFunction.boolSupport`. -/
def boolSupportFamily {ι : Type*} [Fintype ι] (A : Set (ι → Bool)) : Set (Finset ι) :=
  boolSupport '' A

/-- Definitional unfolding of `BooleanFunction.boolSupportFamily`. -/
lemma boolSupportFamily_def {ι : Type*} [Fintype ι] (A : Set (ι → Bool)) :
    boolSupportFamily A = boolSupport '' A := rfl

/-- Membership characterization for `BooleanFunction.boolSupportFamily`. -/
@[simp, grind =]
lemma mem_boolSupportFamily_iff {ι : Type*} [Fintype ι] {A : Set (ι → Bool)} {S : Finset ι} :
    S ∈ boolSupportFamily A ↔ (fun i ↦ @decide (i ∈ S) (Classical.propDecidable _)) ∈ A := by
  classical
  constructor
  · rintro ⟨ω, hω, rfl⟩
    have hEq : (fun i ↦ @decide (i ∈ boolSupport ω) (Classical.propDecidable _)) = ω := by
      ext i; cases h : ω i <;> simp [h]
    rwa [hEq]
  · intro hMem
    refine ⟨fun i ↦ @decide (i ∈ S) (Classical.propDecidable _), hMem, ?_⟩
    ext i
    simp

private lemma isUpperSet_boolSupportFamily {ι : Type*} [Fintype ι] {A : Set (ι → Bool)}
    (hA : IsUpperSet A) : IsUpperSet (boolSupportFamily A) := by
  classical
  intro S T hST hS
  rw [mem_boolSupportFamily_iff] at hS ⊢
  exact hA (fun i ↦ by
    by_cases hi : i ∈ S
    · simp [hi, hST hi]
    · simp [hi, Bool.false_le]) hS

/-- Under `ProbabilityTheory.bernoulliHomMeasure ι p`, the real probability of $A$ coincides with
`BooleanFunction.pBiasedMeasure (p : ℝ) (boolSupportFamily A)`. -/
theorem bernoulliHomMeasure_real_eq_pBiasedMeasure {ι : Type*} [Fintype ι]
    (p : unitInterval) (A : Set (ι → Bool)) :
    (ProbabilityTheory.bernoulliHomMeasure ι p).real A =
      pBiasedMeasure (p : ℝ) (boolSupportFamily A) := by
  classical
  rw [ProbabilityTheory.bernoulliHomMeasure_def,
    ProbabilityTheory.bernoulliProdMeasure_real_apply, tsum_fintype, pBiasedMeasure_def]
  refine Fintype.sum_equiv (boolSupportOrderIso ι) _ _ fun ω ↦ ?_
  have hMem : boolSupportOrderIso ι ω ∈ boolSupportFamily A ↔ ω ∈ A := by
    simp only [boolSupportOrderIso_apply, boolSupportFamily_def]
    exact ⟨fun ⟨ω', hω', hEq⟩ ↦ (boolSupport_inj.mp hEq) ▸ hω', fun hω ↦ ⟨ω, hω, rfl⟩⟩
  have hCoe : ((boolSupportOrderIso ι : (ι → Bool) ≃ Finset ι) ω) = boolSupport ω := rfl
  rw [hCoe]
  by_cases hω : ω ∈ A
  · have hS : boolSupport ω ∈ boolSupportFamily A := by
      simpa [boolSupportOrderIso_apply] using hMem.mpr hω
    simp only [Set.indicator_of_mem hω, pBiasedWeight_def]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hS h)]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      show Finset.univ.filter (fun i ↦ ω i = true) = boolSupport ω from rfl,
      show Finset.univ.filter (fun i ↦ ¬ω i = true) = (boolSupport ω)ᶜ by ext i; simp,
      Finset.card_compl]
  · have hS : boolSupport ω ∉ boolSupportFamily A := by
      simpa [boolSupportOrderIso_apply] using mt hMem.mp hω
    simp only [Set.indicator_of_notMem hω]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hS)]

/-- For an increasing event $A \subseteq (\iota \to \mathrm{Bool})$, homogeneous coordinate
influence coincides with `BooleanFunction.pBiasedCoordInf`. -/
theorem coordInfluence_const_eq_pBiasedCoordInf_of_isUpperSet {ι : Type*} [Fintype ι]
    (p : unitInterval) {A : Set (ι → Bool)} (hA : IsUpperSet A) (i : ι) :
    ProbabilityTheory.coordInfluence (fun _ ↦ p) A i =
      pBiasedCoordInf (p : ℝ) i (boolSupportFamily A) := by
  classical
  rw [ProbabilityTheory.coordInfluence_def, ← ProbabilityTheory.bernoulliHomMeasure_def,
    bernoulliHomMeasure_real_eq_pBiasedMeasure,
    pBiasedCoordInf_upperSet_eq (isUpperSet_boolSupportFamily hA)]
  congr 1
  ext S
  have hIns : ProbabilityTheory.setCoord (fun j ↦ @decide (j ∈ S) (Classical.propDecidable _))
      i true = fun j ↦ @decide (j ∈ insert i S) (Classical.propDecidable _) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · rw [ProbabilityTheory.setCoord_of_ne _ true hji]; simp [hji]
  have hEr : ProbabilityTheory.setCoord (fun j ↦ @decide (j ∈ S) (Classical.propDecidable _))
      i false = fun j ↦ @decide (j ∈ S.erase i) (Classical.propDecidable _) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · rw [ProbabilityTheory.setCoord_of_ne _ false hji]; simp [hji]
  simp only [Set.mem_ofPred_eq, mem_boolSupportFamily_iff, ProbabilityTheory.mem_pivotalSet]
  rw [hIns, hEr]

/-- For an increasing event $A \subseteq (\iota \to \mathrm{Bool})$, homogeneous total influence
coincides with `BooleanFunction.pBiasedTotalInf`. -/
theorem totalInfluence_const_eq_pBiasedTotalInf_of_isUpperSet {ι : Type*} [Fintype ι]
    (p : unitInterval) {A : Set (ι → Bool)} (hA : IsUpperSet A) :
    ProbabilityTheory.totalInfluence (fun _ ↦ p) A =
      pBiasedTotalInf (p : ℝ) (boolSupportFamily A) := by
  rw [ProbabilityTheory.totalInfluence_def, pBiasedTotalInf_def]
  exact Finset.sum_congr rfl fun i _ ↦ coordInfluence_const_eq_pBiasedCoordInf_of_isUpperSet p hA i

/-- **BKKKL inequality for increasing events under `ProbabilityTheory.bernoulliHomMeasure`**:
for any finite index type $\iota$, $p \in [0, 1]$, increasing event $A \subseteq (\iota \to
\mathrm{Bool})$, and $J > 0$ bounding every coordinate influence $\mathrm{Inf}_i^p(A)$,
$$\frac{1}{16}\,\mathbb{P}_p(A)\,(1 - \mathbb{P}_p(A))\,\log(1 / J) \le I^p(A).$$ -/
theorem totalInfluence_const_ge_bkkkl_of_isUpperSet {ι : Type*} [Fintype ι]
    (p : unitInterval) {A : Set (ι → Bool)} (hA : IsUpperSet A)
    {J : ℝ} (hJ : 0 < J)
    (hInf : ∀ i : ι, ProbabilityTheory.coordInfluence (fun _ ↦ p) A i ≤ J) :
    (1 / 16 : ℝ) * ((ProbabilityTheory.bernoulliHomMeasure ι p).real A *
        (1 - (ProbabilityTheory.bernoulliHomMeasure ι p).real A)) * Real.log (1 / J) ≤
      ProbabilityTheory.totalInfluence (fun _ ↦ p) A := by
  rw [bernoulliHomMeasure_real_eq_pBiasedMeasure,
    totalInfluence_const_eq_pBiasedTotalInf_of_isUpperSet p hA]
  refine pBiasedTotalInf_ge_bkkkl p.property (boolSupportFamily A) hJ fun i ↦ ?_
  rw [← coordInfluence_const_eq_pBiasedCoordInf_of_isUpperSet p hA i]
  exact hInf i

/-- **BKKKL inequality at the maximum coordinate influence**: for any nonempty finite index type
$\iota$, $p \in [0, 1]$, and increasing event $A \subseteq (\iota \to \mathrm{Bool})$, whenever
$J = \max_{i \in \iota} \mathrm{Inf}_i^p(A) > 0$,
$$\frac{1}{16}\,\mathbb{P}_p(A)\,(1 - \mathbb{P}_p(A))\,\log(1 / J) \le I^p(A).$$ -/
theorem totalInfluence_const_ge_bkkkl_max_of_isUpperSet {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : unitInterval) {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (hPos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι ↦ ProbabilityTheory.coordInfluence (fun _ ↦ p) A i)) :
    (1 / 16 : ℝ) * ((ProbabilityTheory.bernoulliHomMeasure ι p).real A *
        (1 - (ProbabilityTheory.bernoulliHomMeasure ι p).real A)) *
        Real.log (1 / Finset.univ.sup' Finset.univ_nonempty
          (fun i : ι ↦ ProbabilityTheory.coordInfluence (fun _ ↦ p) A i)) ≤
      ProbabilityTheory.totalInfluence (fun _ ↦ p) A :=
  totalInfluence_const_ge_bkkkl_of_isUpperSet p hA hPos fun i ↦
    Finset.le_sup' (fun j : ι ↦ ProbabilityTheory.coordInfluence (fun _ ↦ p) A j)
      (Finset.mem_univ i)

end ProbabilityBridge

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness on `Fin 2 → Bool`: the 2-bit disjunction $A = \{\omega \mid \omega_0 \lor
\omega_1\}$ at $p = 1/3$ has strictly positive variance, nontrivial coordinate influences $2/3$, and
strictly satisfies the BKKKL inequality with constant $1/16$. -/
theorem exists_bkkkl_witness_fin_two :
    ∃ (p : unitInterval) (A : Set (Fin 2 → Bool)),
      IsUpperSet A ∧
      0 < (ProbabilityTheory.bernoulliHomMeasure (Fin 2) p).real A *
        (1 - (ProbabilityTheory.bernoulliHomMeasure (Fin 2) p).real A) ∧
      (∀ i : Fin 2, ProbabilityTheory.coordInfluence (fun _ ↦ p) A i = 2 / 3) ∧
      (1 / 16 : ℝ) * ((ProbabilityTheory.bernoulliHomMeasure (Fin 2) p).real A *
          (1 - (ProbabilityTheory.bernoulliHomMeasure (Fin 2) p).real A)) *
          Real.log (1 / (2 / 3 : ℝ)) <
        ProbabilityTheory.totalInfluence (fun _ ↦ p) A := by
  let p : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let A : Set (Fin 2 → Bool) := {ω | ω 0 = true ∨ ω 1 = true}
  have hA : IsUpperSet A := by
    intro ω ω' hle hω
    rcases hω with h0 | h1
    · exact Or.inl (Bool.eq_true_of_true_le (h0 ▸ hle 0))
    · exact Or.inr (Bool.eq_true_of_true_le (h1 ▸ hle 1))
  have hFam : boolSupportFamily A = hittingFamily Finset.univ := by
    ext S
    rw [mem_boolSupportFamily_iff, mem_hittingFamily_iff]
    simp [A, Fin.exists_fin_two]
  have hProb : (ProbabilityTheory.bernoulliHomMeasure (Fin 2) p).real A = 5 / 9 := by
    rw [bernoulliHomMeasure_real_eq_pBiasedMeasure, hFam, pBiasedMeasure_hittingFamily]
    norm_num [p]
  have hCoord : ∀ i : Fin 2, ProbabilityTheory.coordInfluence (fun _ ↦ p) A i = 2 / 3 := fun i ↦ by
    rw [coordInfluence_const_eq_pBiasedCoordInf_of_isUpperSet p hA i, hFam,
      pBiasedCoordInf_upperSet_eq (isUpperSet_hittingFamily Finset.univ)]
    have hSet : {B : Finset (Fin 2) |
        insert i B ∈ hittingFamily (Finset.univ : Finset (Fin 2)) ∧
          B.erase i ∉ hittingFamily (Finset.univ : Finset (Fin 2))} =
        {B : Finset (Fin 2) | Disjoint B (Finset.univ.erase i)} := by
      ext B
      simp only [Set.mem_ofPred_eq, mem_hittingFamily_iff, Finset.mem_univ, true_and,
        Finset.disjoint_right, Finset.mem_erase]
      refine ⟨fun ⟨_, hNo⟩ j ⟨hji, _⟩ hB ↦ hNo ⟨j, hji, hB⟩,
        fun hDisj ↦ ⟨⟨i, Finset.mem_insert_self i B⟩,
          fun ⟨j, hjx, hjB⟩ ↦ hDisj ⟨hjx, trivial⟩ hjB⟩⟩
    rw [hSet, pBiasedMeasure_disjoint_from,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    norm_num [p]
  have hLogLt : Real.log (1 / (2 / 3 : ℝ)) < 1 := by
    have hPos : (0 : ℝ) < 3 / 2 := by norm_num
    have hIn := Real.log_le_sub_one_of_pos hPos
    rw [show (1 : ℝ) / (2 / 3 : ℝ) = 3 / 2 by norm_num]
    linarith
  have hTot : ProbabilityTheory.totalInfluence (fun _ ↦ p) A = 4 / 3 := by
    rw [ProbabilityTheory.totalInfluence_def, Fin.sum_univ_two, hCoord 0, hCoord 1]
    norm_num
  refine ⟨p, A, hA, ?_, hCoord, ?_⟩
  · rw [hProb]; norm_num
  · rw [hProb, hTot]
    nlinarith [Real.log_pos (show (1 : ℝ) < 1 / (2 / 3 : ℝ) by norm_num)]

end Witnesses

end BooleanFunction
