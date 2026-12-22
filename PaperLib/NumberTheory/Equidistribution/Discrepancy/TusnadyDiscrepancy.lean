module

public import PaperLib.Combinatorics.Discrepancy.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.Equidistribution.Discrepancy.DyadicDiscrepancy
import PaperLib.Probability.Gaussian.Discrepancy.BanaszczykPrefix
import PaperLib.Probability.GaussianDiscrepancy.GaussianScaling
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Log

/-!
# Nikolov's Combinatorial Tusnády Discrepancy Bound

Unconditional proof of Nikolov's (2017) $O_d((\log m)^{d - 1/2})$ combinatorial discrepancy
bound for axis-aligned lower-left boxes in $\mathbb{R}^d$ ($d \ge 1$), under standard Lean
axioms.

In dimension $d = 1$, sorting the points and assigning alternating signs $\pm 1$ yields the
exact bound $1$ for every finite configuration. In dimension $d = d' + 1 \ge 2$, the proof
sorts the configuration along coordinate $0$, maps the remaining $d'$ coordinates into
tie-safe rank space $\{0, \dots, 2^L - 1\}^{d'}$ with $L = \lceil \log_2 m \rceil$, embeds
each point as a unit vector in the Euclidean space indexed by $d'$-dimensional canonical
dyadic boxes, builds a symmetric Gaussian polytope from $d'$-dimensional binary prefix
decompositions via the Šidák–Khatri multi-slab lower bound, and applies Banaszczyk's prefix
vector balancing theorem to control all sorted prefixes simultaneously.

## Main results

* `PaperLib.NumberTheory.Discrepancy.exists_signVector_box_discrepancy_dim_one_le_one`: sharp
  $O(1)$ axis-aligned box discrepancy bound $1$ in dimension $1$.
* `PaperLib.NumberTheory.Discrepancy.exists_signVector_tusnady_box_discrepancy_le`: Nikolov's
  $O_d((\log m)^{d - 1/2})$ Tusnády combinatorial discrepancy bound for all $d \ge 1$ and
  $m \ge 2$.

## References

* A. Nikolov, *Tighter bounds for the discrepancy of boxes and polytopes*,
  Mathematika 63 (2017), no. 3, 1091–1113.
* Balázs Maga, *On the approximation of permutons*, arXiv:2605.02298 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory Set PaperLib
open scoped BigOperators Pointwise RealInnerProductSpace

namespace PaperLib.NumberTheory.Discrepancy

/-! ### 1. Downward-Closed Prefixes and Exact 1D Discrepancy -/

private lemma card_filter_lt {m r : ℕ} (hr : r ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ j.val < r).card = r := by
  have hbij :
      (Finset.univ : Finset (Fin r)).card =
        (Finset.univ.filter fun j : Fin m ↦ j.val < r).card := by
    refine Finset.card_bij (fun k _ ↦ (⟨k.val, lt_of_lt_of_le k.isLt hr⟩ : Fin m)) ?_ ?_ ?_
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
    · intro k₁ _ k₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← hbij, Finset.card_fin]

private lemma filter_eq_lt_card_of_downward {m : ℕ} (S : Finset (Fin m))
    (hdown : ∀ i j : Fin m, i ≤ j → j ∈ S → i ∈ S) :
    S = Finset.univ.filter (fun j : Fin m ↦ j.val < S.card) := by
  have hsub : S ⊆ Finset.univ.filter (fun j : Fin m ↦ j.val < S.card) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hinj :
        (Finset.univ : Finset (Fin (j.val + 1))).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun k : Fin (j.val + 1) ↦ (⟨k.val, by omega⟩ : Fin m))
        ?_ ?_
      · intro k _
        exact hdown ⟨k.val, by omega⟩ j (Nat.le_of_lt_succ k.isLt) hj
      · intro k₁ _ k₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
    rw [Finset.card_fin] at hinj
    omega
  have hcard : (Finset.univ.filter fun j : Fin m ↦ j.val < S.card).card = S.card :=
    card_filter_lt (by simpa using Finset.card_le_univ S)
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)

private lemma sum_alternating_lt {m : ℕ} :
    ∀ r : ℕ, r ≤ m →
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r),
        (if j.val % 2 = 0 then (1 : ℝ) else -1) = if r % 2 = 0 then 0 else 1
  | 0, _ => by
      simp
  | r + 1, hr => by
      let jr : Fin m := ⟨r, hr⟩
      have hset :
          Finset.univ.filter (fun j : Fin m ↦ j.val < r + 1) =
            insert jr (Finset.univ.filter (fun j : Fin m ↦ j.val < r)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jr]
        omega
      have hnotmem : jr ∉ Finset.univ.filter (fun j : Fin m ↦ j.val < r) := by
        simp [jr]
      rw [hset, Finset.sum_insert hnotmem, sum_alternating_lt r (Nat.le_of_succ_le hr)]
      change (if r % 2 = 0 then (1 : ℝ) else -1) + (if r % 2 = 0 then 0 else 1) =
        if (r + 1) % 2 = 0 then 0 else 1
      by_cases hpar : r % 2 = 0
      · have hpar' : (r + 1) % 2 ≠ 0 := by omega
        simp [hpar, hpar']
      · have hpar' : (r + 1) % 2 = 0 := by omega
        simp [hpar, hpar']

private lemma mem_boxFilter_iff {m d : ℕ} {P : Fin m → Fin d → ℝ} {t : Fin d → ℝ} {k : Fin m} :
    k ∈ @Finset.filter (Fin m) (fun k ↦ P k ≤ t)
        (fun _ ↦ Classical.propDecidable _) Finset.univ ↔ P k ≤ t := by
  simp

/-- In dimension `1`, every finite point configuration `P : Fin m → Fin 1 → ℝ` admits a
`±1` coloring `χ` whose discrepancy over every lower-left interval `(-∞, t]` is at most `1`. -/
theorem exists_signVector_box_discrepancy_dim_one_le_one (m : ℕ) (P : Fin m → Fin 1 → ℝ) :
    ∃ χ : Fin m → ℝ, Discrepancy.IsSignVector χ ∧
      ∀ t : Fin 1 → ℝ,
        |∑ k ∈ @Finset.filter (Fin m) (fun k ↦ P k ≤ t)
            (fun _ ↦ Classical.propDecidable _) Finset.univ, χ k| ≤ 1 := by
  classical
  let σ : Fin m ≃ Fin m := Tuple.sort (fun k : Fin m ↦ P k 0)
  have hσ : Monotone ((fun k : Fin m ↦ P k 0) ∘ σ) := Tuple.monotone_sort _
  let χ : Fin m → ℝ := fun k ↦ if (σ.symm k).val % 2 = 0 then (1 : ℝ) else -1
  have hχ : Discrepancy.IsSignVector χ := fun k ↦ by
    dsimp [χ]
    split_ifs <;> simp
  refine ⟨χ, hχ, fun t ↦ ?_⟩
  let S : Finset (Fin m) :=
    @Finset.filter (Fin m) (fun j ↦ (P ∘ σ) j ≤ t) (fun _ ↦ Classical.propDecidable _) Finset.univ
  have hreindex :
      ∑ k ∈ @Finset.filter (Fin m) (fun k ↦ P k ≤ t)
          (fun _ ↦ Classical.propDecidable _) Finset.univ, χ k =
        ∑ j ∈ S, (if j.val % 2 = 0 then (1 : ℝ) else -1) := by
    refine Finset.sum_bij (fun k _ ↦ σ.symm k) ?_ ?_ ?_ ?_
    · intro k hk
      have hkt : P k ≤ t := mem_boxFilter_iff.mp hk
      exact mem_boxFilter_iff.mpr (by simpa using hkt)
    · intro k₁ _ k₂ _ h
      exact σ.symm.injective h
    · intro j hj
      have hjt : (P ∘ σ) j ≤ t := mem_boxFilter_iff.mp hj
      exact ⟨σ j, mem_boxFilter_iff.mpr hjt, σ.symm_apply_apply j⟩
    · intro k _
      rfl
  have hdown : ∀ i j : Fin m, i ≤ j → j ∈ S → i ∈ S := by
    intro i j hij hj
    have hjt : (P ∘ σ) j ≤ t := mem_boxFilter_iff.mp hj
    refine mem_boxFilter_iff.mpr (fun idx ↦ ?_)
    fin_cases idx
    exact (hσ hij).trans (hjt 0)
  have hS : S = Finset.univ.filter (fun j : Fin m ↦ j.val < S.card) :=
    filter_eq_lt_card_of_downward S hdown
  rw [hreindex, hS, sum_alternating_lt S.card (by simpa using Finset.card_le_univ S)]
  split_ifs <;> norm_num

/-! ### 2. Higher-Dimensional Dyadic-Box Embedding and Banaszczyk Prefix Balancing -/

private abbrev DyadicBox (d' L : ℕ) := Fin d' → DyadicInterval L

private lemma clog_two_bounds {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ Nat.clog 2 m ∧ m ≤ 2 ^ Nat.clog 2 m ∧ 2 ^ Nat.clog 2 m < 2 * m ∧
      ((Nat.clog 2 m : ℝ) + 1) ≤ (3 / Real.log 2) * Real.log (m : ℝ) := by
  set L := Nat.clog 2 m
  have hL_pos : 1 ≤ L := Nat.clog_pos (by omega) (by omega)
  have hm_le : m ≤ 2 ^ L := Nat.le_pow_clog (by omega) m
  have hpow_pred_lt : 2 ^ (L - 1) < m := by
    by_contra h
    push Not at h
    have hle : L ≤ L - 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr h
    omega
  have hpow_lt : 2 ^ L < 2 * m := by
    have hsplit : 2 ^ L = 2 * 2 ^ (L - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hL_pos, pow_succ']
    omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hpow_pred_real : (2 : ℝ) ^ (L - 1) < (m : ℝ) := by exact_mod_cast hpow_pred_lt
  have hlog_pred : ((L - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (m : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) hpow_pred_real
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub hL_pos, Nat.cast_one]
  rw [hcast] at hlog_pred
  have hL_bound : (L : ℝ) + 1 ≤ (3 / Real.log 2) * Real.log (m : ℝ) := by
    have hmul : ((L : ℝ) + 1) * Real.log 2 ≤ 3 * Real.log (m : ℝ) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    linarith
  exact ⟨hL_pos, hm_le, hpow_lt, hL_bound⟩

private noncomputable def dyadicScale (d' L : ℕ) : ℝ :=
  (Real.sqrt (((L : ℝ) + 1) ^ d'))⁻¹

private lemma dyadicScale_pos (d' L : ℕ) : 0 < dyadicScale d' L := by
  dsimp [dyadicScale]
  have hbase : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  exact inv_pos.mpr (Real.sqrt_pos.mpr (pow_pos hbase d'))

private lemma dyadicScale_sq (d' L : ℕ) :
    (dyadicScale d' L) ^ 2 = (((L : ℝ) + 1) ^ d')⁻¹ := by
  dsimp [dyadicScale]
  rw [inv_pow, Real.sq_sqrt (by positivity)]

private noncomputable def pointVec {d' m L : ℕ} (P' : Fin m → Fin (d' + 1) → ℝ) (j : Fin m) :
    EuclideanSpace ℝ (DyadicBox d' L) :=
  WithLp.toLp 2 (fun Q : DyadicBox d' L ↦
    if ∀ i : Fin d', memDyadicInterval (Q i) (coordRank P' i.succ j) then
      dyadicScale d' L
    else 0)

private noncomputable def boxVec (d' L : ℕ) (R : Fin d' → Fin (2 ^ L + 1)) :
    EuclideanSpace ℝ (DyadicBox d' L) :=
  WithLp.toLp 2 (fun Q : DyadicBox d' L ↦
    if ∀ i : Fin d', Q i ∈ dyadicPrefixDecomp L (R i).val then
      dyadicScale d' L
    else 0)

private lemma norm_pointVec_le_one {d' m L : ℕ} (hm_le : m ≤ 2 ^ L)
    (P' : Fin m → Fin (d' + 1) → ℝ) (j : Fin m) :
    ‖pointVec (L := L) P' j‖ ≤ 1 := by
  have hsq : ‖pointVec (L := L) P' j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let S : Fin d' → Finset (DyadicInterval L) := fun i ↦
      Finset.univ.filter fun I : DyadicInterval L ↦ memDyadicInterval I (coordRank P' i.succ j)
    have hsum :
        ∑ Q : DyadicBox d' L, ‖(pointVec (L := L) P' j).ofLp Q‖ ^ 2 =
          ∑ Q ∈ Fintype.piFinset S, (dyadicScale d' L) ^ 2 := by
      have hfilt :
          Finset.univ.filter (fun Q : DyadicBox d' L ↦ Q ∈ Fintype.piFinset S) =
            Fintype.piFinset S := by
        ext Q; simp
      calc
        ∑ Q : DyadicBox d' L, ‖(pointVec (L := L) P' j).ofLp Q‖ ^ 2
            = ∑ Q : DyadicBox d' L,
                if Q ∈ Fintype.piFinset S then (dyadicScale d' L) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun Q _ ↦ ?_
              have hmem :
                  Q ∈ Fintype.piFinset S ↔
                    ∀ i : Fin d', memDyadicInterval (Q i) (coordRank P' i.succ j) := by
                simp [Fintype.mem_piFinset, S]
              dsimp [pointVec]
              split_ifs with h1 h2 h2
              · exact sq_abs _
              · exact False.elim (h2 (hmem.mpr h1))
              · exact False.elim (h1 (hmem.mp h2))
              · simp
        _ = ∑ Q ∈ Finset.univ.filter (fun Q : DyadicBox d' L ↦ Q ∈ Fintype.piFinset S),
              (dyadicScale d' L) ^ 2 := by
              rw [Finset.sum_filter]
        _ = ∑ Q ∈ Fintype.piFinset S, (dyadicScale d' L) ^ 2 := by rw [hfilt]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
    have hcard : ∏ i : Fin d', (S i).card = (L + 1) ^ d' := by
      calc
        ∏ i : Fin d', (S i).card = ∏ _ : Fin d', (L + 1) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact card_filter_memDyadicInterval ((coordRank_lt P' i.succ j).trans_le hm_le)
        _ = (L + 1) ^ d' := by simp
    rw [hcard, dyadicScale_sq]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (pointVec (L := L) P' j)]

private lemma norm_boxVec_le_one (d' L : ℕ) (R : Fin d' → Fin (2 ^ L + 1)) :
    ‖boxVec d' L R‖ ≤ 1 := by
  have hsq : ‖boxVec d' L R‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let S : Fin d' → Finset (DyadicInterval L) := fun i ↦ dyadicPrefixDecomp L (R i).val
    have hsum :
        ∑ Q : DyadicBox d' L, ‖(boxVec d' L R).ofLp Q‖ ^ 2 =
          ((∏ i : Fin d', (S i).card : ℕ) : ℝ) * (dyadicScale d' L) ^ 2 := by
      calc
        ∑ Q : DyadicBox d' L, ‖(boxVec d' L R).ofLp Q‖ ^ 2
            = ∑ Q : DyadicBox d' L,
                if Q ∈ Fintype.piFinset S then (dyadicScale d' L) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun Q _ ↦ ?_
              have hmem :
                  Q ∈ Fintype.piFinset S ↔
                    ∀ i : Fin d', Q i ∈ dyadicPrefixDecomp L (R i).val := by
                simp [Fintype.mem_piFinset, S]
              dsimp [boxVec]
              split_ifs with h1 h2 h2
              · exact sq_abs _
              · exact False.elim (h2 (hmem.mpr h1))
              · exact False.elim (h1 (hmem.mp h2))
              · simp
        _ = ∑ Q ∈ Fintype.piFinset S, (dyadicScale d' L) ^ 2 := by
              rw [← Finset.sum_filter]
              congr 1
              ext Q; simp
        _ = ((∏ i : Fin d', (S i).card : ℕ) : ℝ) * (dyadicScale d' L) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
    rw [hsum, dyadicScale_sq]
    have hprod_le : ∏ i : Fin d', (S i).card ≤ (L + 1) ^ d' := by
      calc
        ∏ i : Fin d', (S i).card ≤ ∏ _ : Fin d', (L + 1) :=
          Finset.prod_le_prod fun i _ ↦ card_dyadicPrefixDecomp_le L (R i).val
        _ = (L + 1) ^ d' := by simp
    have hprod_real : ((∏ i : Fin d', (S i).card : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ d' := by
      exact_mod_cast hprod_le
    calc
      ((∏ i : Fin d', (S i).card : ℕ) : ℝ) * (((L : ℝ) + 1) ^ d')⁻¹
          ≤ ((L : ℝ) + 1) ^ d' * (((L : ℝ) + 1) ^ d')⁻¹ :=
            mul_le_mul_of_nonneg_right hprod_real (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (boxVec d' L R)]

private lemma inner_boxVec_pointVec {d' m L : ℕ} (P' : Fin m → Fin (d' + 1) → ℝ)
    (R : Fin d' → Fin (2 ^ L + 1)) (j : Fin m) :
    ⟪boxVec d' L R, pointVec (L := L) P' j⟫ =
      if ∀ i : Fin d', coordRank P' i.succ j < (R i).val then
        (dyadicScale d' L) ^ 2
      else 0 := by
  rw [PiLp.inner_apply]
  let T : Fin d' → Finset (DyadicInterval L) := fun i ↦
    (dyadicPrefixDecomp L (R i).val).filter fun I ↦
      memDyadicInterval I (coordRank P' i.succ j)
  have hsum :
      ∑ Q : DyadicBox d' L, ⟪(boxVec d' L R).ofLp Q, (pointVec (L := L) P' j).ofLp Q⟫ =
        ((∏ i : Fin d', (T i).card : ℕ) : ℝ) * (dyadicScale d' L) ^ 2 := by
    calc
      ∑ Q : DyadicBox d' L, ⟪(boxVec d' L R).ofLp Q, (pointVec (L := L) P' j).ofLp Q⟫
          = ∑ Q : DyadicBox d' L,
              if Q ∈ Fintype.piFinset T then (dyadicScale d' L) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun Q _ ↦ ?_
            have hmem :
                Q ∈ Fintype.piFinset T ↔
                  (∀ i : Fin d', Q i ∈ dyadicPrefixDecomp L (R i).val) ∧
                    (∀ i : Fin d', memDyadicInterval (Q i) (coordRank P' i.succ j)) := by
              simp [Fintype.mem_piFinset, T, forall_and]
            simp only [hmem]
            dsimp [boxVec, pointVec]
            split_ifs <;> first | tauto | simp [sq]
      _ = ∑ Q ∈ Fintype.piFinset T, (dyadicScale d' L) ^ 2 := by
            rw [← Finset.sum_filter]
            congr 1
            ext Q; simp
      _ = ((∏ i : Fin d', (T i).card : ℕ) : ℝ) * (dyadicScale d' L) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
  rw [hsum]
  have hcard_i (i : Fin d') :
      (T i).card = if coordRank P' i.succ j < (R i).val then 1 else 0 := by
    have hRle : (R i).val ≤ 2 ^ L := Nat.lt_succ_iff.mp (R i).isLt
    split_ifs with hlt
    · obtain ⟨I, hI_mem, hI_in⟩ := (mem_dyadicPrefixDecomp_iff hRle).mpr hlt
      have hTeq : T i = {I} := by
        ext J
        simp only [T, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hJ_mem, hJ_in⟩
          by_contra hne
          exact pairwiseDisjoint_dyadicPrefixDecomp hRle J hJ_mem I hI_mem hne
            (coordRank P' i.succ j) ⟨hJ_in, hI_in⟩
        · rintro rfl
          exact ⟨hI_mem, hI_in⟩
      rw [hTeq, Finset.card_singleton]
    · have hTeq : T i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro I hI
        rw [Finset.mem_filter] at hI
        exact hlt ((mem_dyadicPrefixDecomp_iff hRle).mp ⟨I, hI.1, hI.2⟩)
      rw [hTeq, Finset.card_empty]
  split_ifs with hall
  · have hprod : ∏ i : Fin d', (T i).card = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp only [hcard_i i, hall i, ↓reduceIte]
    rw [hprod, Nat.cast_one, one_mul]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hprod : ∏ i : Fin d', (T i).card = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp only [hcard_i i₀, not_lt.mpr hi₀, ↓reduceIte]
    rw [hprod, Nat.cast_zero, zero_mul]

private noncomputable def polytopeThreshold (d' m L : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log (8 * ((m : ℝ) + 1) * (((2 ^ L + 1) ^ d' : ℕ) : ℝ))) + 1

private lemma stdGaussian_boxPolytope_ge (d' m L : ℕ) (hm : 2 ≤ m) :
    1 - 1 / (4 * ((m : ℝ) + 1)) ≤
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (DyadicBox d' L))).real
        (⋂ R ∈ (Finset.univ : Finset (Fin d' → Fin (2 ^ L + 1))),
          ProbabilityTheory.gaussianStrip (boxVec d' L R) (polytopeThreshold d' m L)) := by
  let lam := polytopeThreshold d' m L
  let M : ℕ := (2 ^ L + 1) ^ d'
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := pow_pos (Nat.succ_pos _) d'
    exact_mod_cast this
  have hM_card : Fintype.card (Fin d' → Fin (2 ^ L + 1)) = M := by
    simp [M]
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have harg_ge_one : (1 : ℝ) ≤ 8 * ((m : ℝ) + 1) * (M : ℝ) := by
    have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by
      have : 1 ≤ M := Nat.one_le_pow d' _ (Nat.succ_pos _)
      exact_mod_cast this
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log (8 * ((m : ℝ) + 1) * (M : ℝ)) :=
    Real.log_nonneg harg_ge_one
  have hlam_ge_one : 1 ≤ lam := by
    dsimp [lam, polytopeThreshold]
    linarith [Real.sqrt_nonneg (2 * Real.log (8 * ((m : ℝ) + 1) * (M : ℝ)))]
  have hlam_sq : 2 * Real.log (8 * ((m : ℝ) + 1) * (M : ℝ)) ≤ lam ^ 2 := by
    have hsq : Real.sqrt (2 * Real.log (8 * ((m : ℝ) + 1) * (M : ℝ))) ^ 2 =
        2 * Real.log (8 * ((m : ℝ) + 1) * (M : ℝ)) :=
      Real.sq_sqrt (by linarith)
    have hrt_nonneg : 0 ≤ Real.sqrt (2 * Real.log (8 * ((m : ℝ) + 1) * (M : ℝ))) :=
      Real.sqrt_nonneg _
    dsimp [lam, polytopeThreshold]
    nlinarith
  have hexp_le : Real.exp (-lam ^ 2 / 2) ≤ (8 * ((m : ℝ) + 1) * (M : ℝ))⁻¹ := by
    calc
      Real.exp (-lam ^ 2 / 2)
          ≤ Real.exp (-Real.log (8 * ((m : ℝ) + 1) * (M : ℝ))) := by
            apply Real.exp_le_exp.mpr
            linarith
      _ = (8 * ((m : ℝ) + 1) * (M : ℝ))⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hpoly := ProbabilityTheory.stdGaussian_real_polytope_ge
    (E := EuclideanSpace ℝ (DyadicBox d' L))
    (Finset.univ : Finset (Fin d' → Fin (2 ^ L + 1)))
    (fun R ↦ boxVec d' L R) (fun _ ↦ lam)
    (fun R _ ↦ norm_boxVec_le_one d' L R)
    (fun _ _ ↦ hlam_ge_one)
  have hsum_exp :
      2 * ∑ _R ∈ (Finset.univ : Finset (Fin d' → Fin (2 ^ L + 1))), Real.exp (-lam ^ 2 / 2) ≤
        1 / (4 * ((m : ℝ) + 1)) := by
    rw [Finset.sum_const, Finset.card_univ, hM_card, nsmul_eq_mul]
    calc
      2 * ((M : ℝ) * Real.exp (-lam ^ 2 / 2))
          ≤ 2 * ((M : ℝ) * (8 * ((m : ℝ) + 1) * (M : ℝ))⁻¹) := by
            gcongr
      _ = 1 / (4 * ((m : ℝ) + 1)) := by
            field_simp [hM_pos.ne', hm1_pos.ne']
            ring
  have hexp_chain :
      1 - 1 / (4 * ((m : ℝ) + 1)) ≤
        Real.exp (-2 * ∑ _R ∈ (Finset.univ : Finset (Fin d' → Fin (2 ^ L + 1))),
          Real.exp (-lam ^ 2 / 2)) := by
    calc
      1 - 1 / (4 * ((m : ℝ) + 1))
          = -(1 / (4 * ((m : ℝ) + 1))) + 1 := by ring
      _ ≤ Real.exp (-(1 / (4 * ((m : ℝ) + 1)))) := Real.add_one_le_exp _
      _ ≤ Real.exp (-2 * ∑ _R ∈ (Finset.univ : Finset (Fin d' → Fin (2 ^ L + 1))),
            Real.exp (-lam ^ 2 / 2)) := by
            apply Real.exp_le_exp.mpr
            linarith
  exact hexp_chain.trans hpoly

private noncomputable def tusnadyConst (d' : ℕ) : ℝ :=
  20000 * (3 / Real.log 2) ^ d' *
    (Real.sqrt (2 * (Real.log (16 * (2 : ℝ) ^ d') / Real.log 2 + ((d' + 1 : ℕ) : ℝ))) +
      (Real.sqrt (Real.log 2))⁻¹)

private lemma tusnadyConst_pos (d' : ℕ) : 0 < tusnadyConst d' := by
  dsimp [tusnadyConst]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_inv : 0 < (Real.sqrt (Real.log 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hlog2)
  have hsqrt_nonneg :
      0 ≤ Real.sqrt (2 * (Real.log (16 * (2 : ℝ) ^ d') / Real.log 2 + ((d' + 1 : ℕ) : ℝ))) :=
    Real.sqrt_nonneg _
  have hsum :
      0 < Real.sqrt (2 * (Real.log (16 * (2 : ℝ) ^ d') / Real.log 2 + ((d' + 1 : ℕ) : ℝ))) +
        (Real.sqrt (Real.log 2))⁻¹ := by linarith
  positivity

private lemma tusnady_asymptotic_bound (d' m : ℕ) (hm : 2 ≤ m) :
    20000 * (((Nat.clog 2 m : ℝ) + 1) ^ d') * polytopeThreshold d' m (Nat.clog 2 m) ≤
      tusnadyConst d' * (Real.log (m : ℝ)) ^ (((d' + 1 : ℕ) : ℝ) - 1 / 2) := by
  set L := Nat.clog 2 m
  obtain ⟨_, _, hpow_lt, hL_bound⟩ := clog_two_bounds hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hlogm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hlog2_pos hlog2_le
  have hpow_fac :
      (((L : ℝ) + 1) ^ d') ≤ (3 / Real.log 2) ^ d' * (Real.log (m : ℝ)) ^ d' := by
    calc
      ((L : ℝ) + 1) ^ d' ≤ ((3 / Real.log 2) * Real.log (m : ℝ)) ^ d' :=
        pow_le_pow_left₀ (by positivity) hL_bound d'
      _ = (3 / Real.log 2) ^ d' * (Real.log (m : ℝ)) ^ d' := mul_pow _ _ _
  have hM_le : (((2 ^ L + 1) ^ d' : ℕ) : ℝ) ≤ (2 * (m : ℝ)) ^ d' := by
    have hpow_lt' : 2 ^ L < 2 * m := hpow_lt
    have hnat : (2 ^ L + 1) ^ d' ≤ (2 * m) ^ d' := Nat.pow_le_pow_left (by omega) d'
    exact_mod_cast hnat
  have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  have harg_le :
      8 * ((m : ℝ) + 1) * (((2 ^ L + 1) ^ d' : ℕ) : ℝ) ≤
        (16 * (2 : ℝ) ^ d') * (m : ℝ) ^ (d' + 1) := by
    calc
      8 * ((m : ℝ) + 1) * (((2 ^ L + 1) ^ d' : ℕ) : ℝ)
          ≤ 8 * (2 * (m : ℝ)) * (2 * (m : ℝ)) ^ d' := by gcongr
      _ = (16 * (2 : ℝ) ^ d') * (m : ℝ) ^ (d' + 1) := by
            rw [mul_pow, pow_succ']
            ring
  let A : ℝ := 16 * (2 : ℝ) ^ d'
  have hA_ge_one : 1 ≤ A := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ d' := one_le_pow₀ (by norm_num)
    dsimp [A]
    linarith
  have hlogA_nonneg : 0 ≤ Real.log A := Real.log_nonneg hA_ge_one
  let B : ℝ := Real.log A / Real.log 2 + ((d' + 1 : ℕ) : ℝ)
  have hlog_bound :
      Real.log (8 * ((m : ℝ) + 1) * (((2 ^ L + 1) ^ d' : ℕ) : ℝ)) ≤
        B * Real.log (m : ℝ) := by
    have harg_pos : (0 : ℝ) < 8 * ((m : ℝ) + 1) * (((2 ^ L + 1) ^ d' : ℕ) : ℝ) := by
      have : 0 < (2 ^ L + 1) ^ d' := pow_pos (Nat.succ_pos _) d'
      positivity
    have hstep1 :
        Real.log (8 * ((m : ℝ) + 1) * (((2 ^ L + 1) ^ d' : ℕ) : ℝ)) ≤
          Real.log (A * (m : ℝ) ^ (d' + 1)) :=
      Real.log_le_log harg_pos harg_le
    have hrhs_log :
        Real.log (A * (m : ℝ) ^ (d' + 1)) =
          Real.log A + ((d' + 1 : ℕ) : ℝ) * Real.log (m : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [hrhs_log] at hstep1
    have hA_le : Real.log A ≤ (Real.log A / Real.log 2) * Real.log (m : ℝ) := by
      have hratio : 1 ≤ Real.log (m : ℝ) / Real.log 2 :=
        (one_le_div hlog2_pos).mpr hlog2_le
      calc
        Real.log A = Real.log A * 1 := (mul_one _).symm
        _ ≤ Real.log A * (Real.log (m : ℝ) / Real.log 2) :=
              mul_le_mul_of_nonneg_left hratio hlogA_nonneg
        _ = (Real.log A / Real.log 2) * Real.log (m : ℝ) := by ring
    dsimp [B]
    linarith
  have hlam_bound :
      polytopeThreshold d' m L ≤
        (Real.sqrt (2 * B) + (Real.sqrt (Real.log 2))⁻¹) * Real.sqrt (Real.log (m : ℝ)) := by
    have hsqrt1 :
        Real.sqrt (2 * Real.log (8 * ((m : ℝ) + 1) * (((2 ^ L + 1) ^ d' : ℕ) : ℝ))) ≤
          Real.sqrt (2 * B) * Real.sqrt (Real.log (m : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt2 : 1 ≤ (Real.sqrt (Real.log 2))⁻¹ * Real.sqrt (Real.log (m : ℝ)) := by
      have hle : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (m : ℝ)) :=
        Real.sqrt_le_sqrt hlog2_le
      have hpos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
      calc
        (1 : ℝ) = (Real.sqrt (Real.log 2))⁻¹ * Real.sqrt (Real.log 2) :=
          (inv_mul_cancel₀ hpos.ne').symm
        _ ≤ (Real.sqrt (Real.log 2))⁻¹ * Real.sqrt (Real.log (m : ℝ)) := by gcongr
    dsimp [polytopeThreshold]
    linarith
  have hrpow :
      (Real.log (m : ℝ)) ^ d' * Real.sqrt (Real.log (m : ℝ)) =
        (Real.log (m : ℝ)) ^ (((d' + 1 : ℕ) : ℝ) - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log (m : ℝ)) d',
      ← Real.rpow_add hlogm_pos]
    congr 1
    push_cast
    ring
  have hlam_nonneg : 0 ≤ polytopeThreshold d' m L := by
    dsimp [polytopeThreshold]
    linarith [Real.sqrt_nonneg (2 * Real.log (8 * ((m : ℝ) + 1) * (((2 ^ L + 1) ^ d' : ℕ) : ℝ)))]
  calc
    20000 * (((L : ℝ) + 1) ^ d') * polytopeThreshold d' m L
        ≤ 20000 * ((3 / Real.log 2) ^ d' * (Real.log (m : ℝ)) ^ d') *
            ((Real.sqrt (2 * B) + (Real.sqrt (Real.log 2))⁻¹) *
              Real.sqrt (Real.log (m : ℝ))) := by
          gcongr
    _ = tusnadyConst d' * ((Real.log (m : ℝ)) ^ d' * Real.sqrt (Real.log (m : ℝ))) := by
          dsimp [tusnadyConst, B, A]
          ring
    _ = tusnadyConst d' * (Real.log (m : ℝ)) ^ (((d' + 1 : ℕ) : ℝ) - 1 / 2) := by
          rw [hrpow]

private lemma exists_signVector_tusnady_box_discrepancy_succ (d' : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ), 2 ≤ m → ∀ P : Fin m → Fin (d' + 1) → ℝ,
      ∃ χ : Fin m → ℝ, Discrepancy.IsSignVector χ ∧
        ∀ t : Fin (d' + 1) → ℝ,
          |∑ k ∈ @Finset.filter (Fin m) (fun k ↦ P k ≤ t)
              (fun _ ↦ Classical.propDecidable _) Finset.univ, χ k| ≤
          K * (Real.log (m : ℝ)) ^ (((d' + 1 : ℕ) : ℝ) - 1 / 2) := by
  classical
  refine ⟨tusnadyConst d', tusnadyConst_pos d', fun m hm P ↦ ?_⟩
  let σ : Fin m ≃ Fin m := Tuple.sort (fun k : Fin m ↦ P k 0)
  have hσ : Monotone ((fun k : Fin m ↦ P k 0) ∘ σ) := Tuple.monotone_sort _
  let P' : Fin m → Fin (d' + 1) → ℝ := P ∘ σ
  set L := Nat.clog 2 m
  obtain ⟨_, hm_le, _, _⟩ := clog_two_bounds hm
  let E := EuclideanSpace ℝ (DyadicBox d' L)
  let lam := polytopeThreshold d' m L
  let Kset : Set E :=
    ⋂ R ∈ (Finset.univ : Finset (Fin d' → Fin (2 ^ L + 1))),
      ProbabilityTheory.gaussianStrip (boxVec d' L R) lam
  have hK_closed : IsClosed Kset :=
    isClosed_biInter fun R _ ↦ ProbabilityTheory.isClosed_gaussianStrip (boxVec d' L R) lam
  have hK_conv : Convex ℝ Kset :=
    convex_iInter fun R ↦ convex_iInter fun _ ↦
      ProbabilityTheory.convex_gaussianStrip (boxVec d' L R) lam
  have hK_sym : ∀ x ∈ Kset, -x ∈ Kset := by
    intro x hx
    simp only [Kset, Set.mem_iInter] at hx ⊢
    intro R hR
    exact ProbabilityTheory.neg_mem_gaussianStrip (hx R hR)
  have hK_meas : 1 - 1 / (4 * ((m : ℝ) + 1)) ≤ (ProbabilityTheory.stdGaussian E).real Kset :=
    stdGaussian_boxPolytope_ge d' m L hm
  obtain ⟨ε, hε, hprefix⟩ :=
    ProbabilityTheory.exists_signVector_prefix_sum_mem_banaszczyk
      hK_closed hK_conv hK_sym hK_meas
      (v := fun j : Fin m ↦ pointVec (L := L) P' j)
      (fun j ↦ norm_pointVec_le_one hm_le P' j)
  let χ : Fin m → ℝ := ε ∘ σ.symm
  refine ⟨χ, hε.comp σ.symm, fun t ↦ ?_⟩
  let S₀ : Finset (Fin m) :=
    @Finset.filter (Fin m) (fun j ↦ P' j 0 ≤ t 0) (fun _ ↦ Classical.propDecidable _) Finset.univ
  have hdown₀ : ∀ i j : Fin m, i ≤ j → j ∈ S₀ → i ∈ S₀ := by
    intro i j hij hj
    have hjt : P' j 0 ≤ t 0 := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hσ hij).trans hjt⟩
  have hS₀ : S₀ = Finset.univ.filter (fun j : Fin m ↦ j.val < S₀.card) :=
    filter_eq_lt_card_of_downward S₀ hdown₀
  let k₀ : ℕ := S₀.card
  have hk₀_le : k₀ ≤ m := by simpa [k₀] using Finset.card_le_univ S₀
  let R : Fin d' → Fin (2 ^ L + 1) := fun i ↦
    ⟨rankThreshold P' i.succ (t i.succ),
      Nat.lt_succ_of_le ((rankThreshold_le P' i.succ (t i.succ)).trans hm_le)⟩
  have hmem_box_iff (j : Fin m) :
      P' j ≤ t ↔
        j.val < k₀ ∧ ∀ i : Fin d', coordRank P' i.succ j < (R i).val := by
    constructor
    · intro hle
      have hj0 : j ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle 0⟩
      rw [hS₀, Finset.mem_filter] at hj0
      refine ⟨hj0.2, fun i ↦ ?_⟩
      exact (le_iff_coordRank_lt_rankThreshold P' i.succ j (t i.succ)).mp (hle i.succ)
    · rintro ⟨hj0, hrest⟩ idx
      refine Fin.cases ?_ (fun i ↦ ?_) idx
      · have hjS₀ : j ∈ S₀ := by
          rw [hS₀]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
        exact (Finset.mem_filter.mp hjS₀).2
      · exact (le_iff_coordRank_lt_rankThreshold P' i.succ j (t i.succ)).mpr (hrest i)
  have hreindex :
      ∑ k ∈ @Finset.filter (Fin m) (fun k ↦ P k ≤ t)
          (fun _ ↦ Classical.propDecidable _) Finset.univ, χ k =
        ∑ j ∈ (Finset.univ.filter fun j : Fin m ↦ j.val < k₀).filter
            (fun j ↦ ∀ i : Fin d', coordRank P' i.succ j < (R i).val), ε j := by
    refine Finset.sum_bij (fun k _ ↦ σ.symm k) ?_ ?_ ?_ ?_
    · intro k hk
      have hkt : P' (σ.symm k) ≤ t := by
        simpa [P'] using mem_boxFilter_iff.mp hk
      have hiff := (hmem_box_iff (σ.symm k)).mp hkt
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiff.1⟩, hiff.2⟩
    · intro k₁ _ k₂ _ h
      exact σ.symm.injective h
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_filter] at hj
      have hjt : P (σ j) ≤ t := (hmem_box_iff j).mpr ⟨hj.1.2, hj.2⟩
      exact ⟨σ j, mem_boxFilter_iff.mpr hjt, σ.symm_apply_apply j⟩
    · intro k _
      rfl
  obtain ⟨y, hyK, hy_eq⟩ := Set.mem_smul_set.mp (hprefix k₀ hk₀_le)
  have hy_strip : |⟪boxVec d' L R, y⟫| ≤ lam := by
    have hyR : y ∈ ProbabilityTheory.gaussianStrip (boxVec d' L R) lam := by
      simp only [Kset, Set.mem_iInter] at hyK
      exact hyK R (Finset.mem_univ R)
    exact ProbabilityTheory.mem_gaussianStrip_iff.mp hyR
  have hinner_bound :
      |⟪boxVec d' L R, ∑ j : Fin m with j.val < k₀, ε j • pointVec (L := L) P' j⟫| ≤
        20000 * lam := by
    rw [← hy_eq, inner_smul_right, abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  have hinner_eq :
      ⟪boxVec d' L R, ∑ j : Fin m with j.val < k₀, ε j • pointVec (L := L) P' j⟫ =
        (dyadicScale d' L) ^ 2 *
          ∑ j ∈ (Finset.univ.filter fun j : Fin m ↦ j.val < k₀).filter
              (fun j ↦ ∀ i : Fin d', coordRank P' i.succ j < (R i).val), ε j := by
    rw [inner_sum]
    conv_rhs => rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_boxVec_pointVec P' R j]
    split_ifs <;> ring
  rw [hinner_eq, abs_mul, abs_of_nonneg (sq_nonneg _)] at hinner_bound
  have hsum_le :
      |∑ j ∈ (Finset.univ.filter fun j : Fin m ↦ j.val < k₀).filter
          (fun j ↦ ∀ i : Fin d', coordRank P' i.succ j < (R i).val), ε j| ≤
        20000 * (((L : ℝ) + 1) ^ d') * lam := by
    have hmul := mul_le_mul_of_nonneg_left hinner_bound
      (show (0 : ℝ) ≤ ((L : ℝ) + 1) ^ d' by positivity)
    have hcancel : ((L : ℝ) + 1) ^ d' * (dyadicScale d' L) ^ 2 = 1 := by
      rw [dyadicScale_sq]
      exact mul_inv_cancel₀ (by positivity)
    calc
      |∑ j ∈ (Finset.univ.filter fun j : Fin m ↦ j.val < k₀).filter
            (fun j ↦ ∀ i : Fin d', coordRank P' i.succ j < (R i).val), ε j|
          = (((L : ℝ) + 1) ^ d' * (dyadicScale d' L) ^ 2) *
              |∑ j ∈ (Finset.univ.filter fun j : Fin m ↦ j.val < k₀).filter
                  (fun j ↦ ∀ i : Fin d', coordRank P' i.succ j < (R i).val), ε j| := by
            rw [hcancel, one_mul]
      _ = ((L : ℝ) + 1) ^ d' * ((dyadicScale d' L) ^ 2 *
              |∑ j ∈ (Finset.univ.filter fun j : Fin m ↦ j.val < k₀).filter
                  (fun j ↦ ∀ i : Fin d', coordRank P' i.succ j < (R i).val), ε j|) := by
            ring
      _ ≤ ((L : ℝ) + 1) ^ d' * (20000 * lam) := hmul
      _ = 20000 * (((L : ℝ) + 1) ^ d') * lam := by ring
  rw [hreindex]
  exact hsum_le.trans (tusnady_asymptotic_bound d' m hm)

/-! ### 3. Main Theorem and Non-Degenerate Witness -/

/-- **Nikolov's Tusnády combinatorial discrepancy bound**: for every dimension `d ≥ 1`, there
exists a constant `K > 0` depending only on `d` such that every `m`-point configuration
`P : Fin m → Fin d → ℝ` (`m ≥ 2`) admits a `±1` coloring `χ` whose discrepancy over every
axis-aligned lower-left box `{x | x ≤ t}` is at most `K * (Real.log m) ^ (d - 1 / 2)`. -/
theorem exists_signVector_tusnady_box_discrepancy_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ), 2 ≤ m → ∀ P : Fin m → Fin d → ℝ,
      ∃ χ : Fin m → ℝ, Discrepancy.IsSignVector χ ∧
        ∀ t : Fin d → ℝ,
          |∑ k ∈ @Finset.filter (Fin m) (fun k ↦ P k ≤ t)
              (fun _ ↦ Classical.propDecidable _) Finset.univ, χ k| ≤
          K * (Real.log (m : ℝ)) ^ ((d : ℝ) - 1 / 2) := by
  cases d with
  | zero => omega
  | succ d' =>
    cases d' with
    | zero =>
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine ⟨(Real.log 2) ^ (-(1 / 2 : ℝ)), Real.rpow_pos_of_pos hlog2_pos _, fun m hm P ↦ ?_⟩
      obtain ⟨χ, hχ, hbound⟩ := exists_signVector_box_discrepancy_dim_one_le_one m P
      refine ⟨χ, hχ, fun t ↦ (hbound t).trans ?_⟩
      have hlog_le : Real.log 2 ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hm)
      have hexp : ((1 : ℕ) : ℝ) - 1 / 2 = (1 / 2 : ℝ) := by norm_num
      rw [hexp]
      calc
        (1 : ℝ) = (Real.log 2) ^ (-(1 / 2 : ℝ)) * (Real.log 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hlog2_pos]
          norm_num
        _ ≤ (Real.log 2) ^ (-(1 / 2 : ℝ)) * (Real.log (m : ℝ)) ^ (1 / 2 : ℝ) := by
          gcongr
    | succ d'' =>
      exact exists_signVector_tusnady_box_discrepancy_succ (d'' + 1)

/-- Non-degenerate witness instantiating `exists_signVector_tusnady_box_discrepancy_le` in
dimension `2` on an injective four-point configuration in `ℝ^2`. -/
private theorem tusnady_box_discrepancy_dim_two_witness :
    ∃ K : ℝ, 0 < K ∧ ∃ P : Fin 4 → Fin 2 → ℝ, Function.Injective P ∧
      ∃ χ : Fin 4 → ℝ, Discrepancy.IsSignVector χ ∧
        ∀ t : Fin 2 → ℝ,
          |∑ k ∈ @Finset.filter (Fin 4) (fun k ↦ P k ≤ t)
              (fun _ ↦ Classical.propDecidable _) Finset.univ, χ k| ≤
          K * (Real.log (4 : ℝ)) ^ ((2 : ℝ) - 1 / 2) := by
  obtain ⟨K, hK, hbound⟩ := exists_signVector_tusnady_box_discrepancy_le 2 (by omega)
  let P : Fin 4 → Fin 2 → ℝ := fun k i ↦
    if i = 0 then (k.val : ℝ) else ((k.val % 2 : ℕ) : ℝ)
  have hP_inj : Function.Injective P := by
    intro k₁ k₂ h
    have h0 := congrFun h 0
    simp only [P, ↓reduceIte] at h0
    exact Fin.ext (by exact_mod_cast h0)
  obtain ⟨χ, hχ, hχ_bound⟩ := hbound 4 (by omega) P
  exact ⟨K, hK, P, hP_inj, χ, hχ, by simpa using hχ_bound⟩

end PaperLib.NumberTheory.Discrepancy
