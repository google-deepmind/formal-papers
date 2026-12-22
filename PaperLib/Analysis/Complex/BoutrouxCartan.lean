module

public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Boutroux--Cartan Minimum-Modulus Theorem

This module proves the Boutroux--Cartan minimum-modulus lemma (Cartan's lemma) for finite point
tuples and complex polynomials via greedy disk extraction and order-statistic counting, together
with an elementary interval-covering lemma guaranteeing uncovered points in every disk of radius
exceeding $2 e H$, non-vacuity witnesses, and boundary-sharpness results:

1. **Greedy disk extraction and point-tuple theorem**:
   `Real.pow_div_factorial_lt_exp_nat`, `Complex.exists_closedBall_prod_dist_gt`, and
   `Complex.exists_closedBall_inv_prod_dist_lt` show that for any `1 ≤ n`, `z : Fin n → ℂ`, and
   `0 < H`, there exist `1 ≤ m ≤ n` closed balls `Metric.closedBall (c j) (r j)` with positive
   radii summing to at most `2 * Real.exp 1 * H` that cover every `z i`, outside whose union
   `H ^ n < ∏ i : Fin n, ‖w - z i‖` and `(∏ i : Fin n, ‖w - z i‖)⁻¹ < H⁻¹ ^ n`.
2. **Polynomial minimum-modulus estimates**:
   `Polynomial.exists_ofFn_eq_roots` enumerates the root multiset of any polynomial over an
   algebraically closed field, and `Polynomial.exists_closedBall_norm_eval_gt`,
   `Polynomial.exists_closedBall_norm_eval_gt_of_monic`,
   `Polynomial.exists_closedBall_inv_norm_eval_lt`,
   `Polynomial.exists_closedBall_norm_eval_gt_of_natDegree`,
   `Complex.exists_closedBall_prod_dist_gt_of_coeff`, and
   `Complex.exists_closedBall_prod_dist_gt_of_natDegree` deduce lower modulus bounds and
   reciprocal upper bounds for complex polynomials outside `≤ P.natDegree` covering disks.
3. **Uncovered points, non-vacuity, and sharpness**:
   `Real.le_sum_sub_of_Icc_subset_iUnion`,
   `Complex.exists_mem_closedBall_notMem_closedBall_of_sum_lt`,
   `Complex.exists_mem_closedBall_prod_dist_gt`, and
   `Polynomial.exists_mem_closedBall_norm_eval_gt` prove that every closed disk of radius
   `R > 2 * Real.exp 1 * H` contains a point avoiding the exceptional disks, while
   `Polynomial.exists_closedBall_witness_sub_one_sq`, `Complex.exists_closedBall_prod_dist_gt_one`,
   `Complex.sum_ge_of_forall_notMem_closedBall_const`,
   `Complex.not_exists_closedBall_prod_dist_gt_zero`, and
   `Complex.not_exists_closedBall_pos_sum_le_of_nonpos` establish non-vacuity and sharpness.

## Main declarations

* `Real.pow_div_factorial_lt_exp_nat`: strict inequality
  `(n : ℝ) ^ n / (n ! : ℝ) < (Real.exp 1) ^ n` for `1 ≤ n`.
* `Complex.exists_closedBall_prod_dist_gt`: Boutroux--Cartan lower product bound on `ℂ`.
* `Complex.exists_closedBall_inv_prod_dist_lt`: reciprocal upper product bound on `ℂ`.
* `Polynomial.exists_ofFn_eq_roots`: indexed root enumeration over an algebraically closed field.
* `Polynomial.exists_closedBall_norm_eval_gt`,
  `Polynomial.exists_closedBall_norm_eval_gt_of_monic`,
  `Polynomial.exists_closedBall_inv_norm_eval_lt`,
  `Polynomial.exists_closedBall_norm_eval_gt_of_natDegree`: Boutroux--Cartan estimates for complex
  polynomials.
* `Complex.exists_closedBall_prod_dist_gt_of_coeff`,
  `Complex.exists_closedBall_prod_dist_gt_of_natDegree`: joint evaluation and inverse-product bounds
  for prescribed polynomial root factorizations.
* `Real.le_sum_sub_of_Icc_subset_iUnion`,
  `Complex.exists_mem_closedBall_notMem_closedBall_of_sum_lt`,
  `Complex.exists_mem_closedBall_prod_dist_gt`, `Polynomial.exists_mem_closedBall_norm_eval_gt`:
  elementary interval covering and existence of uncovered points in disks of radius
  `R > 2 * Real.exp 1 * H`.
* `Polynomial.exists_closedBall_witness_sub_one_sq`,
  `Complex.exists_closedBall_prod_dist_gt_one`,
  `Complex.sum_ge_of_forall_notMem_closedBall_const`,
  `Complex.not_exists_closedBall_prod_dist_gt_zero`,
  `Complex.not_exists_closedBall_pos_sum_le_of_nonpos`: concrete non-vacuity and sharpness results.

## References

* S. Akansha, S. Baskar, *Adaptive Pad\'e-Chebyshev Type Approximation of Piecewise Smooth
  Functions*, arXiv:2110.07173 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat Polynomial

namespace Real

/-- For every positive integer `n`, `(n : ℝ) ^ n / (n ! : ℝ) < (Real.exp 1) ^ n`. -/
theorem pow_div_factorial_lt_exp_nat {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ n / (n ! : ℝ) < (Real.exp 1) ^ n := by
  have hsum : ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i ! : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
  have hpair : ∑ i ∈ ({0, n} : Finset ℕ), (n : ℝ) ^ i / (i ! : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i ! : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ by positivity)
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [Finset.mem_range]
  have hpair_eval : ∑ i ∈ ({0, n} : Finset ℕ), (n : ℝ) ^ i / (i ! : ℝ) =
      1 + (n : ℝ) ^ n / (n ! : ℝ) := by
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ n)]
    simp
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← mul_one (n : ℝ), exp_natCast_mul]
  linarith

end Real

namespace Complex

section GreedyExtraction

/-- Single greedy extraction step on a nonempty finite index subset `S : Finset (Fin n)`. -/
private theorem greedy_step {n : ℕ} (z : Fin n → ℂ) {δ : ℝ} (hδ : 0 < δ)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∃ (p : ℕ) (a : ℂ) (R : Finset (Fin n)),
      1 ≤ p ∧ R ⊆ S ∧ p ≤ R.card ∧ (S \ R).card < S.card ∧ (S \ R).card + p ≤ S.card ∧
      (∀ i ∈ R, dist (z i) a ≤ (p : ℝ) * δ) ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ S.card →
        (∃ b : ℂ, q ≤ (S.filter fun i ↦ dist (z i) b ≤ (q : ℝ) * δ).card) → q ≤ p) := by
  classical
  let adm : Finset ℕ := (Finset.Icc 1 S.card).filter fun q ↦
    ∃ a : ℂ, q ≤ (S.filter fun i ↦ dist (z i) a ≤ (q : ℝ) * δ).card
  obtain ⟨i₀, hi₀⟩ := hS
  have h1_mem : 1 ∈ adm := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, Finset.card_pos.mpr ⟨i₀, hi₀⟩⟩, z i₀, ?_⟩
    exact Finset.one_le_card.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, by simpa using hδ.le⟩⟩
  let p : ℕ := adm.max' ⟨1, h1_mem⟩
  have hp_mem : p ∈ adm := Finset.max'_mem adm ⟨1, h1_mem⟩
  obtain ⟨hp_icc, a, ha⟩ := Finset.mem_filter.mp hp_mem
  have hp_ge : 1 ≤ p := (Finset.mem_Icc.mp hp_icc).1
  let R : Finset (Fin n) := S.filter fun i ↦ dist (z i) a ≤ (p : ℝ) * δ
  have hRS : R ⊆ S := Finset.filter_subset _ _
  have hpR : p ≤ R.card := ha
  have hpart : (S \ R).card + R.card = S.card := by
    have h := Finset.card_sdiff_add_card_inter S R
    simpa [Finset.inter_eq_right.mpr hRS] using h
  refine ⟨p, a, R, hp_ge, hRS, hpR, by omega, by omega, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro q hq1 hqS hqb
    exact Finset.le_max' adm q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqS⟩, hqb⟩)

/-- Complete greedy disk extraction on a finite index subset `S : Finset (Fin n)` by strong
induction on `S.card`. -/
private theorem greedy_cover {n : ℕ} (z : Fin n → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      ∃ T : List (ℂ × ℕ),
        (∀ x ∈ T, 1 ≤ x.2) ∧
        (T.map Prod.snd).sum ≤ S.card ∧
        (∀ i ∈ S, ∃ x ∈ T, dist (z i) x.1 ≤ (x.2 : ℝ) * δ) ∧
        (∀ w : ℂ, (∀ x ∈ T, 2 * (x.2 : ℝ) * δ < dist w x.1) →
          ∀ q : ℕ, 1 ≤ q → (S.filter fun i ↦ dist (z i) w ≤ (q : ℝ) * δ).card < q) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard
    rcases S.eq_empty_or_nonempty with rfl | hS
    · refine ⟨[], by simp, by simp, by simp, fun w _ q hq ↦ ?_⟩
      simp only [Finset.filter_empty, Finset.card_empty]
      omega
    · obtain ⟨p, a, R, hp_ge, hRS, _, hlt, hsum, hR_dist, hmax⟩ := greedy_step z hδ hS
      obtain ⟨T', hT'_pos, hT'_sum, hT'_cov, hT'_avoid⟩ :=
        ih (S \ R).card (hcard ▸ hlt) (S \ R) rfl
      refine ⟨(a, p) :: T', ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hp_ge
        · exact hT'_pos x hx'
      · simp only [List.map_cons, List.sum_cons]
        omega
      · intro i hi
        by_cases hiR : i ∈ R
        · exact ⟨(a, p), List.mem_cons_self, hR_dist i hiR⟩
        · obtain ⟨x, hxT', hxd⟩ := hT'_cov i (Finset.mem_sdiff.mpr ⟨hi, hiR⟩)
          exact ⟨x, List.mem_cons_of_mem _ hxT', hxd⟩
      · intro w hw q hq
        let F : Finset (Fin n) := S.filter fun i ↦ dist (z i) w ≤ (q : ℝ) * δ
        by_contra! hle
        by_cases hdisj : Disjoint F R
        · have hsub : F ⊆ (S \ R).filter fun i ↦ dist (z i) w ≤ (q : ℝ) * δ := by
            intro i hi
            obtain ⟨hiS, hid⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hiS, Finset.disjoint_left.mp hdisj hi⟩, hid⟩
          have hlt' := hT'_avoid w (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)) q hq
          exact absurd (hle.trans (Finset.card_le_card hsub)) (Nat.not_le_of_lt hlt')
        · obtain ⟨i₀, hi₀F, hi₀R⟩ := Finset.not_disjoint_iff.mp hdisj
          have hFS : F ⊆ S := Finset.filter_subset _ _
          have hqp : q ≤ p := hmax q hq (hle.trans (Finset.card_le_card hFS)) ⟨w, hle⟩
          have h1 : dist w (z i₀) ≤ (p : ℝ) * δ := by
            rw [dist_comm]
            have hle_q : dist (z i₀) w ≤ (q : ℝ) * δ := (Finset.mem_filter.mp hi₀F).2
            have hqpR : (q : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hqp
            nlinarith
          have h2 : dist (z i₀) a ≤ (p : ℝ) * δ := hR_dist i₀ hi₀R
          have htri : dist w a ≤ 2 * (p : ℝ) * δ := by
            have := dist_triangle w (z i₀) a
            linarith
          have hstrict := hw (a, p) List.mem_cons_self
          exact absurd htri (not_le_of_gt hstrict)

/-- For a list of pairs `(a, p)` with `1 ≤ p`, its length is at most the sum of second
components. -/
private theorem list_length_le_sum_snd (T : List (ℂ × ℕ)) (hpos : ∀ x ∈ T, 1 ≤ x.2) :
    T.length ≤ (T.map Prod.snd).sum := by
  induction T with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hhd : 1 ≤ hd.2 := hpos hd List.mem_cons_self
    have htl : tl.length ≤ (tl.map Prod.snd).sum :=
      ih fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)
    omega

/-- Counting indices where a predicate holds is invariant under reindexing by a permutation. -/
private theorem card_filter_comp_perm {n : ℕ} (p : ℝ → Prop) [DecidablePred p]
    (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun i : Fin n ↦ p (v (σ i))).card =
      (Finset.univ.filter fun i : Fin n ↦ p (v i)).card := by
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h) ?_
  · simpa using hi
  · intro j hj
    exact ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩

/-- Product of `k + 1` over `Fin n` equals `n !`. -/
private theorem prod_fin_add_one_eq_factorial (n : ℕ) :
    ∏ k : Fin n, (((k : ℕ) + 1 : ℕ) : ℝ) = (n ! : ℝ) := by
  exact_mod_cast (by
    rw [← Finset.prod_range (fun k ↦ k + 1)]
    exact Finset.prod_range_add_one_eq_factorial n)

end GreedyExtraction

/-- **Boutroux--Cartan minimum-modulus theorem (Cartan's lemma)** for a finite tuple of complex
points: given `n ≥ 1`, `z : Fin n → ℂ`, and `H > 0`, there exist `1 ≤ m ≤ n` closed balls
`Metric.closedBall (c j) (r j)` of positive radii summing to at most `2 * Real.exp 1 * H` that
cover every `z i`, outside whose union `H ^ n < ∏ i : Fin n, ‖w - z i‖`. -/
theorem exists_closedBall_prod_dist_gt {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    {H : ℝ} (hH : 0 < H) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ n) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1 * H) ∧
      (∀ i, ∃ j, z i ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ w : ℂ, (∀ j, w ∉ Metric.closedBall (c j) (r j)) →
        H ^ n < ∏ i : Fin n, ‖w - z i‖) := by
  classical
  let δ : ℝ := Real.exp 1 * H / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ : 0 < δ := div_pos (mul_pos (Real.exp_pos 1) hH) hn_pos
  obtain ⟨T, hT_pos, hT_sum, hT_cov, hT_avoid⟩ :=
    greedy_cover z hδ (Finset.univ : Finset (Fin n)).card Finset.univ rfl
  rw [Finset.card_univ, Fintype.card_fin] at hT_sum
  have hm_ge : 1 ≤ T.length := by
    obtain ⟨x, hx, _⟩ := hT_cov ⟨0, hn⟩ (Finset.mem_univ _)
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
  have hm_le : T.length ≤ n := (list_length_le_sum_snd T hT_pos).trans hT_sum
  let c : Fin T.length → ℂ := fun j ↦ (T.get j).1
  let r : Fin T.length → ℝ := fun j ↦ 2 * ((T.get j).2 : ℝ) * δ
  refine ⟨T.length, hm_ge, hm_le, c, r, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj_pos : 1 ≤ (T.get j).2 := hT_pos (T.get j) (List.get_mem T j)
    have hjR : (0 : ℝ) < ((T.get j).2 : ℝ) := Nat.cast_pos.mpr hj_pos
    positivity
  · have hsum_eq : ∑ j : Fin T.length, ((T.get j).2 : ℝ) = ((T.map Prod.snd).sum : ℝ) := by
      have hnat : ∑ j : Fin T.length, (T.get j).2 = (T.map Prod.snd).sum := by
        rw [← Fin.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
      exact_mod_cast hnat
    have hr_sum : ∑ j : Fin T.length, r j =
        2 * (∑ j : Fin T.length, ((T.get j).2 : ℝ)) * δ := by
      simp only [r, Finset.mul_sum, Finset.sum_mul]
    rw [hr_sum, hsum_eq]
    have hcast : ((T.map Prod.snd).sum : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hT_sum
    calc
      2 * ((T.map Prod.snd).sum : ℝ) * δ ≤ 2 * (n : ℝ) * δ := by gcongr
      _ = 2 * Real.exp 1 * H := by
        dsimp only [δ]
        field_simp [hn_pos.ne']
  · intro i
    obtain ⟨x, hxT, hxd⟩ := hT_cov i (Finset.mem_univ i)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hxT
    refine ⟨j, Metric.mem_closedBall.mpr ?_⟩
    have hj_pos : (0 : ℝ) ≤ ((T.get j).2 : ℝ) * δ := by positivity
    change dist (z i) (c j) ≤ r j
    dsimp only [c, r]
    linarith
  · intro w hw
    have hwT : ∀ x ∈ T, 2 * (x.2 : ℝ) * δ < dist w x.1 := by
      intro x hxT
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hxT
      have hnot := hw j
      rw [Metric.mem_closedBall, not_le] at hnot
      exact hnot
    have hcount := hT_avoid w hwT
    let d : Fin n → ℝ := fun i ↦ dist (z i) w
    let σ : Equiv.Perm (Fin n) := Tuple.sort d
    have hmono : Monotone (d ∘ σ) := Tuple.monotone_sort d
    have hstep_lt : ∀ k : Fin n, (((k : ℕ) + 1 : ℕ) : ℝ) * δ < d (σ k) := by
      intro k
      by_contra! hle
      have hcard1 : (k : ℕ) < (Finset.univ.filter fun i : Fin n ↦
          (d ∘ σ) i ≤ (((k : ℕ) + 1 : ℕ) : ℝ) * δ).card :=
        (Tuple.lt_card_le_iff_apply_le_of_monotone hmono).2 hle
      have hcard2 : (Finset.univ.filter fun i : Fin n ↦
          (d ∘ σ) i ≤ (((k : ℕ) + 1 : ℕ) : ℝ) * δ).card =
          (Finset.univ.filter fun i : Fin n ↦
            d i ≤ (((k : ℕ) + 1 : ℕ) : ℝ) * δ).card :=
        card_filter_comp_perm (· ≤ (((k : ℕ) + 1 : ℕ) : ℝ) * δ) d σ
      have hlt_q := hcount ((k : ℕ) + 1) (Nat.succ_pos k)
      change (Finset.univ.filter fun i : Fin n ↦
        d i ≤ (((k : ℕ) + 1 : ℕ) : ℝ) * δ).card < (k : ℕ) + 1 at hlt_q
      omega
    have hprod_lt :
        ∏ k : Fin n, (((k : ℕ) + 1 : ℕ) : ℝ) * δ < ∏ k : Fin n, d (σ k) :=
      Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ by positivity) (fun k _ ↦ hstep_lt k)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hprod_rhs : ∏ k : Fin n, d (σ k) = ∏ i : Fin n, ‖w - z i‖ := by
      rw [Equiv.prod_comp σ d]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show d i = dist (z i) w from rfl, dist_comm, Complex.dist_eq]
    have hprod_lhs : ∏ k : Fin n, (((k : ℕ) + 1 : ℕ) : ℝ) * δ =
        ((n ! : ℝ) * (Real.exp 1) ^ n / (n : ℝ) ^ n) * H ^ n := by
      rw [Finset.prod_mul_distrib, prod_fin_add_one_eq_factorial, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      dsimp only [δ]
      rw [div_pow, mul_pow]
      ring
    have hexp_fac : 1 < (n ! : ℝ) * (Real.exp 1) ^ n / (n : ℝ) ^ n := by
      have hlt_e := Real.pow_div_factorial_lt_exp_nat hn
      have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hpow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn_pos n
      rw [div_lt_iff₀ hfac_pos] at hlt_e
      rw [one_lt_div hpow_pos]
      linarith
    have hH_pow_pos : 0 < H ^ n := pow_pos hH n
    have hH_lt : H ^ n < ((n ! : ℝ) * (Real.exp 1) ^ n / (n : ℝ) ^ n) * H ^ n :=
      lt_mul_of_one_lt_left hH_pow_pos hexp_fac
    linarith [hprod_lt, hprod_rhs, hprod_lhs]

/-- Reciprocal form of the Boutroux--Cartan theorem for a finite tuple of complex points: outside
at most `n` closed balls of positive radii summing to at most `2 * Real.exp 1 * H` covering every
`z i`, `(∏ i : Fin n, ‖w - z i‖)⁻¹ < H⁻¹ ^ n`. -/
theorem exists_closedBall_inv_prod_dist_lt {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    {H : ℝ} (hH : 0 < H) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ n) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1 * H) ∧
      (∀ i, ∃ j, z i ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ w : ℂ, (∀ j, w ∉ Metric.closedBall (c j) (r j)) →
        (∏ i : Fin n, ‖w - z i‖)⁻¹ < H⁻¹ ^ n) := by
  obtain ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, hgt⟩ :=
    exists_closedBall_prod_dist_gt hn z hH
  refine ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, fun w hw ↦ ?_⟩
  have hH_pow : 0 < H ^ n := pow_pos hH n
  have hlt := hgt w hw
  rw [inv_pow]
  exact inv_strictAnti₀ hH_pow hlt

end Complex

namespace Polynomial

/-- Over an algebraically closed field `K`, every polynomial `P : K[X]` admits an indexed
enumeration `z : Fin P.natDegree → K` of its root multiset satisfying
`P.eval w = P.leadingCoeff * ∏ i : Fin P.natDegree, (w - z i)` for all `w : K`. -/
theorem exists_ofFn_eq_roots {K : Type*} [Field K] [IsAlgClosed K] (P : K[X]) :
    ∃ z : Fin P.natDegree → K,
      Multiset.ofList (List.ofFn z) = P.roots ∧
      (∀ w : K, P.eval w = P.leadingCoeff * ∏ i : Fin P.natDegree, (w - z i)) := by
  have hspl : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := hspl.natDegree_eq_card_roots.symm
  let l : List K := P.roots.toList
  have hlen : l.length = P.natDegree := by simp [l, hcard]
  let z : Fin P.natDegree → K := fun i ↦ l[i.val]'(by rw [hlen]; exact i.isLt)
  have hlist : List.ofFn z = l :=
    List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp [z]
  have hmult : Multiset.ofList (List.ofFn z) = P.roots := by
    rw [hlist]
    exact Multiset.coe_toList P.roots
  refine ⟨z, hmult, fun w ↦ ?_⟩
  rw [hspl.eval_eq_prod_roots w, ← hmult]
  congr 1
  rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, Fin.prod_ofFn]
  rfl

/-- **Boutroux--Cartan estimate for complex polynomials**: for every `P : ℂ[X]` with
`1 ≤ P.natDegree` and every `H > 0`, there exist `1 ≤ m ≤ P.natDegree` closed balls of positive
radii summing to at most `2 * Real.exp 1 * H` that cover every complex root of `P`, outside whose
union `‖P.leadingCoeff‖ * H ^ P.natDegree < ‖P.eval w‖`. -/
theorem exists_closedBall_norm_eval_gt {P : ℂ[X]} (hP : 1 ≤ P.natDegree)
    {H : ℝ} (hH : 0 < H) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ P.natDegree) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1 * H) ∧
      (∀ z : ℂ, P.IsRoot z → ∃ j, z ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ w : ℂ, (∀ j, w ∉ Metric.closedBall (c j) (r j)) →
        ‖P.leadingCoeff‖ * H ^ P.natDegree < ‖P.eval w‖) := by
  obtain ⟨z, hz_roots, hz_eval⟩ := exists_ofFn_eq_roots P
  obtain ⟨m, hm1, hmdeg, c, r, hr_pos, hr_sum, hcov, hgt⟩ :=
    Complex.exists_closedBall_prod_dist_gt hP z hH
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP
  have hlc_pos : 0 < ‖P.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  refine ⟨m, hm1, hmdeg, c, r, hr_pos, hr_sum, ?_, ?_⟩
  · intro ζ hζ
    have hmem : ζ ∈ P.roots := (Polynomial.mem_roots hP_ne).mpr hζ
    rw [← hz_roots, Multiset.mem_coe, List.mem_ofFn] at hmem
    obtain ⟨i, rfl⟩ := hmem
    exact hcov i
  · intro w hw
    have hev : ‖P.eval w‖ = ‖P.leadingCoeff‖ * ∏ i : Fin P.natDegree, ‖w - z i‖ := by
      rw [hz_eval w, norm_mul, norm_prod]
    rw [hev]
    exact mul_lt_mul_of_pos_left (hgt w hw) hlc_pos

/-- Monic specialization of `Polynomial.exists_closedBall_norm_eval_gt`: outside the covering
balls, `H ^ P.natDegree < ‖P.eval w‖`. -/
theorem exists_closedBall_norm_eval_gt_of_monic {P : ℂ[X]} (hmon : P.Monic)
    (hP : 1 ≤ P.natDegree) {H : ℝ} (hH : 0 < H) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ P.natDegree) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1 * H) ∧
      (∀ z : ℂ, P.IsRoot z → ∃ j, z ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ w : ℂ, (∀ j, w ∉ Metric.closedBall (c j) (r j)) → H ^ P.natDegree < ‖P.eval w‖) := by
  obtain ⟨m, hm1, hmdeg, c, r, hr_pos, hr_sum, hcov, hgt⟩ :=
    exists_closedBall_norm_eval_gt hP hH
  refine ⟨m, hm1, hmdeg, c, r, hr_pos, hr_sum, hcov, fun w hw ↦ ?_⟩
  simpa [hmon.leadingCoeff] using hgt w hw

/-- Reciprocal Boutroux--Cartan upper bound for complex polynomials: outside the covering balls,
`‖P.eval w‖⁻¹ < (‖P.leadingCoeff‖ * H ^ P.natDegree)⁻¹`. -/
theorem exists_closedBall_inv_norm_eval_lt {P : ℂ[X]} (hP : 1 ≤ P.natDegree)
    {H : ℝ} (hH : 0 < H) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ P.natDegree) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1 * H) ∧
      (∀ z : ℂ, P.IsRoot z → ∃ j, z ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ w : ℂ, (∀ j, w ∉ Metric.closedBall (c j) (r j)) →
        ‖P.eval w‖⁻¹ < (‖P.leadingCoeff‖ * H ^ P.natDegree)⁻¹) := by
  obtain ⟨m, hm1, hmdeg, c, r, hr_pos, hr_sum, hcov, hgt⟩ :=
    exists_closedBall_norm_eval_gt hP hH
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP
  have hden_pos : 0 < ‖P.leadingCoeff‖ * H ^ P.natDegree :=
    mul_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)) (pow_pos hH _)
  exact ⟨m, hm1, hmdeg, c, r, hr_pos, hr_sum, hcov, fun w hw ↦ inv_strictAnti₀ hden_pos (hgt w hw)⟩

/-- Coefficient-indexed form of `Polynomial.exists_closedBall_norm_eval_gt` when `P.natDegree = n`
and `1 ≤ n`. -/
theorem exists_closedBall_norm_eval_gt_of_natDegree {P : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : P.natDegree = n) {H : ℝ} (hH : 0 < H) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ n) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1 * H) ∧
      (∀ z : ℂ, P.IsRoot z → ∃ j, z ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ w : ℂ, (∀ j, w ∉ Metric.closedBall (c j) (r j)) →
        ‖P.coeff n‖ * H ^ n < ‖P.eval w‖) := by
  have hP : 1 ≤ P.natDegree := hdeg ▸ hn
  obtain ⟨m, hm1, hmdeg, c, r, hr_pos, hr_sum, hcov, hgt⟩ :=
    exists_closedBall_norm_eval_gt hP hH
  have hlc : P.leadingCoeff = P.coeff n := congrArg P.coeff hdeg
  refine ⟨m, hm1, hdeg ▸ hmdeg, c, r, hr_pos, hr_sum, hcov, fun w hw ↦ ?_⟩
  rw [← hlc, ← hdeg]
  exact hgt w hw

end Polynomial

namespace Complex

/-- Joint Boutroux--Cartan estimate for a polynomial `P : ℂ[X]` with nonzero `n`-th coefficient
and prescribed root factorization `P.eval w = P.coeff n * ∏ i : Fin n, (w - z i)`: outside at
most `n` covering disks of total radius at most `2 * Real.exp 1 * H`, one simultaneously obtains
`H ^ n < ∏ i, ‖w - z i‖`, `(∏ i, ‖w - z i‖)⁻¹ < H⁻¹ ^ n`, and `‖P.coeff n‖ * H ^ n < ‖P.eval w‖`. -/
theorem exists_closedBall_prod_dist_gt_of_coeff {n : ℕ} (hn : 1 ≤ n) (P : ℂ[X])
    (z : Fin n → ℂ) (hcoeff : P.coeff n ≠ 0)
    (heval : ∀ w : ℂ, P.eval w = P.coeff n * ∏ i : Fin n, (w - z i))
    {H : ℝ} (hH : 0 < H) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ n) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1 * H) ∧
      (∀ i, ∃ j, z i ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ w : ℂ, (∀ j, w ∉ Metric.closedBall (c j) (r j)) →
        H ^ n < ∏ i : Fin n, ‖w - z i‖ ∧
        (∏ i : Fin n, ‖w - z i‖)⁻¹ < H⁻¹ ^ n ∧
        ‖P.coeff n‖ * H ^ n < ‖P.eval w‖) := by
  obtain ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, hgt⟩ :=
    exists_closedBall_prod_dist_gt hn z hH
  have hcoeff_pos : 0 < ‖P.coeff n‖ := norm_pos_iff.mpr hcoeff
  have hH_pow : 0 < H ^ n := pow_pos hH n
  refine ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, fun w hw ↦ ?_⟩
  have hprod := hgt w hw
  have hinv : (∏ i : Fin n, ‖w - z i‖)⁻¹ < H⁻¹ ^ n := by
    rw [inv_pow]
    exact inv_strictAnti₀ hH_pow hprod
  have heval_w : ‖P.coeff n‖ * H ^ n < ‖P.eval w‖ := by
    rw [heval w, norm_mul, norm_prod]
    exact mul_lt_mul_of_pos_left hprod hcoeff_pos
  exact ⟨hprod, hinv, heval_w⟩

/-- Variant of `Complex.exists_closedBall_prod_dist_gt_of_coeff` assuming `P.natDegree = n` in
place of `P.coeff n ≠ 0`. -/
theorem exists_closedBall_prod_dist_gt_of_natDegree {n : ℕ} (hn : 1 ≤ n) (P : ℂ[X])
    (z : Fin n → ℂ) (hdeg : P.natDegree = n)
    (heval : ∀ w : ℂ, P.eval w = P.coeff n * ∏ i : Fin n, (w - z i))
    {H : ℝ} (hH : 0 < H) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ n) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1 * H) ∧
      (∀ i, ∃ j, z i ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ w : ℂ, (∀ j, w ∉ Metric.closedBall (c j) (r j)) →
        H ^ n < ∏ i : Fin n, ‖w - z i‖ ∧
        (∏ i : Fin n, ‖w - z i‖)⁻¹ < H⁻¹ ^ n ∧
        ‖P.coeff n‖ * H ^ n < ‖P.eval w‖) := by
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hdeg ▸ hn)
  have hcoeff : P.coeff n ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  exact exists_closedBall_prod_dist_gt_of_coeff hn P z hcoeff heval hH

end Complex

namespace Real

/-- Elementary interval-covering bound on `ℝ`: if a closed interval `Set.Icc A B` with `A ≤ B` is
covered by finitely many closed intervals `Set.Icc (a j) (b j)` for `j ∈ S`, then
`B - A ≤ ∑ j ∈ S, max (b j - a j) 0`. -/
theorem le_sum_sub_of_Icc_subset_iUnion {ι : Type*} (a b : ι → ℝ) :
    ∀ (k : ℕ) (S : Finset ι), S.card = k → ∀ {A B : ℝ}, A ≤ B →
      Set.Icc A B ⊆ ⋃ j ∈ S, Set.Icc (a j) (b j) →
      B - A ≤ ∑ j ∈ S, max (b j - a j) 0 := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard A B hAB hcov
    rcases eq_or_lt_of_le hAB with rfl | hlt
    · rw [sub_self]
      exact Finset.sum_nonneg fun j _ ↦ le_max_right _ _
    · have hA_mem : A ∈ ⋃ j ∈ S, Set.Icc (a j) (b j) := hcov (Set.left_mem_Icc.mpr hlt.le)
      simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hA_mem
      obtain ⟨j₀, hj₀S, ha₀, hb₀⟩ := hA_mem
      by_cases hB_le : B ≤ b j₀
      · have hle : B - A ≤ max (b j₀ - a j₀) 0 := (by linarith : B - A ≤ b j₀ - a j₀).trans
          (le_max_left _ _)
        exact hle.trans (Finset.single_le_sum (fun j _ ↦ le_max_right (b j - a j) 0) hj₀S)
      · have hB_gt : b j₀ < B := lt_of_not_ge hB_le
        let S' : Finset ι := S.erase j₀
        let U : Finset ι := S'.filter fun j ↦ b j₀ < b j
        have hb₀_cov : ∃ j₁ ∈ S', b j₀ ∈ Set.Icc (a j₁) (b j₁) := by
          by_contra! hno
          by_cases hU : U.Nonempty
          · have ha_gt : ∀ j ∈ U, b j₀ < a j := by
              intro j hj
              have hjS' : j ∈ S' := (Finset.mem_filter.mp hj).1
              have hbj : b j₀ < b j := (Finset.mem_filter.mp hj).2
              by_contra! haj
              exact hno j hjS' ⟨haj, hbj.le⟩
            let ma : ℝ := U.inf' hU a
            have hma_gt : b j₀ < ma := (Finset.lt_inf'_iff hU).mpr ha_gt
            let x : ℝ := (b j₀ + min B ma) / 2
            have hx_gt : b j₀ < x := by
              dsimp only [x]
              linarith [lt_min hB_gt hma_gt]
            have hx_lt_B : x < B := by
              dsimp only [x]
              linarith [min_le_left B ma]
            have hx_lt_ma : x < ma := by
              dsimp only [x]
              linarith [min_le_right B ma]
            have hx_mem : x ∈ Set.Icc A B := ⟨by linarith, hx_lt_B.le⟩
            have hx_cov := hcov hx_mem
            simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hx_cov
            obtain ⟨j, hjS, haj, hbj⟩ := hx_cov
            by_cases hj0 : j = j₀
            · subst hj0
              linarith
            · have hjS' : j ∈ S' := Finset.mem_erase.mpr ⟨hj0, hjS⟩
              by_cases hbj0 : b j₀ < b j
              · have hjU : j ∈ U := Finset.mem_filter.mpr ⟨hjS', hbj0⟩
                have hma_le : ma ≤ a j := Finset.inf'_le a hjU
                linarith
              · linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hU
            let x : ℝ := (b j₀ + B) / 2
            have hx_mem : x ∈ Set.Icc A B := by
              dsimp only [x]
              exact ⟨by linarith, by linarith⟩
            have hx_cov := hcov hx_mem
            simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hx_cov
            obtain ⟨j, hjS, _, hbj⟩ := hx_cov
            by_cases hj0 : j = j₀
            · subst hj0
              dsimp only [x] at hbj
              linarith
            · have hjS' : j ∈ S' := Finset.mem_erase.mpr ⟨hj0, hjS⟩
              have hj_not_U : j ∉ U := by simp [hU]
              have hle_b : b j ≤ b j₀ := by
                by_contra! hgt_b
                exact hj_not_U (Finset.mem_filter.mpr ⟨hjS', hgt_b⟩)
              dsimp only [x] at hbj
              linarith
        have hcov' : Set.Icc (b j₀) B ⊆ ⋃ j ∈ S', Set.Icc (a j) (b j) := by
          intro x hx
          rcases eq_or_lt_of_le hx.1 with rfl | hbx
          · obtain ⟨j₁, hj₁S', hj₁_mem⟩ := hb₀_cov
            exact Set.mem_biUnion hj₁S' hj₁_mem
          · have hx_cov := hcov ⟨by linarith, hx.2⟩
            simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hx_cov ⊢
            obtain ⟨j, hjS, haj, hbj⟩ := hx_cov
            refine ⟨j, Finset.mem_erase.mpr ⟨?_, hjS⟩, haj, hbj⟩
            rintro rfl
            linarith
        have hcard' : S'.card < k := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hj₀S
        have hih := ih S'.card hcard' S' rfl hB_gt.le hcov'
        have hsplit : ∑ j ∈ S, max (b j - a j) 0 =
            max (b j₀ - a j₀) 0 + ∑ j ∈ S', max (b j - a j) 0 :=
          (Finset.add_sum_erase S (fun j ↦ max (b j - a j) 0) hj₀S).symm
        have hleft : b j₀ - A ≤ max (b j₀ - a j₀) 0 :=
          (by linarith : b j₀ - A ≤ b j₀ - a j₀).trans (le_max_left _ _)
        linarith

end Real

namespace Complex

/-- Any finite collection of closed disks `Metric.closedBall (c j) (r j)` satisfying
`∑ j, max (r j) 0 < R` leaves at least one point of `Metric.closedBall z₀ R` uncovered. -/
theorem exists_mem_closedBall_notMem_closedBall_of_sum_lt {m : ℕ} (c : Fin m → ℂ)
    (r : Fin m → ℝ) (z₀ : ℂ) {R : ℝ} (hsum : ∑ j : Fin m, max (r j) 0 < R) :
    ∃ w ∈ Metric.closedBall z₀ R, ∀ j : Fin m, w ∉ Metric.closedBall (c j) (r j) := by
  have hsum_nonneg : 0 ≤ ∑ j : Fin m, max (r j) 0 :=
    Finset.sum_nonneg fun j _ ↦ le_max_right (r j) 0
  have hR_pos : 0 < R := hsum_nonneg.trans_lt hsum
  let a : Fin m → ℝ := fun j ↦ (c j).re - z₀.re - r j
  let b : Fin m → ℝ := fun j ↦ (c j).re - z₀.re + r j
  have hnot_cov : ¬ Set.Icc (-R) R ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin m)), Set.Icc (a j) (b j) := by
    intro hcov
    have hle := Real.le_sum_sub_of_Icc_subset_iUnion a b m Finset.univ (Finset.card_fin m)
      (by linarith : -R ≤ R) hcov
    have hsum_ab : ∑ j : Fin m, max (b j - a j) 0 = 2 * ∑ j : Fin m, max (r j) 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [a, b]
      have heq : (c j).re - z₀.re + r j - ((c j).re - z₀.re - r j) = 2 * r j := by ring
      rw [heq]
      rcases le_total (r j) 0 with hrj | hrj
      · simp [hrj, mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2) hrj]
      · simp [hrj, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hrj]
    linarith
  obtain ⟨x, hx_Icc, hx_not⟩ := Set.not_subset.mp hnot_cov
  refine ⟨z₀ + (x : ℂ), ?_, fun j hj ↦ ?_⟩
  · rw [Metric.mem_closedBall, Complex.dist_eq]
    have hx_abs : |x| ≤ R := abs_le.mpr hx_Icc
    simpa [add_sub_cancel_left] using hx_abs
  · rw [Metric.mem_closedBall, Complex.dist_eq] at hj
    have hre_le : |(z₀ + (x : ℂ) - c j).re| ≤ ‖z₀ + (x : ℂ) - c j‖ := Complex.abs_re_le_norm _
    have hre_eq : (z₀ + (x : ℂ) - c j).re = x - ((c j).re - z₀.re) := by
      simp [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      ring
    have habs : |x - ((c j).re - z₀.re)| ≤ r j := hre_eq ▸ hre_le.trans hj
    have hx_in : x ∈ Set.Icc (a j) (b j) := by
      rcases abs_le.mp habs with ⟨h1, h2⟩
      exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
    exact hx_not (Set.mem_biUnion (Finset.mem_univ j) hx_in)

/-- Unconditional existence of an uncovered large-product point in every closed disk of radius
`R > 2 * Real.exp 1 * H`. -/
theorem exists_mem_closedBall_prod_dist_gt {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    {H : ℝ} (hH : 0 < H) (z₀ : ℂ) {R : ℝ} (hR : 2 * Real.exp 1 * H < R) :
    ∃ w ∈ Metric.closedBall z₀ R, H ^ n < ∏ i : Fin n, ‖w - z i‖ := by
  obtain ⟨m, _, _, c, r, hr_pos, hr_sum, _, hgt⟩ := exists_closedBall_prod_dist_gt hn z hH
  have hsum_max : ∑ j : Fin m, max (r j) 0 < R := by
    have heq : ∑ j : Fin m, max (r j) 0 = ∑ j : Fin m, r j :=
      Finset.sum_congr rfl fun j _ ↦ max_eq_left (hr_pos j).le
    linarith
  obtain ⟨w, hw_ball, hw_out⟩ :=
    exists_mem_closedBall_notMem_closedBall_of_sum_lt c r z₀ hsum_max
  exact ⟨w, hw_ball, hgt w hw_out⟩

end Complex

namespace Polynomial

/-- Unconditional existence of a point in every closed disk of radius `R > 2 * Real.exp 1 * H`
where `‖P.leadingCoeff‖ * H ^ P.natDegree < ‖P.eval w‖`. -/
theorem exists_mem_closedBall_norm_eval_gt {P : ℂ[X]} (hP : 1 ≤ P.natDegree)
    {H : ℝ} (hH : 0 < H) (z₀ : ℂ) {R : ℝ} (hR : 2 * Real.exp 1 * H < R) :
    ∃ w ∈ Metric.closedBall z₀ R, ‖P.leadingCoeff‖ * H ^ P.natDegree < ‖P.eval w‖ := by
  obtain ⟨m, _, _, c, r, hr_pos, hr_sum, _, hgt⟩ := exists_closedBall_norm_eval_gt hP hH
  have hsum_max : ∑ j : Fin m, max (r j) 0 < R := by
    have heq : ∑ j : Fin m, max (r j) 0 = ∑ j : Fin m, r j :=
      Finset.sum_congr rfl fun j _ ↦ max_eq_left (hr_pos j).le
    linarith
  obtain ⟨w, hw_ball, hw_out⟩ :=
    Complex.exists_mem_closedBall_notMem_closedBall_of_sum_lt c r z₀ hsum_max
  exact ⟨w, hw_ball, hgt w hw_out⟩

/-- Concrete degree-`2` non-vacuity witness on `P = (X - 1) ^ 2` with `H = 1`: produces
`1 ≤ m ≤ 2` covering disks of total radius `≤ 2 * Real.exp 1` containing `1`, outside which
`1 < ‖(w - 1) ^ 2‖`, together with a point `w ∈ Metric.closedBall 0 (2 * Real.exp 1 + 1)` outside
every disk where `1 < ‖P.eval w‖`. -/
theorem exists_closedBall_witness_sub_one_sq :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ 2) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1) ∧
      (∃ j, (1 : ℂ) ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ w : ℂ, (∀ j, w ∉ Metric.closedBall (c j) (r j)) → 1 < ‖(w - 1) ^ 2‖) ∧
      (∃ w ∈ Metric.closedBall (0 : ℂ) (2 * Real.exp 1 + 1),
        (∀ j, w ∉ Metric.closedBall (c j) (r j)) ∧
          1 < ‖((Polynomial.X - 1 : ℂ[X]) ^ 2).eval w‖) := by
  let P : ℂ[X] := (Polynomial.X - 1 : ℂ[X]) ^ 2
  have hP_eq : P = (Polynomial.X - Polynomial.C 1 : ℂ[X]) ^ 2 := by simp [P]
  have hmon : P.Monic := hP_eq ▸ (Polynomial.monic_X_sub_C (1 : ℂ)).pow 2
  have hdeg : P.natDegree = 2 := by
    rw [hP_eq, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  have hP1 : 1 ≤ P.natDegree := by omega
  obtain ⟨m, hm1, hm2, c, r, hr_pos, hr_sum, hcov, hgt⟩ :=
    exists_closedBall_norm_eval_gt_of_monic hmon hP1 zero_lt_one
  have hroot : P.IsRoot 1 := by simp [P]
  have hsum_lt : ∑ j : Fin m, max (r j) 0 < 2 * Real.exp 1 + 1 := by
    have heq : ∑ j : Fin m, max (r j) 0 = ∑ j : Fin m, r j :=
      Finset.sum_congr rfl fun j _ ↦ max_eq_left (hr_pos j).le
    linarith [hr_sum]
  obtain ⟨w₀, hw₀_ball, hw₀_out⟩ :=
    Complex.exists_mem_closedBall_notMem_closedBall_of_sum_lt c r 0 hsum_lt
  refine ⟨m, hm1, hdeg ▸ hm2, c, r, hr_pos, by simpa using hr_sum, hcov 1 hroot, ?_, ?_⟩
  · intro w hw
    have h1 := hgt w hw
    simpa [P, hdeg] using h1
  · refine ⟨w₀, hw₀_ball, hw₀_out, ?_⟩
    have h1 := hgt w₀ hw₀_out
    simpa [P, hdeg] using h1

end Polynomial

namespace Complex

/-- Single-point witness (`n = 1`): the single closed ball `Metric.closedBall z₀ H` covers `z₀`
with total radius `H < 2 * Real.exp 1 * H` and achieves `H < ‖w - z₀‖` outside itself. -/
theorem exists_closedBall_prod_dist_gt_one (z₀ : ℂ) {H : ℝ} (hH : 0 < H) :
    ∃ (c : Fin 1 → ℂ) (r : Fin 1 → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j < 2 * Real.exp 1 * H) ∧
      (z₀ ∈ Metric.closedBall (c 0) (r 0)) ∧
      (∀ w : ℂ, (∀ j, w ∉ Metric.closedBall (c j) (r j)) → H < ‖w - z₀‖) := by
  refine ⟨fun _ ↦ z₀, fun _ ↦ H, fun _ ↦ hH, ?_, ?_, ?_⟩
  · have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one,
      one_mul]
    nlinarith
  · simp [hH.le]
  · intro w hw
    have h0 := hw 0
    rw [Metric.mem_closedBall, not_le, Complex.dist_eq] at h0
    exact h0

/-- **Boundary and linear-scale sharpness**: for any constant `n`-tuple `fun _ ↦ z₀` and threshold
`H : ℝ`, any finite family of closed balls outside which `H ^ n < ∏ _i : Fin n, ‖w - z₀‖` must
cover all of `Metric.closedBall z₀ H`, and consequently its positive-part radii sum to at least
`H`. -/
theorem sum_ge_of_forall_notMem_closedBall_const (n m : ℕ) (z₀ : ℂ) (H : ℝ)
    (c : Fin m → ℂ) (r : Fin m → ℝ)
    (hgt : ∀ w : ℂ, (∀ j, w ∉ Metric.closedBall (c j) (r j)) →
      H ^ n < ∏ _i : Fin n, ‖w - z₀‖) :
    Metric.closedBall z₀ H ⊆ ⋃ j : Fin m, Metric.closedBall (c j) (r j) ∧
      H ≤ ∑ j : Fin m, max (r j) 0 := by
  have hcov : Metric.closedBall z₀ H ⊆ ⋃ j : Fin m, Metric.closedBall (c j) (r j) := by
    intro w hw
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hlt := hgt w hnot
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hlt
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw
    have hpow_le : ‖w - z₀‖ ^ n ≤ H ^ n := pow_le_pow_left₀ (norm_nonneg _) hw n
    exact absurd hlt (not_lt_of_ge hpow_le)
  refine ⟨hcov, ?_⟩
  by_contra! hlt_sum
  obtain ⟨w, hw_ball, hw_out⟩ :=
    exists_mem_closedBall_notMem_closedBall_of_sum_lt c r z₀ hlt_sum
  have hw_in := hcov hw_ball
  simp only [Set.mem_iUnion] at hw_in
  obtain ⟨j, hj⟩ := hw_in
  exact hw_out j hj

/-- **Degree-positivity sharpness (`n = 0`)**: the empty product equals `1 = H ^ 0`, so `1 ≤ n`
cannot be dropped from `Complex.exists_closedBall_prod_dist_gt`. -/
theorem not_exists_closedBall_prod_dist_gt_zero (z : Fin 0 → ℂ) (H : ℝ) :
    ¬ ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ 0) (c : Fin m → ℂ) (r : Fin m → ℝ),
        (∀ j, 0 < r j) ∧
        (∑ j, r j ≤ 2 * Real.exp 1 * H) ∧
        (∀ i, ∃ j, z i ∈ Metric.closedBall (c j) (r j)) ∧
        (∀ w : ℂ, (∀ j, w ∉ Metric.closedBall (c j) (r j)) →
          H ^ 0 < ∏ i : Fin 0, ‖w - z i‖) := by
  rintro ⟨m, hm1, hm0, -⟩
  omega

/-- **Parameter-positivity sharpness (`H ≤ 0`)**: no nonempty family of positive-radius closed
balls can satisfy `∑ j, r j ≤ 2 * Real.exp 1 * H` when `H ≤ 0`. -/
theorem not_exists_closedBall_pos_sum_le_of_nonpos {H : ℝ} (hH : H ≤ 0) :
    ¬ ∃ (m : ℕ) (_ : 1 ≤ m) (r : Fin m → ℝ),
        (∀ j, 0 < r j) ∧ ∑ j, r j ≤ 2 * Real.exp 1 * H := by
  rintro ⟨m, hm1, r, hr_pos, hr_sum⟩
  have hpos : 0 < ∑ j : Fin m, r j := by
    have j0 : Fin m := ⟨0, hm1⟩
    exact lt_of_lt_of_le (hr_pos j0)
      (Finset.single_le_sum (fun j _ ↦ (hr_pos j).le) (Finset.mem_univ j0))
  have hnonpos : 2 * Real.exp 1 * H ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (Real.exp_nonneg 1)) hH
  linarith

end Complex
