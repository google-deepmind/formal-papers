module

public import PaperLib.Analysis.SequenceSpace.MaddoxSequence.MatrixClass

/-!
# Grosse-Erdmann Matrix Characterizations on `c₀(p)` and `c(p)`

This module proves Grosse-Erdmann's necessary and sufficient characterizations of infinite matrix
transformations from Maddox's variable-exponent null and convergent sequence spaces `c₀(p)` and
`c(p)` into `ℓ_∞(q)`, `c₀(q)`, and `c(q)`, together with the classical-target specializations at
`q ≡ 1` (`ℓ_∞`, `c₀`, and `c`).

## Main results

* **Matrix classes on `c₀(p)`**:
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC0_maddoxLInfty_iff`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC0_maddoxC0_iff`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC0_maddoxC_iff`.
* **Matrix classes on `c(p)`**:
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC_iff_of_add_smul`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC_maddoxLInfty_iff`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC_maddoxC0_iff`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC_maddoxC_iff`.
* **Classical-target specializations (`q ≡ 1`)**:
  `PaperLib.SequenceSpace.memMatrixClass_maddoxLInfty_lInfty_iff`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxLInfty_c_iff`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC0_lInfty_iff`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC0_c_iff`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC_lInfty_iff`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC_c_iff`.

## References

* Karl-Goswin Grosse-Erdmann, *Matrix Transformations between the Sequence Spaces of Maddox*,
  Journal of Mathematical Analysis and Applications, 1993, doi:10.1006/jmaa.1993.1398.
* C. G. Lascarides and I. J. Maddox, *Matrix transformations between some classes of sequences*,
  Mathematical Proceedings of the Cambridge Philosophical Society, 1970,
  doi:10.1017/s0305004100001109.
* Johann Boos and Peter Cass, *Classical and Modern Methods in Summability*, Oxford University
  Press, 2000, doi:10.1093/oso/9780198501657.001.0001.
* Albert Wilansky, *Summability through Functional Analysis*, North-Holland, 1984,
  doi:10.1016/s0304-0208(08)x7133-6.
* D. Jena, S. Dutta, *Fractional ordered Euler Riesz sequence space*, arXiv:2301.05828 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped BigOperators ComplexConjugate

namespace PaperLib.SequenceSpace
open _root_.SequenceSpace

/-! ### Section 1: Shared real-power and sliding-hump helpers -/

section NullSharedHelpers

private lemma norm_phase_le_one {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : ‖conj z / (‖z‖ : 𝕜)‖ ≤ 1 := by
  simpa using div_self_le_one ‖z‖

private lemma mul_phase_eq_norm {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    z * (conj z / (‖z‖ : 𝕜)) = (‖z‖ : 𝕜) := by
  rw [mul_div_assoc', mul_comm z (conj z), RCLike.conj_mul]
  rcases eq_or_ne (‖z‖ : 𝕜) 0 with hz | hz
  · simp [hz]
  · field_simp

private lemma rpow_le_max_one_rpow' {a r H : ℝ} (ha : 0 ≤ a) (hr₀ : 0 ≤ r) (hrH : r ≤ H) :
    a ^ r ≤ max 1 (a ^ H) :=
  (le_total a 1).elim (fun h ↦ (Real.rpow_le_one ha h hr₀).trans (le_max_left _ _))
    fun h ↦ (Real.rpow_le_rpow_of_exponent_le h hrH).trans (le_max_right _ _)

private lemma tendsto_zero_of_tendsto_rpow' {q : ℕ → ℝ} (hq_pos : ∀ n, 0 < q n) {Q : ℝ}
    (hq_le : ∀ n, q n ≤ Q) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    (ht : Tendsto (fun n ↦ s n ^ q n) atTop (𝓝 0)) : Tendsto s atTop (𝓝 0) := by
  have hQpos : 0 < Q := (hq_pos 0).trans_le (hq_le 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.rpow_const_nhds_zero (one_div_pos.2 hQpos))
    (Eventually.of_forall hs) ((ht.eventually (Iio_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_)
  exact rpow_le_rpow_inv_of_rpow_le_one (hs n) (hq_pos n) (hq_le n) hn.le

private lemma bddAbove_rpow_of_bddAbove {q : ℕ → ℝ} (hq_pos : ∀ n, 0 < q n) {Q : ℝ}
    (hq_le : ∀ n, q n ≤ Q) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (hsup : BddAbove (Set.range s)) :
    BddAbove (Set.range fun n ↦ s n ^ q n) := by
  obtain ⟨M, hM⟩ := hsup
  refine ⟨max 1 ((max 0 M) ^ Q), Set.forall_mem_range.2 fun n ↦ ?_⟩
  have hsn : s n ≤ max 0 M := (hM ⟨n, rfl⟩).trans (le_max_right _ _)
  exact (Real.rpow_le_rpow (hs n) hsn (hq_pos n).le).trans
    (rpow_le_max_one_rpow' (le_max_left 0 M) (hq_pos n).le (hq_le n))

private lemma mem_maddoxC0_le_rpow_eventually {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) {x : ℕ → 𝕜} (hx : MemMaddoxC0 p x) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ k in atTop, ‖x k‖ ≤ (B : ℝ) ^ (-(1 / p k)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  rw [memMaddoxC0_def] at hx
  refine (hx.eventually (Iic_mem_nhds (inv_pos.2 hBpos))).mono fun k hk ↦ ?_
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hk (one_div_pos.2 (hp k)).le
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hp k).ne', Real.rpow_one,
    ← Real.rpow_neg_one, ← Real.rpow_mul hBpos.le, neg_one_mul] at hr
  exact hr

private lemma maddoxC0_subset_maddoxC' {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (p : ℕ → ℝ) :
    ({x : ℕ → 𝕜 | MemMaddoxC0 p x}) ⊆ {x | MemMaddoxC p x} :=
  fun _ hx ↦ MemMaddoxC0.memMaddoxC hx

private lemma memMaddoxC0_of_finset_support {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) {x : ℕ → 𝕜} {K : ℕ} (hx : ∀ k, K ≤ k → x k = 0) :
    MemMaddoxC0 p x := by
  rw [memMaddoxC0_def]
  exact tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ by
    simp [hx k hk, Real.zero_rpow (hp k).ne']

private lemma rpow_sub_three_le {a b c d q Q : ℝ} (hq_pos : 0 < q) (hqQ : q ≤ Q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : d ≤ a + b + c) :
    d ^ q ≤ (4 : ℝ) ^ Q * (a ^ q + b ^ q + c ^ q) := by
  have hQpos : 0 < Q := hq_pos.trans_le hqQ
  let C : ℝ := max 1 (2 ^ (Q - 1))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_le : C ≤ (2 : ℝ) ^ Q := by
    refine max_le (Real.one_le_rpow (by norm_num) hQpos.le) ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hC2_le : C * C ≤ (4 : ℝ) ^ Q := by
    have h4 : (2 : ℝ) ^ Q * (2 : ℝ) ^ Q = (4 : ℝ) ^ Q := by
      rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
    exact (mul_le_mul hC_le hC_le (by positivity) (by positivity)).trans_eq h4
  have h1 : d ^ q ≤ (a + (b + c)) ^ q :=
    Real.rpow_le_rpow hd (by linarith) hq_pos.le
  have h2 := norm_add_rpow_le_const a (b + c) hq_pos hqQ
  rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg (add_nonneg hb hc),
    Real.norm_of_nonneg (add_nonneg ha (add_nonneg hb hc))] at h2
  have h3 := norm_add_rpow_le_const b c hq_pos hqQ
  rw [Real.norm_of_nonneg hb, Real.norm_of_nonneg hc,
    Real.norm_of_nonneg (add_nonneg hb hc)] at h3
  have h4 : C * (a ^ q + C * (b ^ q + c ^ q)) ≤ (C * C) * (a ^ q + b ^ q + c ^ q) := by
    have hA : C * a ^ q ≤ (C * C) * a ^ q :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hC1) (by positivity)
    nlinarith [Real.rpow_nonneg ha q, Real.rpow_nonneg hb q, Real.rpow_nonneg hc q]
  exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl h3) (by positivity)).trans (h4.trans
    (mul_le_mul_of_nonneg_right hC2_le (by positivity)))))

/-- Sliding-hump bound for matrices in `(c₀(p), ℓ_∞(q))`. -/
private lemma sliding_hump_c0_row_bound {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) (hq_pos : ∀ n, 0 < q n) {Q : ℝ} (hq_le : ∀ n, q n ≤ Q)
    {A : ℕ → ℕ → 𝕜} (hA : MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxLInfty q y}) :
    ∃ N : ℕ, 2 ≤ N ∧ (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ∧
      BddAbove (Set.range fun n ↦ (∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ^ q n) := by
  have hQpos : 0 < Q := (hq_pos 0).trans_le (hq_le 0)
  have hA' := memMatrixClass_iff.1 hA
  have hrow_dual (n : ℕ) : A n ∈ maddoxDualZero p :=
    betaDual_maddoxC0 (𝕜 := 𝕜) hp ▸ hA'.1 n
  have hM_row (m : ℕ) :
      ∃ M : ℕ, 2 ≤ M ∧ Summable fun k ↦ ‖A m k‖ * (M : ℝ) ^ (-(1 / p k)) :=
    mem_maddoxDualZero_iff.1 (hrow_dual m)
  choose M_row hM_row2 hM_row_sum using hM_row
  by_contra hnot
  push Not at hnot
  have hstep :
      ∀ state : ℕ × ℕ × ℕ,
        2 ≤ state.2.2 →
        (∀ m ≤ state.1, Summable fun k ↦ ‖A m k‖ * (state.2.2 : ℝ) ^ (-(1 / p k))) →
        ∃ next : ℕ × ℕ × ℕ,
          state.1 < next.1 ∧ state.2.1 < next.2.1 ∧ state.2.2 < next.2.2 ∧
          2 ≤ next.2.2 ∧
          (∀ m ≤ next.1, Summable fun k ↦ ‖A m k‖ * (next.2.2 : ℝ) ^ (-(1 / p k))) ∧
          (∀ m ≤ next.1,
            ∑' k, ‖A m (k + next.2.1)‖ * (next.2.2 : ℝ) ^ (-(1 / p (k + next.2.1))) ≤ 1) ∧
          ∀ x_pref : ℕ → 𝕜, (∀ k, state.2.1 ≤ k → x_pref k = 0) → (∀ k, ‖x_pref k‖ ≤ 1) →
            ∃ P : ℝ, (∀ n, ‖matrixTransform A x_pref n‖ ^ q n ≤ P) ∧
              (4 : ℝ) ^ Q * (P + 1 + (state.1 + 1 : ℕ)) <
                (∑ k ∈ Finset.Ico state.2.1 next.2.1,
                  ‖A next.1 k‖ * (state.2.2 : ℝ) ^ (-(1 / p k))) ^ q next.1 := by
    rintro ⟨n_prev, K_prev, N_prev⟩ hN_prev_ge2 hN_prev_sum
    dsimp only at hN_prev_ge2 hN_prev_sum
    have hN_prev_pos : (0 : ℝ) < (N_prev : ℝ) := by exact_mod_cast (by omega : 0 < N_prev)
    let P_prev : ℝ :=
      sSup (Set.range fun n ↦
        (∑ k ∈ Finset.range K_prev, ‖A n k‖) ^ q n)
    have hP_prev_bdd :
        BddAbove (Set.range fun n ↦ (∑ k ∈ Finset.range K_prev, ‖A n k‖) ^ q n) := by
      have hcol (k : ℕ) : BddAbove (Set.range fun n ↦ ‖A n k‖ ^ q n) := by
        let ek : ℕ → 𝕜 := unitSeq k
        have hek : ek ∈ {y : ℕ → 𝕜 | MemMaddoxC0 p y} := by
          rw [Set.mem_ofPred_eq, memMaddoxC0_def]
          exact tendsto_atTop_of_eventually_const (i₀ := k + 1) fun j hj ↦ by
            dsimp only [ek]
            rw [unitSeq_apply, ite_eq_right (by omega : j ≠ k), norm_zero,
              Real.zero_rpow (hp j).ne']
        obtain ⟨B, hB⟩ := (memMaddoxLInfty_def q _).1 (hA'.2 ek hek)
        refine ⟨B, Set.forall_mem_range.2 fun n ↦ ?_⟩
        simpa [ek, matrixTransform_unitSeq] using hB ⟨n, rfl⟩
      induction K_prev with
      | zero => exact ⟨0, Set.forall_mem_range.2 fun n ↦ by simp [Real.zero_rpow (hq_pos n).ne']⟩
      | succ K ih =>
        obtain ⟨B₁, hB₁⟩ := ih
        obtain ⟨B₂, hB₂⟩ := hcol K
        let C : ℝ := max 1 (2 ^ (Q - 1))
        refine ⟨C * (max 0 B₁ + max 0 B₂), Set.forall_mem_range.2 fun n ↦ ?_⟩
        rw [Finset.sum_range_succ]
        have hnorm := norm_add_rpow_le_const (∑ k ∈ Finset.range K, ‖A n k‖) ‖A n K‖
          (hq_pos n) (hq_le n)
        rw [Real.norm_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (norm_nonneg _)), Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
          Real.norm_of_nonneg (norm_nonneg _)] at hnorm
        exact hnorm.trans (mul_le_mul_of_nonneg_left
          (add_le_add ((hB₁ ⟨n, rfl⟩).trans (le_max_right 0 B₁))
            ((hB₂ ⟨n, rfl⟩).trans (le_max_right 0 B₂))) (by positivity))
    have hP_prev_nonneg : 0 ≤ P_prev :=
      le_csSup_of_le hP_prev_bdd ⟨0, rfl⟩
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) _)
    let Target : ℝ := (4 : ℝ) ^ Q * (P_prev + 1 + (n_prev + 1 : ℕ)) + 1
    have hTarget_pos : 0 < Target := by positivity
    have h_exists_n_K :
        ∃ n K_mid : ℕ, n_prev < n ∧ K_prev < K_mid ∧
          Target < (∑ k ∈ Finset.Ico K_prev K_mid,
            ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k))) ^ q n := by
      have hfail := hnot N_prev hN_prev_ge2
      have h_unbdd_row (n : ℕ) (hnsum : ¬ Summable fun k ↦ ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k))) :
          ∃ K_mid : ℕ, K_prev < K_mid ∧
            Target < (∑ k ∈ Finset.Ico K_prev K_mid,
              ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k))) ^ q n := by
        have hnsum_shift :
            ¬ Summable fun k ↦ ‖A n (k + K_prev)‖ * (N_prev : ℝ) ^ (-(1 / p (k + K_prev))) := by
          rwa [summable_nat_add_iff K_prev (f := fun k ↦ ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k)))]
        let s : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range m,
          ‖A n (k + K_prev)‖ * (N_prev : ℝ) ^ (-(1 / p (k + K_prev)))
        have hs_not_bdd : ¬ BddAbove (Set.range s) := fun ⟨B, hB⟩ ↦
          hnsum_shift (summable_of_sum_range_le (fun _ ↦ by positivity) fun m ↦ hB ⟨m, rfl⟩)
        obtain ⟨m, hm⟩ : ∃ m : ℕ, Target ^ (1 / q n) < s m := by
          by_contra! hle
          exact hs_not_bdd ⟨Target ^ (1 / q n), Set.forall_mem_range.2 hle⟩
        refine ⟨K_prev + (m + 1), by omega, ?_⟩
        have hsum_eq :
            ∑ k ∈ Finset.Ico K_prev (K_prev + (m + 1)),
              ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k)) = s (m + 1) := by
          simp only [s, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm K_prev k]
        have hs_mono : s m ≤ s (m + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
            fun _ _ _ ↦ by positivity
        rw [hsum_eq]
        have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hTarget_pos.le _) (hm.trans_le hs_mono)
          (hq_pos n)
        rwa [← Real.rpow_mul hTarget_pos.le, one_div_mul_cancel (hq_pos n).ne',
          Real.rpow_one] at hr
      by_cases hall_sum : ∀ n, Summable fun k ↦ ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k))
      · have h_not_bdd := hfail hall_sum
        rw [bddAbove_def] at h_not_bdd
        push Not at h_not_bdd
        let B_init : ℝ :=
          (4 : ℝ) ^ Q * (P_prev + Target) + (Finset.range (n_prev + 1)).sup' (by simp) fun m ↦
            (∑' k, ‖A m k‖ * (N_prev : ℝ) ^ (-(1 / p k))) ^ q m
        obtain ⟨_, ⟨n, rfl⟩, hn_big⟩ := h_not_bdd (B_init + 1)
        have hn_gt : n_prev < n := by
          by_contra! hle
          have hle_sup := Finset.le_sup'
            (fun m ↦ (∑' k, ‖A m k‖ * (N_prev : ℝ) ^ (-(1 / p k))) ^ q m)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
          have h4_nonneg : (0 : ℝ) ≤ (4 : ℝ) ^ Q * (P_prev + Target) := by positivity
          linarith
        have hpref_le :
            (∑ k ∈ Finset.range K_prev, ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k))) ^ q n ≤ P_prev := by
          have hle1 :
              ∑ k ∈ Finset.range K_prev, ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k)) ≤
                ∑ k ∈ Finset.range K_prev, ‖A n k‖ := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (norm_nonneg _) ?_
            rw [Real.rpow_neg hN_prev_pos.le]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow
              (by exact_mod_cast (by omega : 1 ≤ N_prev)) (one_div_pos.2 (hp k)).le)
          exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hle1
            (hq_pos n).le).trans (le_csSup hP_prev_bdd ⟨n, rfl⟩)
        let C : ℝ := max 1 (2 ^ (Q - 1))
        have hC_le : C ≤ (4 : ℝ) ^ Q := by
          have h1 : C ≤ (2 : ℝ) ^ Q := max_le (Real.one_le_rpow (by norm_num) hQpos.le)
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          exact h1.trans (Real.rpow_le_rpow (by positivity) (by norm_num) hQpos.le)
        have htail_big :
            Target < (∑' k, ‖A n (k + K_prev)‖ * (N_prev : ℝ) ^ (-(1 / p (k + K_prev)))) ^ q n := by
          have hsplit := ((hall_sum n).sum_add_tsum_nat_add K_prev).symm
          have hnorm := norm_add_rpow_le_const
            (∑ k ∈ Finset.range K_prev, ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k)))
            (∑' k, ‖A n (k + K_prev)‖ * (N_prev : ℝ) ^ (-(1 / p (k + K_prev))))
            (hq_pos n) (hq_le n)
          rw [Real.norm_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (tsum_nonneg fun _ ↦ by positivity)),
            Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity),
            Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity), ← hsplit] at hnorm
          change (∑' k, ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k))) ^ q n ≤
            C * ((∑ k ∈ Finset.range K_prev, ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k))) ^ q n +
              (∑' k, ‖A n (k + K_prev)‖ * (N_prev : ℝ) ^ (-(1 / p (k + K_prev)))) ^ q n) at hnorm
          have hB0 : 0 ≤ (Finset.range (n_prev + 1)).sup' (by simp) fun m ↦
              (∑' k, ‖A m k‖ * (N_prev : ℝ) ^ (-(1 / p k))) ^ q m :=
            le_trans (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _)
              (Finset.le_sup' (fun m ↦ (∑' k, ‖A m k‖ * (N_prev : ℝ) ^ (-(1 / p k))) ^ q m)
                (Finset.mem_range.2 (Nat.zero_lt_succ n_prev)))
          have hbig' : B_init + 1 < (∑' k, ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k))) ^ q n := hn_big
          dsimp only [B_init] at hbig'
          by_contra! hle
          have hbound : (∑' k, ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k))) ^ q n ≤
              (4 : ℝ) ^ Q * (P_prev + Target) :=
            hnorm.trans (mul_le_mul hC_le (add_le_add hpref_le hle)
              (add_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
                (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _))
              (by positivity))
          linarith
        have htend_tail :
            Tendsto (fun m : ℕ ↦
              (∑ k ∈ Finset.range m, ‖A n (k + K_prev)‖ *
                (N_prev : ℝ) ^ (-(1 / p (k + K_prev)))) ^ q n) atTop
              (𝓝 ((∑' k, ‖A n (k + K_prev)‖ * (N_prev : ℝ) ^ (-(1 / p (k + K_prev)))) ^ q n)) :=
          (((hall_sum n).comp_injective
              (add_left_injective K_prev)).hasSum.tendsto_sum_nat).rpow_const
            (Or.inr (hq_pos n).le)
        obtain ⟨m, hm⟩ := (htend_tail.eventually (lt_mem_nhds htail_big)).exists
        refine ⟨n, K_prev + (m + 1), hn_gt, by omega, ?_⟩
        have hsum_eq :
            ∑ k ∈ Finset.Ico K_prev (K_prev + (m + 1)),
              ‖A n k‖ * (N_prev : ℝ) ^ (-(1 / p k)) =
              ∑ k ∈ Finset.range (m + 1),
                ‖A n (k + K_prev)‖ * (N_prev : ℝ) ^ (-(1 / p (k + K_prev))) := by
          simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm K_prev k]
        rw [hsum_eq]
        have hs_mono :
            (∑ k ∈ Finset.range m, ‖A n (k + K_prev)‖ *
              (N_prev : ℝ) ^ (-(1 / p (k + K_prev)))) ^ q n ≤
            (∑ k ∈ Finset.range (m + 1), ‖A n (k + K_prev)‖ *
              (N_prev : ℝ) ^ (-(1 / p (k + K_prev)))) ^ q n :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
              fun _ _ _ ↦ by positivity) (hq_pos n).le
        exact hm.trans_le hs_mono
      · push Not at hall_sum
        obtain ⟨n₀, hn₀⟩ := hall_sum
        have hn₀_gt : n_prev < n₀ := by
          by_contra! hle
          exact hn₀ (hN_prev_sum n₀ hle)
        obtain ⟨K_mid, hK_lt, hK_big⟩ := h_unbdd_row n₀ hn₀
        exact ⟨n₀, K_mid, hn₀_gt, hK_lt, hK_big⟩
    obtain ⟨n_next, K_mid, hn_gt, hK_mid_gt, hK_big⟩ := h_exists_n_K
    let N_next : ℕ := max (N_prev + 1) ((Finset.range (n_next + 1)).sup M_row)
    have hN_next_gt : N_prev < N_next := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hN_next_ge2 : 2 ≤ N_next := by omega
    have hN_next_pos : (0 : ℝ) < (N_next : ℝ) := by exact_mod_cast (by omega : 0 < N_next)
    have hsum_next (m : ℕ) (hm : m ≤ n_next) :
        Summable fun k ↦ ‖A m k‖ * (N_next : ℝ) ^ (-(1 / p k)) := by
      have hMm_le : M_row m ≤ N_next :=
        (Finset.le_sup (f := M_row) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))).trans
          (le_max_right _ _)
      have hMm_pos : (0 : ℝ) < (M_row m : ℝ) := by
        have := hM_row2 m; exact_mod_cast (by omega : 0 < M_row m)
      refine (hM_row_sum m).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.rpow_neg hN_next_pos.le, Real.rpow_neg hMm_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hMm_pos _)
        (Real.rpow_le_rpow hMm_pos.le (by exact_mod_cast hMm_le) (one_div_pos.2 (hp k)).le)
    have htail_m (m : ℕ) :
        ∃ K_m : ℕ, ∑' k, ‖A m (k + K_m)‖ * (N_next : ℝ) ^ (-(1 / p (k + K_m))) ≤ 1 := by
      have ht := tendsto_sum_nat_add fun k ↦ ‖A m k‖ * (N_next : ℝ) ^ (-(1 / p k))
      obtain ⟨K_m, hK_m⟩ := (ht.eventually (Iio_mem_nhds zero_lt_one)).exists
      exact ⟨K_m, hK_m.le⟩
    choose K_tail hK_tail using fun m : Fin (n_next + 1) ↦ htail_m m.val
    let K_next : ℕ := max (K_mid + 1) (Finset.univ.sup K_tail)
    have hK_next_gt : K_prev < K_next := by
      have : K_mid < K_next := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      omega
    have htail_next (m : ℕ) (hm : m ≤ n_next) :
        ∑' k, ‖A m (k + K_next)‖ * (N_next : ℝ) ^ (-(1 / p (k + K_next))) ≤ 1 := by
      let idx : Fin (n_next + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      have hKm_le : K_tail idx ≤ K_next :=
        (Finset.le_sup (Finset.mem_univ idx)).trans (le_max_right _ _)
      have hs := hsum_next m hm
      have h1 := hs.sum_add_tsum_nat_add K_next
      have h2 := hs.sum_add_tsum_nat_add (K_tail idx)
      have hpref_mono :
          ∑ k ∈ Finset.range (K_tail idx), ‖A m k‖ * (N_next : ℝ) ^ (-(1 / p k)) ≤
            ∑ k ∈ Finset.range K_next, ‖A m k‖ * (N_next : ℝ) ^ (-(1 / p k)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKm_le) fun _ _ _ ↦ by positivity
      linarith [hK_tail idx]
    refine ⟨(n_next, K_next, N_next), hn_gt, hK_next_gt, hN_next_gt, hN_next_ge2, hsum_next,
      htail_next, fun x_pref hpref_supp hpref_one ↦ ?_⟩
    refine ⟨P_prev, fun n ↦ ?_, ?_⟩
    · have hsum_x : Summable fun k ↦ A n k * x_pref k :=
        summable_of_ne_finset_zero (s := Finset.range K_prev) fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          simp [hpref_supp k hk]
      have htr : matrixTransform A x_pref n = ∑ k ∈ Finset.range K_prev, A n k * x_pref k := by
        rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hsum_x,
          tsum_eq_sum fun k hk ↦ ?_]
        rw [Finset.mem_range, not_lt] at hk
        simp [hpref_supp k hk]
      rw [htr]
      have hle1 : ‖∑ k ∈ Finset.range K_prev, A n k * x_pref k‖ ≤
          ∑ k ∈ Finset.range K_prev, ‖A n k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hpref_one k))
      exact (Real.rpow_le_rpow (norm_nonneg _) hle1 (hq_pos n).le).trans
        (le_csSup hP_prev_bdd ⟨n, rfl⟩)
    · have hIco_mono :
          ∑ k ∈ Finset.Ico K_prev K_mid, ‖A n_next k‖ * (N_prev : ℝ) ^ (-(1 / p k)) ≤
            ∑ k ∈ Finset.Ico K_prev K_next, ‖A n_next k‖ * (N_prev : ℝ) ^ (-(1 / p k)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (by omega : K_mid ≤ K_next)) fun _ _ _ ↦ by positivity
      have hlt : (4 : ℝ) ^ Q * (P_prev + 1 + (n_prev + 1 : ℕ)) < Target := by
        dsimp only [Target]; linarith
      exact (hlt.trans hK_big).trans_le
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
          hIco_mono (hq_pos n_next).le)
  classical
  let seq : ℕ → ℕ × ℕ × ℕ :=
    Nat.rec (0, 0, M_row 0) fun _ st ↦
      if h : 2 ≤ st.2.2 ∧ ∀ m ≤ st.1, Summable fun k ↦ ‖A m k‖ * (st.2.2 : ℝ) ^ (-(1 / p k)) then
        Classical.choose (hstep st h.1 h.2)
      else st
  have hseq_inv :
      ∀ s : ℕ, 2 ≤ (seq s).2.2 ∧
        ∀ m ≤ (seq s).1, Summable fun k ↦ ‖A m k‖ * ((seq s).2.2 : ℝ) ^ (-(1 / p k)) := by
    intro s
    induction s with
    | zero =>
      refine ⟨hM_row2 0, fun m hm ↦ ?_⟩
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0; exact hM_row_sum 0
    | succ s ih =>
      have hdef : seq (s + 1) = Classical.choose (hstep (seq s) ih.1 ih.2) := by
        dsimp only [seq]; rw [dite_eq_left ih]
      rw [hdef]
      have hspec := Classical.choose_spec (hstep (seq s) ih.1 ih.2)
      exact ⟨hspec.2.2.2.1, hspec.2.2.2.2.1⟩
  have hseq_step (s : ℕ) :
      (seq s).1 < (seq (s + 1)).1 ∧ (seq s).2.1 < (seq (s + 1)).2.1 ∧
      (seq s).2.2 < (seq (s + 1)).2.2 ∧
      (∀ m ≤ (seq (s + 1)).1,
        ∑' k, ‖A m (k + (seq (s + 1)).2.1)‖ *
          ((seq (s + 1)).2.2 : ℝ) ^ (-(1 / p (k + (seq (s + 1)).2.1))) ≤ 1) ∧
      ∀ x_pref : ℕ → 𝕜, (∀ k, (seq s).2.1 ≤ k → x_pref k = 0) → (∀ k, ‖x_pref k‖ ≤ 1) →
        ∃ P : ℝ, (∀ n, ‖matrixTransform A x_pref n‖ ^ q n ≤ P) ∧
          (4 : ℝ) ^ Q * (P + 1 + ((seq s).1 + 1 : ℕ)) <
            (∑ k ∈ Finset.Ico (seq s).2.1 (seq (s + 1)).2.1,
              ‖A (seq (s + 1)).1 k‖ * ((seq s).2.2 : ℝ) ^ (-(1 / p k))) ^ q (seq (s + 1)).1 := by
    have ih := hseq_inv s
    have hdef : seq (s + 1) = Classical.choose (hstep (seq s) ih.1 ih.2) := by
      dsimp only [seq]; rw [dite_eq_left ih]
    rw [hdef]
    have hspec := Classical.choose_spec (hstep (seq s) ih.1 ih.2)
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2⟩
  have hn_mono : StrictMono (fun s ↦ (seq s).1) :=
    strictMono_nat_of_lt_succ fun s ↦ (hseq_step s).1
  have hK_mono : StrictMono (fun s ↦ (seq s).2.1) :=
    strictMono_nat_of_lt_succ fun s ↦ (hseq_step s).2.1
  have hN_mono : StrictMono (fun s ↦ (seq s).2.2) :=
    strictMono_nat_of_lt_succ fun s ↦ (hseq_step s).2.2.1
  have hN_ge (s : ℕ) : 2 + s ≤ (seq s).2.2 := by
    induction s with
    | zero => simpa using (hseq_inv 0).1
    | succ s ih =>
      have := (hseq_step s).2.2.1
      omega
  let x : ℕ → 𝕜 := fun k ↦
    if h : ∃ s : ℕ, (seq s).2.1 ≤ k ∧ k < (seq (s + 1)).2.1 then
      let s := Classical.choose h
      let n := (seq (s + 1)).1
      ((((seq s).2.2 : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜) * (conj (A n k) / (‖A n k‖ : 𝕜))
    else 0
  have hx_norm_le (s k : ℕ) (hk1 : (seq s).2.1 ≤ k) (hk2 : k < (seq (s + 1)).2.1) :
      ‖x k‖ ≤ ((seq s).2.2 : ℝ) ^ (-(1 / p k)) := by
    have hex : ∃ s', (seq s').2.1 ≤ k ∧ k < (seq (s' + 1)).2.1 := ⟨s, hk1, hk2⟩
    have hs_eq : Classical.choose hex = s := by
      have hspec := Classical.choose_spec hex
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hK_mono.monotone (Nat.succ_le_of_lt hlt), hspec.2]
      · linarith [hK_mono.monotone (Nat.succ_le_of_lt hgt), hspec.1]
    have hxk : x k = ((((seq s).2.2 : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜) *
        (conj (A (seq (s + 1)).1 k) / (‖A (seq (s + 1)).1 k‖ : 𝕜)) := by
      dsimp only [x]; rw [dite_eq_left hex]; simp only [hs_eq]
    have hNs_pos : (0 : ℝ) < ((seq s).2.2 : ℝ) := by
      have := (hseq_inv s).1; exact_mod_cast (by omega : 0 < (seq s).2.2)
    rw [hxk, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hNs_pos.le _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hNs_pos.le _) (norm_phase_le_one _)
  have hx_one (k : ℕ) : ‖x k‖ ≤ 1 := by
    by_cases hex : ∃ s : ℕ, (seq s).2.1 ≤ k ∧ k < (seq (s + 1)).2.1
    · obtain ⟨s, hk1, hk2⟩ := hex
      have hNs_pos : (0 : ℝ) < ((seq s).2.2 : ℝ) := by
        have := (hseq_inv s).1; exact_mod_cast (by omega : 0 < (seq s).2.2)
      refine (hx_norm_le s k hk1 hk2).trans ?_
      rw [Real.rpow_neg hNs_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow
        (by have := (hseq_inv s).1; exact_mod_cast (by omega : 1 ≤ (seq s).2.2))
        (one_div_pos.2 (hp k)).le)
    · dsimp only [x]; rw [dite_eq_right hex]; simp
  have hx_c0 : x ∈ {y : ℕ → 𝕜 | MemMaddoxC0 p y} := by
    rw [Set.mem_ofPred_eq, memMaddoxC0_def, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨S, hS⟩ := exists_nat_gt ε⁻¹
    refine ⟨(seq S).2.1, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hex : ∃ s : ℕ, (seq s).2.1 ≤ k ∧ k < (seq (s + 1)).2.1
    · obtain ⟨s, hk1, hk2⟩ := hex
      have hSs : S ≤ s := by
        by_contra! hlt
        linarith [hK_mono.monotone (Nat.succ_le_of_lt hlt)]
      have hNs_ge : 2 + S ≤ (seq s).2.2 := (by omega : 2 + S ≤ 2 + s).trans (hN_ge s)
      have hNs_pos : (0 : ℝ) < ((seq s).2.2 : ℝ) := by exact_mod_cast (by omega : 0 < (seq s).2.2)
      have hr1 := Real.rpow_le_rpow (norm_nonneg _) (hx_norm_le s k hk1 hk2) (hp k).le
      rw [← Real.rpow_mul hNs_pos.le, neg_mul, one_div_mul_cancel (hp k).ne',
        Real.rpow_neg_one] at hr1
      have hinv_lt : ((seq s).2.2 : ℝ)⁻¹ < ε := by
        rw [inv_lt_comm₀ hNs_pos hε]
        refine hS.trans_le ?_
        exact_mod_cast (by omega : S ≤ (seq s).2.2)
      exact hr1.trans_lt hinv_lt
    · have hxk0 : x k = 0 := by dsimp only [x]; rw [dite_eq_right hex]
      simpa [hxk0, Real.zero_rpow (hp k).ne'] using hε
  obtain ⟨B_Ax, hB_Ax⟩ := (memMaddoxLInfty_def q _).1 (hA'.2 x hx_c0)
  have h_unbdd_Ax (s : ℕ) : ((seq s).1 + 1 : ℕ) < ‖matrixTransform A x (seq (s + 1)).1‖ ^
      q (seq (s + 1)).1 := by
    let n := (seq (s + 1)).1
    let K₁ := (seq s).2.1
    let K₂ := (seq (s + 1)).2.1
    have hK12 : K₁ ≤ K₂ := (hseq_step s).2.1.le
    have hx_tail_le (m : ℕ) (hm : K₂ ≤ m) :
        ‖x m‖ ≤ ((seq (s + 1)).2.2 : ℝ) ^ (-(1 / p m)) := by
      by_cases hex : ∃ s' : ℕ, (seq s').2.1 ≤ m ∧ m < (seq (s' + 1)).2.1
      · obtain ⟨s', hm1, hm2⟩ := hex
        have hs' : s + 1 ≤ s' := by
          by_contra! hlt
          linarith [hK_mono.monotone (Nat.succ_le_of_lt hlt)]
        have hN_le : ((seq (s + 1)).2.2 : ℝ) ≤ ((seq s').2.2 : ℝ) := by
          exact_mod_cast hN_mono.monotone hs'
        have hN1_pos : (0 : ℝ) < ((seq (s + 1)).2.2 : ℝ) := by
          have := (hseq_inv (s + 1)).1; exact_mod_cast (by omega : 0 < (seq (s + 1)).2.2)
        have hN2_pos : (0 : ℝ) < ((seq s').2.2 : ℝ) := by
          have := (hseq_inv s').1; exact_mod_cast (by omega : 0 < (seq s').2.2)
        refine (hx_norm_le s' m hm1 hm2).trans ?_
        rw [Real.rpow_neg hN2_pos.le, Real.rpow_neg hN1_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hN1_pos _)
          (Real.rpow_le_rpow hN1_pos.le hN_le (one_div_pos.2 (hp m)).le)
      · have hxm0 : x m = 0 := by dsimp only [x]; rw [dite_eq_right hex]
        rw [hxm0, norm_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have htail_sum :
        Summable fun k ↦ ‖A n (k + K₂)‖ *
          ((seq (s + 1)).2.2 : ℝ) ^ (-(1 / p (k + K₂))) :=
      ((hseq_inv (s + 1)).2 n le_rfl).comp_injective (add_left_injective K₂)
    have hAx_tail_sum : Summable fun k ↦ A n (k + K₂) * x (k + K₂) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hx_tail_le (k + K₂) (by omega)) (norm_nonneg _))
        htail_sum)
    have hAx_sum : Summable fun k ↦ A n k * x k :=
      (summable_nat_add_iff K₂).1 hAx_tail_sum
    have hsplit : matrixTransform A x n =
        (∑ k ∈ Finset.range K₁, A n k * x k) +
          (∑ k ∈ Finset.Ico K₁ K₂, A n k * x k) +
          ∑' k, A n (k + K₂) * x (k + K₂) := by
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hAx_sum,
        ← hAx_sum.sum_add_tsum_nat_add K₂, ← Finset.sum_range_add_sum_Ico _ hK12]
    let x_pref : ℕ → 𝕜 := fun k ↦ if k < K₁ then x k else 0
    obtain ⟨P, hP_bound, hP_target⟩ :=
      (hseq_step s).2.2.2.2 x_pref
        (fun k hk ↦ by dsimp only [x_pref]; rw [ite_eq_right (not_lt.2 hk)])
        (fun k ↦ by
          dsimp only [x_pref]
          split_ifs
          · exact hx_one k
          · simp)
    have hpref_eq : matrixTransform A x_pref n = ∑ k ∈ Finset.range K₁, A n k * x k := by
      have hsum_xp : Summable fun k ↦ A n k * x_pref k :=
        summable_of_ne_finset_zero (s := Finset.range K₁) fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          dsimp only [x_pref]; rw [ite_eq_right (not_lt.2 hk), mul_zero]
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hsum_xp,
        tsum_eq_sum (s := Finset.range K₁) fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          dsimp only [x_pref]; rw [ite_eq_right (not_lt.2 hk), mul_zero]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [x_pref, Finset.mem_range.1 hk]
    have hpref_P : ‖∑ k ∈ Finset.range K₁, A n k * x k‖ ^ q n ≤ P := by
      rw [← hpref_eq]; exact hP_bound n
    have htail_one : ‖∑' k, A n (k + K₂) * x (k + K₂)‖ ^ q n ≤ 1 := by
      have hle1 : ‖∑' k, A n (k + K₂) * x (k + K₂)‖ ≤ 1 :=
        (norm_tsum_le_tsum_norm hAx_tail_sum.norm).trans
          ((hAx_tail_sum.norm.tsum_le_tsum (fun k ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hx_tail_le (k + K₂) (by omega)) (norm_nonneg _))
            htail_sum).trans ((hseq_step s).2.2.2.1 n le_rfl))
      exact (Real.rpow_le_rpow (norm_nonneg _) hle1 (hq_pos n).le).trans_eq (Real.one_rpow _)
    have hmid_eq : ∑ k ∈ Finset.Ico K₁ K₂, A n k * x k =
        ((∑ k ∈ Finset.Ico K₁ K₂,
          ‖A n k‖ * ((seq s).2.2 : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hex : ∃ s', (seq s').2.1 ≤ k ∧ k < (seq (s' + 1)).2.1 := ⟨s, hk.1, hk.2⟩
      have hs_eq : Classical.choose hex = s := by
        have hspec := Classical.choose_spec hex
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hK_mono.monotone (Nat.succ_le_of_lt hlt), hspec.2]
        · linarith [hK_mono.monotone (Nat.succ_le_of_lt hgt), hspec.1]
      have hxk : x k = ((((seq s).2.2 : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜) *
          (conj (A n k) / (‖A n k‖ : 𝕜)) := by
        dsimp only [x]; rw [dite_eq_left hex]; simp only [hs_eq, n]
      calc A n k * x k
          = (A n k * (conj (A n k) / (‖A n k‖ : 𝕜))) *
              ((((seq s).2.2 : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜) := by rw [hxk]; ring
        _ = (((‖A n k‖ * ((seq s).2.2 : ℝ) ^ (-(1 / p k)) : ℝ)) : 𝕜) := by
            rw [mul_phase_eq_norm, RCLike.ofReal_mul]
    have hmid_norm : ‖∑ k ∈ Finset.Ico K₁ K₂, A n k * x k‖ =
        ∑ k ∈ Finset.Ico K₁ K₂, ‖A n k‖ * ((seq s).2.2 : ℝ) ^ (-(1 / p k)) := by
      rw [hmid_eq, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have htri : ‖∑ k ∈ Finset.Ico K₁ K₂, A n k * x k‖ ≤
        ‖∑ k ∈ Finset.range K₁, A n k * x k‖ + ‖matrixTransform A x n‖ +
          ‖∑' k, A n (k + K₂) * x (k + K₂)‖ := by
      have h1 : ∑ k ∈ Finset.Ico K₁ K₂, A n k * x k =
          matrixTransform A x n - (∑ k ∈ Finset.range K₁, A n k * x k) -
            ∑' k, A n (k + K₂) * x (k + K₂) := by
        rw [hsplit]; ring
      rw [h1]
      calc ‖matrixTransform A x n - (∑ k ∈ Finset.range K₁, A n k * x k) -
              ∑' k, A n (k + K₂) * x (k + K₂)‖
          ≤ ‖matrixTransform A x n - ∑ k ∈ Finset.range K₁, A n k * x k‖ +
              ‖∑' k, A n (k + K₂) * x (k + K₂)‖ := norm_sub_le _ _
        _ ≤ (‖matrixTransform A x n‖ + ‖∑ k ∈ Finset.range K₁, A n k * x k‖) +
              ‖∑' k, A n (k + K₂) * x (k + K₂)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖∑ k ∈ Finset.range K₁, A n k * x k‖ + ‖matrixTransform A x n‖ +
              ‖∑' k, A n (k + K₂) * x (k + K₂)‖ := by ring
    have hcube := rpow_sub_three_le (hq_pos n) (hq_le n) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) htri
    rw [hmid_norm] at hcube
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ Q := by positivity
    nlinarith
  obtain ⟨S, hS⟩ := exists_nat_gt B_Ax
  have hS_le : S ≤ (seq S).1 := hn_mono.id_le S
  have h1 := h_unbdd_Ax S
  have h2 := hB_Ax ⟨(seq (S + 1)).1, rfl⟩
  have h3 : (S : ℝ) < (((seq S).1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S < (seq S).1 + 1)
  linarith

end NullSharedHelpers

/-! ### Section 2: Grosse-Erdmann matrix characterizations on `c₀(p)` -/

section GrosseErdmannC0

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_matrixTransform_le_tsum_rpow_neg_inv {A : ℕ → ℕ → 𝕜} {p : ℕ → ℝ}
    {N : ℕ} (hsum : ∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (-(1 / p k)))
    {x : ℕ → 𝕜} (hx : ∀ k, ‖x k‖ ≤ (N : ℝ) ^ (-(1 / p k))) (n : ℕ) :
    ‖matrixTransform A x n‖ ≤ ∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k)) := by
  have hterm : Summable fun k ↦ ‖A n k * x k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _)) (hsum n)
  rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable (Summable.of_norm hterm)]
  exact (norm_tsum_le_tsum_norm hterm).trans (hterm.tsum_le_tsum (fun k ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _)) (hsum n))

/-- **Grosse-Erdmann characterization of `(c₀(p), ℓ_∞(q))`**: for `p_k > 0` and
`0 < q_n ≤ Q < ∞`, `A ∈ (c₀(p), ℓ_∞(q))` iff there exists an integer `N ≥ 2` such that every
row satisfies `∑_k ‖A n k‖ N^{-1 / p_k} < ∞` and `sup_n (∑_k ‖A n k‖ N^{-1 / p_k})^{q_n} < ∞`. -/
theorem memMatrixClass_maddoxC0_maddoxLInfty_iff {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxLInfty q y} ↔
      ∃ N : ℕ, 2 ≤ N ∧ (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ∧
        BddAbove (Set.range fun n ↦ (∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ^ q n) := by
  obtain ⟨Q, hQ⟩ := hq_bdd
  constructor
  · exact sliding_hump_c0_row_bound hp hq_pos fun n ↦ hQ ⟨n, rfl⟩
  · rintro ⟨N, hN, hsum, M, hM⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    refine memMatrixClass_iff.2 ⟨fun n ↦ betaDual_maddoxC0 (𝕜 := 𝕜) hp ▸
      (mem_maddoxDualZero_iff.2 ⟨N, hN, hsum n⟩), fun x hx ↦ ?_⟩
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (mem_maddoxC0_le_rpow_eventually hp hx hN)
    let C_pref : ℝ :=
      (Finset.range (K + 1)).sup' (by simp) fun j ↦ ‖x j‖ * (N : ℝ) ^ (1 / p j) + 1
    let C : ℝ := max 1 C_pref
    have hC_ge1 : 1 ≤ C := le_max_left 1 C_pref
    have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
    let z : ℕ → 𝕜 := fun k ↦ ((C⁻¹ : ℝ) : 𝕜) * x k
    have hz_bound (k : ℕ) : ‖z k‖ ≤ (N : ℝ) ^ (-(1 / p k)) := by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hC_pos.le),
        inv_mul_le_iff₀ hC_pos]
      by_cases hk : K ≤ k
      · exact (hK k hk).trans (le_mul_of_one_le_left (Real.rpow_nonneg hNpos.le _) hC_ge1)
      · push Not at hk
        have hle := (Finset.le_sup' (fun j ↦ ‖x j‖ * (N : ℝ) ^ (1 / p j) + 1)
          (Finset.mem_range.2 (Nat.lt_succ_of_lt hk))).trans (le_max_right 1 C_pref)
        have h1 : ‖x k‖ * (N : ℝ) ^ (1 / p k) ≤ C := by linarith
        rw [Real.rpow_neg hNpos.le, ← one_div, mul_one_div,
          le_div_iff₀ (Real.rpow_pos_of_pos hNpos _)]
        exact h1
    refine (memMaddoxLInfty_def q _).2 ⟨C ^ Q * max 1 M, Set.forall_mem_range.2 fun n ↦ ?_⟩
    have hAz : ‖matrixTransform A z n‖ ≤ ∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k)) :=
      norm_matrixTransform_le_tsum_rpow_neg_inv hsum hz_bound n
    have hAx_eq : matrixTransform A x n = (C : 𝕜) * matrixTransform A z n := by
      have hs_z : Summable fun k ↦ A n k * z k :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hz_bound k) (norm_nonneg _)) (hsum n))
      have hs_x : Summable fun k ↦ A n k * x k :=
        (hs_z.mul_left (C : 𝕜)).congr fun k ↦ by
          dsimp only [z]
          have hCc : (C : 𝕜) * ((C⁻¹ : ℝ) : 𝕜) = 1 := by
            rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hC_pos.ne', RCLike.ofReal_one]
          calc (C : 𝕜) * (A n k * (((C⁻¹ : ℝ) : 𝕜) * x k))
              = ((C : 𝕜) * ((C⁻¹ : ℝ) : 𝕜)) * (A n k * x k) := by ring
            _ = A n k * x k := by rw [hCc, one_mul]
      rw [matrixTransform_apply, matrixTransform_apply,
        seriesLim_eq_tsum_of_summable hs_x, seriesLim_eq_tsum_of_summable hs_z, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp only [z]
      have hCc : (C : 𝕜) * ((C⁻¹ : ℝ) : 𝕜) = 1 := by
        rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hC_pos.ne', RCLike.ofReal_one]
      calc A n k * x k = ((C : 𝕜) * ((C⁻¹ : ℝ) : 𝕜)) * (A n k * x k) := by rw [hCc, one_mul]
        _ = (C : 𝕜) * (A n k * (((C⁻¹ : ℝ) : 𝕜) * x k)) := by ring
    rw [hAx_eq, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hC_pos.le,
      Real.mul_rpow hC_pos.le (norm_nonneg _)]
    have hCq : C ^ q n ≤ C ^ Q := Real.rpow_le_rpow_of_exponent_le hC_ge1 (hQ ⟨n, rfl⟩)
    have hzq : ‖matrixTransform A z n‖ ^ q n ≤ max 1 M :=
      ((Real.rpow_le_rpow (norm_nonneg _) hAz (hq_pos n).le).trans
        (hM ⟨n, rfl⟩)).trans (le_max_right 1 M)
    exact mul_le_mul hCq hzq (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)

/-- **Grosse-Erdmann characterization of `(c₀(p), c₀(q))`**: for `0 < p_k ≤ P < ∞` and
`0 < q_n ≤ Q < ∞`, `A ∈ (c₀(p), c₀(q))` iff every column vanishes in `c₀(q)` and for every
integer `M ≥ 2` there exists an integer `N ≥ 2` such that every row satisfies
`∑_k ‖A n k‖ N^{-1 / p_k} < ∞` and `sup_n (∑_k ‖A n k‖ N^{-1 / p_k}) M^{1 / q_n} < ∞`. -/
theorem memMatrixClass_maddoxC0_maddoxC0_iff {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hp_bdd : BddAbove (Set.range p)) (hq_pos : ∀ n, 0 < q n)
    (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxC0 q y} ↔
      (∀ k, Tendsto (fun n ↦ ‖A n k‖ ^ q n) atTop (𝓝 0)) ∧
      ∀ M : ℕ, 2 ≤ M → ∃ N : ℕ, 2 ≤ N ∧
        (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ∧
        BddAbove (Set.range fun n ↦
          (∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) * (M : ℝ) ^ (1 / q n)) := by
  obtain ⟨P, hP⟩ := hp_bdd
  obtain ⟨Q, hQ⟩ := hq_bdd
  have hPpos : 0 < P := (hp 0).trans_le (hP ⟨0, rfl⟩)
  constructor
  · intro hA
    have hA' := memMatrixClass_iff.1 hA
    have hcol (k : ℕ) : Tendsto (fun n ↦ ‖A n k‖ ^ q n) atTop (𝓝 0) := by
      have hek : unitSeq (𝕜 := 𝕜) k ∈ {x | MemMaddoxC0 p x} :=
        memMaddoxC0_of_finset_support hp (K := k + 1) fun j hj ↦ by
          rw [unitSeq_apply, ite_eq_right (by omega : j ≠ k)]
      simpa [matrixTransform_unitSeq] using (memMaddoxC0_def q _).1 (hA'.2 _ hek)
    refine ⟨hcol, fun M hM ↦ ?_⟩
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let B : ℕ → ℕ → 𝕜 := fun n k ↦ (((M : ℝ) ^ (1 / q n) : ℝ) : 𝕜) * A n k
    have hB_class :
        MemMatrixClass B {x | MemMaddoxC0 p x} {y | MemMaddoxLInfty (fun _ : ℕ ↦ (1 : ℝ)) y} := by
      refine memMatrixClass_iff.2 ⟨fun n ↦ ?_, fun x hx ↦ ?_⟩
      · have hrow : B n = (((M : ℝ) ^ (1 / q n) : ℝ) : 𝕜) • A n := rfl
        rw [hrow]
        exact betaDual_smul_mem _ (hA'.1 n)
      · have hAx0 := (memMaddoxC0_def q _).1 (hA'.2 x hx)
        obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
          (hAx0.eventually (Iic_mem_nhds (inv_pos.2 hMpos)))
        have hBx_eq (n : ℕ) :
            matrixTransform B x n = (((M : ℝ) ^ (1 / q n) : ℝ) : 𝕜) * matrixTransform A x n := by
          have hcsA : MemCSSeq fun k ↦ A n k * x k :=
            (mem_betaDual_iff.1 (hA'.1 n)) x hx
          have heq_fn : (fun k ↦ (((M : ℝ) ^ (1 / q n) : ℝ) : 𝕜) * (A n k * x k)) =
              (((M : ℝ) ^ (1 / q n) : ℝ) : 𝕜) • fun k ↦ A n k * x k :=
            funext fun k ↦ rfl
          rw [matrixTransform_apply, matrixTransform_apply]
          have hsm := seriesLim_smul (((M : ℝ) ^ (1 / q n) : ℝ) : 𝕜) hcsA
          simpa only [B, mul_assoc, smul_eq_mul] using
            (congrArg seriesLim heq_fn).trans hsm
        let C_init : ℝ :=
          (Finset.range (N₀ + 1)).sup' (by simp) fun n ↦ ‖matrixTransform B x n‖ + 1
        refine (memMaddoxLInfty_def (fun _ : ℕ ↦ (1 : ℝ)) _).2
          ⟨max 1 C_init, Set.forall_mem_range.2 fun n ↦ ?_⟩
        rw [Real.rpow_one]
        by_cases hn : N₀ ≤ n
        · have hle1 : ‖matrixTransform A x n‖ ≤ (M : ℝ) ^ (-(1 / q n)) := by
            have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hN₀ n hn)
              (one_div_pos.2 (hq_pos n)).le
            rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hq_pos n).ne', Real.rpow_one,
              ← Real.rpow_neg_one, ← Real.rpow_mul hMpos.le, neg_one_mul] at hr
          rw [hBx_eq n, norm_mul, RCLike.norm_ofReal,
            abs_of_nonneg (Real.rpow_nonneg hMpos.le _)]
          calc (M : ℝ) ^ (1 / q n) * ‖matrixTransform A x n‖
              ≤ (M : ℝ) ^ (1 / q n) * (M : ℝ) ^ (-(1 / q n)) :=
                mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg hMpos.le _)
            _ = 1 := by rw [← Real.rpow_add hMpos, add_neg_cancel, Real.rpow_zero]
            _ ≤ max 1 C_init := le_max_left 1 C_init
        · push Not at hn
          have hle := Finset.le_sup' (fun j ↦ ‖matrixTransform B x j‖ + 1)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hn.le))
          exact (by linarith : ‖matrixTransform B x n‖ ≤ C_init).trans (le_max_right 1 C_init)
    obtain ⟨N, hN, hB_sum, C_B, hB_bdd⟩ :=
      (memMatrixClass_maddoxC0_maddoxLInfty_iff hp (fun _ ↦ zero_lt_one)
        ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ B).1 hB_class
    have hB_norm (n k : ℕ) :
        ‖B n k‖ * (N : ℝ) ^ (-(1 / p k)) =
          (‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) * (M : ℝ) ^ (1 / q n) := by
      dsimp only [B]
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hMpos.le _)]
      ring
    refine ⟨N, hN, fun n ↦ ?_, ⟨C_B, Set.forall_mem_range.2 fun n ↦ ?_⟩⟩
    · have hs := (hB_sum n).mul_right ((M : ℝ) ^ (-(1 / q n)))
      refine hs.congr fun k ↦ ?_
      rw [hB_norm n k, mul_assoc, ← Real.rpow_add hMpos, add_neg_cancel, Real.rpow_zero, mul_one]
    · have h1 : (∑' k, ‖B n k‖ * (N : ℝ) ^ (-(1 / p k))) ^ (1 : ℝ) ≤ C_B :=
        hB_bdd (Set.mem_range_self n)
      rw [Real.rpow_one] at h1
      simpa only [hB_norm, tsum_mul_right] using h1
  · rintro ⟨hcol, hcond⟩
    refine memMatrixClass_iff.2 ⟨fun n ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨N, hN, hsum, _⟩ := hcond 2 le_rfl
      exact betaDual_maddoxC0 (𝕜 := 𝕜) hp ▸ (mem_maddoxDualZero_iff.2 ⟨N, hN, hsum n⟩)
    · rw [Set.mem_ofPred_eq, memMaddoxC0_def, Metric.tendsto_atTop]
      intro ε hε
      let C₂ : ℝ := max 1 (2 ^ (Q - 1))
      have hC₂_pos : 0 < C₂ := zero_lt_one.trans_le (le_max_left 1 _)
      obtain ⟨M, hM⟩ := exists_nat_gt (max 2 (2 * C₂ / ε))
      have hM_ge2 : 2 ≤ M := by exact_mod_cast ((le_max_left 2 _).trans_lt hM).le
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      obtain ⟨N, hN, hsum, C_raw, hC_raw⟩ := hcond M hM_ge2
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      let C_M : ℝ := max 1 C_raw
      have hC_M_ge1 : 1 ≤ C_M := le_max_left 1 C_raw
      have hC_M_pos : 0 < C_M := zero_lt_one.trans_le hC_M_ge1
      obtain ⟨R, hR⟩ := exists_nat_gt (max 2 (C_M ^ P))
      have hR_ge2 : 2 ≤ R := by exact_mod_cast ((le_max_left 2 _).trans_lt hR).le
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
      have hB_ge2 : 2 ≤ N * R := by nlinarith
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (mem_maddoxC0_le_rpow_eventually hp hx hB_ge2)
      have hpref_tend : Tendsto (fun n ↦ (∑ k ∈ Finset.range K, ‖A n k * x k‖) ^ q n)
          atTop (𝓝 0) := by
        clear hK
        induction K with
        | zero => simp [Real.zero_rpow (hq_pos _).ne']
        | succ K' ih =>
          refine squeeze_zero
            (fun _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) _)
            (fun n ↦ ?_) (by
              have hterm : Tendsto (fun n ↦ ‖A n K' * x K'‖ ^ q n) atTop (𝓝 0) := by
                have hxk_le (n : ℕ) : ‖x K'‖ ^ q n ≤ max 1 (‖x K'‖ ^ Q) :=
                  rpow_le_max_one_rpow' (norm_nonneg _) (hq_pos n).le (hQ ⟨n, rfl⟩)
                refine squeeze_zero (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_)
                  (by simpa using (hcol K').mul_const (max 1 (‖x K'‖ ^ Q)))
                rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
                exact mul_le_mul_of_nonneg_left (hxk_le n) (Real.rpow_nonneg (norm_nonneg _) _)
              simpa using (ih.add hterm).const_mul C₂)
          rw [Finset.sum_range_succ]
          have hnorm := norm_add_rpow_le_const (∑ k ∈ Finset.range K', ‖A n k * x k‖)
            ‖A n K' * x K'‖ (hq_pos n) (hQ ⟨n, rfl⟩)
          rw [Real.norm_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (norm_nonneg _)), Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            Real.norm_of_nonneg (norm_nonneg _)] at hnorm
          dsimp only [C₂]
          simp_rw [← norm_mul]
          exact hnorm
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
        (hpref_tend.eventually
          (gt_mem_nhds (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hC₂_pos))))
      refine ⟨N₀, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hx_tail (k : ℕ) : ‖x (k + K)‖ ≤ C_M⁻¹ * (N : ℝ) ^ (-(1 / p (k + K))) := by
        have h1 := hK (k + K) (by omega)
        have hNR : ((N * R : ℕ) : ℝ) ^ (-(1 / p (k + K))) =
            (R : ℝ) ^ (-(1 / p (k + K))) * (N : ℝ) ^ (-(1 / p (k + K))) := by
          push_cast
          rw [mul_comm (N : ℝ) (R : ℝ), Real.mul_rpow hRpos.le hNpos.le]
        have hR_inv : (R : ℝ) ^ (-(1 / p (k + K))) ≤ C_M⁻¹ := by
          rw [Real.rpow_neg hRpos.le]
          refine inv_anti₀ hC_M_pos ?_
          have h1_le : C_M ≤ (R : ℝ) ^ (1 / P) := by
            have hr := Real.rpow_le_rpow (by positivity)
              ((le_max_right 2 (C_M ^ P)).trans hR.le) (one_div_pos.2 hPpos).le
            rwa [← Real.rpow_mul hC_M_pos.le, mul_one_div_cancel hPpos.ne', Real.rpow_one] at hr
          exact h1_le.trans (Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ R))
            (one_div_le_one_div_of_le (hp (k + K)) (hP ⟨k + K, rfl⟩)))
        rw [hNR] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hR_inv (Real.rpow_nonneg hNpos.le _))
      have htail_sum : Summable fun k ↦ ‖A n (k + K) * x (k + K)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ((hx_tail k).trans ?_) (norm_nonneg _)
          exact mul_le_of_le_one_left (Real.rpow_nonneg hNpos.le _)
            (inv_le_one_of_one_le₀ hC_M_ge1))
          ((hsum n).comp_injective (add_left_injective K))
      have hfull_sum : Summable fun k ↦ A n k * x k :=
        (summable_nat_add_iff K).1 (Summable.of_norm htail_sum)
      have hsplit : matrixTransform A x n =
          (∑ k ∈ Finset.range K, A n k * x k) + ∑' k, A n (k + K) * x (k + K) := by
        rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hfull_sum,
          ← hfull_sum.sum_add_tsum_nat_add K]
      have hnorm_split : ‖matrixTransform A x n‖ ≤
          (∑ k ∈ Finset.range K, ‖A n k * x k‖) + ∑' k, ‖A n (k + K) * x (k + K)‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans
          (add_le_add (norm_sum_le _ _) (norm_tsum_le_tsum_norm htail_sum))
      have hnorm_const := norm_add_rpow_le_const (∑ k ∈ Finset.range K, ‖A n k * x k‖)
        (∑' k, ‖A n (k + K) * x (k + K)‖) (hq_pos n) (hQ ⟨n, rfl⟩)
      rw [Real.norm_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (tsum_nonneg fun _ ↦ norm_nonneg _)),
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at hnorm_const
      have hpow1 := (Real.rpow_le_rpow (norm_nonneg _) hnorm_split (hq_pos n).le).trans hnorm_const
      have htail_le : ∑' k, ‖A n (k + K) * x (k + K)‖ ≤ (M : ℝ) ^ (-(1 / q n)) := by
        have h1 : ∑' k, ‖A n (k + K) * x (k + K)‖ ≤
            C_M⁻¹ * ∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k)) := by
          have hs1 : ∑' k, ‖A n (k + K) * x (k + K)‖ ≤
              ∑' k, C_M⁻¹ * (‖A n (k + K)‖ * (N : ℝ) ^ (-(1 / p (k + K)))) :=
            htail_sum.tsum_le_tsum (fun k ↦ by
              rw [norm_mul]
              exact (mul_le_mul_of_nonneg_left (hx_tail k) (norm_nonneg _)).trans_eq (by ring))
              (((hsum n).comp_injective (add_left_injective K)).mul_left C_M⁻¹)
          rw [tsum_mul_left] at hs1
          have h2 := (hsum n).sum_add_tsum_nat_add K
          have h3 : 0 ≤ ∑ k ∈ Finset.range K, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k)) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          exact hs1.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hC_M_pos.le))
        have h2 : ∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k)) ≤ C_M * (M : ℝ) ^ (-(1 / q n)) := by
          have h3 : (∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) * (M : ℝ) ^ (1 / q n) ≤ C_M :=
            (hC_raw ⟨n, rfl⟩).trans (le_max_right 1 C_raw)
          rw [Real.rpow_neg hMpos.le, ← one_div, mul_one_div,
            le_div_iff₀ (Real.rpow_pos_of_pos hMpos _)]
          exact h3
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hC_M_pos.le)).trans_eq (by
          rw [← mul_assoc, inv_mul_cancel₀ hC_M_pos.ne', one_mul]))
      have h1 : C₂ * (∑ k ∈ Finset.range K, ‖A n k * x k‖) ^ q n < ε / 2 := by
        rw [← lt_div_iff₀' hC₂_pos, div_div]
        exact hN₀ n hn
      have h2 : C₂ * (∑' k, ‖A n (k + K) * x (k + K)‖) ^ q n < ε / 2 := by
        have hr1 := Real.rpow_le_rpow (tsum_nonneg fun _ ↦ norm_nonneg _) htail_le (hq_pos n).le
        rw [← Real.rpow_mul hMpos.le, neg_mul, one_div_mul_cancel (hq_pos n).ne',
          Real.rpow_neg_one] at hr1
        have hM_inv : (M : ℝ)⁻¹ < ε / (2 * C₂) := by
          rw [inv_lt_comm₀ hMpos (by positivity), inv_div]
          exact ((le_max_right 2 (2 * C₂ / ε)).trans_lt hM)
        calc C₂ * (∑' k, ‖A n (k + K) * x (k + K)‖) ^ q n
            ≤ C₂ * (M : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hr1 hC₂_pos.le
          _ < C₂ * (ε / (2 * C₂)) := mul_lt_mul_of_pos_left hM_inv hC₂_pos
          _ = ε / 2 := by field_simp
      linarith

/-- **Grosse-Erdmann characterization of `(c₀(p), c(q))`**: for `0 < p_k ≤ P < ∞` and
`0 < q_n ≤ Q < ∞`, `A ∈ (c₀(p), c(q))` iff there exists `α : ℕ → 𝕜` such that
`(A n k - α k) ∈ (c₀(p), c₀(q))` and `A ∈ (c₀(p), ℓ_∞(q))` (equivalently `α ∈ M_0(p)`). -/
theorem memMatrixClass_maddoxC0_maddoxC_iff {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hp_bdd : BddAbove (Set.range p)) (hq_pos : ∀ n, 0 < q n)
    (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxC q y} ↔
      (∃ α : ℕ → 𝕜,
        (∀ k, Tendsto (fun n ↦ ‖A n k - α k‖ ^ q n) atTop (𝓝 0)) ∧
        ∀ M : ℕ, 2 ≤ M → ∃ N : ℕ, 2 ≤ N ∧
          (∀ n, Summable fun k ↦ ‖A n k - α k‖ * (N : ℝ) ^ (-(1 / p k))) ∧
          BddAbove (Set.range fun n ↦
            (∑' k, ‖A n k - α k‖ * (N : ℝ) ^ (-(1 / p k))) * (M : ℝ) ^ (1 / q n))) ∧
      ∃ N : ℕ, 2 ≤ N ∧ (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ∧
        BddAbove (Set.range fun n ↦ (∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ^ q n) := by
  obtain ⟨Q, hQ⟩ := hq_bdd
  have hsummable_of_dual {u : ℕ → 𝕜} {N : ℕ} (hN : 2 ≤ N)
      (hu : Summable fun k ↦ ‖u k‖ * (N : ℝ) ^ (-(1 / p k)))
      {x : ℕ → 𝕜} (hx : x ∈ {y | MemMaddoxC0 p y}) : Summable fun k ↦ u k * x k := by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (mem_maddoxC0_le_rpow_eventually hp hx hN)
    refine Summable.of_norm ((summable_nat_add_iff K).1 ?_)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hu.comp_injective (add_left_injective K))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK (k + K) (by omega)) (norm_nonneg _)
  constructor
  · intro hA
    have hA' := memMatrixClass_iff.1 hA
    have hlinf : MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxLInfty q y} :=
      memMatrixClass_iff.2 ⟨hA'.1, fun x hx ↦
        (hA'.2 x hx).memMaddoxLInfty hq_pos ⟨Q, hQ⟩⟩
    obtain ⟨N₁, hN₁, hsum₁, hbdd₁⟩ :=
      (memMatrixClass_maddoxC0_maddoxLInfty_iff hp hq_pos ⟨Q, hQ⟩ A).1 hlinf
    have hcol_ex (k : ℕ) : ∃ α_k : 𝕜, Tendsto (fun n ↦ A n k) atTop (𝓝 α_k) := by
      have hek : unitSeq (𝕜 := 𝕜) k ∈ {x | MemMaddoxC0 p x} :=
        memMaddoxC0_of_finset_support hp (K := k + 1) fun j hj ↦ by
          rw [unitSeq_apply, ite_eq_right (by omega : j ≠ k)]
      simpa [matrixTransform_unitSeq] using
        (memConvergentSeq_def _).1 ((hA'.2 _ hek).memConvergentSeq hq_pos ⟨Q, hQ⟩)
    choose α hα using hcol_ex
    obtain ⟨P, hP⟩ := hp_bdd
    have hPpos : 0 < P := (hp 0).trans_le (hP ⟨0, rfl⟩)
    have hA_one : MemMatrixClass A {x | MemMaddoxC0 p x}
        {y | MemMaddoxLInfty (fun _ : ℕ ↦ (1 : ℝ)) y} := by
      refine memMatrixClass_iff.2 ⟨hA'.1, fun x hx ↦ ?_⟩
      obtain ⟨B, hB⟩ := (memLInftySeq_def _).1
        ((hA'.2 x hx).memConvergentSeq hq_pos ⟨Q, hQ⟩).memLInftySeq
      refine (memMaddoxLInfty_def (fun _ : ℕ ↦ (1 : ℝ)) _).2
        ⟨B, Set.forall_mem_range.2 fun n ↦ ?_⟩
      simpa only [Real.rpow_one] using hB ⟨n, rfl⟩
    obtain ⟨N₂, hN₂, hsum₂, B₂, hB₂⟩ :=
      (memMatrixClass_maddoxC0_maddoxLInfty_iff hp (fun _ ↦ zero_lt_one)
        ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ A).1 hA_one
    have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast (by omega : 0 < N₂)
    have hα_N₂ : Summable fun k ↦ ‖α k‖ * (N₂ : ℝ) ^ (-(1 / p k)) := by
      refine summable_of_sum_le (c := B₂) (fun _ ↦ by positivity) fun s ↦ ?_
      refine le_of_tendsto (tendsto_finsetSum s fun k _ ↦
        ((hα k).norm.mul_const ((N₂ : ℝ) ^ (-(1 / p k))))) (Eventually.of_forall fun n ↦ ?_)
      have hBn : ∑' k, ‖A n k‖ * (N₂ : ℝ) ^ (-(1 / p k)) ≤ B₂ := by
        simpa only [Real.rpow_one] using hB₂ ⟨n, rfl⟩
      exact ((hsum₂ n).sum_le_tsum s fun _ _ ↦ by positivity).trans hBn
    have hdiff_class :
        MemMatrixClass (fun n k ↦ A n k - α k) {x | MemMaddoxC0 p x} {y | MemMaddoxC0 q y} := by
      refine memMatrixClass_iff.2 ⟨fun n ↦ betaDual_maddoxC0 (𝕜 := 𝕜) hp ▸
        (mem_maddoxDualZero_iff.2 ⟨N₂, hN₂,
          Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
            exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
              (Real.rpow_nonneg hN₂_pos.le _)).trans_eq (add_mul _ _ _))
            ((hsum₂ n).add hα_N₂)⟩), fun x hx ↦ ?_⟩
      obtain ⟨l, hl⟩ := (memMaddoxC_def q _).1 (hA'.2 x hx)
      have hAx_lim : Tendsto (matrixTransform A x) atTop (𝓝 l) :=
        tendsto_sub_nhds_zero_iff.1 (tendsto_zero_iff_norm_tendsto_zero.2
          (tendsto_zero_of_tendsto_rpow' hq_pos (fun n ↦ hQ ⟨n, rfl⟩)
            (fun _ ↦ norm_nonneg _) hl))
      have hAx_s (n : ℕ) : Summable fun k ↦ A n k * x k := hsummable_of_dual hN₁ (hsum₁ n) hx
      have hαx_s : Summable fun k ↦ α k * x k := hsummable_of_dual hN₂ hα_N₂ hx
      have hAx_lim' : Tendsto (matrixTransform A x) atTop (𝓝 (∑' k, α k * x k)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let B_tot : ℝ := max 1 B₂
        have hB_tot_pos : 0 < B_tot := zero_lt_one.trans_le (le_max_left 1 B₂)
        obtain ⟨R, hR⟩ := exists_nat_gt (max 2 ((4 * B_tot / ε) ^ P))
        have hR_ge2 : 2 ≤ R := by exact_mod_cast ((le_max_left 2 _).trans_lt hR).le
        have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
        have hNR_ge2 : 2 ≤ N₂ * R := by nlinarith
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (mem_maddoxC0_le_rpow_eventually hp hx hNR_ge2)
        have hx_tail (k : ℕ) :
            ‖x (k + K)‖ ≤ (ε / (4 * B_tot)) * (N₂ : ℝ) ^ (-(1 / p (k + K))) := by
          have h1 := hK (k + K) (by omega)
          have hNR : ((N₂ * R : ℕ) : ℝ) ^ (-(1 / p (k + K))) =
              (R : ℝ) ^ (-(1 / p (k + K))) * (N₂ : ℝ) ^ (-(1 / p (k + K))) := by
            push_cast; rw [mul_comm (N₂ : ℝ) (R : ℝ), Real.mul_rpow hRpos.le hN₂_pos.le]
          have hR_inv : (R : ℝ) ^ (-(1 / p (k + K))) ≤ ε / (4 * B_tot) := by
            rw [Real.rpow_neg hRpos.le, ← one_div, one_div_le (Real.rpow_pos_of_pos hRpos _)
              (by positivity), one_div_div]
            have h1_le : 4 * B_tot / ε ≤ (R : ℝ) ^ (1 / P) := by
              have hr := Real.rpow_le_rpow (by positivity)
                ((le_max_right 2 _).trans hR.le) (one_div_pos.2 hPpos).le
              rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hPpos.ne',
                Real.rpow_one] at hr
            exact h1_le.trans (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (by omega : 1 ≤ R))
              (one_div_le_one_div_of_le (hp (k + K)) (hP ⟨k + K, rfl⟩)))
          rw [hNR] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hR_inv (Real.rpow_nonneg hN₂_pos.le _))
        have hpref_tend :
            Tendsto (fun n ↦ ∑ k ∈ Finset.range K, (A n k - α k) * x k) atTop (𝓝 0) := by
          simpa using tendsto_finsetSum (Finset.range K) fun k _ ↦
            ((tendsto_sub_nhds_zero_iff.2 (hα k)).mul_const (x k))
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hpref_tend (ε / 2) (half_pos hε)
        refine ⟨N₀, fun n hn ↦ ?_⟩
        rw [dist_eq_norm, matrixTransform_apply, seriesLim_eq_tsum_of_summable (hAx_s n),
          ← Summable.tsum_sub (hAx_s n) hαx_s]
        have hsub_s : Summable fun k ↦ A n k * x k - α k * x k := (hAx_s n).sub hαx_s
        rw [← hsub_s.sum_add_tsum_nat_add K]
        have hpref_n : ‖∑ k ∈ Finset.range K, (A n k * x k - α k * x k)‖ < ε / 2 := by
          have h1 := hN₀ n hn
          rw [dist_zero_right] at h1
          simpa only [sub_mul] using h1
        have htail_n : ‖∑' k, (A n (k + K) * x (k + K) - α (k + K) * x (k + K))‖ ≤ ε / 2 := by
          have htail_norm :
              Summable fun k ↦ ‖A n (k + K) * x (k + K) - α (k + K) * x (k + K)‖ :=
            (hsub_s.comp_injective (add_left_injective K)).norm
          have hmaj : Summable fun k ↦
              (ε / (4 * B_tot)) *
                (‖A n (k + K)‖ * (N₂ : ℝ) ^ (-(1 / p (k + K))) +
                  ‖α (k + K)‖ * (N₂ : ℝ) ^ (-(1 / p (k + K)))) :=
            (((hsum₂ n).comp_injective (add_left_injective K)).add
              (hα_N₂.comp_injective (add_left_injective K))).mul_left _
          refine (norm_tsum_le_tsum_norm htail_norm).trans ((htail_norm.tsum_le_tsum (fun k ↦ ?_)
            hmaj).trans ?_)
          · calc ‖A n (k + K) * x (k + K) - α (k + K) * x (k + K)‖
                ≤ ‖A n (k + K) * x (k + K)‖ + ‖α (k + K) * x (k + K)‖ := norm_sub_le _ _
              _ = (‖A n (k + K)‖ + ‖α (k + K)‖) * ‖x (k + K)‖ := by rw [norm_mul, norm_mul]; ring
              _ ≤ (‖A n (k + K)‖ + ‖α (k + K)‖) *
                    ((ε / (4 * B_tot)) * (N₂ : ℝ) ^ (-(1 / p (k + K)))) :=
                  mul_le_mul_of_nonneg_left (hx_tail k) (by positivity)
              _ = (ε / (4 * B_tot)) *
                    (‖A n (k + K)‖ * (N₂ : ℝ) ^ (-(1 / p (k + K))) +
                      ‖α (k + K)‖ * (N₂ : ℝ) ^ (-(1 / p (k + K)))) := by ring
          · rw [tsum_mul_left, Summable.tsum_add
              (f := fun k ↦ ‖A n (k + K)‖ * (N₂ : ℝ) ^ (-(1 / p (k + K))))
              (g := fun k ↦ ‖α (k + K)‖ * (N₂ : ℝ) ^ (-(1 / p (k + K))))
              ((hsum₂ n).comp_injective (add_left_injective K))
              (hα_N₂.comp_injective (add_left_injective K))]
            have hs1 : ∑' k, ‖A n (k + K)‖ * (N₂ : ℝ) ^ (-(1 / p (k + K))) ≤ B_tot := by
              have h1 := (hsum₂ n).sum_add_tsum_nat_add K
              have h2 : ∑' k, ‖A n k‖ * (N₂ : ℝ) ^ (-(1 / p k)) ≤ B₂ := by
                simpa only [Real.rpow_one] using hB₂ ⟨n, rfl⟩
              have h3 : 0 ≤ ∑ k ∈ Finset.range K, ‖A n k‖ * (N₂ : ℝ) ^ (-(1 / p k)) :=
                Finset.sum_nonneg fun _ _ ↦ by positivity
              linarith [le_max_right 1 B₂]
            have hs2 : ∑' k, ‖α (k + K)‖ * (N₂ : ℝ) ^ (-(1 / p (k + K))) ≤ B_tot := by
              have h1 := hα_N₂.sum_add_tsum_nat_add K
              have h2 : ∑' k, ‖α k‖ * (N₂ : ℝ) ^ (-(1 / p k)) ≤ B₂ := by
                refine le_of_tendsto (hα_N₂.hasSum.tendsto_sum_nat)
                  (Eventually.of_forall fun m ↦ ?_)
                refine le_of_tendsto (tendsto_finsetSum (Finset.range m) fun k _ ↦
                  ((hα k).norm.mul_const ((N₂ : ℝ) ^ (-(1 / p k)))))
                  (Eventually.of_forall fun n' ↦ ?_)
                have hBn' : ∑' k, ‖A n' k‖ * (N₂ : ℝ) ^ (-(1 / p k)) ≤ B₂ := by
                  simpa only [Real.rpow_one] using hB₂ ⟨n', rfl⟩
                exact ((hsum₂ n').sum_le_tsum (Finset.range m) fun _ _ ↦ by positivity).trans hBn'
              have h3 : 0 ≤ ∑ k ∈ Finset.range K, ‖α k‖ * (N₂ : ℝ) ^ (-(1 / p k)) :=
                Finset.sum_nonneg fun _ _ ↦ by positivity
              linarith [le_max_right 1 B₂]
            calc (ε / (4 * B_tot)) *
                  ((∑' k, ‖A n (k + K)‖ * (N₂ : ℝ) ^ (-(1 / p (k + K)))) +
                    ∑' k, ‖α (k + K)‖ * (N₂ : ℝ) ^ (-(1 / p (k + K))))
                ≤ (ε / (4 * B_tot)) * (B_tot + B_tot) :=
                  mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (by positivity)
              _ = ε / 2 := by field_simp; ring
        exact (norm_add_le _ _).trans_lt (by linarith)
      have hl_eq : l = ∑' k, α k * x k := tendsto_nhds_unique hAx_lim hAx_lim'
      rw [Set.mem_ofPred_eq, memMaddoxC0_def]
      refine hl.congr fun n ↦ ?_
      have hdiff_s : Summable fun k ↦ (A n k - α k) * x k :=
        ((hAx_s n).sub hαx_s).congr fun k ↦ by ring
      rw [matrixTransform_apply, matrixTransform_apply,
        seriesLim_eq_tsum_of_summable (hAx_s n), seriesLim_eq_tsum_of_summable hdiff_s,
        hl_eq, ← Summable.tsum_sub (hAx_s n) hαx_s]
      congr 2
      exact tsum_congr fun k ↦ by ring
    exact ⟨⟨α, (memMatrixClass_maddoxC0_maddoxC0_iff hp ⟨P, hP⟩ hq_pos ⟨Q, hQ⟩ _).1 hdiff_class⟩,
      N₁, hN₁, hsum₁, hbdd₁⟩
  · rintro ⟨⟨α, hα⟩, N₁, hN₁, hsum₁, _⟩
    obtain ⟨N₂, hN₂, hsum₂, _⟩ := hα.2 2 le_rfl
    let N₃ := max N₁ N₂
    have hN₃_ge2 : 2 ≤ N₃ := le_trans hN₁ (le_max_left _ _)
    have hN₃_pos : (0 : ℝ) < (N₃ : ℝ) := by exact_mod_cast (by omega : 0 < N₃)
    have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
    have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast (by omega : 0 < N₂)
    have hα_N₃ : Summable fun k ↦ ‖α k‖ * (N₃ : ℝ) ^ (-(1 / p k)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((hsum₁ 0).add (hsum₂ 0))
      have htri : ‖α k‖ ≤ ‖A 0 k‖ + ‖A 0 k - α k‖ := by
        calc ‖α k‖ = ‖A 0 k - (A 0 k - α k)‖ := by ring_nf
          _ ≤ ‖A 0 k‖ + ‖A 0 k - α k‖ := norm_sub_le _ _
      have hle1 : (N₃ : ℝ) ^ (-(1 / p k)) ≤ (N₁ : ℝ) ^ (-(1 / p k)) := by
        rw [Real.rpow_neg hN₃_pos.le, Real.rpow_neg hN₁_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hN₁_pos _)
          (Real.rpow_le_rpow hN₁_pos.le (by exact_mod_cast (le_max_left N₁ N₂))
            (one_div_pos.2 (hp k)).le)
      have hle2 : (N₃ : ℝ) ^ (-(1 / p k)) ≤ (N₂ : ℝ) ^ (-(1 / p k)) := by
        rw [Real.rpow_neg hN₃_pos.le, Real.rpow_neg hN₂_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hN₂_pos _)
          (Real.rpow_le_rpow hN₂_pos.le (by exact_mod_cast (le_max_right N₁ N₂))
            (one_div_pos.2 (hp k)).le)
      nlinarith [norm_nonneg (A 0 k), norm_nonneg (A 0 k - α k),
        Real.rpow_nonneg hN₃_pos.le (-(1 / p k))]
    have hdiff_class :
        MemMatrixClass (fun n k ↦ A n k - α k) {x | MemMaddoxC0 p x} {y | MemMaddoxC0 q y} :=
      (memMatrixClass_maddoxC0_maddoxC0_iff hp hp_bdd hq_pos ⟨Q, hQ⟩ _).2 hα
    refine memMatrixClass_iff.2 ⟨fun n ↦ betaDual_maddoxC0 (𝕜 := 𝕜) hp ▸
      (mem_maddoxDualZero_iff.2 ⟨N₁, hN₁, hsum₁ n⟩), fun x hx ↦ ?_⟩
    have hAx_s (n : ℕ) : Summable fun k ↦ A n k * x k := hsummable_of_dual hN₁ (hsum₁ n) hx
    have hαx_s : Summable fun k ↦ α k * x k := hsummable_of_dual hN₃_ge2 hα_N₃ hx
    refine (memMaddoxC_def q _).2 ⟨∑' k, α k * x k, ?_⟩
    have hdiff_mem := (memMaddoxC0_def q _).1 ((memMatrixClass_iff.1 hdiff_class).2 x hx)
    refine hdiff_mem.congr fun n ↦ ?_
    have hsub_s : Summable fun k ↦ (A n k - α k) * x k :=
      ((hAx_s n).sub hαx_s).congr fun k ↦ by ring
    rw [matrixTransform_apply, matrixTransform_apply,
      seriesLim_eq_tsum_of_summable (hAx_s n), seriesLim_eq_tsum_of_summable hsub_s,
      ← Summable.tsum_sub (hAx_s n) hαx_s]
    congr 2
    exact tsum_congr fun k ↦ by ring

end GrosseErdmannC0

/-! ### Section 3: Grosse-Erdmann matrix characterizations on `c(p)` -/

section GrosseErdmannC

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Decomposition of `c(p)`-matrix classes: for `0 < p_k` and any additive/scalar-closed
target space `Y`, `A ∈ (c(p), Y)` iff `A ∈ (c₀(p), Y)`, every row is conditionally summable
(`MemCSSeq (A n)`), and `matrixTransform A (fun _ ↦ 1) ∈ Y`. -/
theorem memMatrixClass_maddoxC_iff_of_add_smul {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    {Y : Set (ℕ → 𝕜)}
    (hY_add : ∀ {u v : ℕ → 𝕜}, u ∈ Y → v ∈ Y → u + v ∈ Y)
    (hY_smul : ∀ (c : 𝕜) {u : ℕ → 𝕜}, u ∈ Y → (fun n ↦ c * u n) ∈ Y) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC p x} Y ↔
      MemMatrixClass A {x | MemMaddoxC0 p x} Y ∧
      (∀ n, MemCSSeq (A n)) ∧
      matrixTransform A (fun _ : ℕ ↦ (1 : 𝕜)) ∈ Y := by
  have he_mem : (fun _ : ℕ ↦ (1 : 𝕜)) ∈ {x | MemMaddoxC p x} := by
    rw [Set.mem_ofPred_eq, memMaddoxC_def]
    refine ⟨1, tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ ?_⟩
    simp [Real.zero_rpow (hp k).ne']
  constructor
  · intro hA
    have hA' := memMatrixClass_iff.1 hA
    have hA0 : MemMatrixClass A {x | MemMaddoxC0 p x} Y :=
      memMatrixClass_iff.2 ⟨fun n ↦ betaDual_antitone (maddoxC0_subset_maddoxC' p) (hA'.1 n),
        fun x hx ↦ hA'.2 x (maddoxC0_subset_maddoxC' p hx)⟩
    have hrow (n : ℕ) : MemCSSeq (A n) := by
      simpa only [mul_one] using (mem_betaDual_iff.1 (hA'.1 n)) _ he_mem
    exact ⟨hA0, hrow, hA'.2 _ he_mem⟩
  · rintro ⟨hA0, hrow, hAe⟩
    have hA0' := memMatrixClass_iff.1 hA0
    refine memMatrixClass_iff.2 ⟨fun n ↦ (mem_betaDual_maddoxC_iff hp).2
      ⟨betaDual_maddoxC0 (𝕜 := 𝕜) hp ▸ hA0'.1 n, hrow n⟩, fun x hx ↦ ?_⟩
    obtain ⟨l, hl⟩ := (memMaddoxC_def p x).1 hx
    let y : ℕ → 𝕜 := fun k ↦ x k - l
    have hy : y ∈ {z | MemMaddoxC0 p z} := (memMaddoxC0_def p y).2 hl
    have hrow_y (n : ℕ) : MemCSSeq fun k ↦ A n k * y k :=
      (mem_betaDual_iff.1 (hA0'.1 n)) y hy
    have hrow_le (n : ℕ) : MemCSSeq fun k ↦ l * A n k :=
      (hrow n).smul l
    have heq : matrixTransform A x =
        (fun n ↦ l * matrixTransform A (fun _ : ℕ ↦ (1 : 𝕜)) n) + matrixTransform A y := by
      ext n
      have h1 : (fun k ↦ A n k * x k) = (fun k ↦ l * A n k) + (fun k ↦ A n k * y k) := by
        ext k; simp only [Pi.add_apply, y]; ring
      have hsm : seriesLim (fun k ↦ l * A n k) = l * seriesLim (fun k ↦ A n k * 1) := by
        have heq1 : (fun k ↦ l * A n k) = l • A n := funext fun k ↦ rfl
        have heq2 : (fun k ↦ A n k * (1 : 𝕜)) = A n := funext fun k ↦ mul_one _
        rw [heq1, heq2, seriesLim_smul l (hrow n), smul_eq_mul]
      rw [Pi.add_apply, matrixTransform_apply, matrixTransform_apply, matrixTransform_apply,
        h1, seriesLim_add (hrow_le n) (hrow_y n), hsm]
    rw [heq]
    exact hY_add (hY_smul l hAe) (hA0'.2 y hy)

/-- **Grosse-Erdmann characterization of `(c(p), ℓ_∞(q))`**. -/
theorem memMatrixClass_maddoxC_maddoxLInfty_iff {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq_pos : ∀ n, 0 < q n)
    (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC p x} {y | MemMaddoxLInfty q y} ↔
      MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxLInfty q y} ∧
      (∀ n, MemCSSeq (A n)) ∧
      BddAbove (Set.range fun n ↦ ‖seriesLim (A n)‖ ^ q n) := by
  obtain ⟨Q, hQ⟩ := hq_bdd
  rw [memMatrixClass_maddoxC_iff_of_add_smul hp
    (fun {u v} hu hv ↦ by
      obtain ⟨B₁, hB₁⟩ := (memMaddoxLInfty_def q u).1 hu
      obtain ⟨B₂, hB₂⟩ := (memMaddoxLInfty_def q v).1 hv
      let C : ℝ := max 1 (2 ^ (Q - 1))
      refine (memMaddoxLInfty_def q (u + v)).2
        ⟨C * (max 0 B₁ + max 0 B₂), Set.forall_mem_range.2 fun n ↦ ?_⟩
      rw [Pi.add_apply]
      have hnorm := norm_add_rpow_le_const (u n) (v n) (hq_pos n) (hQ ⟨n, rfl⟩)
      exact hnorm.trans (mul_le_mul_of_nonneg_left
        (add_le_add ((hB₁ ⟨n, rfl⟩).trans (le_max_right 0 B₁))
          ((hB₂ ⟨n, rfl⟩).trans (le_max_right 0 B₂))) (by positivity)))
    (fun c {u} hu ↦ by
      obtain ⟨B, hB⟩ := (memMaddoxLInfty_def q u).1 hu
      refine (memMaddoxLInfty_def q _).2
        ⟨(max 1 ‖c‖) ^ Q * max 0 B, Set.forall_mem_range.2 fun n ↦ ?_⟩
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) (hQ ⟨n, rfl⟩) |>
          le_trans (Real.rpow_le_rpow (norm_nonneg _) (le_max_right 1 _) (hq_pos n).le))
        ((hB ⟨n, rfl⟩).trans (le_max_right 0 B)) (Real.rpow_nonneg (norm_nonneg _) _)
        (by positivity))]
  simp only [Set.mem_ofPred_eq, memMaddoxLInfty_def, matrixTransform_apply, mul_one]

/-- **Grosse-Erdmann characterization of `(c(p), c₀(q))`**. -/
theorem memMatrixClass_maddoxC_maddoxC0_iff {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq_pos : ∀ n, 0 < q n)
    (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC p x} {y | MemMaddoxC0 q y} ↔
      MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxC0 q y} ∧
      (∀ n, MemCSSeq (A n)) ∧
      Tendsto (fun n ↦ ‖seriesLim (A n)‖ ^ q n) atTop (𝓝 0) := by
  obtain ⟨Q, hQ⟩ := hq_bdd
  rw [memMatrixClass_maddoxC_iff_of_add_smul hp
    (fun {u v} hu hv ↦ by
      rw [Set.mem_ofPred_eq, memMaddoxC0_def] at hu hv ⊢
      let C : ℝ := max 1 (2 ^ (Q - 1))
      refine squeeze_zero (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_)
        (by simpa using (hu.add hv).const_mul C)
      rw [Pi.add_apply]
      exact norm_add_rpow_le_const (u n) (v n) (hq_pos n) (hQ ⟨n, rfl⟩))
    (fun c {u} hu ↦ by
      rw [Set.mem_ofPred_eq, memMaddoxC0_def] at hu ⊢
      refine squeeze_zero (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_)
        (by simpa using hu.const_mul ((max 1 ‖c‖) ^ Q))
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow (norm_nonneg _) (le_max_right 1 _) (hq_pos n).le).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) (hQ ⟨n, rfl⟩)))
        (Real.rpow_nonneg (norm_nonneg _) _))]
  simp only [Set.mem_ofPred_eq, memMaddoxC0_def, matrixTransform_apply, mul_one]

/-- **Grosse-Erdmann characterization of `(c(p), c(q))`**. -/
theorem memMatrixClass_maddoxC_maddoxC_iff {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq_pos : ∀ n, 0 < q n)
    (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC p x} {y | MemMaddoxC q y} ↔
      MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxC q y} ∧
      (∀ n, MemCSSeq (A n)) ∧
      ∃ l : 𝕜, Tendsto (fun n ↦ ‖seriesLim (A n) - l‖ ^ q n) atTop (𝓝 0) := by
  obtain ⟨Q, hQ⟩ := hq_bdd
  rw [memMatrixClass_maddoxC_iff_of_add_smul hp
    (fun {u v} hu hv ↦ by
      obtain ⟨l₁, hl₁⟩ := (memMaddoxC_def q u).1 hu
      obtain ⟨l₂, hl₂⟩ := (memMaddoxC_def q v).1 hv
      rw [Set.mem_ofPred_eq, memMaddoxC_def]
      refine ⟨l₁ + l₂, ?_⟩
      let C : ℝ := max 1 (2 ^ (Q - 1))
      refine squeeze_zero (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_)
        (by simpa using (hl₁.add hl₂).const_mul C)
      rw [Pi.add_apply, show u n + v n - (l₁ + l₂) = (u n - l₁) + (v n - l₂) by ring]
      exact norm_add_rpow_le_const (u n - l₁) (v n - l₂) (hq_pos n) (hQ ⟨n, rfl⟩))
    (fun c {u} hu ↦ by
      obtain ⟨l, hl⟩ := (memMaddoxC_def q u).1 hu
      rw [Set.mem_ofPred_eq, memMaddoxC_def]
      refine ⟨c * l, ?_⟩
      refine squeeze_zero (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_)
        (by simpa using hl.const_mul ((max 1 ‖c‖) ^ Q))
      rw [show c * u n - c * l = c * (u n - l) by ring, norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow (norm_nonneg _) (le_max_right 1 _) (hq_pos n).le).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) (hQ ⟨n, rfl⟩)))
        (Real.rpow_nonneg (norm_nonneg _) _))]
  simp only [Set.mem_ofPred_eq, memMaddoxC_def, matrixTransform_apply, mul_one]

end GrosseErdmannC

/-! ### Section 4: Classical-target specializations (`q ≡ 1`) for `ℓ_∞`, `c₀`, and `c` -/

section ClassicalTargets

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Characterization of `(ℓ_∞(p), ℓ_∞)` for `p_k > 0`. -/
theorem memMatrixClass_maddoxLInfty_lInfty_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxLInfty p x} {y | MemLInftySeq y} ↔
      ∀ N : ℕ, 2 ≤ N → (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k)) ∧
        BddAbove (Set.range fun n ↦ ∑' k, ‖A n k‖ * (N : ℝ) ^ (1 / p k)) := by
  have hset : ({y : ℕ → 𝕜 | MemLInftySeq y}) = {y | MemMaddoxLInfty (fun _ : ℕ ↦ (1 : ℝ)) y} := by
    ext y; simp [memMaddoxLInfty_one_iff]
  rw [hset, memMatrixClass_maddoxLInfty_maddoxLInfty_iff hp (fun _ ↦ zero_lt_one)
    ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ A]
  simp only [Real.rpow_one]

/-- Characterization of `(ℓ_∞(p), c)` for `p_k > 0`. -/
theorem memMatrixClass_maddoxLInfty_c_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxLInfty p x} {y | MemConvergentSeq y} ↔
      (∀ N : ℕ, 2 ≤ N → ∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k)) ∧
      ∃ α : ℕ → 𝕜, ∀ N : ℕ, 2 ≤ N →
        (∀ n, Summable fun k ↦ ‖A n k - α k‖ * (N : ℝ) ^ (1 / p k)) ∧
        Tendsto (fun n ↦ ∑' k, ‖A n k - α k‖ * (N : ℝ) ^ (1 / p k)) atTop (𝓝 0) := by
  have hset : ({y : ℕ → 𝕜 | MemConvergentSeq y}) = {y | MemMaddoxC (fun _ : ℕ ↦ (1 : ℝ)) y} := by
    ext y; simp [memMaddoxC_one_iff]
  rw [hset, memMatrixClass_maddoxLInfty_maddoxC_iff hp (fun _ ↦ zero_lt_one)
    ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ A]
  simp only [Real.rpow_one]

/-- Characterization of `(c₀(p), ℓ_∞)` for `p_k > 0`. -/
theorem memMatrixClass_maddoxC0_lInfty_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemLInftySeq y} ↔
      ∃ N : ℕ, 2 ≤ N ∧ (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ∧
        BddAbove (Set.range fun n ↦ ∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) := by
  have hset : ({y : ℕ → 𝕜 | MemLInftySeq y}) = {y | MemMaddoxLInfty (fun _ : ℕ ↦ (1 : ℝ)) y} := by
    ext y; simp [memMaddoxLInfty_one_iff]
  rw [hset, memMatrixClass_maddoxC0_maddoxLInfty_iff hp (fun _ ↦ zero_lt_one)
    ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ A]
  simp only [Real.rpow_one]

/-- Characterization of `(c₀(p), c)` for `0 < p_k ≤ P < ∞`. -/
theorem memMatrixClass_maddoxC0_c_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hp_bdd : BddAbove (Set.range p)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemConvergentSeq y} ↔
      (∃ α : ℕ → 𝕜,
        (∀ k, Tendsto (fun n ↦ A n k) atTop (𝓝 (α k))) ∧
        ∃ N : ℕ, 2 ≤ N ∧ (∀ n, Summable fun k ↦ ‖A n k - α k‖ * (N : ℝ) ^ (-(1 / p k))) ∧
          BddAbove (Set.range fun n ↦ ∑' k, ‖A n k - α k‖ * (N : ℝ) ^ (-(1 / p k)))) ∧
      ∃ N : ℕ, 2 ≤ N ∧ (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ∧
        BddAbove (Set.range fun n ↦ ∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) := by
  have hset : ({y : ℕ → 𝕜 | MemConvergentSeq y}) = {y | MemMaddoxC (fun _ : ℕ ↦ (1 : ℝ)) y} := by
    ext y; simp [memMaddoxC_one_iff]
  rw [hset, memMatrixClass_maddoxC0_maddoxC_iff hp hp_bdd (fun _ ↦ zero_lt_one)
    ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ A]
  simp only [Real.rpow_one, div_one]
  simp_rw [← tendsto_zero_iff_norm_tendsto_zero, tendsto_sub_nhds_zero_iff]
  constructor
  · rintro ⟨⟨α, hα_lim, hα_M⟩, hlinf⟩
    obtain ⟨N, hN, hsum, C, hC⟩ := hα_M 2 le_rfl
    refine ⟨⟨α, hα_lim, N, hN, hsum, ⟨C / 2, Set.forall_mem_range.2 fun n ↦ ?_⟩⟩, hlinf⟩
    have h1 : (∑' k, ‖A n k - α k‖ * (N : ℝ) ^ (-(1 / p k))) * (2 : ℝ) ≤ C := hC ⟨n, rfl⟩
    linarith
  · rintro ⟨⟨α, hα_lim, N, hN, hsum, C, hC⟩, hlinf⟩
    refine ⟨⟨α, hα_lim, fun M _ ↦ ⟨N, hN, hsum, ⟨C * (M : ℝ), Set.forall_mem_range.2 fun n ↦ ?_⟩⟩⟩,
      hlinf⟩
    have h1 : ∑' k, ‖A n k - α k‖ * (N : ℝ) ^ (-(1 / p k)) ≤ C := hC ⟨n, rfl⟩
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg M)

/-- Characterization of `(c(p), ℓ_∞)` for `0 < p_k`. -/
theorem memMatrixClass_maddoxC_lInfty_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC p x} {y | MemLInftySeq y} ↔
      MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemLInftySeq y} ∧
      (∀ n, MemCSSeq (A n)) ∧
      BddAbove (Set.range fun n ↦ ‖seriesLim (A n)‖) := by
  have hset : ({y : ℕ → 𝕜 | MemLInftySeq y}) = {y | MemMaddoxLInfty (fun _ : ℕ ↦ (1 : ℝ)) y} := by
    ext y; simp [memMaddoxLInfty_one_iff]
  rw [hset, memMatrixClass_maddoxC_maddoxLInfty_iff hp (fun _ ↦ zero_lt_one)
    ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ A]
  simp only [Real.rpow_one]

/-- Characterization of `(c(p), c)` for `0 < p_k`. -/
theorem memMatrixClass_maddoxC_c_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC p x} {y | MemConvergentSeq y} ↔
      MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemConvergentSeq y} ∧
      (∀ n, MemCSSeq (A n)) ∧
      ∃ l : 𝕜, Tendsto (fun n ↦ seriesLim (A n)) atTop (𝓝 l) := by
  have hset : ({y : ℕ → 𝕜 | MemConvergentSeq y}) = {y | MemMaddoxC (fun _ : ℕ ↦ (1 : ℝ)) y} := by
    ext y; simp [memMaddoxC_one_iff]
  rw [hset, memMatrixClass_maddoxC_maddoxC_iff hp (fun _ ↦ zero_lt_one)
    ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ A]
  simp only [Real.rpow_one]
  simp_rw [← tendsto_zero_iff_norm_tendsto_zero, tendsto_sub_nhds_zero_iff]

end ClassicalTargets

end PaperLib.SequenceSpace
