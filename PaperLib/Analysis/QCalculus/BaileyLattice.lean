module

public import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QGauss

/-!
# Confluent Bailey Transformations and the Agarwal--Andrews--Bressoud Bailey Lattice

Square-root-free Bressoud--Ismail--Stanton confluent Bailey transformations, the $a \mapsto a / q$
parameter shift, and the $k$-fold Agarwal--Andrews--Bressoud Bailey lattice.

## Main declarations

* Confluent transformations: `QCalculus.summable_bailey_s2_one_neg_lhs`,
  `QCalculus.summable_bailey_s2_one_neg_rhs`, `QCalculus.tsum_bailey_s2_one_neg`,
  `QCalculus.summable_bailey_s2_self_lhs`, `QCalculus.summable_bailey_s2_self_rhs`,
  `QCalculus.tsum_bailey_s2_self`, `QCalculus.summable_bailey_s4_sq_neg_lhs`,
  `QCalculus.summable_bailey_s4_sq_neg_rhs`, `QCalculus.tsum_bailey_s4_sq_neg`,
  `QCalculus.summable_bailey_s6_one_lhs`, `QCalculus.summable_bailey_s6_one_rhs`,
  `QCalculus.tsum_bailey_s6_one`.
* Parameter shift: `QCalculus.baileyShiftAlpha`, `QCalculus.baileyShiftAlpha_def`,
  `QCalculus.baileyShiftAlpha_zero`, `QCalculus.baileyShiftAlpha_succ`,
  `QCalculus.IsBaileyPair.shiftParam`.
* Suffix sums & Bailey lattice: `QCalculus.suffixSum`, `QCalculus.suffixSum_def`,
  `QCalculus.suffixSum_antitone`, `QCalculus.suffixSum_sub_succ`, `QCalculus.suffixSum_last`,
  `QCalculus.baileyChainEquiv`, `QCalculus.baileyChainEquiv_apply`,
  `QCalculus.baileyChainEquiv_symm_apply`, `QCalculus.summable_bailey_lattice_chain`,
  `QCalculus.tsum_bailey_lattice_chain`, `QCalculus.summable_bailey_lattice`,
  `QCalculus.tsum_bailey_lattice`.
* Witnesses: `QCalculus.tsum_bailey_lattice_unit_witness`,
  `QCalculus.tsum_bailey_s2_one_neg_unit_witness`.
-/

@[expose] public section

namespace QCalculus

open TauCeti (qPochhammer qPochhammerInf qPochhammer_zero qPochhammer_succ qPochhammer_succ'
  qPochhammerInf_ne_zero_of_norm_lt_one)

section ConfluentTransforms
variable {𝕜 : Type*} [NormedField 𝕜]

private lemma norm_sq_lt_one {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma pow_sq_from_q2 {M : Type*} [Monoid M] (q : M) (n : ℕ) :
    (q ^ 2) ^ (n * (n - 1) / 2) * q ^ n = q ^ (n ^ 2) := by
  rw [← pow_mul, ← pow_add, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  cases n with | zero => simp | succ n => congr 1; simp only [Nat.add_sub_cancel]; ring

private lemma pow_tri_succ {M : Type*} [Monoid M] (q : M) (n : ℕ) :
    q ^ (n * (n - 1) / 2) * q ^ n = q ^ (n * (n + 1) / 2) := by
  rw [← pow_add]; congr 1; cases n with | zero => simp | succ n =>
    simp only [Nat.add_sub_cancel]
    have : (n + 1) * n + 2 * (n + 1) = (n + 1) * (n + 1 + 1) := by ring
    omega

private lemma tri_succ_ne_zero {n : ℕ} (hn : n ≠ 0) : n * (n + 1) / 2 ≠ 0 := by
  cases n with | zero => exact (hn rfl).elim | succ m =>
    exact Nat.ne_of_gt (Nat.div_pos (by nlinarith) two_pos)

private lemma neg_one_mul_neg_pow (q : 𝕜) (n : ℕ) : (-1 : 𝕜) ^ n * (-q) ^ n = q ^ n := by
  rw [← mul_pow, neg_one_mul, neg_neg]

variable [CompleteSpace 𝕜]

private lemma qPochhammer_cube_div_self {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammer (q ^ 3) (q ^ 2) n / qPochhammer q (q ^ 2) n = (1 - q ^ (2 * n + 1)) / (1 - q) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hq; exact lt_irrefl 1 hq
  have hden := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero (norm_sq_lt_one hq)
    (qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq) hq) n
  have hL : qPochhammer q (q ^ 2) (n + 1) = (1 - q) * qPochhammer (q ^ 3) (q ^ 2) n := by
    rw [qPochhammer_succ', show q * q ^ 2 = q ^ 3 by ring]
  have hR : qPochhammer q (q ^ 2) (n + 1) = qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1)) := by
    rw [qPochhammer_succ, ← pow_mul, ← pow_succ']
  rw [div_eq_div_iff hden h1q]; linear_combination hR - hL

private lemma confluent_q2_core {q a ρ : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair a (q ^ 2) α β)
    (hq : ‖q‖ < 1) (hρ0 : ρ ≠ 0) (haq : qPochhammerInf (a * q ^ 2) (q ^ 2) ≠ 0)
    (hdiv : a * q ^ 2 / ρ = q) (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n ^ 2)) :
    (Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2) * qPochhammer ρ (q ^ 2) n * β n) ∧
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) * qPochhammer ρ (q ^ 2) n * β n) =
      (qPochhammerInf q (q ^ 2) / qPochhammerInf (a * q ^ 2) (q ^ 2)) *
        ∑' n : ℕ, qPochhammer ρ (q ^ 2) n / qPochhammer q (q ^ 2) n *
          (-1 : 𝕜) ^ n * q ^ (n ^ 2) * α n := by
  have hq2 := norm_sq_lt_one hq
  have h1q : qPochhammerInf (a * q ^ 2 / ρ) (q ^ 2) ≠ 0 :=
    hdiv.symm ▸ qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hα' : Summable fun r ↦ ‖α r‖ * ‖q ^ 2‖ ^ (r * (r - 1) / 2) * ‖a * q ^ 2 / ρ‖ ^ r :=
    hα.congr fun r ↦ by rw [hdiv, mul_assoc, norm_pow, pow_sq_from_q2]
  refine ⟨(summable_bailey_lemma_one_param_lhs (ρ₁ := ρ) hpair hq2 haq hα').congr fun n ↦ by
      rw [hdiv, ← pow_sq_from_q2 q n]; ring, ?_⟩
  have hm := tsum_bailey_lemma_one_param (ρ₁ := ρ) hpair hq2 hρ0 haq h1q hα'; rw [hdiv] at hm
  exact (tsum_congr fun n ↦ by rw [← pow_sq_from_q2 q n]; ring).trans
    (hm.trans (congrArg _ (tsum_congr fun n ↦ by rw [← pow_sq_from_q2 q n]; ring)))

private lemma confluent_q_core {q a ρ : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair a q α β)
    (hq : ‖q‖ < 1) (hρ0 : ρ ≠ 0) (haq : qPochhammerInf (a * q) q ≠ 0) (hdiv : a * q / ρ = -q)
    (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n * (n + 1) / 2)) :
    (Summable fun n : ℕ ↦ q ^ (n * (n + 1) / 2) * qPochhammer ρ q n * β n) ∧
    (∑' n : ℕ, q ^ (n * (n + 1) / 2) * qPochhammer ρ q n * β n) =
      (qPochhammerInf (-q) q / qPochhammerInf (a * q) q) *
        ∑' n : ℕ, qPochhammer ρ q n / qPochhammer (-q) q n * q ^ (n * (n + 1) / 2) * α n := by
  have h1q : qPochhammerInf (a * q / ρ) q ≠ 0 :=
    hdiv.symm ▸ qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)
  have hα' : Summable fun r ↦ ‖α r‖ * ‖q‖ ^ (r * (r - 1) / 2) * ‖a * q / ρ‖ ^ r :=
    hα.congr fun r ↦ by rw [hdiv, norm_neg, mul_assoc, pow_tri_succ]
  refine ⟨(summable_bailey_lemma_one_param_lhs (ρ₁ := ρ) hpair hq haq hα').congr fun n ↦ by
      rw [hdiv, ← pow_tri_succ q n, ← neg_one_mul_neg_pow q n]; ring, ?_⟩
  have hm := tsum_bailey_lemma_one_param (ρ₁ := ρ) hpair hq hρ0 haq h1q hα'; rw [hdiv] at hm
  exact (tsum_congr fun n ↦ by rw [← pow_tri_succ q n, ← neg_one_mul_neg_pow q n]; ring).trans
    (hm.trans (congrArg _ (tsum_congr fun n ↦ by
      rw [← pow_tri_succ q n, ← neg_one_mul_neg_pow q n]; ring)))

private lemma bailey_s2_one_neg_aux {q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair 1 (q ^ 2) α β)
    (hq : ‖q‖ < 1) (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n ^ 2)) :
    (Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2) * qPochhammer q (q ^ 2) n * β n) ∧
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) * qPochhammer q (q ^ 2) n * β n) =
      (qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) * α n := by
  rcases eq_or_ne q 0 with rfl | hq0
  · refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [zero_pow (pow_ne_zero 2 (Finset.mem_singleton.not.mp hn))], ?_⟩
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow (pow_ne_zero 2 hn)]),
      tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow (pow_ne_zero 2 hn)])]; simp [hpair.beta_zero]
  · have hq2 := norm_sq_lt_one hq
    obtain ⟨hs, hm⟩ := confluent_q2_core hpair hq hq0
      (by rw [one_mul]; exact qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
      (by field_simp [hq0]) hα
    rw [one_mul] at hm; refine ⟨hs, hm.trans (congrArg _ (tsum_congr fun n ↦ ?_))⟩
    rw [div_self (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq) n), one_mul]

/-- Summability of the LHS of the `(S2)` $a = 1$ alternating confluent Bailey transformation. -/
theorem summable_bailey_s2_one_neg_lhs {q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair 1 (q ^ 2) α β)
    (hq : ‖q‖ < 1) (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n ^ 2)) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2) * qPochhammer q (q ^ 2) n * β n :=
  (bailey_s2_one_neg_aux hpair hq hα).1

/-- Summability of the RHS of the `(S2)` $a = 1$ alternating confluent Bailey transformation. -/
theorem summable_bailey_s2_one_neg_rhs {q : 𝕜} {α : ℕ → 𝕜}
    (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n ^ 2)) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2) * α n :=
  Summable.of_norm_bounded hα fun _ ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, mul_comm]

/-- Square-root-free `(S2)` alternating confluent Bailey transformation for $(1, q^2)$. -/
theorem tsum_bailey_s2_one_neg {q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair 1 (q ^ 2) α β)
    (hq : ‖q‖ < 1) (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n ^ 2)) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) * qPochhammer q (q ^ 2) n * β n) =
      (qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) * α n :=
  (bailey_s2_one_neg_aux hpair hq hα).2

private lemma bailey_s2_self_aux {q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair q q α β) (hq : ‖q‖ < 1)
    (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n * (n + 1) / 2)) :
    (Summable fun n : ℕ ↦ qPochhammer (-q) q n * q ^ (n * (n + 1) / 2) * β n) ∧
    (∑' n : ℕ, qPochhammer (-q) q n * q ^ (n * (n + 1) / 2) * β n) =
      (qPochhammerInf (-q) q / qPochhammerInf (q ^ 2) q) *
        ∑' n : ℕ, q ^ (n * (n + 1) / 2) * α n := by
  rcases eq_or_ne q 0 with rfl | hq0
  · refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [zero_pow (tri_succ_ne_zero (Finset.mem_singleton.not.mp hn))], ?_⟩
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow (tri_succ_ne_zero hn)]),
      tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow (tri_succ_ne_zero hn)])]
    simp [hpair.beta_zero]
  · obtain ⟨hs, hm⟩ := confluent_q_core hpair hq (neg_ne_zero.mpr hq0)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq (by rw [← sq]; exact norm_sq_lt_one hq))
      (by field_simp [hq0]) hα
    rw [← sq q] at hm
    refine ⟨hs.congr fun _ ↦ by ring,
      (tsum_congr fun _ ↦ by ring).trans (hm.trans (congrArg _ (tsum_congr fun n ↦ ?_)))⟩
    rw [div_self (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
      (qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)) n), one_mul]

/-- Summability of the LHS of the `(S2)` $a = q$ confluent Bailey transformation. -/
theorem summable_bailey_s2_self_lhs {q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair q q α β)
    (hq : ‖q‖ < 1) (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n * (n + 1) / 2)) :
    Summable fun n : ℕ ↦ qPochhammer (-q) q n * q ^ (n * (n + 1) / 2) * β n :=
  (bailey_s2_self_aux hpair hq hα).1

/-- Summability of the RHS of the `(S2)` $a = q$ confluent Bailey transformation. -/
theorem summable_bailey_s2_self_rhs {q : 𝕜} {α : ℕ → 𝕜}
    (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n * (n + 1) / 2)) :
    Summable fun n : ℕ ↦ q ^ (n * (n + 1) / 2) * α n :=
  Summable.of_norm_bounded hα fun _ ↦ by rw [norm_mul, norm_pow, mul_comm]

/-- Square-root-free `(S2)` confluent Bailey transformation for $(q, q)$. -/
theorem tsum_bailey_s2_self {q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair q q α β) (hq : ‖q‖ < 1)
    (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n * (n + 1) / 2)) :
    (∑' n : ℕ, qPochhammer (-q) q n * q ^ (n * (n + 1) / 2) * β n) =
      (qPochhammerInf (-q) q / qPochhammerInf (q ^ 2) q) *
        ∑' n : ℕ, q ^ (n * (n + 1) / 2) * α n :=
  (bailey_s2_self_aux hpair hq hα).2

private lemma bailey_s4_sq_neg_aux {q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair (q ^ 2) (q ^ 2) α β)
    (hq : ‖q‖ < 1) (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n ^ 2)) :
    (Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2) * qPochhammer (q ^ 3) (q ^ 2) n * β n) ∧
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) * qPochhammer (q ^ 3) (q ^ 2) n * β n) =
      (qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 4) (q ^ 2)) *
        ∑' n : ℕ, (1 - q ^ (2 * n + 1)) / (1 - q) * (-1 : 𝕜) ^ n * q ^ (n ^ 2) * α n := by
  rcases eq_or_ne q 0 with rfl | hq0
  · refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [zero_pow (pow_ne_zero 2 (Finset.mem_singleton.not.mp hn))], ?_⟩
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow (pow_ne_zero 2 hn)]),
      tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow (pow_ne_zero 2 hn)])]; simp [hpair.beta_zero]
  · have hq2 := norm_sq_lt_one hq
    obtain ⟨hs, hm⟩ := confluent_q2_core hpair hq (pow_ne_zero 3 hq0)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rw [← sq]; exact norm_sq_lt_one hq2))
      (by field_simp [hq0]) hα
    rw [show q ^ 2 * q ^ 2 = q ^ 4 by ring] at hm
    exact ⟨hs, hm.trans (congrArg _ (tsum_congr fun n ↦ by rw [qPochhammer_cube_div_self hq n]))⟩

/-- Summability of the LHS of the `(S4)` $a = q^2$ alternating confluent Bailey transformation. -/
theorem summable_bailey_s4_sq_neg_lhs {q : 𝕜} {α β : ℕ → 𝕜}
    (hpair : IsBaileyPair (q ^ 2) (q ^ 2) α β) (hq : ‖q‖ < 1)
    (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n ^ 2)) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2) * qPochhammer (q ^ 3) (q ^ 2) n * β n :=
  (bailey_s4_sq_neg_aux hpair hq hα).1

/-- Summability of the RHS of the `(S4)` $a = q^2$ alternating confluent Bailey transformation. -/
theorem summable_bailey_s4_sq_neg_rhs {q : 𝕜} {α : ℕ → 𝕜} (hq : ‖q‖ < 1)
    (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n ^ 2)) :
    Summable fun n : ℕ ↦ (1 - q ^ (2 * n + 1)) / (1 - q) * (-1 : 𝕜) ^ n * q ^ (n ^ 2) * α n := by
  refine Summable.of_norm_bounded (hα.mul_left (2 / ‖1 - q‖)) fun n ↦ ?_
  have hnum : ‖1 - q ^ (2 * n + 1)‖ ≤ 2 := (norm_sub_le (1 : 𝕜) _).trans (by
    rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * n + 1)])
  rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow (-1 : 𝕜), norm_neg, norm_one, one_pow,
    mul_one, norm_pow, show ‖1 - q ^ (2 * n + 1)‖ / ‖1 - q‖ * ‖q‖ ^ (n ^ 2) * ‖α n‖ =
      (‖1 - q ^ (2 * n + 1)‖ / ‖1 - q‖) * (‖α n‖ * ‖q‖ ^ (n ^ 2)) by ring]; gcongr

/-- Square-root-free `(S4)` alternating confluent Bailey transformation for $(q^2, q^2)$. -/
theorem tsum_bailey_s4_sq_neg {q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair (q ^ 2) (q ^ 2) α β)
    (hq : ‖q‖ < 1) (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n ^ 2)) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) * qPochhammer (q ^ 3) (q ^ 2) n * β n) =
      (qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 4) (q ^ 2)) *
        ∑' n : ℕ, (1 - q ^ (2 * n + 1)) / (1 - q) * (-1 : 𝕜) ^ n * q ^ (n ^ 2) * α n :=
  (bailey_s4_sq_neg_aux hpair hq hα).2

/-- Summability of the LHS of the `(S6)` $a = 1$ confluent Bailey transformation. -/
theorem summable_bailey_s6_one_lhs {q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair 1 q α β)
    (hq : ‖q‖ < 1) (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n * (n + 1) / 2)) :
    Summable fun n : ℕ ↦ q ^ (n * (n + 1) / 2) * qPochhammer (-1) q n * β n :=
  (confluent_q_core hpair hq (neg_ne_zero.mpr one_ne_zero)
    (by rw [one_mul]; exact qPochhammerInf_ne_zero_of_norm_lt_one hq hq) (by ring) hα).1

/-- Summability of the RHS of the `(S6)` $a = 1$ confluent Bailey transformation. -/
theorem summable_bailey_s6_one_rhs {q : 𝕜} {α : ℕ → 𝕜} (hq : ‖q‖ < 1)
    (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n * (n + 1) / 2)) :
    Summable fun n : ℕ ↦
      qPochhammer (-1) q n / qPochhammer (-q) q n * q ^ (n * (n + 1) / 2) * α n := by
  have hdiv : (1 : 𝕜) * q / (-1) = -q := by ring
  exact (summable_bailey_lemma_one_param_rhs (a := (1 : 𝕜)) (q := q) (ρ₁ := -1) (α := α) hq
    (hdiv.symm ▸ qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq))
    (hα.congr fun r ↦ by rw [hdiv, norm_neg, mul_assoc, pow_tri_succ])).congr fun n ↦ by
      rw [hdiv, ← pow_tri_succ q n, ← neg_one_mul_neg_pow q n]; ring

/-- Square-root-free `(S6)` confluent Bailey transformation for $(1, q)$. -/
theorem tsum_bailey_s6_one {q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair 1 q α β) (hq : ‖q‖ < 1)
    (hα : Summable fun n : ℕ ↦ ‖α n‖ * ‖q‖ ^ (n * (n + 1) / 2)) :
    (∑' n : ℕ, q ^ (n * (n + 1) / 2) * qPochhammer (-1) q n * β n) =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' n : ℕ, qPochhammer (-1) q n / qPochhammer (-q) q n * q ^ (n * (n + 1) / 2) * α n := by
  simpa only [one_mul] using (confluent_q_core hpair hq (neg_ne_zero.mpr one_ne_zero)
    (by rw [one_mul]; exact qPochhammerInf_ne_zero_of_norm_lt_one hq hq) (by ring) hα).2

end ConfluentTransforms

section ParamShift
variable {F : Type*} [Field F]

/-- Transformed $\alpha$-sequence for the parameter shift $a \mapsto a / q$. -/
def baileyShiftAlpha (a q : F) (α : ℕ → F) : ℕ → F
  | 0 => α 0
  | r + 1 => (1 - a) *
      (α (r + 1) / (1 - a * q ^ (2 * r + 2)) - a * q ^ (2 * r) * α r / (1 - a * q ^ (2 * r)))

/-- Defining formula for `QCalculus.baileyShiftAlpha`. -/
theorem baileyShiftAlpha_def (a q : F) (α : ℕ → F) (r : ℕ) :
    baileyShiftAlpha a q α r = match r with
      | 0 => α 0
      | k + 1 => (1 - a) * (α (k + 1) / (1 - a * q ^ (2 * k + 2)) -
          a * q ^ (2 * k) * α k / (1 - a * q ^ (2 * k))) := rfl

@[simp, grind =] theorem baileyShiftAlpha_zero (a q : F) (α : ℕ → F) :
    baileyShiftAlpha a q α 0 = α 0 := rfl

@[simp, grind =] theorem baileyShiftAlpha_succ (a q : F) (α : ℕ → F) (r : ℕ) :
    baileyShiftAlpha a q α (r + 1) = (1 - a) * (α (r + 1) / (1 - a * q ^ (2 * r + 2)) -
      a * q ^ (2 * r) * α r / (1 - a * q ^ (2 * r))) := rfl

private lemma one_sub_mul_pow_ne_zero_of_qPochhammer {a q : F}
    (ha : ∀ m : ℕ, qPochhammer a q m ≠ 0) (k : ℕ) : 1 - a * q ^ k ≠ 0 :=
  right_ne_zero_of_mul (qPochhammer_succ a q k ▸ ha (k + 1))

/-- Agarwal--Andrews--Bressoud algebraic parameter-shift lemma ($a \mapsto a / q$). -/
theorem IsBaileyPair.shiftParam {a q : F} {α β : ℕ → F} (hpair : IsBaileyPair a q α β)
    (hq0 : q ≠ 0) (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) (ha : ∀ m : ℕ, qPochhammer a q m ≠ 0) :
    IsBaileyPair (a / q) q (baileyShiftAlpha a q α) β := by
  intro n; rw [hpair n]; cases n with | zero => simp | succ n =>
  simp only [div_mul_cancel₀ _ hq0]
  let D : ℕ → F := fun r ↦ qPochhammer a q (n + 1 + r) * qPochhammer q q (n + 1 - r)
  let C : ℕ → F := fun r ↦ qPochhammer (a * q) q (n + 1 + r) * qPochhammer q q (n + 1 - r)
  let t : ℕ → F := fun r ↦ if r = 0 then 0 else if r ≤ n + 1 then
    (1 - a) * (a * q ^ (2 * (r - 1))) * α (r - 1) / ((1 - a * q ^ (2 * (r - 1))) * D r) else 0
  have h1a : 1 - a ≠ 0 := by simpa using one_sub_mul_pow_ne_zero_of_qPochhammer ha 0
  have htel : (∑ r ∈ Finset.range (n + 2), baileyShiftAlpha a q α r / D r) =
      ∑ r ∈ Finset.range (n + 2), (α r / C r + (t (r + 1) - t r)) :=
    Finset.sum_congr rfl fun r hr ↦ by
      have hrle : r ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hCr : (1 - a) * C r = D r * (1 - a * q ^ (n + 1 + r)) := by
        dsimp only [C, D]; rw [← mul_assoc, ← qPochhammer_succ', qPochhammer_succ]; ring
      have hDr : D r ≠ 0 := mul_ne_zero (ha (n + 1 + r)) (hq (n + 1 - r))
      have hCn : C r ≠ 0 := right_ne_zero_of_mul
        (hCr.symm ▸ mul_ne_zero hDr (one_sub_mul_pow_ne_zero_of_qPochhammer ha (n + 1 + r)))
      have h2r := one_sub_mul_pow_ne_zero_of_qPochhammer ha (2 * r)
      have ht1 : α r / C r + t (r + 1) = (1 - a) * α r / ((1 - a * q ^ (2 * r)) * D r) := by
        dsimp only [t]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hrn : r + 1 ≤ n + 1
        · simp only [hrn, ↓reduceIte]
          have hD_rel : D (r + 1) * (1 - q ^ (n + 1 - r)) = D r * (1 - a * q ^ (n + 1 + r)) := by
            dsimp only [D]; rw [show n + 1 + (r + 1) = (n + 1 + r) + 1 by omega, qPochhammer_succ,
              show n + 1 - r = (n + 1 - (r + 1)) + 1 by omega, qPochhammer_succ, ← pow_succ']; ring
          have hD1 : D (r + 1) ≠ 0 := mul_ne_zero (ha (n + 1 + (r + 1))) (hq (n + 1 - (r + 1)))
          have hqpow : q ^ (2 * r) * q ^ (n + 1 - r) = q ^ (n + 1 + r) := by
            rw [← pow_add, show 2 * r + (n + 1 - r) = n + 1 + r by omega]
          rw [← hqpow] at hCr hD_rel
          rw [div_add_div _ _ hCn (mul_ne_zero h2r hD1), div_eq_div_iff
            (mul_ne_zero hCn (mul_ne_zero h2r hD1)) (mul_ne_zero h2r hDr)]
          generalize D r = d0, D (r + 1) = d1, C r = c at hCr hD_rel ⊢
          linear_combination
            α r * (1 - a * q ^ (2 * r)) * (a * q ^ (2 * r) * d0 - d1) * hCr -
              α r * (1 - a * q ^ (2 * r)) * d0 * (a * q ^ (2 * r)) * hD_rel
        · obtain rfl : r = n + 1 := by omega
          simp only [hrn, ↓reduceIte, add_zero,
            show n + 1 + (n + 1) = 2 * (n + 1) by omega] at hCr ⊢
          field_simp [hCn, hDr, h2r]; linear_combination -α (n + 1) * hCr
      rw [show α r / C r + (t (r + 1) - t r) = (α r / C r + t (r + 1)) - t r by ring, ht1]
      cases r with
      | zero =>
        dsimp only [t]; simp only [↓reduceIte, sub_zero, baileyShiftAlpha_zero, mul_zero, pow_zero,
          mul_one]; field_simp [h1a]
      | succ k =>
        dsimp only [t]; simp only [Nat.succ_ne_zero, hrle, ↓reduceIte, Nat.add_sub_cancel,
          baileyShiftAlpha_succ, show 2 * (k + 1) = 2 * k + 2 by omega, mul_sub, sub_div,
          ← mul_div_assoc, div_div, mul_assoc (1 - a)]
  change (∑ r ∈ Finset.range (n + 2), α r / C r) =
    ∑ r ∈ Finset.range (n + 2), baileyShiftAlpha a q α r / D r
  rw [htel, Finset.sum_add_distrib, Finset.sum_range_sub t (n + 2)]; simp [t]

end ParamShift

section SuffixSum

/-- Suffix partial sum $\sum_{s \ge i} d_s$ of a tuple `d : Fin k → ℕ` at index `i : Fin k`. -/
def suffixSum {k : ℕ} (d : Fin k → ℕ) (i : Fin k) : ℕ := ∑ s ∈ Finset.Ici i, d s

/-- Defining formula for `QCalculus.suffixSum`. -/
theorem suffixSum_def {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    suffixSum d i = ∑ s ∈ Finset.Ici i, d s := rfl

@[simp] theorem suffixSum_antitone {k : ℕ} (d : Fin k → ℕ) : Antitone (suffixSum d) := fun _ _ h ↦
  Finset.sum_le_sum_of_subset (Finset.Ici_subset_Ici.mpr h)

@[simp, grind =] theorem suffixSum_sub_succ {k : ℕ} (d : Fin k → ℕ) (i : Fin (k - 1)) :
    suffixSum d ⟨i.val, by omega⟩ - suffixSum d ⟨i.val + 1, by omega⟩ = d ⟨i.val, by omega⟩ := by
  rw [suffixSum_def, suffixSum_def, show Finset.Ici (⟨i.val, by omega⟩ : Fin k) =
      insert ⟨i.val, by omega⟩ (Finset.Ici ⟨i.val + 1, by omega⟩) by
    ext s; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Ici, Fin.le_def]; omega), Nat.add_sub_cancel]

@[simp, grind =] theorem suffixSum_last {k : ℕ} (hk : 1 ≤ k) (d : Fin k → ℕ) :
    suffixSum d ⟨k - 1, by omega⟩ = d ⟨k - 1, by omega⟩ := by
  rw [suffixSum_def, show Finset.Ici (⟨k - 1, by omega⟩ : Fin k) = {⟨k - 1, by omega⟩} by
    ext s; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega,
    Finset.sum_singleton]

/-- Canonical bijection between `Fin k → ℕ` and `{N : Fin k → ℕ // Antitone N}` via `suffixSum`. -/
def baileyChainEquiv (k : ℕ) : (Fin k → ℕ) ≃ {N : Fin k → ℕ // Antitone N} where
  toFun d := ⟨suffixSum d, suffixSum_antitone d⟩
  invFun N i := if h : i.val + 1 < k then N.val i - N.val ⟨i.val + 1, h⟩ else N.val i
  left_inv d := funext fun i ↦ by
    dsimp only; split_ifs with h
    · exact suffixSum_sub_succ d ⟨i.val, by omega⟩
    · rw [show i = ⟨k - 1, by omega⟩ by ext; dsimp; omega, suffixSum_last (by omega)]
  right_inv N := Subtype.ext (funext fun i ↦ by
    suffices ∀ m (hm : m < k),
        suffixSum (fun j : Fin k ↦ if h : j.val + 1 < k then N.val j - N.val ⟨j.val +
            1, h⟩ else N.val j)
          ⟨k - 1 - m, by omega⟩ = N.val ⟨k - 1 - m, by omega⟩ by
      simpa only [show k - 1 - (k - 1 - i.val) = i.val by omega, Fin.eta] using
        this (k - 1 - i.val) (by omega)
    intro m hm; induction m with
    | zero =>
      rw [show (⟨k - 1 - 0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ by ext; simp,
        suffixSum_last (by omega)]; simp [show ¬ (k - 1 + 1 < k) by omega]
    | succ m ih =>
      have hlt : k - 1 - (m + 1) + 1 < k := by omega
      rw [suffixSum_def, show Finset.Ici (⟨k - 1 - (m + 1), by omega⟩ : Fin k) =
          insert ⟨k - 1 - (m + 1), by omega⟩ (Finset.Ici ⟨k - 1 - m, by omega⟩) by
        ext s; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Ici, Fin.le_def]; omega), ← suffixSum_def,
        ih (by omega), dite_eq_left_of_eq_true (eq_true hlt),
        show (⟨k - 1 - (m + 1) + 1, hlt⟩ : Fin k) = ⟨k - 1 - m, by omega⟩ by ext; dsimp; omega]
      exact Nat.sub_add_cancel (N.property (Fin.le_def.mpr (by dsimp; omega))))

@[simp, grind =] theorem baileyChainEquiv_apply {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    (baileyChainEquiv k d).val i = suffixSum d i := rfl

@[simp, grind =]
theorem baileyChainEquiv_symm_apply {k : ℕ} (N : {N : Fin k → ℕ // Antitone N}) (i : Fin k) :
    (baileyChainEquiv k).symm N i =
      if h : i.val + 1 < k then N.val i - N.val ⟨i.val + 1, h⟩ else N.val i := rfl

end SuffixSum

section BaileyLattice
variable {𝕜 : Type*} [NormedField 𝕜]

private lemma card_fin_lt {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter (fun i : Fin k ↦ i.val < m)).card = m :=
  (Finset.card_bij (fun i _ ↦ i.val) (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun t ht ↦ ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)).trans
    (Finset.card_range m)

private lemma chain_exp_bound {k j : ℕ} (hj : j ≤ k) (r : ℕ) (s : Fin k → ℕ) :
    (k * r ^ 2 - j * r) + (∑ i : Fin k, (s i ^ 2 - s i)) ≤
      (∑ i : Fin k, (r + s i) ^ 2) - ∑ i ∈ Finset.univ.filter (·.val < j), (r + s i) := by
  have hsum_filt : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j), (r + s i)) ≤
      j * r + ∑ i : Fin k, s i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_fin_lt hj]
    exact Nat.add_le_add_left (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) _
  have hsum_sq : (∑ i : Fin k, (r + s i) ^ 2) =
      k * r ^ 2 + 2 * r * (∑ i : Fin k, s i) + ∑ i : Fin k, s i ^ 2 := by
    simp only [show ∀ i : Fin k, (r + s i) ^ 2 = r ^ 2 + 2 * r * s i + s i ^ 2 from fun _ ↦ by
      ring, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum]
  have hsum_sub : (∑ i : Fin k, (s i ^ 2 - s i)) + ∑ i : Fin k, s i = ∑ i : Fin k, s i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.sub_add_cancel (by nlinarith)
  have hjr := (Nat.mul_le_mul_right r hj).trans (Nat.mul_le_mul_left k (by nlinarith : r ≤ r ^ 2))
  rw [hsum_sq]; omega

private noncomputable def latticeChainTerm {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (a q : 𝕜) (β : ℕ → 𝕜)
    (N : {N : Fin k → ℕ // Antitone N}) : 𝕜 :=
  q ^ ((∑ i : Fin k, N.val i ^ 2) - ∑ i ∈ Finset.univ.filter (·.val < j), N.val i) *
    a ^ (∑ i : Fin k, N.val i) /
    (∏ i : Fin (k - 1),
      qPochhammer q q (N.val ⟨i.val, by omega⟩ - N.val ⟨i.val + 1, by omega⟩)) *
    β (N.val ⟨k - 1, by omega⟩)

private lemma latticeChainTerm_shift_param {k : ℕ} (hk : 1 ≤ k) {a q : 𝕜} (hq0 : q ≠ 0)
    (β : ℕ → 𝕜) (N : {N : Fin k → ℕ // Antitone N}) :
    latticeChainTerm hk k a q β N = latticeChainTerm hk 0 (a / q) q β N := by
  dsimp only [latticeChainTerm]
  rw [show Finset.univ.filter (fun i : Fin k ↦ i.val < k) = Finset.univ by ext i; simp,
    show Finset.univ.filter (fun i : Fin k ↦ i.val < 0) = ∅ by ext i; simp,
    Finset.sum_empty, Nat.sub_zero, div_pow]
  have hpow : q ^ ((∑ i : Fin k, N.val i ^ 2) - ∑ i : Fin k, N.val i) * q ^ (∑ i : Fin k, N.val i) =
      q ^ (∑ i : Fin k, N.val i ^ 2) := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.sum_le_sum fun _ _ ↦ by nlinarith)]
  rw [show q ^ ((∑ i : Fin k, N.val i ^ 2) - ∑ i : Fin k, N.val i) * a ^ (∑ i : Fin k, N.val i) =
      q ^ (∑ i : Fin k, N.val i ^ 2) * (a ^ (∑ i : Fin k, N.val i) / q ^ (∑ i : Fin k, N.val i)) by
    rw [← hpow]; field_simp [pow_ne_zero _ hq0]]

private lemma tsum_bailey_lattice_chain_diag_zero_q {k : ℕ} (hk : 1 ≤ k)
    {a : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair a 0 α β) (ha : qPochhammerInf a 0 ≠ 0) :
    (∑' N : {N : Fin k → ℕ // Antitone N}, latticeChainTerm hk k a 0 β N) =
      (qPochhammerInf (a * 0) 0)⁻¹ * ∑' r : ℕ, a ^ (k * r) * (0 : 𝕜) ^ (k * r ^ 2 - k * r) *
        ((1 - a ^ (k + 1) * (0 : 𝕜) ^ (2 * r * (k + 1))) / (1 - a * (0 : 𝕜) ^ (2 * r))) * α r := by
  have h1a : 1 - a ≠ 0 := by simpa using ha
  have hβ1 : β 1 = α 0 + α 1 := by
    simpa [Finset.sum_range_succ, TauCeti.qPochhammer_base_zero_succ] using hpair 1
  let c : Fin (k + 1) → {N : Fin k → ℕ // Antitone N} :=
    fun m ↦ ⟨fun i ↦ if i.val < m.val then 1 else 0, fun i₁ i₂ h ↦ by
      have := Fin.le_def.mp h; dsimp only; split_ifs <;> omega⟩
  have hsum1 : ∀ m : Fin (k + 1), (∑ i : Fin k, (c m).val i) = m.val := fun m ↦ by
    dsimp only [c]; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      card_fin_lt (by omega)]
  have hcinj : Function.Injective c := fun m₁ m₂ h ↦
    Fin.ext (by rw [← hsum1 m₁, ← hsum1 m₂, h])
  have hsupp : ∀ N, N ∉ Finset.univ.image c → latticeChainTerm hk k a 0 β N = 0 := fun N hN ↦ by
    dsimp only [latticeChainTerm]
    rw [show Finset.univ.filter (fun i : Fin k ↦ i.val < k) = Finset.univ by ext i; simp]
    suffices hpos : (∑ i : Fin k, N.val i ^ 2) - ∑ i : Fin k, N.val i ≠ 0 by simp [zero_pow hpos]
    intro hzero
    have h01 : ∀ i : Fin k, N.val i ≤ 1 := fun i ↦ by
      by_contra hgt
      have := Finset.sum_lt_sum (s := Finset.univ) (f := N.val) (g := fun s ↦ N.val s ^ 2)
        (fun _ _ ↦ by nlinarith) ⟨i, Finset.mem_univ i, by nlinarith⟩; omega
    let s : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ N.val i = 1
    rcases s.eq_empty_or_nonempty with hs | hs
    · exact hN (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Subtype.ext (funext fun i ↦ by
        have hne : N.val i ≠ 1 := fun h1 ↦ by
          have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
          rw [hs] at hmem; exact absurd hmem (Finset.notMem_empty i)
        have := h01 i; simp [c]; omega)⟩)
    · let i₀ := s.max' hs
      have hi₀1 : N.val i₀ = 1 := (Finset.mem_filter.mp (s.max'_mem hs)).2
      refine hN (Finset.mem_image.mpr ⟨⟨i₀.val + 1, by omega⟩, Finset.mem_univ _,
        Subtype.ext (funext fun i ↦ ?_)⟩)
      dsimp only [c]; split_ifs with hi
      · have := h01 i; have := hi₀1 ▸ N.property (Fin.le_def.mpr (by omega : i.val ≤ i₀.val)); omega
      · have hnot : i ∉ s := fun hmem ↦ by have := Fin.le_def.mp (s.le_max' i hmem); omega
        have hne : N.val i ≠ 1 := fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
        have := h01 i; omega
  have hval : ∀ m : Fin (k + 1), latticeChainTerm hk k a 0 β (c m) =
      a ^ m.val * (if m.val = k then β 1 else β 0) := fun m ↦ by
    dsimp only [latticeChainTerm]
    rw [show Finset.univ.filter (fun i : Fin k ↦ i.val < k) = Finset.univ by ext i; simp,
      Finset.sum_congr rfl fun i _ ↦ (by dsimp only [c]; split_ifs <;> simp :
        (c m).val i ^ 2 = (c m).val i),
      hsum1 m, Nat.sub_self, pow_zero, one_mul, Finset.prod_eq_one fun _ _ ↦ by
        rw [TauCeti.qPochhammer_zero_right]; dsimp only [c]; split_ifs <;> simp, div_one]
    dsimp only [c]; by_cases hmk : m.val = k
    · simp [hmk, show k - 1 < k by omega]
    · simp [hmk, show ¬ (k - 1 < m.val) by omega]
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun _ _ _ _ h ↦ hcinj h),
    Finset.sum_congr rfl fun m _ ↦ hval m, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte,
    show ∀ i : Fin k, i.val ≠ k from fun i ↦ Nat.ne_of_lt i.isLt, hpair.beta_zero, hβ1, mul_add,
    mul_zero, TauCeti.qPochhammerInf_zero_left, inv_one, one_mul]
  have hgeom : (∑ i : Fin k, a ^ i.val) + a ^ k = (1 - a ^ (k + 1)) / (1 - a) := by
    have h := Fin.sum_univ_castSucc (fun m : Fin (k + 1) ↦ a ^ m.val)
    simp only [Fin.val_castSucc, Fin.val_last] at h
    rw [← h, Fin.sum_univ_eq_sum_range, geom_sum_eq (sub_ne_zero.mp h1a).symm,
      ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [← add_assoc, ← Finset.sum_mul, ← add_mul, hgeom, tsum_eq_sum (s := {0, 1})]
  · rw [Finset.sum_pair zero_ne_one]
    simp only [mul_zero, zero_mul, zero_pow two_ne_zero, one_pow, Nat.sub_self, pow_zero, mul_one,
      one_mul, add_zero, zero_pow (show 2 * k + 2 ≠ 0 by omega), sub_zero, div_one]
  · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have hr2 : 2 ≤ r := by omega
    have hpos : k * r ^ 2 - k * r ≠ 0 := by
      have := Nat.mul_lt_mul_of_pos_left (show r < r ^ 2 by nlinarith) hk; omega
    simp [zero_pow hpos]

private lemma summable_pi_prod_real {k : ℕ} {f : ℕ → ℝ} (hnn : ∀ s, 0 ≤ f s) (hf : Summable f) :
    Summable fun s : Fin k → ℕ ↦ ∏ i : Fin k, f (s i) := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ k ih =>
    let e : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun v ↦ (v 0, Fin.tail v),
        left_inv := fun _ ↦ Prod.ext rfl (by ext _; rfl), right_inv := Fin.cons_self_tail }
    refine e.summable_iff.mp ((hf.mul_of_nonneg ih hnn
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hnn _)).congr fun _ ↦ ?_)
    dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]; rw [Fin.prod_univ_succ]; simp

variable [CompleteSpace 𝕜]

private lemma summable_norm_pow_sq_sub_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) :
    Summable fun s : ℕ ↦ ‖a‖ ^ s * ‖q‖ ^ (s ^ 2 - s) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_)
    ((summable_norm_euler_qPochhammerInf hq a).mul_left (Real.exp (‖q‖ / (1 - ‖q‖))))
  have hne : ‖qPochhammer q q s‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (qPochhammer_self_ne_zero_of_norm_lt_one hq s)
  simp only [Nat.choose_two_right, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]
  have hexp : s * (s - 1) / 2 ≤ s ^ 2 - s := by
    rw [show s * (s - 1) = s ^ 2 - s by
      cases s with | zero => simp | succ s =>
        simp only [Nat.add_sub_cancel]; zify [show s + 1 ≤ (s + 1) ^ 2 by nlinarith]; ring]
    exact Nat.div_le_self _ 2
  have hle := mul_le_mul_of_nonneg_right (norm_qPochhammer_le_exp q hq s)
    (div_nonneg (by positivity : 0 ≤ ‖q‖ ^ (s * (s - 1) / 2) * ‖a‖ ^ s)
      (norm_nonneg (qPochhammer q q s)))
  rw [mul_div_cancel₀ _ hne] at hle
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp)
    (by positivity)).trans (by rwa [mul_comm (‖a‖ ^ s)])

private lemma qPochhammerInf_mul_ne_zero {a q : 𝕜} (hq : ‖q‖ < 1) (ha : qPochhammerInf a q ≠ 0) :
    qPochhammerInf (a * q) q ≠ 0 :=
  right_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_mul_shift hq a ▸ ha)

private lemma one_sub_mul_pow_ne_zero_of_inf {a q : 𝕜} (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0) (m : ℕ) : 1 - a * q ^ m ≠ 0 :=
  right_ne_zero_of_mul
    (qPochhammer_succ a q m ▸ qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq ha (m + 1))

private lemma norm_inv_one_sub_mul_pow_le {a q : 𝕜} (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0) (m : ℕ) :
    ‖(1 - a * q ^ m)⁻¹‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) *
      ((1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) / ‖qPochhammerInf a q‖) := by
  have h1 := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq ha m
  have h2 := one_sub_mul_pow_ne_zero_of_inf hq ha m
  rw [show (1 - a * q ^ m)⁻¹ = qPochhammer a q m * (qPochhammer a q (m + 1))⁻¹ by
      rw [qPochhammer_succ]; field_simp [h1, h2], norm_mul]
  exact mul_le_mul (norm_qPochhammer_le_exp a hq m) (norm_inv_qPochhammer_le hq ha (m + 1))
    (norm_nonneg _) (by positivity)

private lemma summable_norm_latticeChainTerm {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k)
    {a q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1)
    (haq : qPochhammerInf (a * q) q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * (‖a‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2 - j * r))) :
    Summable fun N : {N : Fin k → ℕ // Antitone N} ↦ ‖latticeChainTerm hk j a q β N‖ := by
  have hqinf : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  set Bq : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
  set Ba : ℝ := (1 + ‖a * q‖) * Real.exp (‖a * q‖ / (1 - ‖q‖)) / ‖qPochhammerInf (a * q) q‖
  have hM : Summable fun p : ℕ × (Fin k → ℕ) ↦
      (Ba * Bq ^ k) * (‖α p.1‖ * (‖a‖ ^ (k * p.1) * ‖q‖ ^ (k * p.1 ^ 2 - j * p.1))) *
        ∏ i : Fin k, (‖a‖ ^ p.2 i * ‖q‖ ^ (p.2 i ^ 2 - p.2 i)) :=
    (hα.mul_left (Ba * Bq ^ k)).mul_of_nonneg (summable_pi_prod_real (k := k)
      (fun _ ↦ by positivity) (summable_norm_pow_sq_sub_mul_pow hq a))
      (fun _ ↦ by positivity) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
  let ψ : (Σ N : {N : Fin k → ℕ // Antitone N}, Fin (N.val ⟨k - 1, by omega⟩ + 1)) →
      ℕ × (Fin k → ℕ) := fun p ↦ (p.2.val, fun i ↦ p.1.val i - p.2.val)
  have hψ : Function.Injective ψ := by
    rintro ⟨N₁, r₁, hr₁⟩ ⟨N₂, r₂, hr₂⟩ heq
    simp only [ψ, Prod.mk.injEq] at heq; obtain ⟨rfl, hfun⟩ := heq
    have hN : N₁ = N₂ := Subtype.ext (funext fun i ↦ by
      have h1 : r₁ ≤ N₁.val i :=
        (Nat.lt_succ_iff.mp hr₁).trans (N₁.property (Fin.le_def.mpr (by dsimp; omega)))
      have h2 : r₁ ≤ N₂.val i :=
        (Nat.lt_succ_iff.mp hr₂).trans (N₂.property (Fin.le_def.mpr (by dsimp; omega)))
      rw [← Nat.sub_add_cancel h1, ← Nat.sub_add_cancel h2, congr_fun hfun i])
    subst hN; rfl
  have hg : Summable fun p : Σ N : {N : Fin k →
      ℕ // Antitone N}, Fin (N.val ⟨k - 1, by omega⟩ + 1) ↦
      (Ba * Bq ^ k) * ‖α p.2.val‖ *
        ‖q‖ ^ ((∑ i : Fin k, p.1.val i ^ 2) - ∑ i ∈ Finset.univ.filter (·.val < j), p.1.val i) *
        ‖a‖ ^ (∑ i : Fin k, p.1.val i) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨N, r, hr⟩ ↦ ?_)
      (hM.comp_injective hψ)
    dsimp only [Function.comp_apply, ψ]
    have hEq : ∀ i : Fin k, N.val i = r + (N.val i - r) := fun i ↦ (Nat.add_sub_of_le
      ((Nat.lt_succ_iff.mp hr).trans (N.property (Fin.le_def.mpr (by dsimp; omega))))).symm
    have hsumN : (∑ i : Fin k, N.val i) = k * r + ∑ i : Fin k, (N.val i - r) := by
      rw [Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hEq i,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hqle : ‖q‖ ^ ((∑ i : Fin k, N.val i ^ 2) - ∑ i ∈ Finset.univ.filter (·.val < j), N.val i) ≤
        ‖q‖ ^ (k * r ^ 2 - j * r) * ∏ i : Fin k, ‖q‖ ^ ((N.val i - r) ^ 2 - (N.val i - r)) := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
      refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
      have hexp := chain_exp_bound hj r (fun i ↦ N.val i - r)
      rwa [Finset.sum_congr rfl fun i _ ↦ show (r + (N.val i - r)) ^ 2 =
          N.val i ^ 2 by rw [← hEq i],
        Finset.sum_congr rfl fun i _ ↦ (hEq i).symm] at hexp
    rw [hsumN, pow_add ‖a‖, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
    calc _ ≤ (Ba * Bq ^ k) * ‖α r‖ *
            (‖q‖ ^ (k * r ^ 2 - j * r) * ∏ i : Fin k, ‖q‖ ^ ((N.val i - r) ^ 2 - (N.val i - r))) *
            (‖a‖ ^ (k * r) * ∏ i : Fin k, ‖a‖ ^ (N.val i - r)) := by gcongr
      _ = _ := by ring
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hg.sigma
  rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun r ↦ (Ba * Bq ^ k) * ‖α r‖ *
      ‖q‖ ^ ((∑ i : Fin k, N.val i ^ 2) - ∑ i ∈ Finset.univ.filter (·.val < j), N.val i) *
      ‖a‖ ^ (∑ i : Fin k, N.val i)),
    latticeChainTerm, hpair (N.val ⟨k - 1, by omega⟩), Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  have hinv_prod : ‖(∏ i : Fin (k - 1),
      qPochhammer q q (N.val ⟨i.val, by omega⟩ - N.val ⟨i.val + 1, by omega⟩))⁻¹‖ ≤
      Bq ^ (k - 1) := by
    rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
    calc _ ≤ ∏ _i : Fin (k - 1), Bq := by
            gcongr with i _; rw [← norm_inv]; exact norm_inv_qPochhammer_le hq hqinf _
      _ = Bq ^ (k - 1) := by simp
  have hinv_a := norm_inv_qPochhammer_le hq haq (N.val ⟨k - 1, by omega⟩ + r)
  have hinv_q := norm_inv_qPochhammer_le hq hqinf (N.val ⟨k - 1, by omega⟩ - r)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_pow, norm_pow]
  calc _ ≤ ‖q‖ ^ ((∑ i : Fin k, N.val i ^ 2) - ∑ i ∈ Finset.univ.filter (·.val < j), N.val i) *
          ‖a‖ ^ (∑ i : Fin k, N.val i) * Bq ^ (k - 1) * (‖α r‖ * (Ba * Bq)) := by gcongr
    _ = _ := by
        rw [← show Bq ^ (k - 1) * Bq = Bq ^ k by rw [← pow_succ, Nat.sub_add_cancel hk]]; ring

/-- Summability of the antitone-chain $k$-fold Bailey lattice series. -/
theorem summable_bailey_lattice_chain {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k)
    {a q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * (‖a‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2 - j * r))) :
    Summable fun N : {N : Fin k → ℕ // Antitone N} ↦
      q ^ ((∑ i : Fin k, N.val i ^ 2) - ∑ i ∈ Finset.univ.filter (·.val < j), N.val i) *
        a ^ (∑ i : Fin k, N.val i) /
        (∏ i : Fin (k - 1),
          qPochhammer q q (N.val ⟨i.val, by omega⟩ - N.val ⟨i.val + 1, by omega⟩)) *
        β (N.val ⟨k - 1, by omega⟩) :=
  (summable_norm_latticeChainTerm hk hj hpair hq (qPochhammerInf_mul_ne_zero hq ha) hα).of_norm

/-- Summability of the unconstrained-increment $k$-fold Bailey lattice series. -/
theorem summable_bailey_lattice {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k)
    {a q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * (‖a‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2 - j * r))) :
    Summable fun d : Fin k → ℕ ↦
      q ^ ((∑ i : Fin k, suffixSum d i ^ 2) -
          ∑ i ∈ Finset.univ.filter (·.val < j), suffixSum d i) *
        a ^ (∑ i : Fin k, suffixSum d i) /
        (∏ i : Fin (k - 1), qPochhammer q q (d ⟨i.val, by omega⟩)) *
        β (d ⟨k - 1, by omega⟩) :=
  ((baileyChainEquiv k).summable_iff.mpr (summable_bailey_lattice_chain hk hj hpair hq ha hα)).congr
    fun d ↦ by
      simp only [Function.comp_apply, baileyChainEquiv_apply, suffixSum_sub_succ,
        suffixSum_last hk]

private lemma chain_peel_step {m j : ℕ} (hj : j ≤ m + 1)
    {a q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1)
    (haq : qPochhammerInf (a * q) q ≠ 0)
    (hα : Summable fun r : ℕ ↦
      ‖α r‖ * (‖a‖ ^ ((m + 2) * r) * ‖q‖ ^ ((m + 2) * r ^ 2 - j * r))) :
    (∑' N : {N : Fin (m + 2) → ℕ // Antitone N},
        latticeChainTerm (by omega : 1 ≤ m + 2) j a q β N) =
      ∑' M : {M : Fin (m + 1) → ℕ // Antitone M},
        latticeChainTerm (by omega : 1 ≤ m + 1) j a q (weakBaileyStepBeta a q β) M := by
  have hsum := summable_norm_latticeChainTerm (k := m + 2) (by omega) (by omega) hpair hq haq hα
  let e : (Σ M : {M : Fin (m + 1) → ℕ // Antitone M}, Fin (M.val (Fin.last m) + 1)) ≃
      {N : Fin (m + 2) → ℕ // Antitone N} :=
    { toFun := fun ⟨M, s⟩ ↦ ⟨Fin.snoc M.val s.val, fun i₁ i₂ h ↦ by
        revert h; refine Fin.lastCases (fun h ↦ ?_) (fun i₂' h ↦ ?_) i₂
        · revert h; refine Fin.lastCases (fun _ ↦ le_rfl) (fun i₁' _ ↦ ?_) i₁
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact (Nat.lt_succ_iff.mp s.isLt).trans (M.property (Fin.le_last i₁'))
        · revert h; refine Fin.lastCases (fun h' ↦ ?_) (fun i₁' h' ↦ ?_) i₁
          · exfalso; have := Fin.le_def.mp h'; simp at this; omega
          · simp only [Fin.snoc_castSucc]; exact M.property (Fin.castSucc_le_castSucc_iff.mp h')⟩
      invFun := fun N ↦ ⟨⟨Fin.init N.val, fun _ _ h ↦ N.property
          (Fin.castSucc_le_castSucc_iff.mpr h)⟩,
        ⟨N.val (Fin.last (m + 1)), Nat.lt_succ_of_le (N.property (Fin.le_last _))⟩⟩
      left_inv := fun ⟨M, s⟩ ↦ by
        have hinit : Fin.init (Fin.snoc (α := fun _ ↦ ℕ) M.val s.val) = M.val := by simp
        exact Sigma.ext (Subtype.ext hinit)
          ((Fin.heq_ext_iff (by dsimp only; rw [hinit])).mpr (by simp))
      right_inv := fun N ↦ Subtype.ext (Fin.snoc_init_self N.val) }
  have hsum_e : Summable fun p ↦ latticeChainTerm (by omega : 1 ≤ m + 2) j a q β (e p) :=
    e.summable_iff.mpr hsum.of_norm
  rw [← e.tsum_eq, hsum_e.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  refine tsum_congr fun M ↦ ?_
  rw [tsum_fintype, latticeChainTerm, weakBaileyStepBeta_def, Finset.mul_sum]; symm
  rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [latticeChainTerm, e, Equiv.coe_fn_mk]
  have hsum_sq : (∑ i : Fin (m + 2), Fin.snoc M.val s.val i ^ 2) =
      (∑ i : Fin (m + 1), M.val i ^ 2) + s.val ^ 2 := by rw [Fin.sum_univ_castSucc]; simp
  have hsum_lin : (∑ i : Fin (m + 2), Fin.snoc M.val s.val i) =
      (∑ i : Fin (m + 1), M.val i) + s.val := by rw [Fin.sum_univ_castSucc]; simp
  have hsum_flt :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) ↦ i.val < j), Fin.snoc M.val s.val i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.val < j), M.val i := by
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
    simp [show ¬ (m + 1 < j) by omega]
  have hprod : (∏ i : Fin (m + 2 - 1),
      qPochhammer q q (Fin.snoc (α := fun _ ↦ ℕ) M.val s.val ⟨i.val, by omega⟩ -
        Fin.snoc (α := fun _ ↦ ℕ) M.val s.val ⟨i.val + 1, by omega⟩)) =
      (∏ i : Fin (m + 1 - 1),
        qPochhammer q q (M.val ⟨i.val, by omega⟩ - M.val ⟨i.val + 1, by omega⟩)) *
        qPochhammer q q (M.val (Fin.last m) - s.val) := by
    refine (Fin.prod_univ_castSucc _).trans (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ ↦ ?_) ?_)
    · change qPochhammer q q
        (Fin.snoc (α := fun _ ↦ ℕ) M.val s.val (Fin.castSucc ⟨i.val, by omega⟩) -
          Fin.snoc (α := fun _ ↦ ℕ) M.val s.val (Fin.castSucc ⟨i.val + 1, by omega⟩)) = _
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    · change qPochhammer q q
        (Fin.snoc (α := fun _ ↦ ℕ) M.val s.val (Fin.castSucc (Fin.last m)) -
          Fin.snoc (α := fun _ ↦ ℕ) M.val s.val (Fin.last (m + 1))) = _
      rw [Fin.snoc_castSucc, Fin.snoc_last]
  have hflt_le : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.val < j), M.val i) ≤
      ∑ i : Fin (m + 1), M.val i ^ 2 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans
      (Finset.sum_le_sum fun _ _ ↦ by nlinarith)
  rw [hsum_sq, hsum_lin, hsum_flt, hprod,
    show (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl, Fin.snoc_last,
    Nat.sub_add_comm hflt_le, pow_add q, pow_add a]; ring

private lemma tsum_bailey_lattice_chain_zero_j {k : ℕ} (hk : 1 ≤ k) {a q : 𝕜} {α β : ℕ → 𝕜}
    (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1) (haq : qPochhammerInf (a * q) q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * (‖a‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2))) :
    (∑' N : {N : Fin k → ℕ // Antitone N}, latticeChainTerm hk 0 a q β N) =
      (qPochhammerInf (a * q) q)⁻¹ * ∑' r : ℕ, a ^ (k * r) * q ^ (k * r ^ 2) * α r := by
  induction k generalizing α β with
  | zero => omega
  | succ m ih => cases m with
    | zero =>
      let e1 : ℕ ≃ {N : Fin 1 → ℕ // Antitone N} :=
        { toFun := fun n ↦ ⟨fun _ ↦ n, fun _ _ _ ↦ le_rfl⟩, invFun := fun N ↦ N.val 0,
          left_inv := fun _ ↦ rfl,
          right_inv := fun N ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]) }
      rw [← e1.tsum_eq, tsum_congr (fun n ↦ by simp [latticeChainTerm, e1, mul_comm] :
          ∀ n, latticeChainTerm (by omega : 1 ≤ 1) 0 a q β (e1 n) = a ^ n * q ^ (n ^ 2) * β n),
        tsum_weak_bailey_lemma hpair hq haq (hα.congr fun r ↦ by
          rw [show (0 + 1) * r = r by omega, show (0 + 1) * r ^ 2 = r ^ 2 by omega]; ring)]
      congr 1; exact tsum_congr fun r ↦ by simp
    | succ m =>
      have hpair' := hpair.weakBaileyStep (qPochhammer_self_ne_zero_of_norm_lt_one hq)
        (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq haq)
      have hα' : Summable fun r : ℕ ↦
          ‖weakBaileyStepAlpha a q α r‖ * (‖a‖ ^ ((m + 1) * r) * ‖q‖ ^ ((m + 1) * r ^ 2)) :=
        hα.congr fun r ↦ by
          rw [weakBaileyStepAlpha_def, norm_mul, norm_mul, norm_pow, norm_pow,
            show (m + 2) * r = r + (m + 1) * r by ring,
            show (m + 2) * r ^ 2 = r ^ 2 + (m + 1) * r ^ 2 by ring, pow_add ‖a‖, pow_add ‖q‖]; ring
      rw [chain_peel_step (m := m) (j := 0) (by omega) hpair hq haq
        (by simpa only [zero_mul, Nat.sub_zero] using hα), ih (by omega) hpair' hα']
      congr 1; exact tsum_congr fun r ↦ by
        rw [weakBaileyStepAlpha_def, show (m + 2) * r = (m + 1) * r + r by ring,
          show (m + 2) * r ^ 2 = (m + 1) * r ^ 2 + r ^ 2 by ring, pow_add a, pow_add q]; ring

private lemma tsum_bailey_lattice_chain_diag {k : ℕ} (hk : 1 ≤ k) {a q : 𝕜} {α β : ℕ → 𝕜}
    (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : qPochhammerInf a q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * (‖a‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2 - k * r))) :
    (∑' N : {N : Fin k → ℕ // Antitone N}, latticeChainTerm hk k a q β N) =
      (qPochhammerInf (a * q) q)⁻¹ *
        ∑' r : ℕ, a ^ (k * r) * q ^ (k * r ^ 2 - k * r) *
          ((1 - a ^ (k + 1) * q ^ (2 * r * (k + 1))) / (1 - a * q ^ (2 * r))) * α r := by
  have h1a : 1 - a ≠ 0 := by simpa using one_sub_mul_pow_ne_zero_of_inf hq ha 0
  have hshift := hpair.shiftParam hq0 (qPochhammer_self_ne_zero_of_norm_lt_one hq)
    (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq ha)
  have hdiv_pow : ∀ r : ℕ, (a / q) ^ (k * r) * q ^ (k * r ^ 2) =
      a ^ (k * r) * q ^ (k * r ^ 2 - k * r) := fun r ↦ by
    have hqpow : q ^ (k * r ^ 2 - k * r) * q ^ (k * r) = q ^ (k * r ^ 2) := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.mul_le_mul_left k (by nlinarith))]
    rw [div_pow, ← hqpow]; field_simp [pow_ne_zero (k * r) hq0]
  set C : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) *
    ((1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) / ‖qPochhammerInf a q‖)
  let u : ℕ → 𝕜 := fun r ↦ a ^ (k * r) * q ^ (k * r ^ 2 - k * r) * α r / (1 - a * q ^ (2 * r))
  let v : ℕ → 𝕜 := fun r ↦ a ^ (k * (r + 1)) * q ^ (k * (r + 1) ^ 2 - k * (r + 1)) *
    (a * q ^ (2 * r) * α r) / (1 - a * q ^ (2 * r))
  have hv_eq : ∀ r : ℕ, v r = a ^ (k * r) * q ^ (k * r ^ 2 - k * r) *
      (a ^ (k + 1) * q ^ (2 * r * (k + 1))) * α r / (1 - a * q ^ (2 * r)) := fun r ↦ by
    dsimp only [v]
    have hle1 : k * r ≤ k * r ^ 2 := Nat.mul_le_mul_left k (by nlinarith)
    have hle2 : k * (r + 1) ≤ k * (r + 1) ^ 2 := Nat.mul_le_mul_left k (by nlinarith)
    have ha_eq : a ^ (k * (r + 1)) * a = a ^ (k * r) * a ^ (k + 1) := by
      rw [← pow_succ, show k * (r + 1) + 1 = k * r + (k + 1) by ring, pow_add]
    have hq_eq : q ^ (k * (r + 1) ^ 2 - k * (r + 1)) * q ^ (2 * r) =
        q ^ (k * r ^ 2 - k * r) * q ^ (2 * r * (k + 1)) := by
      rw [← pow_add, show k * (r + 1) ^ 2 - k * (r + 1) + 2 * r =
        (k * r ^ 2 - k * r) + 2 * r * (k + 1) by zify [hle1, hle2]; ring, pow_add]
    calc _ = (a ^ (k * (r + 1)) * a) * (q ^ (k * (r + 1) ^ 2 - k * (r + 1)) * q ^ (2 * r)) * α r /
            (1 - a * q ^ (2 * r)) := by ring
      _ = _ := by rw [ha_eq, hq_eq]; ring
  have hu_sum : Summable fun r ↦ ‖u r‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ by
      dsimp only [u]; rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      have hb := norm_inv_one_sub_mul_pow_le hq ha (2 * r)
      calc _ ≤ ‖a‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2 - k * r) * ‖α r‖ * C := by gcongr
        _ = _ := by ring) (hα.mul_left C)
  have hv_sum : Summable fun r ↦ ‖v r‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ by
      rw [hv_eq r, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
        norm_pow, norm_pow, norm_pow]
      have hb := norm_inv_one_sub_mul_pow_le hq ha (2 * r)
      have hq1 : ‖q‖ ^ (2 * r * (k + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      calc _ ≤ ‖a‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2 - k * r) * (‖a‖ ^ (k + 1) * 1) * ‖α r‖ * C := by
            gcongr
        _ = _ := by ring) (hα.mul_left (C * ‖a‖ ^ (k + 1)))
  have hα_shift : Summable fun r : ℕ ↦
      ‖baileyShiftAlpha a q α r‖ * (‖a / q‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2)) := by
    refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun r ↦ ?_) (((hu_sum.comp_injective Nat.succ_injective).add hv_sum).mul_left ‖1 - a‖))
    have hdiv_norm : ‖a / q‖ ^ (k * (r + 1)) * ‖q‖ ^ (k * (r + 1) ^ 2) =
        ‖a‖ ^ (k * (r + 1)) * ‖q‖ ^ (k * (r + 1) ^ 2 - k * (r + 1)) := by
      simpa only [norm_mul, norm_pow] using congrArg norm (hdiv_pow (r + 1))
    rw [hdiv_norm, baileyShiftAlpha_succ, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (norm_sub_le _ _)
      (by positivity)).trans_eq ?_) (norm_nonneg _)
    rw [add_mul]; congr 1
    · dsimp only [Function.comp_apply, u]
      rw [show r.succ = r + 1 from rfl, show 2 * (r + 1) = 2 * r + 2 by omega]
      simp only [norm_div, norm_mul, norm_pow]; ring
    · dsimp only [v]; simp only [norm_div, norm_mul, norm_pow]; ring
  rw [tsum_congr (latticeChainTerm_shift_param hk hq0 β),
    tsum_bailey_lattice_chain_zero_j hk hshift hq (by rwa [div_mul_cancel₀ _ hq0]) hα_shift,
    div_mul_cancel₀ _ hq0]
  have htsum_eq : (∑' r : ℕ, (a / q) ^ (k * r) * q ^ (k * r ^ 2) * baileyShiftAlpha a q α r) =
      (1 - a) * ∑' r : ℕ, (u r - v r) := by
    have hterm_eq : ∀ r : ℕ, (a / q) ^ (k * (r + 1)) * q ^ (k * (r + 1) ^ 2) *
        baileyShiftAlpha a q α (r + 1) = (1 - a) * (u (r + 1) - v r) := fun r ↦ by
      rw [hdiv_pow (r + 1), baileyShiftAlpha_succ]; dsimp only [u, v]
      rw [show 2 * (r + 1) = 2 * r + 2 by omega]; ring
    have hsum_lhs : Summable fun r : ℕ ↦
        (a / q) ^ (k * r) * q ^ (k * r ^ 2) * baileyShiftAlpha a q α r :=
      Summable.of_norm_bounded hα_shift fun r ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_comm]
    rw [hsum_lhs.tsum_eq_zero_add, tsum_congr hterm_eq, tsum_mul_left,
      ((summable_nat_add_iff 1).mpr hu_sum.of_norm).tsum_sub hv_sum.of_norm,
      hu_sum.of_norm.tsum_sub hv_sum.of_norm, hu_sum.of_norm.tsum_eq_zero_add]
    have hu0 : (1 - a) * u 0 = (a / q) ^ (k * 0) * q ^ (k * 0 ^ 2) * baileyShiftAlpha a q α 0 := by
      dsimp only [u]; simp only [mul_zero, zero_pow two_ne_zero, Nat.sub_self, pow_zero, one_mul,
        mul_one, baileyShiftAlpha_zero]; field_simp [h1a]
    rw [← hu0]; ring
  rw [htsum_eq, TauCeti.qPochhammerInf_eq_mul_shift hq a, mul_inv,
    show ((1 - a)⁻¹ * (qPochhammerInf (a * q) q)⁻¹) * ((1 - a) * ∑' r : ℕ, (u r - v r)) =
      ((1 - a)⁻¹ * (1 - a)) * ((qPochhammerInf (a * q) q)⁻¹ * ∑' r : ℕ, (u r - v r)) by ring,
    inv_mul_cancel₀ h1a, one_mul]
  congr 1; exact tsum_congr fun r ↦ by rw [hv_eq r]; dsimp only [u]; ring

/-- The Agarwal--Andrews--Bressoud $k$-fold Bailey lattice theorem in antitone-chain form. -/
theorem tsum_bailey_lattice_chain {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k)
    {a q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * (‖a‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2 - j * r))) :
    (∑' N : {N : Fin k → ℕ // Antitone N},
        q ^ ((∑ i : Fin k, N.val i ^ 2) - ∑ i ∈ Finset.univ.filter (·.val < j), N.val i) *
          a ^ (∑ i : Fin k, N.val i) /
          (∏ i : Fin (k - 1),
            qPochhammer q q (N.val ⟨i.val, by omega⟩ - N.val ⟨i.val + 1, by omega⟩)) *
          β (N.val ⟨k - 1, by omega⟩)) =
      (qPochhammerInf (a * q) q)⁻¹ *
        ∑' r : ℕ, a ^ (k * r) * q ^ (k * r ^ 2 - j * r) *
          ((1 - a ^ (j + 1) * q ^ (2 * r * (j + 1))) / (1 - a * q ^ (2 * r))) * α r := by
  change (∑' N : {N : Fin k → ℕ // Antitone N}, latticeChainTerm hk j a q β N) = _
  induction k generalizing α β with
  | zero => omega
  | succ m ih =>
    by_cases hjm : j = m + 1
    · subst hjm; rcases eq_or_ne q 0 with rfl | hq0
      · exact tsum_bailey_lattice_chain_diag_zero_q hk hpair ha
      · exact tsum_bailey_lattice_chain_diag hk hpair hq hq0 ha hα
    · cases m with
      | zero =>
        obtain rfl : j = 0 := by omega
        rw [tsum_bailey_lattice_chain_zero_j hk hpair hq (qPochhammerInf_mul_ne_zero hq ha)
          (by simpa only [zero_mul, Nat.sub_zero] using hα)]
        congr 1; exact tsum_congr fun r ↦ by
          simp only [zero_mul, Nat.sub_zero, zero_add, pow_one, mul_one,
            div_self (one_sub_mul_pow_ne_zero_of_inf hq ha (2 * r))]
      | succ m =>
        have haq := qPochhammerInf_mul_ne_zero hq ha
        have hpair' := hpair.weakBaileyStep (qPochhammer_self_ne_zero_of_norm_lt_one hq)
          (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq haq)
        have hsub_add : ∀ r : ℕ, (m + 2) * r ^ 2 - j * r = r ^ 2 + ((m + 1) * r ^ 2 - j * r) :=
          fun r ↦ by
            have hjle := (Nat.mul_le_mul_right r (by omega : j ≤ m + 1)).trans
              (Nat.mul_le_mul_left (m + 1) (by nlinarith : r ≤ r ^ 2))
            have : (m + 2) * r ^ 2 = r ^ 2 + (m + 1) * r ^ 2 := by ring
            omega
        have hα' : Summable fun r : ℕ ↦ ‖weakBaileyStepAlpha a q α r‖ *
            (‖a‖ ^ ((m + 1) * r) * ‖q‖ ^ ((m + 1) * r ^ 2 - j * r)) :=
          hα.congr fun r ↦ by
            rw [weakBaileyStepAlpha_def, norm_mul, norm_mul, norm_pow, norm_pow,
              show (m + 2) * r = r + (m + 1) * r by ring, hsub_add r, pow_add ‖a‖, pow_add ‖q‖]
            ring
        rw [chain_peel_step (m := m) (j := j) (by omega) hpair hq haq hα,
          ih (by omega) (by omega) hpair' hα']
        congr 1; exact tsum_congr fun r ↦ by
          rw [weakBaileyStepAlpha_def, show (m + 2) * r = (m + 1) * r + r by ring, hsub_add r,
            pow_add a, pow_add q]; ring

/-- The Agarwal--Andrews--Bressoud $k$-fold Bailey lattice theorem over increments `Fin k → ℕ`. -/
theorem tsum_bailey_lattice {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k)
    {a q : 𝕜} {α β : ℕ → 𝕜} (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * (‖a‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2 - j * r))) :
    (∑' d : Fin k → ℕ,
        q ^ ((∑ i : Fin k, suffixSum d i ^ 2) -
            ∑ i ∈ Finset.univ.filter (·.val < j), suffixSum d i) *
          a ^ (∑ i : Fin k, suffixSum d i) /
          (∏ i : Fin (k - 1), qPochhammer q q (d ⟨i.val, by omega⟩)) *
          β (d ⟨k - 1, by omega⟩)) =
      (qPochhammerInf (a * q) q)⁻¹ *
        ∑' r : ℕ, a ^ (k * r) * q ^ (k * r ^ 2 - j * r) *
          ((1 - a ^ (j + 1) * q ^ (2 * r * (j + 1))) / (1 - a * q ^ (2 * r))) * α r := by
  rw [← tsum_bailey_lattice_chain hk hj hpair hq ha hα, ← (baileyChainEquiv k).tsum_eq]
  exact tsum_congr fun d ↦ by
    simp only [baileyChainEquiv_apply, suffixSum_sub_succ, suffixSum_last hk]

end BaileyLattice

section Witnesses

/-- Concrete non-vacuity witness for `QCalculus.tsum_bailey_lattice` on `ℝ` ($k = 2$, $j = 1$). -/
theorem tsum_bailey_lattice_unit_witness :
    (∑' d : Fin 2 → ℕ,
        (1 / 2 : ℝ) ^ ((∑ i : Fin 2, suffixSum d i ^ 2) -
            ∑ i ∈ Finset.univ.filter (·.val < 1), suffixSum d i) *
          (1 / 4 : ℝ) ^ (∑ i : Fin 2, suffixSum d i) /
          (∏ i : Fin 1, qPochhammer (1 / 2 : ℝ) (1 / 2) (d ⟨i.val, by omega⟩)) *
          unitBaileyBeta (1 / 4 : ℝ) (1 / 2) (d ⟨1, by omega⟩)) =
      (qPochhammerInf (1 / 8 : ℝ) (1 / 2))⁻¹ * (5 / 4 : ℝ) ∧
      (qPochhammerInf (1 / 8 : ℝ) (1 / 2))⁻¹ * (5 / 4 : ℝ) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h := tsum_bailey_lattice (k := 2) (j := 1) (by omega) (by omega)
    (isBaileyPair_unit (1 / 4 : ℝ) (1 / 2)) hq
    (qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))
    (summable_of_ne_finset_zero (s := {0}) fun r hr ↦ by
      simp [unitBaileyAlpha_def, Finset.mem_singleton.not.mp hr])
  refine ⟨h.trans ?_, mul_ne_zero
    (inv_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))) (by norm_num)⟩
  rw [tsum_eq_single 0 fun _ hr ↦ by simp [unitBaileyAlpha_def, hr], unitBaileyAlpha_zero]; norm_num

/-- Concrete non-vacuity witness for `QCalculus.tsum_bailey_s2_one_neg` on `ℝ` ($q = 1 / 2$). -/
theorem tsum_bailey_s2_one_neg_unit_witness :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n ^ 2) * qPochhammer (1 / 2 : ℝ) (1 / 4) n *
        unitBaileyBeta (1 : ℝ) (1 / 4) n) =
      qPochhammerInf (1 / 2 : ℝ) (1 / 4) / qPochhammerInf (1 / 4 : ℝ) (1 / 4) ∧
      qPochhammerInf (1 / 2 : ℝ) (1 / 4) / qPochhammerInf (1 / 4 : ℝ) (1 / 4) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hq2 : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have hsq : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  have h := tsum_bailey_s2_one_neg (q := (1 / 2 : ℝ))
    (hsq.symm ▸ isBaileyPair_unit (1 : ℝ) (1 / 4)) hq
    (summable_of_ne_finset_zero (s := {0}) fun r hr ↦ by
      simp [unitBaileyAlpha_def, Finset.mem_singleton.not.mp hr])
  rw [hsq] at h
  refine ⟨h.trans ?_, div_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq)
    (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)⟩
  rw [tsum_eq_single 0 fun _ hr ↦ by simp [unitBaileyAlpha_def, hr], unitBaileyAlpha_zero]; norm_num
end Witnesses
end QCalculus
