module

public import PaperLib.Statistics.Asymptotic.UStatistic
public import PaperLib.Statistics.Asymptotic.UStatisticMoment
public import PaperLib.Statistics.Resampling.Jackknife

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Jackknife Theory and Pseudo-Value Asymptotics for $U$-Statistics

This module develops the finite-sample Quenouille–Tukey delete-one jackknife identities and the
asymptotic pseudo-value projection and variance-consistency theory for Hoeffding's complete ordered
$U$-statistics (`ProbabilityTheory.orderedUStatistic`) and empirical increasing-tuple $U$-statistics
(`ProbabilityTheory.empiricalUStat`), including leave-one-out recurrence and pseudo-value
decomposition, Quenouille–Tukey replicate-mean/bias/pseudo-value-average identities, Hoeffding's
sharp $(r + 1) / n$ variance bound via Efron–Stein, the $O(n^{-1})$ mean-square Hájek projection
remainder bound, the $L^1$ and in-probability weak law of large numbers on product spaces, Arvesen's
(1969) jackknife second-moment consistency, the $o_p(n^{1/2})$ maximal pseudo-value bound, and
concrete degree-$2$ witnesses for `ProbabilityTheory.rademacherPairProd` on
$\mathrm{Fin}\,3 \to \mathbb{R}$.

## Main declarations

- `ProbabilityTheory.orderedUStatistic_finSucc_eq_jackknifeReplicate_add`,
  `ProbabilityTheory.jackknifePseudoValue_orderedUStatistic_eq`,
  `ProbabilityTheory.jackknifeMean_orderedUStatistic`,
  `ProbabilityTheory.jackknifeBias_orderedUStatistic`,
  `ProbabilityTheory.jackknifeBiasCorrected_orderedUStatistic`,
  `ProbabilityTheory.avg_jackknifePseudoValue_orderedUStatistic`,
  `ProbabilityTheory.jackknifeMean_empiricalUStat`,
  `ProbabilityTheory.jackknifeBias_empiricalUStat`,
  `ProbabilityTheory.jackknifeBiasCorrected_empiricalUStat`,
  `ProbabilityTheory.avg_jackknifePseudoValue_empiricalUStat`: leave-one-out decomposition and
  Quenouille–Tukey identities for `orderedUStatistic` and `empiricalUStat`.
- `ProbabilityTheory.variance_orderedUStatistic_pi_le_mul_div`,
  `ProbabilityTheory.uStatJackknifeRem`, `ProbabilityTheory.uStatJackknifeRem_def`,
  `ProbabilityTheory.uStatJackknifeRem_eq_sub`,
  `ProbabilityTheory.integral_uStatJackknifeRem_sq_le`: sharp $m / n$ $U$-statistic variance bound,
  jackknife pseudo-value projection remainder, leave-one-out decomposition, and explicit $O(n^{-1})$
  $L^2$ remainder bound.
- `ProbabilityTheory.tendsto_integral_avg_uStatJackknifeRem_sq`,
  `ProbabilityTheory.tendsto_measureReal_exists_abs_uStatJackknifeRem_ge_sqrt`,
  `ProbabilityTheory.tendsto_integral_abs_avg_sub_pi`,
  `ProbabilityTheory.tendsto_measureReal_abs_avg_sub_ge_pi`,
  `ProbabilityTheory.tendsto_integral_abs_avg_jackknifePseudoValue_sub_sq`,
  `ProbabilityTheory.tendsto_measureReal_abs_avg_jackknifePseudoValue_sub_sq_ge`,
  `ProbabilityTheory.tendsto_measureReal_exists_abs_jackknifePseudoValue_sub_ge_sqrt`: remainder
  convergence, $L^1$ weak law of large numbers, Arvesen's jackknife second-moment consistency, and
  maximal pseudo-value bound.
- `ProbabilityTheory.jackknifeMean_orderedUStatistic_rademacherPairProd`,
  `ProbabilityTheory.jackknifePseudoValue_orderedUStatistic_rademacherPairProd`: concrete degree-$2$
  witnesses for `rademacherPairProd` on $\mathrm{Fin}\,3 \to \mathbb{R}$.

## References

* Anjana S, Sudheesh Kattumannil, *Jackknife empirical likelihood ratio test for log symmetric
  distribution using probability weighted moments*, arXiv:2410.04082 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Leave-One-Out Decomposition and Quenouille–Tukey Jackknife Identities -/

section QuenouilleTukey

private lemma card_filter_notMem_image {m n : ℕ} (e : Fin m ↪ Fin (n + 1)) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦ i ∉ Finset.univ.image e).card = n + 1 - m := by
  classical
  have hcard : (Finset.univ.image e).card = m := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  rw [show (Finset.univ.filter fun i : Fin (n + 1) ↦ i ∉ Finset.univ.image e) =
      Finset.univ \ Finset.univ.image e by ext i; simp,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]

private lemma sum_notMem_image_eq_sum_removeNth {m n : ℕ} {α : Type*}
    (h : (Fin m → α) → ℝ) (x : Fin (n + 1) → α) (i : Fin (n + 1)) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin m ↪ Fin (n + 1) ↦ i ∉ Finset.univ.image e),
        h (x ∘ e) =
      ∑ e' : Fin m ↪ Fin n, h ((i.removeNth x) ∘ e') := by
  classical
  symm
  refine Finset.sum_bij (fun (e' : Fin m ↪ Fin n) _ ↦ e'.trans i.succAboveEmb) ?_ ?_ ?_ ?_
  · intro e' _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_image]
    rintro ⟨k, _, hk⟩
    exact Fin.succAbove_ne i (e' k) hk
  · intro e₁ _ e₂ _ h12
    exact DFunLike.ext _ _ fun k ↦ i.succAboveEmb.injective (DFunLike.congr_fun h12 k)
  · intro e he
    rw [Finset.mem_filter] at he
    have hex : ∀ k : Fin m, ∃ j : Fin n, i.succAbove j = e k := fun k ↦
      Fin.exists_succAbove_eq fun hk ↦ he.2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    let f : Fin m → Fin n := fun k ↦ Classical.choose (hex k)
    have hf : ∀ k : Fin m, i.succAbove (f k) = e k := fun k ↦ Classical.choose_spec (hex k)
    refine ⟨⟨f, fun k₁ k₂ hk ↦ e.injective (by rw [← hf k₁, ← hf k₂, hk])⟩,
      Finset.mem_univ _, DFunLike.ext _ _ fun k ↦ hf k⟩
  · intro e' _; congr 1

private def consSuccAboveEmb {r n : ℕ} (i : Fin (n + 1)) (e' : Fin r ↪ Fin n) :
    Fin (r + 1) ↪ Fin (n + 1) where
  toFun := Fin.cases i (fun j ↦ i.succAbove (e' j))
  inj' a b hab := by
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Fin.cases_zero, Fin.cases_succ] at hab
        exact absurd hab.symm (Fin.succAbove_ne i (e' j))
    | succ j₁ =>
      induction b using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero, Fin.cases_succ] at hab
        exact absurd hab (Fin.succAbove_ne i (e' j₁))
      | succ j₂ =>
        simp only [Fin.cases_succ] at hab
        exact congrArg Fin.succ (e'.injective (i.succAboveEmb.injective hab))

private lemma sum_eval_zero_eq_sum_cons_removeNth {r n : ℕ} {α : Type*}
    (h : (Fin (r + 1) → α) → ℝ) (x : Fin (n + 1) → α) (i : Fin (n + 1)) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin (r + 1) ↪ Fin (n + 1) ↦ e 0 = i), h (x ∘ e) =
      ∑ e' : Fin r ↪ Fin n, h (Fin.cons (x i) ((i.removeNth x) ∘ e')) := by
  classical
  symm
  refine Finset.sum_bij (fun (e' : Fin r ↪ Fin n) _ ↦ consSuccAboveEmb i e') ?_ ?_ ?_ ?_
  · intro e' _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · intro e₁ _ e₂ _ h12
    exact DFunLike.ext _ _ fun j ↦ i.succAboveEmb.injective (DFunLike.congr_fun h12 j.succ)
  · intro e he
    rw [Finset.mem_filter] at he
    have hex : ∀ j : Fin r, ∃ u : Fin n, i.succAbove u = e j.succ := fun j ↦
      Fin.exists_succAbove_eq fun hj ↦ Fin.succ_ne_zero j (e.injective (hj.trans he.2.symm))
    let f : Fin r → Fin n := fun j ↦ Classical.choose (hex j)
    have hf : ∀ j : Fin r, i.succAbove (f j) = e j.succ := fun j ↦ Classical.choose_spec (hex j)
    refine ⟨⟨f, fun j₁ j₂ hj ↦
      Fin.succ_injective _ (e.injective (by rw [← hf j₁, ← hf j₂, hj]))⟩,
      Finset.mem_univ _, DFunLike.ext _ _ fun k ↦ Fin.cases he.2.symm hf k⟩
  · intro e' _; exact congrArg h (funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k)

private lemma sum_eval_eq_sum_eval_zero {r n : ℕ} {α : Type*}
    {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (x : Fin (n + 1) → α) (i : Fin (n + 1)) (k : Fin (r + 1)) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin (r + 1) ↪ Fin (n + 1) ↦ e k = i), h (x ∘ e) =
      ∑ e ∈ Finset.univ.filter (fun e : Fin (r + 1) ↪ Fin (n + 1) ↦ e 0 = i), h (x ∘ e) := by
  classical
  let τ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 k
  refine Finset.sum_bij (fun e _ ↦ τ.toEmbedding.trans e) ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨Finset.mem_univ _, by change e (τ 0) = i; rw [Equiv.swap_apply_left, he.2]⟩
  · intro e₁ _ e₂ _ h12
    exact DFunLike.ext _ _ fun j ↦ by simpa [τ] using DFunLike.congr_fun h12 (τ j)
  · intro e he
    rw [Finset.mem_filter] at he
    refine ⟨τ.toEmbedding.trans e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      DFunLike.ext _ _ fun j ↦ by change e (τ (τ j)) = e j; simp [τ]⟩
    change e (τ k) = i; rw [Equiv.swap_apply_right, he.2]
  · intro e _; exact (hh_sym τ (x ∘ e)).symm

private lemma sum_mem_image_eq_mul_sum_cons_removeNth {r n : ℕ} {α : Type*}
    {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (x : Fin (n + 1) → α) (i : Fin (n + 1)) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin (r + 1) ↪ Fin (n + 1) ↦ i ∈ Finset.univ.image e),
        h (x ∘ e) =
      ((r + 1 : ℕ) : ℝ) *
        ∑ e' : Fin r ↪ Fin n, h (Fin.cons (x i) ((i.removeNth x) ∘ e')) := by
  classical
  have hbiU : Finset.univ.filter (fun e : Fin (r + 1) ↪ Fin (n + 1) ↦ i ∈ Finset.univ.image e) =
      Finset.univ.biUnion (fun k : Fin (r + 1) ↦
        Finset.univ.filter (fun e : Fin (r + 1) ↪ Fin (n + 1) ↦ e k = i)) := by ext e; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (r + 1))))
      (fun k : Fin (r + 1) ↦
        Finset.univ.filter (fun e : Fin (r + 1) ↪ Fin (n + 1) ↦ e k = i)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_filter] at he₁ he₂
    exact hne (e.injective (he₁.2.trans he₂.2.symm))
  rw [hbiU, Finset.sum_biUnion hdisj]
  simp_rw [sum_eval_eq_sum_eval_zero hh_sym x i, sum_eval_zero_eq_sum_cons_removeNth h x i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Leave-one-out recurrence for complete ordered $U$-statistics**: for $r + 1 \le n$, a
symmetric kernel $h : (\mathrm{Fin}\,(r + 1) \to \alpha) \to \mathbb{R}$, a sample
$x : \mathrm{Fin}\,(n + 1) \to \alpha$, and a coordinate $i \in \mathrm{Fin}\,(n + 1)$,
$(n + 1) U_{n + 1}(h; x)$ decomposes into $(n - r)$ times the $i$-th delete-one replicate plus
$(r + 1)$ times the degree-$r$ conditional $U$-statistic with $x_i$ fixed in the first slot. -/
theorem orderedUStatistic_finSucc_eq_jackknifeReplicate_add {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (x : Fin (n + 1) → α) (i : Fin (n + 1)) :
    ((n + 1 : ℕ) : ℝ) * orderedUStatistic h x =
      ((n - r : ℕ) : ℝ) * jackknifeReplicate (orderedUStatistic h) x i +
        ((r + 1 : ℕ) : ℝ) *
          orderedUStatistic (fun y : Fin r → α ↦ h (Fin.cons (x i) y)) (i.removeNth x) := by
  classical
  have hr_le : r ≤ n := le_trans (Nat.le_succ r) hrn
  have hdr_ne : ((n.descFactorial r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hr_le).ne'
  have hnr_ne : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hcard_n1 : Fintype.card (Fin (r + 1) ↪ Fin (n + 1)) = (n + 1) * n.descFactorial r := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.succ_descFactorial_succ]
  have hcard_n : Fintype.card (Fin (r + 1) ↪ Fin n) = (n - r) * n.descFactorial r := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_succ]
  have hcard_r : Fintype.card (Fin r ↪ Fin n) = n.descFactorial r := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hpart : (∑ e : Fin (r + 1) ↪ Fin (n + 1), h (x ∘ e)) =
      ∑ e' : Fin (r + 1) ↪ Fin n, h ((i.removeNth x) ∘ e') +
        ((r + 1 : ℕ) : ℝ) *
          ∑ e' : Fin r ↪ Fin n, h (Fin.cons (x i) ((i.removeNth x) ∘ e')) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun e : Fin (r + 1) ↪ Fin (n + 1) ↦ i ∉ Finset.univ.image e)]
    simp_rw [not_not]
    rw [sum_notMem_image_eq_sum_removeNth h x i,
      sum_mem_image_eq_mul_sum_cons_removeNth hh_sym x i]
  rw [orderedUStatistic_def, jackknifeReplicate_apply, orderedUStatistic_def,
    orderedUStatistic_def, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hcard_n1, hcard_n, hcard_r, hpart]
  push_cast
  field_simp [hn1_ne, hnr_ne, hdr_ne]

/-- **Leave-one-out conditional $U$-statistic decomposition of Tukey jackknife pseudo-values**: for
$r + 1 \le n$ and a symmetric kernel $h : (\mathrm{Fin}\,(r + 1) \to \alpha) \to \mathbb{R}$, the
$i$-th Tukey jackknife pseudo-value of `orderedUStatistic h` equals $(r + 1)$ times the degree-$r$
conditional $U$-statistic at $x_i$ minus $r$ times the $i$-th delete-one replicate. -/
theorem jackknifePseudoValue_orderedUStatistic_eq {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (x : Fin (n + 1) → α) (i : Fin (n + 1)) :
    jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i =
      ((r + 1 : ℕ) : ℝ) *
        orderedUStatistic (fun y : Fin r → α ↦ h (Fin.cons (x i) y)) (i.removeNth x) -
        (r : ℝ) * jackknifeReplicate (orderedUStatistic h) x i := by
  have hr_le : r ≤ n := le_trans (Nat.le_succ r) hrn
  rw [jackknifePseudoValue_def, smul_eq_mul, smul_eq_mul,
    orderedUStatistic_finSucc_eq_jackknifeReplicate_add hrn hh_sym x i, Nat.cast_sub hr_le]
  ring

/-- **Quenouille–Tukey jackknife replicate-mean identity for complete ordered $U$-statistics**: for
any (not necessarily symmetric) kernel $h : (\mathrm{Fin}\,(r + 1) \to \alpha) \to \mathbb{R}$ with
$r + 1 \le n$, the average of the $n + 1$ delete-one jackknife replicates of `orderedUStatistic h`
equals `orderedUStatistic h x`. -/
theorem jackknifeMean_orderedUStatistic {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} (h : (Fin (r + 1) → α) → ℝ) (x : Fin (n + 1) → α) :
    jackknifeMean (orderedUStatistic h) x = orderedUStatistic h x := by
  classical
  have hr_le : r ≤ n := le_trans (Nat.le_succ r) hrn
  have hdr_ne : ((n.descFactorial r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hr_le).ne'
  have hnr_ne : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hcard_n1 : Fintype.card (Fin (r + 1) ↪ Fin (n + 1)) = (n + 1) * n.descFactorial r := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.succ_descFactorial_succ]
  have hcard_n : Fintype.card (Fin (r + 1) ↪ Fin n) = (n - r) * n.descFactorial r := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_succ]
  have hdouble :
      (∑ i : Fin (n + 1), ∑ e' : Fin (r + 1) ↪ Fin n, h ((i.removeNth x) ∘ e')) =
        ((n - r : ℕ) : ℝ) * ∑ e : Fin (r + 1) ↪ Fin (n + 1), h (x ∘ e) := by
    simp_rw [← sum_notMem_image_eq_sum_removeNth h x, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ e : Fin (r + 1) ↪ Fin (n + 1),
        (∑ i : Fin (n + 1), if i ∉ Finset.univ.image e then h (x ∘ e) else 0) =
          ((n - r : ℕ) : ℝ) * h (x ∘ e) := fun e ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, card_filter_notMem_image e,
        show n + 1 - (r + 1) = n - r by omega, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
  rw [jackknifeMean_def, smul_eq_mul]
  simp_rw [jackknifeReplicate_apply, orderedUStatistic_def, smul_eq_mul, hcard_n, hcard_n1,
    ← Finset.mul_sum, hdouble]
  push_cast
  field_simp [hn1_ne, hnr_ne, hdr_ne]

/-- The Quenouille delete-one jackknife bias estimator of `orderedUStatistic h` vanishes identically
whenever $r + 1 \le n$. -/
theorem jackknifeBias_orderedUStatistic {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} (h : (Fin (r + 1) → α) → ℝ) (x : Fin (n + 1) → α) :
    jackknifeBias (orderedUStatistic h) (orderedUStatistic h) x = 0 := by
  rw [jackknifeBias_def, jackknifeMean_orderedUStatistic hrn h x, sub_self, smul_zero]

/-- The Quenouille bias-corrected jackknife estimator of `orderedUStatistic h` coincides with
`orderedUStatistic h x` whenever $r + 1 \le n$. -/
theorem jackknifeBiasCorrected_orderedUStatistic {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} (h : (Fin (r + 1) → α) → ℝ) (x : Fin (n + 1) → α) :
    jackknifeBiasCorrected (orderedUStatistic h) (orderedUStatistic h) x =
      orderedUStatistic h x := by
  rw [jackknifeBiasCorrected_eq_sub_jackknifeBias, jackknifeBias_orderedUStatistic hrn h x,
    sub_zero]

/-- The sample average of the Tukey jackknife pseudo-values of `orderedUStatistic h` equals
`orderedUStatistic h x` whenever $r + 1 \le n$. -/
theorem avg_jackknifePseudoValue_orderedUStatistic {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} (h : (Fin (r + 1) → α) → ℝ) (x : Fin (n + 1) → α) :
    ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 1),
        jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i =
      orderedUStatistic h x := by
  simpa only [smul_eq_mul, jackknifeBiasCorrected_orderedUStatistic hrn h x] using
    avg_jackknifePseudoValue_eq_jackknifeBiasCorrected
      (orderedUStatistic h) (orderedUStatistic h) x

/-- Quenouille–Tukey jackknife replicate-mean identity for `empiricalUStat (r + 1) h` under a
symmetric kernel $h$ with $r + 1 \le n$. -/
theorem jackknifeMean_empiricalUStat {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (x : Fin (n + 1) → α) :
    jackknifeMean (empiricalUStat (r + 1) h) x = empiricalUStat (r + 1) h x := by
  rw [show (empiricalUStat (r + 1) h : (Fin n → α) → ℝ) = orderedUStatistic h from
      funext (empiricalUStat_eq_orderedUStatistic hh_sym),
    empiricalUStat_eq_orderedUStatistic hh_sym x,
    jackknifeMean_orderedUStatistic hrn h x]

/-- The Quenouille delete-one jackknife bias estimator of `empiricalUStat (r + 1) h` vanishes
identically for a symmetric kernel $h$ with $r + 1 \le n$. -/
theorem jackknifeBias_empiricalUStat {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (x : Fin (n + 1) → α) :
    jackknifeBias (empiricalUStat (r + 1) h) (empiricalUStat (r + 1) h) x = 0 := by
  rw [jackknifeBias_def, jackknifeMean_empiricalUStat hrn hh_sym x, sub_self, smul_zero]

/-- The Quenouille bias-corrected jackknife estimator of `empiricalUStat (r + 1) h` coincides with
`empiricalUStat (r + 1) h x` for a symmetric kernel $h$ with $r + 1 \le n$. -/
theorem jackknifeBiasCorrected_empiricalUStat {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (x : Fin (n + 1) → α) :
    jackknifeBiasCorrected (empiricalUStat (r + 1) h) (empiricalUStat (r + 1) h) x =
      empiricalUStat (r + 1) h x := by
  rw [jackknifeBiasCorrected_eq_sub_jackknifeBias,
    jackknifeBias_empiricalUStat hrn hh_sym x, sub_zero]

/-- The sample average of the Tukey jackknife pseudo-values of `empiricalUStat (r + 1) h` equals
`empiricalUStat (r + 1) h x` for a symmetric kernel $h$ with $r + 1 \le n$. -/
theorem avg_jackknifePseudoValue_empiricalUStat {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (x : Fin (n + 1) → α) :
    ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 1),
        jackknifePseudoValue (empiricalUStat (r + 1) h) (empiricalUStat (r + 1) h) x i =
      empiricalUStat (r + 1) h x := by
  simpa only [smul_eq_mul, jackknifeBiasCorrected_empiricalUStat hrn hh_sym x] using
    avg_jackknifePseudoValue_eq_jackknifeBiasCorrected
      (empiricalUStat (r + 1) h) (empiricalUStat (r + 1) h) x

end QuenouilleTukey

/-! ### 2. First-Order Projection Approximation of Jackknife Pseudo-Values -/

section ProjectionRemainder

private lemma integral_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f ν₁ ν₂) {g : Ω₂ → ℝ} (hg : AEStronglyMeasurable g ν₂) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ :=
  (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)).symm.trans (hf.map_eq ▸ rfl)

private lemma measurePreserving_removeNth_pi {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : Fin (n + 1)) :
    MeasurePreserving (fun x : Fin (n + 1) → α ↦ i.removeNth x)
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) :=
  TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (n + 1) ↦ μ) i.succAboveEmb

private lemma measurable_orderedUStatistic {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {h : (Fin m → α) → ℝ} (hh : Measurable h) :
    Measurable (fun x : Fin n → α ↦ orderedUStatistic h x) := by
  simp only [orderedUStatistic_def, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
    hh.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)))

private lemma isSymmetricStatistic_orderedUStatistic {m n : ℕ} {α : Type*}
    (h : (Fin m → α) → ℝ) :
    IsSymmetricStatistic (fun x : Fin n → α ↦ orderedUStatistic h x) :=
  fun w σ ↦ orderedUStatistic_comp_equiv h w σ

private lemma sum_sq_jackknifeReplicate_sub_jackknifeMean_eq_sub {n : ℕ} {α : Type*}
    (T : (Fin n → α) → ℝ) (c : ℝ) (x : Fin (n + 1) → α) :
    ∑ i : Fin (n + 1), (jackknifeReplicate T x i - jackknifeMean T x) ^ 2 =
      (∑ i : Fin (n + 1), (jackknifeReplicate T x i - c) ^ 2) -
        ((n + 1 : ℕ) : ℝ) * (jackknifeMean T x - c) ^ 2 := by
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hsum_dev : ∑ i : Fin (n + 1), (jackknifeReplicate T x i - c) =
      ((n + 1 : ℕ) : ℝ) * (jackknifeMean T x - c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, jackknifeMean_def, smul_eq_mul]
    field_simp [hn1_ne]
  have hterm : ∀ i : Fin (n + 1),
      (jackknifeReplicate T x i - jackknifeMean T x) ^ 2 =
        (jackknifeReplicate T x i - c) ^ 2 -
          2 * (jackknifeMean T x - c) * (jackknifeReplicate T x i - c) +
          (jackknifeMean T x - c) ^ 2 := fun _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum_dev, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma integral_jackknifeVariance_eq_mul_variance_sub {n : ℕ}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {T : (Fin n → α) → ℝ} (hT2 : MemLp T 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    ∫ x : Fin (n + 1) → α, jackknifeVariance T x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      (n : ℝ) * (Var[T; Measure.pi fun _ : Fin n ↦ μ] -
        Var[jackknifeMean T; Measure.pi fun _ : Fin (n + 1) ↦ μ]) := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let Pn1 : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  let c : ℝ := ∫ y, T y ∂Pn
  change ∫ x, jackknifeVariance T x ∂Pn1 = (n : ℝ) * (Var[T; Pn] - Var[jackknifeMean T; Pn1])
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hrep_mem : ∀ i : Fin (n + 1),
      MemLp (fun x : Fin (n + 1) → α ↦ jackknifeReplicate T x i) 2 Pn1 := fun i ↦
    hT2.comp_measurePreserving (measurePreserving_removeNth_pi μ i)
  have hmean_mem : MemLp (jackknifeMean T) 2 Pn1 := by
    rw [show jackknifeMean T = fun x : Fin (n + 1) → α ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), jackknifeReplicate T x i from
      funext fun x ↦ by rw [jackknifeMean_def, smul_eq_mul]]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ hrep_mem i).const_mul _
  have hrep_int : ∀ i : Fin (n + 1), ∫ x, jackknifeReplicate T x i ∂Pn1 = c := fun i ↦
    integral_comp_mp (measurePreserving_removeNth_pi μ i) hT2.aestronglyMeasurable
  have hmean_int : ∫ x, jackknifeMean T x ∂Pn1 = c := by
    simp only [jackknifeMean_def, smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      (hrep_mem i).integrable one_le_two]
    simp_rw [hrep_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn1_ne, one_mul]
  have hrep_sq_int : ∀ i : Fin (n + 1),
      Integrable (fun x : Fin (n + 1) → α ↦ (jackknifeReplicate T x i - c) ^ 2) Pn1 :=
    fun i ↦ ((hrep_mem i).sub (memLp_const c)).integrable_sq
  have hmean_sq_int :
      Integrable (fun x : Fin (n + 1) → α ↦ (jackknifeMean T x - c) ^ 2) Pn1 :=
    (hmean_mem.sub (memLp_const c)).integrable_sq
  have hrep_var : ∀ i : Fin (n + 1),
      ∫ x, (jackknifeReplicate T x i - c) ^ 2 ∂Pn1 = Var[T; Pn] := fun i ↦ by
    rw [variance_eq_integral hT2.aemeasurable]
    exact integral_comp_mp (measurePreserving_removeNth_pi μ i)
      ((hT2.sub (memLp_const c)).aestronglyMeasurable.pow 2)
  have hmean_var : ∫ x, (jackknifeMean T x - c) ^ 2 ∂Pn1 = Var[jackknifeMean T; Pn1] := by
    rw [variance_eq_integral hmean_mem.aemeasurable, hmean_int]
  simp_rw [jackknifeVariance_def, sum_sq_jackknifeReplicate_sub_jackknifeMean_eq_sub T c]
  rw [integral_const_mul,
    integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ hrep_sq_int i)
      (hmean_sq_int.const_mul _),
    integral_finsetSum Finset.univ fun i _ ↦ hrep_sq_int i, integral_const_mul]
  simp_rw [hrep_var, hmean_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hn1_ne]

private lemma mul_variance_orderedUStatistic_succ_le {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ} (hh_meas : Measurable h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    ((n + 1 : ℕ) : ℝ) *
        Var[fun x : Fin (n + 1) → α ↦ orderedUStatistic h x;
          Measure.pi fun _ : Fin (n + 1) ↦ μ] ≤
      (n : ℝ) *
        Var[fun x : Fin n → α ↦ orderedUStatistic h x; Measure.pi fun _ : Fin n ↦ μ] := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos r) hrn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hU_mem : MemLp (fun x : Fin n → α ↦ orderedUStatistic h x) 2
      (Measure.pi fun _ : Fin n ↦ μ) := memLp_two_orderedUStatistic_pi μ hh2
  have hes := variance_le_succ_div_mul_integral_jackknifeVariance hn_pos
    (measurable_orderedUStatistic hh_meas) (isSymmetricStatistic_orderedUStatistic h) hU_mem
  rw [integral_jackknifeVariance_eq_mul_variance_sub μ hU_mem,
    show jackknifeMean (orderedUStatistic h) =
        fun x : Fin (n + 1) → α ↦ orderedUStatistic h x from
      funext (jackknifeMean_orderedUStatistic hrn h)] at hes
  have hsimp : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
      ((n : ℝ) * (Var[fun x : Fin n → α ↦ orderedUStatistic h x;
          Measure.pi fun _ : Fin n ↦ μ] -
        Var[fun x : Fin (n + 1) → α ↦ orderedUStatistic h x;
          Measure.pi fun _ : Fin (n + 1) ↦ μ])) =
      (n : ℝ) *
        Var[fun x : Fin n → α ↦ orderedUStatistic h x; Measure.pi fun _ : Fin n ↦ μ] +
        Var[fun x : Fin n → α ↦ orderedUStatistic h x; Measure.pi fun _ : Fin n ↦ μ] -
        ((n + 1 : ℕ) : ℝ) *
          Var[fun x : Fin (n + 1) → α ↦ orderedUStatistic h x;
            Measure.pi fun _ : Fin (n + 1) ↦ μ] := by
    field_simp [hn_ne]; push_cast; ring
  rw [hsimp] at hes
  linarith

/-- **Hoeffding's sharp finite-sample $U$-statistic variance bound**: for any $1 \le m \le n$, a
probability measure $\mu$, and a measurable kernel $h \in L^2(\mu^{\otimes m})$ (not necessarily
symmetric), $\mathrm{Var}_{\mu^{\otimes n}}(U_{\mathrm{Fin}\,m}(h; \cdot)) \le
\frac{m}{n}\mathrm{Var}_{\mu^{\otimes m}}(h)$. -/
theorem variance_orderedUStatistic_pi_le_mul_div {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin m → α) → ℝ} (hh_meas : Measurable h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin m ↦ μ)) :
    Var[fun x : Fin n → α ↦ orderedUStatistic h x; Measure.pi fun _ : Fin n ↦ μ] ≤
      (m : ℝ) * Var[h; Measure.pi fun _ : Fin m ↦ μ] / (n : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hmul : (n : ℝ) *
      Var[fun x : Fin n → α ↦ orderedUStatistic h x; Measure.pi fun _ : Fin n ↦ μ] ≤
      ((r + 1 : ℕ) : ℝ) * Var[h; Measure.pi fun _ : Fin (r + 1) ↦ μ] := by
    induction n, hmn using Nat.le_induction with
    | base =>
      have hbase := variance_orderedUStatistic_pi_le (Nat.succ_pos r) (le_refl (r + 1))
        μ hh_meas hh2
      rw [Nat.div_self (Nat.succ_pos r), Nat.cast_one, div_one] at hbase
      exact mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)
    | succ k hkr ih =>
      exact (mul_variance_orderedUStatistic_succ_le hkr μ hh_meas hh2).trans ih
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos r) hmn)
  rw [mul_comm] at hmul
  exact (le_div_iff₀ hn_pos).mpr hmul

/-- The first-order Hájek projection remainder of the $i$-th Tukey jackknife pseudo-value of
`orderedUStatistic h`:
$R_{n, i}(x) = \widehat{V}_i(x) - \theta - (r + 1) g_1(x_i)$. -/
noncomputable def uStatJackknifeRem {r n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ) (x : Fin (n + 1) → α)
    (i : Fin (n + 1)) : ℝ :=
  jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
    uStatMean μ h - ((r + 1 : ℕ) : ℝ) * uStatProj1 μ h (x i)

/-- Defining formula for `ProbabilityTheory.uStatJackknifeRem`. -/
theorem uStatJackknifeRem_def {r n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ) (x : Fin (n + 1) → α)
    (i : Fin (n + 1)) :
    uStatJackknifeRem μ h x i =
      jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
        uStatMean μ h - ((r + 1 : ℕ) : ℝ) * uStatProj1 μ h (x i) := rfl

/-- Leave-one-out conditional $U$-statistic decomposition of `uStatJackknifeRem`: for
$r + 1 \le n$ and a symmetric kernel $h$, $R_{n, i}(x)$ equals $(r + 1)$ times the centered
degree-$r$ conditional $U$-statistic at $x_i$ on $i.\mathrm{removeNth}\,x$ minus $r$ times the
centered degree-$(r + 1)$ $U$-statistic on $i.\mathrm{removeNth}\,x$. -/
theorem uStatJackknifeRem_eq_sub {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (x : Fin (n + 1) → α) (i : Fin (n + 1)) :
    uStatJackknifeRem μ h x i =
      ((r + 1 : ℕ) : ℝ) *
        (orderedUStatistic (fun y : Fin r → α ↦ h (Fin.cons (x i) y)) (i.removeNth x) -
          ∫ y : Fin r → α, h (Fin.cons (x i) y) ∂(Measure.pi fun _ : Fin r ↦ μ)) -
        (r : ℝ) * (orderedUStatistic h (i.removeNth x) - uStatMean μ h) := by
  rw [uStatJackknifeRem_def, jackknifePseudoValue_orderedUStatistic_eq hrn hh_sym x i,
    jackknifeReplicate_apply, uStatProj1_eq_integral_finCons μ h (x i)]
  push_cast
  ring

private lemma measurePreserving_finCons {r : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : α × (Fin r → α) ↦ Fin.cons p.1 p.2)
      (μ.prod (Measure.pi fun _ : Fin r ↦ μ)) (Measure.pi fun _ : Fin (r + 1) ↦ μ) := by
  rw [show (fun p : α × (Fin r → α) ↦ Fin.cons p.1 p.2) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ α) 0).symm from
    funext fun p ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ μ) 0).symm

private lemma integral_cond_orderedUStatistic_sub_sq_le {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ} (hh_meas : Measurable h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) (i : Fin (n + 1)) :
    ∫ x : Fin (n + 1) → α,
        (((r + 1 : ℕ) : ℝ) *
          (orderedUStatistic (fun y : Fin r → α ↦ h (Fin.cons (x i) y)) (i.removeNth x) -
            ∫ y : Fin r → α, h (Fin.cons (x i) y) ∂(Measure.pi fun _ : Fin r ↦ μ))) ^ 2
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) ≤
      (((r + 1 : ℕ) : ℝ) ^ 3 *
        ∫ y : Fin (r + 1) → α, (h y) ^ 2 ∂(Measure.pi fun _ : Fin (r + 1) ↦ μ)) /
        (n : ℝ) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have hconst (x : Fin (n + 1) → α) (y : Fin 0 → α) :
        h (Fin.cons (x i) y) = h (Fin.cons (x i) Fin.elim0) := by
      rw [Subsingleton.elim y Fin.elim0]
    have hne : Nonempty (Fin 0 ↪ Fin n) := ⟨⟨Fin.elim0, fun a _ _ ↦ Fin.elim0 a⟩⟩
    have hzero (x : Fin (n + 1) → α) :
        orderedUStatistic (fun y : Fin 0 → α ↦ h (Fin.cons (x i) y)) (i.removeNth x) -
          ∫ y : Fin 0 → α, h (Fin.cons (x i) y) ∂(Measure.pi fun _ : Fin 0 ↦ μ) = 0 := by
      simp_rw [hconst x, orderedUStatistic_const, integral_const, probReal_univ, one_smul,
        sub_self]
    simp_rw [hzero, mul_zero, zero_pow two_ne_zero, integral_zero]
    exact div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
      (Nat.cast_nonneg n)
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
    have hr_le : r ≤ n := le_trans (Nat.le_succ r) hrn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hr1 hr_le)
    let πr : Measure (Fin r → α) := Measure.pi fun _ : Fin r ↦ μ
    let πn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
    let πr1 : Measure (Fin (r + 1) → α) := Measure.pi fun _ : Fin (r + 1) ↦ μ
    let F : α × (Fin n → α) → ℝ := fun p ↦
      orderedUStatistic (fun y : Fin r → α ↦ h (Fin.cons p.1 y)) p.2 -
        ∫ y : Fin r → α, h (Fin.cons p.1 y) ∂πr
    have hcons_meas :
        Measurable (fun p : α × (Fin r → α) ↦ (Fin.cons p.1 p.2 : Fin (r + 1) → α)) :=
      (measurePreserving_finCons μ).measurable
    have hcons_mem : MemLp (fun p : α × (Fin r → α) ↦ h (Fin.cons p.1 p.2)) 2 (μ.prod πr) :=
      hh2.comp_measurePreserving (measurePreserving_finCons μ)
    have hproj_mem : MemLp (fun a : α ↦ ∫ y : Fin r → α, h (Fin.cons a y) ∂πr) 2 μ := by
      rw [show (fun a : α ↦ ∫ y : Fin r → α, h (Fin.cons a y) ∂πr) =
          fun a : α ↦ uStatProj1 μ h a + uStatMean μ h from
        funext fun a ↦ by rw [uStatProj1_eq_integral_finCons μ h a, sub_add_cancel]]
      exact (memLp_two_uStatProj1 μ hh2).add (memLp_const _)
    have hterm_mem (e : Fin r ↪ Fin n) :
        MemLp (fun p : α × (Fin n → α) ↦ h (Fin.cons p.1 (p.2 ∘ e))) 2 (μ.prod πn) :=
      hcons_mem.comp_measurePreserving
        ((MeasurePreserving.id μ).prod
          (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e))
    have hU_prod_mem : MemLp
        (fun p : α × (Fin n → α) ↦
          orderedUStatistic (fun y : Fin r → α ↦ h (Fin.cons p.1 y)) p.2) 2 (μ.prod πn) := by
      simp only [orderedUStatistic_def]
      exact (memLp_finsetSum Finset.univ fun e _ ↦ hterm_mem e).const_smul
        (((Fintype.card (Fin r ↪ Fin n) : ℕ) : ℝ)⁻¹)
    have hF_mem : MemLp F 2 (μ.prod πn) :=
      hU_prod_mem.sub (hproj_mem.comp_measurePreserving measurePreserving_fst)
    have hmp_i := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) i
    rw [show (fun x : Fin (n + 1) → α ↦
        (((r + 1 : ℕ) : ℝ) *
          (orderedUStatistic (fun y : Fin r → α ↦ h (Fin.cons (x i) y)) (i.removeNth x) -
            ∫ y : Fin r → α, h (Fin.cons (x i) y) ∂πr)) ^ 2) =
        fun x ↦ ((r + 1 : ℕ) : ℝ) ^ 2 *
          (F (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) i x)) ^ 2 from
        funext fun _ ↦ by rw [mul_pow]; rfl,
      integral_const_mul,
      integral_comp_mp hmp_i (g := fun q : α × (Fin n → α) ↦ (F q) ^ 2)
        (hF_mem.aestronglyMeasurable.pow 2),
      integral_prod _ hF_mem.integrable_sq]
    have hae_slice : ∀ᵐ a ∂μ,
        ∫ z : Fin n → α, (F (a, z)) ^ 2 ∂πn ≤
          (r : ℝ) * (∫ y : Fin r → α, (h (Fin.cons a y)) ^ 2 ∂πr) / (n : ℝ) := by
      filter_upwards [(hcons_mem.integrable one_le_two).prod_right_ae,
        hcons_mem.integrable_sq.prod_right_ae] with a hai hasq
      have ha_meas : Measurable (fun y : Fin r → α ↦ h (Fin.cons a y)) :=
        hh_meas.comp (hcons_meas.comp (measurable_const.prodMk measurable_id))
      have ha_mem : MemLp (fun y : Fin r → α ↦ h (Fin.cons a y)) 2 πr :=
        (memLp_two_iff_integrable_sq hai.aestronglyMeasurable).mpr hasq
      have hne_emb : Nonempty (Fin r ↪ Fin n) :=
        ⟨⟨Fin.castLE hr_le, Fin.castLE_injective hr_le⟩⟩
      have hU_a_mem : MemLp (fun z : Fin n → α ↦
          orderedUStatistic (fun y : Fin r → α ↦ h (Fin.cons a y)) z) 2 πn :=
        memLp_two_orderedUStatistic_pi μ ha_mem
      rw [show ∫ z : Fin n → α, (F (a, z)) ^ 2 ∂πn =
          Var[fun z : Fin n → α ↦
            orderedUStatistic (fun y : Fin r → α ↦ h (Fin.cons a y)) z; πn] by
        rw [variance_eq_integral hU_a_mem.aemeasurable,
          integral_orderedUStatistic_pi hne_emb μ (ha_mem.integrable one_le_two)]]
      exact (variance_orderedUStatistic_pi_le_mul_div hr1 hr_le μ ha_meas ha_mem).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (variance_le_expectation_sq ha_mem.aestronglyMeasurable) (Nat.cast_nonneg r))
          hn_pos.le)
    have hslice_le : ∫ a : α, (∫ z : Fin n → α, (F (a, z)) ^ 2 ∂πn) ∂μ ≤
        ((r : ℝ) * ∫ y : Fin (r + 1) → α, (h y) ^ 2 ∂πr1) / (n : ℝ) :=
      (integral_mono_ae hF_mem.integrable_sq.integral_prod_left
        ((hcons_mem.integrable_sq.integral_prod_left.const_mul (r : ℝ)).div_const (n : ℝ))
        hae_slice).trans_eq <| by
        rw [integral_div, integral_const_mul, ← integral_prod _ hcons_mem.integrable_sq,
          integral_comp_mp (measurePreserving_finCons μ)
            (g := fun y : Fin (r + 1) → α ↦ (h y) ^ 2) (hh2.aestronglyMeasurable.pow 2)]
    refine (mul_le_mul_of_nonneg_left hslice_le (sq_nonneg _)).trans ?_
    have hr_lt : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
    have hint_nn : 0 ≤ ∫ y : Fin (r + 1) → α, (h y) ^ 2 ∂πr1 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    calc ((r + 1 : ℕ) : ℝ) ^ 2 * ((r : ℝ) * ∫ y : Fin (r + 1) → α, (h y) ^ 2 ∂πr1)
        = (((r + 1 : ℕ) : ℝ) ^ 2 * (r : ℝ)) * ∫ y : Fin (r + 1) → α, (h y) ^ 2 ∂πr1 := by ring
      _ ≤ (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ)) *
          ∫ y : Fin (r + 1) → α, (h y) ^ 2 ∂πr1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_lt (sq_nonneg _)) hint_nn
      _ = ((r + 1 : ℕ) : ℝ) ^ 3 * ∫ y : Fin (r + 1) → α, (h y) ^ 2 ∂πr1 := by ring

/-- **Explicit $O(n^{-1})$ mean-square bound for the jackknife pseudo-value Hájek projection
remainder**: for $r + 1 \le n$, a probability measure $\mu$, a measurable symmetric kernel
$h \in L^2(\mu^{\otimes (r + 1)})$, and any coordinate $i \in \mathrm{Fin}\,(n + 1)$,
$\int R_{n, i}(x)^2\,\mathrm{d}\mu^{\otimes (n + 1)}(x) \le
\frac{4 (r + 1)^3 \int h^2\,\mathrm{d}\mu^{\otimes (r + 1)}}{n}$. -/
theorem integral_uStatJackknifeRem_sq_le {r n : ℕ} (hrn : r + 1 ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ} (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) (i : Fin (n + 1)) :
    ∫ x : Fin (n + 1) → α, (uStatJackknifeRem μ h x i) ^ 2
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) ≤
      (4 * ((r + 1 : ℕ) : ℝ) ^ 3 *
        ∫ y : Fin (r + 1) → α, (h y) ^ 2 ∂(Measure.pi fun _ : Fin (r + 1) ↦ μ)) /
        (n : ℝ) := by
  let Pn1 : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let πr1 : Measure (Fin (r + 1) → α) := Measure.pi fun _ : Fin (r + 1) ↦ μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos r) hrn)
  let A : (Fin (n + 1) → α) → ℝ := fun x ↦
    ((r + 1 : ℕ) : ℝ) *
      (orderedUStatistic (fun y : Fin r → α ↦ h (Fin.cons (x i) y)) (i.removeNth x) -
        ∫ y : Fin r → α, h (Fin.cons (x i) y) ∂(Measure.pi fun _ : Fin r ↦ μ))
  let B : (Fin (n + 1) → α) → ℝ := fun x ↦
    (r : ℝ) * (orderedUStatistic h (i.removeNth x) - uStatMean μ h)
  have hB_mem : MemLp B 2 Pn1 :=
    (((memLp_two_orderedUStatistic_pi μ hh2).sub (memLp_const _)).comp_measurePreserving
      (measurePreserving_removeNth_pi μ i)).const_mul (r : ℝ)
  have hR_mem : MemLp (fun x : Fin (n + 1) → α ↦ uStatJackknifeRem μ h x i) 2 Pn1 := by
    have hV_mem : MemLp
        (fun x : Fin (n + 1) → α ↦
          jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i) 2 Pn1 := by
      simp only [jackknifePseudoValue_def, jackknifeReplicate_apply, smul_eq_mul]
      exact ((memLp_two_orderedUStatistic_pi μ hh2).const_mul _).sub
        (((memLp_two_orderedUStatistic_pi μ hh2).comp_measurePreserving
          (measurePreserving_removeNth_pi μ i)).const_mul _)
    exact (hV_mem.sub (memLp_const _)).sub
      (((memLp_two_uStatProj1 μ hh2).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i)).const_mul _)
  have hA_mem : MemLp A 2 Pn1 := by
    rw [show A = fun x : Fin (n + 1) → α ↦ uStatJackknifeRem μ h x i + B x from
      funext fun x ↦ by rw [uStatJackknifeRem_eq_sub hrn μ hh_sym x i]; dsimp only [A, B]; ring]
    exact hR_mem.add hB_mem
  have hpt : ∀ x : Fin (n + 1) → α,
      (uStatJackknifeRem μ h x i) ^ 2 ≤ 2 * (A x) ^ 2 + 2 * (B x) ^ 2 := fun x ↦ by
    rw [uStatJackknifeRem_eq_sub hrn μ hh_sym x i]
    dsimp only [A, B]
    nlinarith [sq_nonneg (A x + B x)]
  have hB_le : ∫ x, (B x) ^ 2 ∂Pn1 ≤
      (((r + 1 : ℕ) : ℝ) ^ 3 * ∫ y, (h y) ^ 2 ∂πr1) / (n : ℝ) := by
    have hne : Nonempty (Fin (r + 1) ↪ Fin n) :=
      ⟨⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩⟩
    have hU_mem : MemLp (fun z : Fin n → α ↦ orderedUStatistic h z) 2 Pn :=
      memLp_two_orderedUStatistic_pi μ hh2
    have hB_eq : ∫ x, (B x) ^ 2 ∂Pn1 =
        (r : ℝ) ^ 2 * Var[fun z : Fin n → α ↦ orderedUStatistic h z; Pn] := by
      dsimp only [B]
      simp_rw [mul_pow]
      rw [integral_const_mul,
        integral_comp_mp (measurePreserving_removeNth_pi μ i)
          (g := fun z : Fin n → α ↦ (orderedUStatistic h z - uStatMean μ h) ^ 2)
          (((hU_mem.sub (memLp_const _)).aestronglyMeasurable).pow 2),
        variance_eq_integral hU_mem.aemeasurable,
        integral_orderedUStatistic_pi hne μ (hh2.integrable one_le_two)]
      rfl
    rw [hB_eq]
    have hvar_le := (variance_orderedUStatistic_pi_le_mul_div (Nat.succ_pos r) hrn
      μ hh_meas hh2).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (variance_le_expectation_sq hh2.aestronglyMeasurable) (Nat.cast_nonneg (r + 1)))
        hn_pos.le)
    refine (mul_le_mul_of_nonneg_left hvar_le (sq_nonneg (r : ℝ))).trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hr_sq_le : (r : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast Nat.le_succ r) 2
    have hint_nn : 0 ≤ ∫ y, (h y) ^ 2 ∂πr1 := integral_nonneg fun _ ↦ sq_nonneg _
    calc (r : ℝ) ^ 2 * (((r + 1 : ℕ) : ℝ) * ∫ y, (h y) ^ 2 ∂πr1)
        = ((r : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ)) * ∫ y, (h y) ^ 2 ∂πr1 := by ring
      _ ≤ (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ)) * ∫ y, (h y) ^ 2 ∂πr1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hr_sq_le (Nat.cast_nonneg (r + 1))) hint_nn
      _ = ((r + 1 : ℕ) : ℝ) ^ 3 * ∫ y, (h y) ^ 2 ∂πr1 := by ring
  have hA_le : ∫ x, (A x) ^ 2 ∂Pn1 ≤
      (((r + 1 : ℕ) : ℝ) ^ 3 * ∫ y, (h y) ^ 2 ∂πr1) / (n : ℝ) :=
    integral_cond_orderedUStatistic_sub_sq_le hrn μ hh_meas hh2 i
  calc ∫ x, (uStatJackknifeRem μ h x i) ^ 2 ∂Pn1
      ≤ ∫ x, (2 * (A x) ^ 2 + 2 * (B x) ^ 2) ∂Pn1 :=
        integral_mono hR_mem.integrable_sq
          ((hA_mem.integrable_sq.const_mul 2).add (hB_mem.integrable_sq.const_mul 2)) hpt
    _ = 2 * (∫ x, (A x) ^ 2 ∂Pn1) + 2 * (∫ x, (B x) ^ 2 ∂Pn1) := by
        rw [integral_add (hA_mem.integrable_sq.const_mul 2)
          (hB_mem.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ (4 * ((r + 1 : ℕ) : ℝ) ^ 3 * ∫ y, (h y) ^ 2 ∂πr1) / (n : ℝ) :=
        (add_le_add (mul_le_mul_of_nonneg_left hA_le zero_le_two)
          (mul_le_mul_of_nonneg_left hB_le zero_le_two)).trans_eq (by ring)

end ProjectionRemainder

/-! ### 3. Remainder Convergence, Arvesen Second-Moment Consistency, and Maximal Bound -/

section Asymptotics

private lemma integrable_eval_pi {n : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (i : Fin n) :
    Integrable (fun x : Fin n → α ↦ f (x i)) (Measure.pi fun _ : Fin n ↦ μ) :=
  (measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable hf

private lemma memLp_two_uStatJackknifeRem {r n : ℕ}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ} (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ))
    (i : Fin (n + 1)) :
    MemLp (fun x : Fin (n + 1) → α ↦ uStatJackknifeRem μ h x i) 2
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  let Pn1 : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hV_mem : MemLp
      (fun x : Fin (n + 1) → α ↦
        jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i) 2 Pn1 := by
    simp only [jackknifePseudoValue_def, jackknifeReplicate_apply, smul_eq_mul]
    exact ((memLp_two_orderedUStatistic_pi μ hh2).const_mul _).sub
      (((memLp_two_orderedUStatistic_pi μ hh2).comp_measurePreserving
        (measurePreserving_removeNth_pi μ i)).const_mul _)
  exact (hV_mem.sub (memLp_const _)).sub
    (((memLp_two_uStatProj1 μ hh2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i)).const_mul _)

private lemma measureReal_ge_le_integral_div {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → ℝ} (hF : Integrable F ν) (hF0 : ∀ ω, 0 ≤ F ω) {c : ℝ} (hc : 0 < c) :
    ν.real {ω | c ≤ F ω} ≤ (∫ ω, F ω ∂ν) / c := by
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (integral_nonneg hF0) hc.le) ?_
  calc ν {ω | c ≤ F ω}
      ≤ ν {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (F ω)} :=
        measure_mono fun ω (hω : c ≤ F ω) ↦ ENNReal.ofReal_le_ofReal hω
    _ ≤ (∫⁻ ω, ENNReal.ofReal (F ω) ∂ν) / ENNReal.ofReal c :=
        meas_ge_le_lintegral_div hF.aemeasurable.ennreal_ofReal
          (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((∫ ω, F ω ∂ν) / c) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hF (.of_forall hF0),
          ENNReal.ofReal_div_of_pos hc]

/-- The expected sample average of the squared jackknife pseudo-value projection remainders
converges to $0$ as $n \to \infty$ for any symmetric kernel $h \in L^2(\mu^{\otimes (r + 1)})$. -/
theorem tendsto_integral_avg_uStatJackknifeRem_sq {r : ℕ}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ} (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    Tendsto (fun n : ℕ ↦
      ∫ x : Fin (n + 1) → α,
        (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (uStatJackknifeRem μ h x i) ^ 2)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ)) atTop (𝓝 0) := by
  let C : ℝ := 4 * ((r + 1 : ℕ) : ℝ) ^ 3 *
    ∫ y : Fin (r + 1) → α, (h y) ^ 2 ∂(Measure.pi fun _ : Fin (r + 1) ↦ μ)
  refine squeeze_zero' (g := fun n : ℕ ↦ C / (n : ℝ))
    (Filter.Eventually.of_forall fun n ↦
      integral_nonneg fun x ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    ?_
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (r + 1)] with n hrn
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ (memLp_two_uStatJackknifeRem μ hh2 i).integrable_sq]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ integral_uStatJackknifeRem_sq_le hrn μ hh_meas hh_sym hh2 i)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn1_ne, one_mul]

/-- The maximal jackknife pseudo-value projection remainder satisfies
$\max_{i \in \mathrm{Fin}\,(n + 1)} |R_{n, i}(x)| = o_p((n + 1)^{1/2})$ under
$\mu^{\otimes (n + 1)}$. -/
theorem tendsto_measureReal_exists_abs_uStatJackknifeRem_ge_sqrt {r : ℕ}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ} (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {x : Fin (n + 1) → α |
        ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |uStatJackknifeRem μ h x i|})
      atTop (𝓝 0) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by
    simpa only [zero_div] using
      (tendsto_integral_avg_uStatJackknifeRem_sq μ hh_meas hh_sym hh2).div_const (ε ^ 2))
  let Pn1 : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  let F : (Fin (n + 1) → α) → ℝ := fun x ↦
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), (uStatJackknifeRem μ h x j) ^ 2
  have hF_int : Integrable F Pn1 :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      (memLp_two_uStatJackknifeRem μ hh2 j).integrable_sq).const_mul _
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsub : {x : Fin (n + 1) → α |
      ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |uStatJackknifeRem μ h x i|} ⊆
      {x : Fin (n + 1) → α | ε ^ 2 ≤ F x} := by
    rintro x ⟨i, hi⟩
    change ε ^ 2 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), (uStatJackknifeRem μ h x j) ^ 2
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hsq_le : (ε * √((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (uStatJackknifeRem μ h x i) ^ 2 := by
      rw [← sq_abs (uStatJackknifeRem μ h x i)]
      exact pow_le_pow_left₀ (by positivity) hi 2
    rw [mul_pow, Real.sq_sqrt hn1_pos.le] at hsq_le
    have hsum_le : ε ^ 2 * ((n + 1 : ℕ) : ℝ) ≤
        ∑ j : Fin (n + 1), (uStatJackknifeRem μ h x j) ^ 2 :=
      hsq_le.trans (Finset.single_le_sum
        (f := fun j : Fin (n + 1) ↦ (uStatJackknifeRem μ h x j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn1_pos.le)
    have hlhs : ((n + 1 : ℕ) : ℝ)⁻¹ * (ε ^ 2 * ((n + 1 : ℕ) : ℝ)) = ε ^ 2 := by
      field_simp [hn1_pos.ne']
    rwa [hlhs] at hmul
  exact (measureReal_mono hsub).trans (measureReal_ge_le_integral_div hF_int hF_nn hε2)

private def truncAt (k : ℕ) (t : ℝ) : ℝ :=
  max (-(k : ℝ)) (min (k : ℝ) t)

private lemma abs_truncAt_le (k : ℕ) (t : ℝ) : |truncAt k t| ≤ (k : ℝ) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_truncAt_le_abs (k : ℕ) (t : ℝ) : |t - truncAt k t| ≤ |t| := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  dsimp only [truncAt]
  rcases le_total (k : ℝ) t with hkt | htk
  · rw [min_eq_left hkt, max_eq_right (by linarith),
      abs_of_nonneg (sub_nonneg.mpr hkt), abs_of_nonneg (le_trans hk hkt)]
    linarith
  · rw [min_eq_right htk]
    rcases le_total (-(k : ℝ)) t with hnk | htnk
    · rw [max_eq_right hnk, sub_self, abs_zero]
      exact abs_nonneg t
    · rw [max_eq_left htnk, abs_of_nonpos (sub_nonpos.mpr htnk),
        abs_of_nonpos (le_trans htnk (by linarith))]
      linarith

private lemma sub_truncAt_eq_zero_of_abs_le {k : ℕ} {t : ℝ} (ht : |t| ≤ (k : ℝ)) :
    t - truncAt k t = 0 := by
  rw [abs_le] at ht
  dsimp only [truncAt]
  rw [min_eq_right ht.2, max_eq_right ht.1, sub_self]

private lemma tendsto_integral_abs_sub_truncAt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {φ : α → ℝ} (hφ : Integrable φ μ) :
    Tendsto (fun k : ℕ ↦ ∫ a, |φ a - truncAt k (φ a)| ∂μ) atTop (𝓝 0) := by
  have hzero : ∫ a : α, (0 : ℝ) ∂μ = 0 := integral_zero α ℝ
  rw [← hzero]
  refine tendsto_integral_of_dominated_convergence (fun a ↦ |φ a|) ?_ hφ.abs ?_ ?_
  · intro k
    have hcont : Continuous (fun t : ℝ ↦ |t - truncAt k t|) :=
      (continuous_id.sub (continuous_const.max (continuous_const.min continuous_id))).abs
    exact hcont.comp_aestronglyMeasurable hφ.aestronglyMeasurable
  · intro k
    refine Filter.Eventually.of_forall fun a ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_sub_truncAt_le_abs k (φ a)
  · refine Filter.Eventually.of_forall fun a ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_ge |φ a|
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    rw [sub_truncAt_eq_zero_of_abs_le (hK.trans (Nat.cast_le.mpr hk)), abs_zero]

private lemma integral_abs_avg_sub_le_two_mul_integral_abs {n : ℕ}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {ψ : α → ℝ} (hψ : Integrable ψ μ) :
    ∫ x : Fin (n + 1) → α,
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ψ (x i) - ∫ a, ψ a ∂μ|
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) ≤
      2 * ∫ a, |ψ a| ∂μ := by
  let Pn1 : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hpt : ∀ x : Fin (n + 1) → α,
      |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ψ (x i) - ∫ a, ψ a ∂μ| ≤
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |ψ (x i)| + ∫ a, |ψ a| ∂μ := fun x ↦ by
    refine (abs_sub _ _).trans (add_le_add ?_ (abs_integral_le_integral_abs))
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn1_pos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn1_pos.le)
  have hsum_int : Integrable (fun x : Fin (n + 1) → α ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ψ (x i)) Pn1 :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_eval_pi hψ i).const_mul _
  have hsum_abs_int : Integrable (fun x : Fin (n + 1) → α ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |ψ (x i)|) Pn1 :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_eval_pi hψ.abs i).const_mul _
  calc ∫ x, |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ψ (x i) - ∫ a, ψ a ∂μ| ∂Pn1
      ≤ ∫ x, (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |ψ (x i)| + ∫ a, |ψ a| ∂μ) ∂Pn1 :=
        integral_mono (hsum_int.sub (integrable_const _)).abs
          (hsum_abs_int.add (integrable_const _)) hpt
    _ = 2 * ∫ a, |ψ a| ∂μ := by
        rw [integral_add hsum_abs_int (integrable_const _), integral_const_mul,
          integral_finsetSum Finset.univ fun i _ ↦ integrable_eval_pi hψ.abs i,
          integral_const, probReal_univ, one_smul]
        simp_rw [integral_comp_mp (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) _)
          hψ.abs.aestronglyMeasurable, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn1_pos.ne', one_mul]
        ring

private lemma integral_abs_avg_sub_le_div_sqrt_of_memLp_two {n : ℕ}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg2 : MemLp g 2 μ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ a, |g a| ≤ M) :
    ∫ x : Fin (n + 1) → α,
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g (x i) - ∫ a, g a ∂μ|
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) ≤
      M / √((n + 1 : ℕ) : ℝ) := by
  let Pn1 : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  let Z : (Fin (n + 1) → α) → ℝ := fun x ↦
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g (x i) - ∫ a, g a ∂μ
  have havg_mem : MemLp (fun x : Fin (n + 1) → α ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g (x i)) 2 Pn1 :=
    (memLp_finsetSum Finset.univ fun i _ ↦
      hg2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i)).const_mul _
  have hZ_mem : MemLp Z 2 Pn1 := havg_mem.sub (memLp_const _)
  have havg_mean : ∫ x, (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g (x i)) ∂Pn1 = ∫ a, g a ∂μ := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_eval_pi (hg2.integrable one_le_two) i]
    simp_rw [integral_comp_mp (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) _)
      hg2.aestronglyMeasurable, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn1_pos.ne', one_mul]
  have hZ_sq : ∫ x, (Z x) ^ 2 ∂Pn1 =
      Var[fun x : Fin (n + 1) → α ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g (x i); Pn1] := by
    rw [variance_eq_integral havg_mem.aemeasurable, havg_mean]
  have hvar_avg :
      Var[fun x : Fin (n + 1) → α ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g (x i); Pn1] =
        Var[g; μ] / ((n + 1 : ℕ) : ℝ) := by
    rw [show (fun x : Fin (n + 1) → α ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g (x i)) =
        fun x ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
          (∑ i : Fin (n + 1), fun y : Fin (n + 1) → α ↦ g (y i)) x from
        funext fun x ↦ by simp only [Finset.sum_apply],
      variance_const_mul, variance_sum_pi (fun _ : Fin (n + 1) ↦ hg2),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn1_pos.ne']
  have hvar_g_le : Var[g; μ] ≤ M ^ 2 := by
    refine (variance_le_expectation_sq hg2.aestronglyMeasurable).trans ?_
    have hpt_g : ∀ a, (g a) ^ 2 ≤ M ^ 2 := fun a ↦ by
      rw [← sq_abs (g a)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM a) 2
    calc ∫ a, (g a) ^ 2 ∂μ
        ≤ ∫ _, M ^ 2 ∂μ := integral_mono hg2.integrable_sq (integrable_const _) hpt_g
      _ = M ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hv_abs := variance_nonneg |Z| Pn1
  rw [variance_eq_sub hZ_mem.abs] at hv_abs
  have hsq_abs_Z : (fun x ↦ |Z x| ^ 2) = fun x ↦ (Z x) ^ 2 := funext fun x ↦ sq_abs (Z x)
  simp only [Pi.pow_apply, Pi.abs_apply, hsq_abs_Z, sub_nonneg] at hv_abs
  have hsq_le : (∫ x, |Z x| ∂Pn1) ^ 2 ≤ (M / √((n + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn1_pos.le]
    exact hv_abs.trans (hZ_sq.trans_le (hvar_avg.trans_le
      (div_le_div_of_nonneg_right hvar_g_le hn1_pos.le)))
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le

/-- **$L^1$ weak law of large numbers on product probability spaces**: for any probability measure
$\mu$ and any Bochner-integrable function $\varphi \in L^1(\mu)$, the $L^1(\mu^{\otimes (n + 1)})$
deviation of the sample average $\frac{1}{n + 1}\sum_{i=0}^n \varphi(x_i)$ from
$\int \varphi\,\mathrm{d}\mu$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_integral_abs_avg_sub_pi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {φ : α → ℝ} (hφ : Integrable φ μ) :
    Tendsto (fun n : ℕ ↦
      ∫ x : Fin (n + 1) → α,
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ (x i) - ∫ a, φ a ∂μ|
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp (tendsto_integral_abs_sub_truncAt μ hφ))
    (ε / 4) (by linarith)
  have hk_lt : ∫ a, |φ a - truncAt k (φ a)| ∂μ < ε / 4 := by
    have h0 := hk k (le_refl k)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h0
  let φk : α → ℝ := fun a ↦ truncAt k (φ a)
  let ψk : α → ℝ := fun a ↦ φ a - φk a
  have hφk_aem : AEStronglyMeasurable φk μ :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      hφ.aestronglyMeasurable
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hφk_mem : MemLp φk 2 μ :=
    memLp_of_bounded (a := -(k : ℝ)) (b := (k : ℝ))
      (Filter.Eventually.of_forall fun a ↦
        ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
      hφk_aem 2
  have hψk_int : Integrable ψk μ := hφ.sub (hφk_mem.integrable one_le_two)
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max b 0 ^ 2, fun x hx ↦ ?_⟩
    calc b ≤ max b 0 := le_max_left b 0
      _ = √(max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
      _ ≤ √x := Real.sqrt_le_sqrt hx
  have hsqrt_tendsto :
      Tendsto (fun n : ℕ ↦ (k : ℝ) / √((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (k : ℝ))).div_atTop
      (hsqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsqrt_tendsto) (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  let Pn1 : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hN_lt : (k : ℝ) / √((n + 1 : ℕ) : ℝ) < ε / 2 := by
    have h0 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
  let D (f : α → ℝ) (x : Fin (n + 1) → α) : ℝ :=
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), f (x i) - ∫ a, f a ∂μ
  have hD_int (f : α → ℝ) (hf : Integrable f μ) : Integrable (fun x ↦ |D f x|) Pn1 :=
    (((integrable_finsetSum Finset.univ fun i _ ↦ integrable_eval_pi hf i).const_mul _).sub
      (integrable_const _)).abs
  have hD_split : ∀ x : Fin (n + 1) → α, |D φ x| ≤ |D φk x| + |D ψk x| := fun x ↦ by
    have heq : D φ x = D φk x + D ψk x := by
      dsimp only [D, ψk]
      rw [integral_sub hφ (hφk_mem.integrable one_le_two), Finset.sum_sub_distrib, mul_sub]
      ring
    rw [heq]; exact abs_add_le _ _
  have hle_sum : ∫ x, |D φ x| ∂Pn1 ≤ (∫ x, |D φk x| ∂Pn1) + ∫ x, |D ψk x| ∂Pn1 :=
    (integral_mono (hD_int φ hφ)
      ((hD_int φk (hφk_mem.integrable one_le_two)).add (hD_int ψk hψk_int)) hD_split).trans_eq
      (integral_add (hD_int φk (hφk_mem.integrable one_le_two)) (hD_int ψk hψk_int))
  have hle1 : ∫ x, |D φk x| ∂Pn1 ≤ (k : ℝ) / √((n + 1 : ℕ) : ℝ) :=
    integral_abs_avg_sub_le_div_sqrt_of_memLp_two μ hφk_mem hk_nn
      (fun a ↦ abs_truncAt_le k (φ a))
  have hle2 : ∫ x, |D ψk x| ∂Pn1 ≤ 2 * ∫ a, |ψk a| ∂μ :=
    integral_abs_avg_sub_le_two_mul_integral_abs μ hψk_int
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  dsimp only [D, ψk, φk] at hle_sum hle1 hle2
  linarith

/-- **Weak law of large numbers in probability on product probability spaces**: for any probability
measure $\mu$, any $\varphi \in L^1(\mu)$, and any $\varepsilon > 0$,
$\mu^{\otimes (n + 1)}\{x \mid \varepsilon \le
|\frac{1}{n + 1}\sum_{i=0}^n \varphi(x_i) - \int \varphi\,\mathrm{d}\mu|\} \to 0$ as
$n \to \infty$. -/
theorem tendsto_measureReal_abs_avg_sub_ge_pi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {φ : α → ℝ} (hφ : Integrable φ μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {x : Fin (n + 1) → α |
        ε ≤ |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ (x i) - ∫ a, φ a ∂μ|})
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by
    simpa only [zero_div] using (tendsto_integral_abs_avg_sub_pi μ hφ).div_const ε)
  let Pn1 : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hF_int : Integrable (fun x : Fin (n + 1) → α ↦
      |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ (x i) - ∫ a, φ a ∂μ|) Pn1 :=
    (((integrable_finsetSum Finset.univ fun i _ ↦ integrable_eval_pi hφ i).const_mul _).sub
      (integrable_const _)).abs
  exact measureReal_ge_le_integral_div hF_int (fun _ ↦ abs_nonneg _) hε

/-- **Arvesen's (1969) jackknife second-moment consistency in $L^1$**: for a symmetric kernel
$h \in L^2(\mu^{\otimes (r + 1)})$, the sample average of squared centered jackknife pseudo-values
$\frac{1}{n + 1}\sum_{i=0}^n (\widehat{V}_i(x) - \theta)^2$ converges in
$L^1(\mu^{\otimes (n + 1)})$ to the asymptotic variance $(r + 1)^2 \mathrm{Var}_\mu(g_1)$ as
$n \to \infty$. -/
theorem tendsto_integral_abs_avg_jackknifePseudoValue_sub_sq {r : ℕ}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ} (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    Tendsto (fun n : ℕ ↦
      ∫ x : Fin (n + 1) → α,
        |((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1),
            (jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
              uStatMean μ h) ^ 2 -
          ((r + 1 : ℕ) : ℝ) ^ 2 * Var[uStatProj1 μ h; μ]|
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ)) atTop (𝓝 0) := by
  let φ : α → ℝ := fun a ↦ (((r + 1 : ℕ) : ℝ) * uStatProj1 μ h a) ^ 2
  have hg2 : MemLp (uStatProj1 μ h) 2 μ := memLp_two_uStatProj1 μ hh2
  have hφ_int : Integrable φ μ := (hg2.const_mul ((r + 1 : ℕ) : ℝ)).integrable_sq
  have hφ_mean : ∫ a, φ a ∂μ = ((r + 1 : ℕ) : ℝ) ^ 2 * Var[uStatProj1 μ h; μ] := by
    dsimp only [φ]; simp_rw [mul_pow]
    rw [integral_const_mul, variance_uStatProj1_eq_integral_sq μ hh2]
  have hwlln := tendsto_integral_abs_avg_sub_pi μ hφ_int
  rw [hφ_mean] at hwlln
  have hrem := tendsto_integral_avg_uStatJackknifeRem_sq μ hh_meas hh_sym hh2
  rw [Metric.tendsto_atTop]
  intro ε hε
  let V : ℝ := ((r + 1 : ℕ) : ℝ) ^ 2 * Var[uStatProj1 μ h; μ]
  let η : ℝ := (ε / 3) / (V + 1)
  have hV_nn : 0 ≤ V := mul_nonneg (sq_nonneg _) (variance_nonneg _ _)
  have hη_pos : 0 < η := div_pos (by linarith) (by linarith)
  have hηV_lt : η * V < ε / 3 := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hwlln) (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp
    ((hrem.const_mul (1 + η⁻¹)).trans (by rw [mul_zero]))) (ε / 3) (by linarith)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  let Pn1 : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  let S_V (x : Fin (n + 1) → α) : ℝ :=
    ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 1),
        (jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i - uStatMean μ h) ^ 2
  let S_φ (x : Fin (n + 1) → α) : ℝ :=
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ (x i)
  let S_R (x : Fin (n + 1) → α) : ℝ :=
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (uStatJackknifeRem μ h x i) ^ 2
  have hS_V_int : Integrable S_V Pn1 := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    have hVi : MemLp (fun x : Fin (n + 1) → α ↦
        jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i - uStatMean μ h)
        2 Pn1 := by
      rw [show (fun x : Fin (n + 1) → α ↦
          jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i - uStatMean μ h) =
          fun x ↦ uStatJackknifeRem μ h x i + ((r + 1 : ℕ) : ℝ) * uStatProj1 μ h (x i) from
        funext fun x ↦ by rw [uStatJackknifeRem_def]; ring]
      exact (memLp_two_uStatJackknifeRem μ hh2 i).add
        ((hg2.comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i)).const_mul _)
    exact hVi.integrable_sq
  have hS_φ_int : Integrable S_φ Pn1 :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_eval_pi hφ_int i).const_mul _
  have hS_R_int : Integrable S_R Pn1 :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (memLp_two_uStatJackknifeRem μ hh2 i).integrable_sq).const_mul _
  have hS_φ_mean : ∫ x, S_φ x ∂Pn1 = V := by
    dsimp only [S_φ]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ integrable_eval_pi hφ_int i]
    simp_rw [integral_comp_mp (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) _)
      hφ_int.aestronglyMeasurable, hφ_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn1_pos.ne', one_mul]
    rfl
  have hpt_young : ∀ x : Fin (n + 1) → α,
      |S_V x - V| ≤ |S_φ x - V| + (η * S_φ x + (1 + η⁻¹) * S_R x) := fun x ↦ by
    have hterm (i : Fin (n + 1)) :
        |(jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
            uStatMean μ h) ^ 2 - φ (x i)| ≤
          η * φ (x i) + (1 + η⁻¹) * (uStatJackknifeRem μ h x i) ^ 2 := by
      let a := ((r + 1 : ℕ) : ℝ) * uStatProj1 μ h (x i)
      let b := uStatJackknifeRem μ h x i
      have hab : jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
          uStatMean μ h = a + b := by dsimp only [a, b]; rw [uStatJackknifeRem_def]; ring
      change |(jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
          uStatMean μ h) ^ 2 - a ^ 2| ≤ η * a ^ 2 + (1 + η⁻¹) * b ^ 2
      rw [hab]
      have hy : 2 * |a * b| ≤ η * a ^ 2 + η⁻¹ * b ^ 2 := by
        have h0 : 0 ≤ η⁻¹ * (η * |a| - |b|) ^ 2 :=
          mul_nonneg (inv_nonneg.mpr hη_pos.le) (sq_nonneg _)
        have h1 : η⁻¹ * (η * |a| - |b|) ^ 2 =
            η * a ^ 2 + η⁻¹ * b ^ 2 - 2 * |a * b| := by
          calc η⁻¹ * (η * |a| - |b|) ^ 2
              = (η⁻¹ * η) * (η * |a| ^ 2 - 2 * (|a| * |b|)) + η⁻¹ * |b| ^ 2 := by ring
            _ = η * a ^ 2 + η⁻¹ * b ^ 2 - 2 * |a * b| := by
                rw [inv_mul_cancel₀ hη_pos.ne', sq_abs, sq_abs, ← abs_mul a b]; ring
        linarith
      have htri : |(a + b) ^ 2 - a ^ 2| ≤ 2 * |a * b| + b ^ 2 := by
        rw [show (a + b) ^ 2 - a ^ 2 = 2 * (a * b) + b ^ 2 by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos two_pos, abs_sq]
      linarith
    have hdiff : |S_V x - S_φ x| ≤ η * S_φ x + (1 + η⁻¹) * S_R x := by
      have hsum_le := (Finset.abs_sum_le_sum_abs
        (fun i : Fin (n + 1) ↦
          (jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
            uStatMean μ h) ^ 2 - φ (x i)) Finset.univ).trans
        (Finset.sum_le_sum fun i _ ↦ hterm i)
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn1_pos.le)
      have hrew_l : ((n + 1 : ℕ) : ℝ)⁻¹ *
          |∑ i : Fin (n + 1),
            ((jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
              uStatMean μ h) ^ 2 - φ (x i))| = |S_V x - S_φ x| := by
        dsimp only [S_V, S_φ]
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn1_pos)]
      have hrew_r : ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1), (η * φ (x i) + (1 + η⁻¹) * (uStatJackknifeRem μ h x i) ^ 2) =
          η * S_φ x + (1 + η⁻¹) * S_R x := by
        dsimp only [S_φ, S_R]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      rwa [hrew_l, hrew_r] at hmul
    have htri2 : |S_V x - V| ≤ |S_V x - S_φ x| + |S_φ x - V| := by
      rw [show S_V x - V = (S_V x - S_φ x) + (S_φ x - V) by ring]
      exact abs_add_le _ _
    linarith
  have hSV_abs : Integrable (fun x ↦ |S_V x - V|) Pn1 :=
    (hS_V_int.sub (integrable_const V)).norm
  have hSφ_abs : Integrable (fun x ↦ |S_φ x - V|) Pn1 :=
    (hS_φ_int.sub (integrable_const V)).norm
  have hSR_comb_int : Integrable (fun x ↦ η * S_φ x + (1 + η⁻¹) * S_R x) Pn1 :=
    (hS_φ_int.const_mul η).add (hS_R_int.const_mul (1 + η⁻¹))
  have hRHS_int :
      Integrable (fun x ↦ |S_φ x - V| + (η * S_φ x + (1 + η⁻¹) * S_R x)) Pn1 :=
    hSφ_abs.add hSR_comb_int
  have hle_int : ∫ x, |S_V x - V| ∂Pn1 ≤
      (∫ x, |S_φ x - V| ∂Pn1) + (η * V + (1 + η⁻¹) * ∫ x, S_R x ∂Pn1) := by
    refine (integral_mono hSV_abs hRHS_int hpt_young).trans_eq ?_
    rw [integral_add hSφ_abs hSR_comb_int,
      integral_add (hS_φ_int.const_mul η) (hS_R_int.const_mul (1 + η⁻¹)),
      integral_const_mul, hS_φ_mean, integral_const_mul]
  have h1_lt : ∫ x, |S_φ x - V| ∂Pn1 < ε / 3 := by
    have h0 := hN₁ n (le_trans (le_max_left _ _) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h0
  have h2_lt : (1 + η⁻¹) * ∫ x, S_R x ∂Pn1 < ε / 3 := by
    have h0 := hN₂ n (le_trans (le_max_right _ _) hn)
    have hSR_nn : 0 ≤ (1 + η⁻¹) * ∫ x, S_R x ∂Pn1 :=
      mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr hn1_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hSR_nn] at h0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  dsimp only [S_V, V] at hle_int
  linarith

/-- **Arvesen's (1969) jackknife second-moment consistency in probability**: for a symmetric kernel
$h \in L^2(\mu^{\otimes (r + 1)})$ and any $\varepsilon > 0$,
$\frac{1}{n + 1}\sum_{i=0}^n (\widehat{V}_i(x) - \theta)^2$ converges in
$\mu^{\otimes (n + 1)}$-probability to $(r + 1)^2 \mathrm{Var}_\mu(g_1)$ as $n \to \infty$. -/
theorem tendsto_measureReal_abs_avg_jackknifePseudoValue_sub_sq_ge {r : ℕ}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ} (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {x : Fin (n + 1) → α |
        ε ≤ |((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1),
            (jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
              uStatMean μ h) ^ 2 -
          ((r + 1 : ℕ) : ℝ) ^ 2 * Var[uStatProj1 μ h; μ]|})
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by
    simpa only [zero_div] using
      (tendsto_integral_abs_avg_jackknifePseudoValue_sub_sq μ hh_meas hh_sym hh2).div_const ε)
  let Pn1 : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hg2 : MemLp (uStatProj1 μ h) 2 μ := memLp_two_uStatProj1 μ hh2
  have hS_V_int : Integrable (fun x : Fin (n + 1) → α ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1),
          (jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
            uStatMean μ h) ^ 2) Pn1 := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    have hVi : MemLp (fun x : Fin (n + 1) → α ↦
        jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i - uStatMean μ h)
        2 Pn1 := by
      rw [show (fun x : Fin (n + 1) → α ↦
          jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i - uStatMean μ h) =
          fun x ↦ uStatJackknifeRem μ h x i + ((r + 1 : ℕ) : ℝ) * uStatProj1 μ h (x i) from
        funext fun x ↦ by rw [uStatJackknifeRem_def]; ring]
      exact (memLp_two_uStatJackknifeRem μ hh2 i).add
        ((hg2.comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i)).const_mul _)
    exact hVi.integrable_sq
  exact measureReal_ge_le_integral_div
    (hS_V_int.sub (integrable_const _)).abs (fun _ ↦ abs_nonneg _) hε

private lemma tendsto_measureReal_exists_abs_comp_ge_sqrt_of_memLp_two
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {ψ : α → ℝ} (hψ2 : MemLp ψ 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {x : Fin (n + 1) → α |
        ∃ i : Fin (n + 1), δ * √((n + 1 : ℕ) : ℝ) ≤ |ψ (x i)|})
      atTop (𝓝 0) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  let g (n : ℕ) (a : α) : ℝ :=
    if δ * √((n + 1 : ℕ) : ℝ) ≤ |ψ a| then (ψ a) ^ 2 else 0
  have hg_aem (n : ℕ) : AEStronglyMeasurable (g n) μ := by
    have hset : MeasurableSet {t : ℝ | δ * √((n + 1 : ℕ) : ℝ) ≤ |t|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    have hm : Measurable (fun t : ℝ ↦ if δ * √((n + 1 : ℕ) : ℝ) ≤ |t| then t ^ 2 else 0) :=
      Measurable.ite hset (measurable_id.pow_const 2) measurable_const
    exact (hm.comp_aemeasurable hψ2.aemeasurable).aestronglyMeasurable
  have hg_le (n : ℕ) (a : α) : ‖g n a‖ ≤ (ψ a) ^ 2 := by
    dsimp only [g]; split_ifs <;> simp [Real.norm_of_nonneg (sq_nonneg _), sq_nonneg]
  have hg_int (n : ℕ) : Integrable (g n) μ :=
    hψ2.integrable_sq.mono' (hg_aem n) (Filter.Eventually.of_forall (hg_le n))
  have hg_tendsto : Tendsto (fun n : ℕ ↦ ∫ a, g n a ∂μ) atTop (𝓝 0) := by
    have hzero : ∫ a : α, (0 : ℝ) ∂μ = 0 := integral_zero α ℝ
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun a ↦ (ψ a) ^ 2)
      hg_aem hψ2.integrable_sq (fun n ↦ Filter.Eventually.of_forall (hg_le n)) ?_
    refine Filter.Eventually.of_forall fun a ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt ((|ψ a| / δ) ^ 2)
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun n hn ↦ ?_
    have hn_gt : (|ψ a| / δ) ^ 2 < ((n + 1 : ℕ) : ℝ) :=
      hK.trans_le (Nat.cast_le.mpr (le_trans hn (Nat.le_succ n)))
    have hnot : ¬ (δ * √((n + 1 : ℕ) : ℝ) ≤ |ψ a|) := by
      intro hle
      have hdiv : √((n + 1 : ℕ) : ℝ) ≤ |ψ a| / δ := (le_div_iff₀' hδ).mpr hle
      have hsq : ((n + 1 : ℕ) : ℝ) ≤ (|ψ a| / δ) ^ 2 := by
        rw [← Real.sq_sqrt (Nat.cast_nonneg (n + 1))]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiv 2
      linarith
    dsimp only [g]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by
    simpa only [zero_div] using hg_tendsto.div_const (δ ^ 2))
  let Pn1 : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  let F (x : Fin (n + 1) → α) : ℝ :=
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g n (x i)
  have hF_int : Integrable F Pn1 :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_eval_pi (hg_int n) i).const_mul _
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hn1_pos.le)
      (Finset.sum_nonneg fun i _ ↦ by dsimp only [g]; split_ifs <;> positivity)
  have hF_mean : ∫ x, F x ∂Pn1 = ∫ a, g n a ∂μ := by
    dsimp only [F]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_eval_pi (hg_int n) i]
    simp_rw [integral_comp_mp (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) _)
      (hg_int n).aestronglyMeasurable, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn1_pos.ne', one_mul]
  have hsub : {x : Fin (n + 1) → α |
      ∃ i : Fin (n + 1), δ * √((n + 1 : ℕ) : ℝ) ≤ |ψ (x i)|} ⊆
      {x : Fin (n + 1) → α | δ ^ 2 ≤ F x} := by
    rintro x ⟨i, hi⟩
    change δ ^ 2 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), g n (x j)
    have hgi : δ ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ g n (x i) := by
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h,
        ← sq_abs (ψ (x i)), ← Real.sq_sqrt hn1_pos.le, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hi 2
    have hgn_nn (j : Fin (n + 1)) : 0 ≤ g n (x j) := by
      dsimp only [g]; split_ifs <;> positivity
    have hsum_le : δ ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ ∑ j : Fin (n + 1), g n (x j) :=
      hgi.trans (Finset.single_le_sum (f := fun j : Fin (n + 1) ↦ g n (x j))
        (fun j _ ↦ hgn_nn j) (Finset.mem_univ i))
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn1_pos.le)
    have hlhs : ((n + 1 : ℕ) : ℝ)⁻¹ * (δ ^ 2 * ((n + 1 : ℕ) : ℝ)) = δ ^ 2 := by
      field_simp [hn1_pos.ne']
    rwa [hlhs] at hmul
  rw [← hF_mean]
  exact (measureReal_mono hsub).trans (measureReal_ge_le_integral_div hF_int hF_nn hδ2)

/-- **Maximal Tukey jackknife pseudo-value deviation bound**: for a symmetric kernel
$h \in L^2(\mu^{\otimes (r + 1)})$ and any $\varepsilon > 0$,
$\max_{i \in \mathrm{Fin}\,(n + 1)} |\widehat{V}_i(x) - \theta| = o_p((n + 1)^{1/2})$ under
$\mu^{\otimes (n + 1)}$. -/
theorem tendsto_measureReal_exists_abs_jackknifePseudoValue_sub_ge_sqrt {r : ℕ}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ} (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {x : Fin (n + 1) → α |
        ∃ i : Fin (n + 1),
          ε * √((n + 1 : ℕ) : ℝ) ≤
            |jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
              uStatMean μ h|})
      atTop (𝓝 0) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  let ψ : α → ℝ := fun a ↦ ((r + 1 : ℕ) : ℝ) * uStatProj1 μ h a
  have hψ2 : MemLp ψ 2 μ := (memLp_two_uStatProj1 μ hh2).const_mul _
  have h1 := tendsto_measureReal_exists_abs_comp_ge_sqrt_of_memLp_two μ hψ2 hε2
  have h2 := tendsto_measureReal_exists_abs_uStatJackknifeRem_ge_sqrt μ hh_meas hh_sym hh2 hε2
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by
    simpa only [add_zero] using h1.add h2)
  have hsub :
      {x : Fin (n + 1) → α |
        ∃ i : Fin (n + 1),
          ε * √((n + 1 : ℕ) : ℝ) ≤
            |jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
              uStatMean μ h|} ⊆
      {x : Fin (n + 1) → α |
        ∃ i : Fin (n + 1), (ε / 2) * √((n + 1 : ℕ) : ℝ) ≤ |ψ (x i)|} ∪
      {x : Fin (n + 1) → α |
        ∃ i : Fin (n + 1),
          (ε / 2) * √((n + 1 : ℕ) : ℝ) ≤ |uStatJackknifeRem μ h x i|} := by
    rintro x ⟨i, hi⟩
    have hdecomp : jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
        uStatMean μ h = ψ (x i) + uStatJackknifeRem μ h x i := by
      dsimp only [ψ]; rw [uStatJackknifeRem_def]; ring
    rw [hdecomp] at hi
    have htri := hi.trans (abs_add_le (ψ (x i)) (uStatJackknifeRem μ h x i))
    by_cases hψ_ge : (ε / 2) * √((n + 1 : ℕ) : ℝ) ≤ |ψ (x i)|
    · exact Or.inl ⟨i, hψ_ge⟩
    · exact Or.inr ⟨i, by linarith⟩
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end Asymptotics

/-! ### 4. Concrete Degree-2 Pairwise-Product Witnesses -/

section Witnesses

private lemma isSymmetricKernel_rademacherPairProd :
    IsSymmetricKernel rademacherPairProd :=
  fun e y ↦ isSymmetricStatistic_rademacherPairProd y e

/-- Concrete degree-$2$ witness on $\mathrm{Fin}\,3 \to \mathbb{R}$: the delete-one jackknife
replicate mean of `orderedUStatistic rademacherPairProd` coincides with
`orderedUStatistic rademacherPairProd x`, and its Quenouille jackknife bias vanishes. -/
theorem jackknifeMean_orderedUStatistic_rademacherPairProd (x : Fin 3 → ℝ) :
    jackknifeMean (orderedUStatistic rademacherPairProd) x =
      orderedUStatistic rademacherPairProd x ∧
    jackknifeBias (orderedUStatistic rademacherPairProd)
      (orderedUStatistic rademacherPairProd) x = 0 :=
  ⟨jackknifeMean_orderedUStatistic (r := 1) (n := 2) (le_refl 2) rademacherPairProd x,
    jackknifeBias_orderedUStatistic (r := 1) (n := 2) (le_refl 2) rademacherPairProd x⟩

/-- Concrete degree-$2$ witness on $\mathrm{Fin}\,3 \to \mathbb{R}$: for every coordinate
$i \in \mathrm{Fin}\,3$, the $i$-th Tukey jackknife pseudo-value of
`orderedUStatistic rademacherPairProd` satisfies the exact conditional degree-$1$ leave-one-out
decomposition and averages over $i \in \mathrm{Fin}\,3$ to
`orderedUStatistic rademacherPairProd x`. -/
theorem jackknifePseudoValue_orderedUStatistic_rademacherPairProd
    (x : Fin 3 → ℝ) (i : Fin 3) :
    jackknifePseudoValue (orderedUStatistic rademacherPairProd)
        (orderedUStatistic rademacherPairProd) x i =
      2 * orderedUStatistic (fun y : Fin 1 → ℝ ↦ rademacherPairProd (Fin.cons (x i) y))
        (i.removeNth x) -
        jackknifeReplicate (orderedUStatistic rademacherPairProd) x i ∧
    ((3 : ℝ)⁻¹ * ∑ j : Fin 3,
      jackknifePseudoValue (orderedUStatistic rademacherPairProd)
        (orderedUStatistic rademacherPairProd) x j =
      orderedUStatistic rademacherPairProd x) := by
  refine ⟨?_, ?_⟩
  · simpa using jackknifePseudoValue_orderedUStatistic_eq (r := 1) (n := 2) (le_refl 2)
      isSymmetricKernel_rademacherPairProd x i
  · simpa using avg_jackknifePseudoValue_orderedUStatistic (r := 1) (n := 2) (le_refl 2)
      rademacherPairProd x

end Witnesses

end ProbabilityTheory
