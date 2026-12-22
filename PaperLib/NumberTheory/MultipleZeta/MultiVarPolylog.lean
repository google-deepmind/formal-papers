module

public import PaperLib.NumberTheory.MultipleZeta.EulerSum
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
public import PaperLib.NumberTheory.MultipleZeta.SeqHarmonicSum

/-!
# Multi-Variable Multiple Harmonic Sums and Polylogarithms

This module develops finite multi-variable multiple harmonic sums
$Z_n(k_1, \dots, k_r; x_1, \dots, x_r)$ and star sums
$Z_n^\star(k_1, \dots, k_r; x_1, \dots, x_r)$ together with their complex limits, the
multi-variable multiple polylogarithms $\mathrm{Li}_{k_1, \dots, k_r}(x_1, \dots, x_r)$ and
$\mathrm{Li}_{k_1, \dots, k_r}^\star(x_1, \dots, x_r)$, establishing:
* recursive definitions via `MultipleZeta.seqHarmonicSum` and `MultipleZeta.seqHarmonicStarSum`,
  boundary evaluations, upper-endpoint step recurrences, and monotone-tuple expansions;
* absolute summability, convergence of finite partial sums, and outer single-series expansions on
  the open prefix-product domain $\bigl|\prod_{i=1}^j x_i\bigr| < 1$ and on the closed
  prefix-product domain $\bigl|\prod_{i=1}^j x_i\bigr| \le 1$ when $k_1 \ge 2$ and
  $k_2, \dots, k_r \ge 1$;
* specialization bridges to `MultipleZeta.multiplePolylog`, `MultipleZeta.multipleZeta`, and
  `MultipleZeta.multipleZetaStar`;
* logarithmic-power growth bounds on `MultipleZeta.mvHarmonicSum` and
  `MultipleZeta.mvHarmonicStarSum` (and their head-weighted variants) on closed prefix-product
  domains;
* Abel summation-by-parts convergence (`MultipleZeta.tendsto_sum_mul_pow_of_summable_diff`) and
  conditional convergence of both `MultipleZeta.mvHarmonicSum` and
  `MultipleZeta.mvHarmonicStarSum` on the closed unit polydisc $|x_i| \le 1$ whenever $k_i \ge 1$
  and $(k_1, x_1) \ne (1, 1)$.

## Main declarations

- `MultipleZeta.mvHarmonicSum`, `MultipleZeta.mvHarmonicStarSum`, `MultipleZeta.mvPolylog`,
  `MultipleZeta.mvPolylogStar`: finite multi-variable harmonic and star sums and multi-variable
  multiple and star polylogarithms
- `MultipleZeta.mvHarmonicSum_eq_sum_strictAnti`, `MultipleZeta.mvHarmonicStarSum_eq_sum_antitone`:
  representations over strictly antitone and antitone tuples in $\mathrm{Fin}\,n$
- `MultipleZeta.summable_mvPolylogStar_of_norm_prod_take_lt_one`,
  `MultipleZeta.summable_mvPolylog_of_norm_prod_take_lt_one`,
  `MultipleZeta.tendsto_mvHarmonicSum_of_norm_prod_take_lt_one`,
  `MultipleZeta.tendsto_mvHarmonicStarSum_of_norm_prod_take_lt_one`,
  `MultipleZeta.mvPolylog_cons_eq_tsum_of_norm_prod_take_lt_one`: open prefix-product summability,
  partial-sum convergence, and outer single-series expansion
- `MultipleZeta.summable_norm_mvPolylogStar_cons_of_two_le`,
  `MultipleZeta.mvPolylog_cons_eq_tsum_of_two_le`,
  `MultipleZeta.tendsto_mvHarmonicSum_cons_of_two_le`,
  `MultipleZeta.tendsto_mvHarmonicStarSum_cons_of_two_le`: closed prefix-product absolute
  summability and convergence for $k_1 \ge 2$
- `MultipleZeta.mvPolylog_cons_replicate_one_eq_multiplePolylog`,
  `MultipleZeta.mvPolylog_replicate_one_eq_multipleZeta`,
  `MultipleZeta.mvPolylogStar_replicate_one_eq_multipleZetaStar`: specialization bridges to
  single-variable multiple polylogarithms, MZVs, and MZSVs
- `MultipleZeta.norm_mvHarmonicStarSum_le_log_pow`, `MultipleZeta.norm_mvHarmonicSum_le_log_pow`,
  `MultipleZeta.norm_mul_pow_mvHarmonicSum_le_log_pow`,
  `MultipleZeta.norm_mul_pow_mvHarmonicStarSum_le_log_pow`: logarithmic-power growth bounds on
  closed prefix-product domains
- `MultipleZeta.tendsto_sum_mul_pow_of_summable_diff`,
  `MultipleZeta.tendsto_mvHarmonicSum_of_norm_le_one`,
  `MultipleZeta.tendsto_mvHarmonicStarSum_of_norm_le_one`: Abel summation by parts and closed unit
  polydisc convergence for $(k_1, x_1) \ne (1, 1)$

## References

* Ce Xu, Jianqiang Zhao, *Explicit Relations of Some Variants of Convoluted Multiple Zeta
  Values*, arXiv:2103.01377 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultipleZeta

open Filter Finset
open scoped Topology

section Definitions

/-- Finite multi-variable multiple harmonic sum
$Z_n(k_1, \dots, k_r; x_1, \dots, x_r) =
  \sum_{n \ge m_1 > \cdots > m_r \ge 1}
    \frac{x_1^{m_1} \cdots x_r^{m_r}}{m_1^{k_1} \cdots m_r^{k_r}}$,
truncated to depth $\min(|\mathbf{k}|, |\mathbf{x}|)$ with $Z_n(\varnothing; \mathbf{x}) =
Z_n(\mathbf{k}; \varnothing) = 1$. -/
noncomputable def mvHarmonicSum (n : ℕ) (k : List ℕ) (x : List ℂ) : ℂ :=
  seqHarmonicSum n (List.zipWith (fun kj xj m ↦ xj ^ m / (m : ℂ) ^ kj) k x)

/-- Finite multi-variable multiple harmonic star sum
$Z_n^\star(k_1, \dots, k_r; x_1, \dots, x_r) =
  \sum_{n \ge m_1 \ge \cdots \ge m_r \ge 1}
    \frac{x_1^{m_1} \cdots x_r^{m_r}}{m_1^{k_1} \cdots m_r^{k_r}}$,
truncated to depth $\min(|\mathbf{k}|, |\mathbf{x}|)$ with $Z_n^\star(\varnothing; \mathbf{x}) =
Z_n^\star(\mathbf{k}; \varnothing) = 1$. -/
noncomputable def mvHarmonicStarSum (n : ℕ) (k : List ℕ) (x : List ℂ) : ℂ :=
  seqHarmonicStarSum n (List.zipWith (fun kj xj m ↦ xj ^ m / (m : ℂ) ^ kj) k x)

/-- Multi-variable multiple polylogarithm $\mathrm{Li}_{k_1, \dots, k_r}(x_1, \dots, x_r)$,
defined as the limit of `MultipleZeta.mvHarmonicSum` along `Filter.atTop`. -/
noncomputable def mvPolylog (k : List ℕ) (x : List ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun n ↦ mvHarmonicSum n k x)

/-- Multi-variable multiple star polylogarithm
$\mathrm{Li}_{k_1, \dots, k_r}^\star(x_1, \dots, x_r)$,
defined as the limit of `MultipleZeta.mvHarmonicStarSum` along `Filter.atTop`. -/
noncomputable def mvPolylogStar (k : List ℕ) (x : List ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun n ↦ mvHarmonicStarSum n k x)

/-- Explicit definition of `MultipleZeta.mvHarmonicSum` via `MultipleZeta.seqHarmonicSum`. -/
theorem mvHarmonicSum_def (n : ℕ) (k : List ℕ) (x : List ℂ) :
    mvHarmonicSum n k x =
      seqHarmonicSum n (List.zipWith (fun kj xj m ↦ xj ^ m / (m : ℂ) ^ kj) k x) := rfl

/-- Explicit definition of `MultipleZeta.mvHarmonicStarSum` via
`MultipleZeta.seqHarmonicStarSum`. -/
theorem mvHarmonicStarSum_def (n : ℕ) (k : List ℕ) (x : List ℂ) :
    mvHarmonicStarSum n k x =
      seqHarmonicStarSum n (List.zipWith (fun kj xj m ↦ xj ^ m / (m : ℂ) ^ kj) k x) := rfl

/-- Explicit limit definition of `MultipleZeta.mvPolylog`. -/
theorem mvPolylog_def (k : List ℕ) (x : List ℂ) :
    mvPolylog k x = Filter.limUnder Filter.atTop (fun n ↦ mvHarmonicSum n k x) := rfl

/-- Explicit limit definition of `MultipleZeta.mvPolylogStar`. -/
theorem mvPolylogStar_def (k : List ℕ) (x : List ℂ) :
    mvPolylogStar k x = Filter.limUnder Filter.atTop (fun n ↦ mvHarmonicStarSum n k x) := rfl

/-- Empty-weight evaluation $Z_n(\varnothing; \mathbf{x}) = 1$. -/
@[simp, grind =] theorem mvHarmonicSum_nil_left (n : ℕ) (x : List ℂ) :
    mvHarmonicSum n [] x = 1 := rfl

/-- Empty-variable evaluation $Z_n(\mathbf{k}; \varnothing) = 1$. -/
@[simp, grind =] theorem mvHarmonicSum_nil_right (n : ℕ) (k : List ℕ) :
    mvHarmonicSum n k [] = 1 := by simp [mvHarmonicSum_def]

/-- Empty-weight star evaluation $Z_n^\star(\varnothing; \mathbf{x}) = 1$. -/
@[simp, grind =] theorem mvHarmonicStarSum_nil_left (n : ℕ) (x : List ℂ) :
    mvHarmonicStarSum n [] x = 1 := rfl

/-- Empty-variable star evaluation $Z_n^\star(\mathbf{k}; \varnothing) = 1$. -/
@[simp, grind =] theorem mvHarmonicStarSum_nil_right (n : ℕ) (k : List ℕ) :
    mvHarmonicStarSum n k [] = 1 := by simp [mvHarmonicStarSum_def]

/-- Empty-weight evaluation $\mathrm{Li}_{\varnothing}(\mathbf{x}) = 1$. -/
@[simp, grind =] theorem mvPolylog_nil_left (x : List ℂ) : mvPolylog [] x = 1 :=
  tendsto_const_nhds.limUnder_eq

/-- Empty-variable evaluation $\mathrm{Li}_{\mathbf{k}}(\varnothing) = 1$. -/
@[simp, grind =] theorem mvPolylog_nil_right (k : List ℕ) : mvPolylog k [] = 1 := by
  simp_rw [mvPolylog_def, mvHarmonicSum_nil_right]; exact tendsto_const_nhds.limUnder_eq

/-- Empty-weight star evaluation $\mathrm{Li}_{\varnothing}^\star(\mathbf{x}) = 1$. -/
@[simp, grind =] theorem mvPolylogStar_nil_left (x : List ℂ) : mvPolylogStar [] x = 1 :=
  tendsto_const_nhds.limUnder_eq

/-- Empty-variable star evaluation $\mathrm{Li}_{\mathbf{k}}^\star(\varnothing) = 1$. -/
@[simp, grind =] theorem mvPolylogStar_nil_right (k : List ℕ) : mvPolylogStar k [] = 1 := by
  simp_rw [mvPolylogStar_def, mvHarmonicStarSum_nil_right]; exact tendsto_const_nhds.limUnder_eq

/-- Recursive head-unfolding step for `MultipleZeta.mvHarmonicSum`. -/
@[simp, grind =] theorem mvHarmonicSum_cons (n k₁ : ℕ) (ks : List ℕ) (x₁ : ℂ) (xs : List ℂ) :
    mvHarmonicSum n (k₁ :: ks) (x₁ :: xs) =
      ∑ m ∈ Finset.Icc 1 n, x₁ ^ m / (m : ℂ) ^ k₁ * mvHarmonicSum (m - 1) ks xs := rfl

/-- Recursive head-unfolding step for `MultipleZeta.mvHarmonicStarSum`. -/
@[simp, grind =] theorem mvHarmonicStarSum_cons (n k₁ : ℕ) (ks : List ℕ) (x₁ : ℂ) (xs : List ℂ) :
    mvHarmonicStarSum n (k₁ :: ks) (x₁ :: xs) =
      ∑ m ∈ Finset.Icc 1 n, x₁ ^ m / (m : ℂ) ^ k₁ * mvHarmonicStarSum m ks xs := rfl

/-- Upper-endpoint step recurrence for `MultipleZeta.mvHarmonicSum`:
$Z_{n+1}(k_1 :: \mathrm{ks}; x_1 :: \mathrm{xs}) =
  Z_n(k_1 :: \mathrm{ks}; x_1 :: \mathrm{xs}) +
  \frac{x_1^{n+1}}{(n + 1)^{k_1}} Z_n(\mathrm{ks}; \mathrm{xs})$. -/
@[grind =] theorem mvHarmonicSum_succ (n k₁ : ℕ) (ks : List ℕ) (x₁ : ℂ) (xs : List ℂ) :
    mvHarmonicSum (n + 1) (k₁ :: ks) (x₁ :: xs) =
      mvHarmonicSum n (k₁ :: ks) (x₁ :: xs) +
        x₁ ^ (n + 1) / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks xs := by
  simpa only [mvHarmonicSum_def, List.zipWith_cons_cons, Nat.cast_add, Nat.cast_one] using
    seqHarmonicSum_succ n (fun m ↦ x₁ ^ m / (m : ℂ) ^ k₁)
      (List.zipWith (fun kj xj m ↦ xj ^ m / (m : ℂ) ^ kj) ks xs)

/-- Upper-endpoint step recurrence for `MultipleZeta.mvHarmonicStarSum`:
$Z_{n+1}^\star(k_1 :: \mathrm{ks}; x_1 :: \mathrm{xs}) =
  Z_n^\star(k_1 :: \mathrm{ks}; x_1 :: \mathrm{xs}) +
  \frac{x_1^{n+1}}{(n + 1)^{k_1}} Z_{n+1}^\star(\mathrm{ks}; \mathrm{xs})$. -/
@[grind =] theorem mvHarmonicStarSum_succ (n k₁ : ℕ) (ks : List ℕ) (x₁ : ℂ) (xs : List ℂ) :
    mvHarmonicStarSum (n + 1) (k₁ :: ks) (x₁ :: xs) =
      mvHarmonicStarSum n (k₁ :: ks) (x₁ :: xs) +
        x₁ ^ (n + 1) / (n + 1 : ℂ) ^ k₁ * mvHarmonicStarSum (n + 1) ks xs := by
  simpa only [mvHarmonicStarSum_def, List.zipWith_cons_cons, Nat.cast_add, Nat.cast_one] using
    seqHarmonicStarSum_succ n (fun m ↦ x₁ ^ m / (m : ℂ) ^ k₁)
      (List.zipWith (fun kj xj m ↦ xj ^ m / (m : ℂ) ^ kj) ks xs)

/-- Depth-$1$ evaluation $Z_n([k_1]; [x_1]) = \sum_{m=1}^n x_1^m / m^{k_1}$. -/
@[grind =] theorem mvHarmonicSum_singleton (n k₁ : ℕ) (x₁ : ℂ) :
    mvHarmonicSum n [k₁] [x₁] = ∑ m ∈ Finset.Icc 1 n, x₁ ^ m / (m : ℂ) ^ k₁ := by
  simp only [mvHarmonicSum_cons, mvHarmonicSum_nil_left, mul_one]

/-- Depth-$1$ star evaluation $Z_n^\star([k_1]; [x_1]) = \sum_{m=1}^n x_1^m / m^{k_1}$. -/
@[grind =] theorem mvHarmonicStarSum_singleton (n k₁ : ℕ) (x₁ : ℂ) :
    mvHarmonicStarSum n [k₁] [x₁] = ∑ m ∈ Finset.Icc 1 n, x₁ ^ m / (m : ℂ) ^ k₁ := by
  simp only [mvHarmonicStarSum_cons, mvHarmonicStarSum_nil_left, mul_one]

/-- At upper bound $n = 0$, `mvHarmonicSum 0 k x = 0` whenever both `k` and `x` are nonempty. -/
@[simp, grind =] theorem mvHarmonicSum_zero_of_ne_nil {k : List ℕ} {x : List ℂ} (hk : k ≠ [])
    (hx : x ≠ []) : mvHarmonicSum 0 k x = 0 := by
  cases k with
  | nil => contradiction
  | cons _ _ => cases x with | nil => contradiction | cons _ _ => simp

/-- At upper bound $n = 0$, `mvHarmonicStarSum 0 k x = 0` whenever both `k` and `x` are
nonempty. -/
@[simp, grind =] theorem mvHarmonicStarSum_zero_of_ne_nil {k : List ℕ} {x : List ℂ} (hk : k ≠ [])
    (hx : x ≠ []) : mvHarmonicStarSum 0 k x = 0 := by
  cases k with
  | nil => contradiction
  | cons _ _ => cases x with | nil => contradiction | cons _ _ => simp

private lemma sum_strictAnti_fin_cast {α : Type*} [CommSemiring α] {n r₁ r₂ : ℕ} (h : r₁ = r₂)
    (g : Fin r₁ → Fin n → α) :
    (∑ u : {u : Fin r₁ → Fin n // StrictAnti u}, ∏ i : Fin r₁, g i (u.val i)) =
      ∑ u : {u : Fin r₂ → Fin n // StrictAnti u}, ∏ i : Fin r₂, g (i.cast h.symm) (u.val i) := by
  subst h; rfl

private lemma sum_antitone_fin_cast {α : Type*} [CommSemiring α] {n r₁ r₂ : ℕ} (h : r₁ = r₂)
    (g : Fin r₁ → Fin n → α) :
    (∑ u : {u : Fin r₁ → Fin n // Antitone u}, ∏ i : Fin r₁, g i (u.val i)) =
      ∑ u : {u : Fin r₂ → Fin n // Antitone u}, ∏ i : Fin r₂, g (i.cast h.symm) (u.val i) := by
  subst h; rfl

/-- Representation of `MultipleZeta.mvHarmonicSum` for equal-length tuples `k` and `x` as a sum over
strictly antitone tuples `u : Fin k.length → Fin n` via $m_i = u(i) + 1$. -/
theorem mvHarmonicSum_eq_sum_strictAnti {n : ℕ} {k : List ℕ} {x : List ℂ}
    (hlen : k.length = x.length) :
    mvHarmonicSum n k x = ∑ u : {u : Fin k.length → Fin n // StrictAnti u},
      ∏ i : Fin k.length,
        x[i.cast hlen] ^ ((u.val i : ℕ) + 1) / (((u.val i : ℕ) + 1 : ℂ) ^ k[i]) := by
  have hzl : (List.zipWith (fun kj xj (m : ℕ) ↦ xj ^ m / (m : ℂ) ^ kj) k x).length = k.length := by
    simp [hlen]
  rw [mvHarmonicSum_def, seqHarmonicSum_eq_sum_strictAnti]
  refine (sum_strictAnti_fin_cast hzl (fun i m ↦
    (List.zipWith (fun kj xj (m : ℕ) ↦ xj ^ m / (m : ℂ) ^ kj) k x)[i] ((m : ℕ) + 1))).trans ?_
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Representation of `MultipleZeta.mvHarmonicStarSum` for equal-length tuples `k` and `x` as a sum
over antitone tuples `u : Fin k.length → Fin n` via $m_i = u(i) + 1$. -/
theorem mvHarmonicStarSum_eq_sum_antitone {n : ℕ} {k : List ℕ} {x : List ℂ}
    (hlen : k.length = x.length) :
    mvHarmonicStarSum n k x = ∑ u : {u : Fin k.length → Fin n // Antitone u},
      ∏ i : Fin k.length,
        x[i.cast hlen] ^ ((u.val i : ℕ) + 1) / (((u.val i : ℕ) + 1 : ℂ) ^ k[i]) := by
  have hzl : (List.zipWith (fun kj xj (m : ℕ) ↦ xj ^ m / (m : ℂ) ^ kj) k x).length = k.length := by
    simp [hlen]
  rw [mvHarmonicStarSum_def, seqHarmonicStarSum_eq_sum_antitone]
  refine (sum_antitone_fin_cast hzl (fun i m ↦
    (List.zipWith (fun kj xj (m : ℕ) ↦ xj ^ m / (m : ℂ) ^ kj) k x)[i] ((m : ℕ) + 1))).trans ?_
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by simp

/-- At all-unit arguments $x = (1, \dots, 1)$, `MultipleZeta.mvHarmonicStarSum` coincides with
`(MultipleZeta.unsignedHarmonicStar n k : ℂ)`. -/
@[simp, grind =] theorem mvHarmonicStarSum_replicate_one (n : ℕ) (k : List ℕ) :
    mvHarmonicStarSum n k (List.replicate k.length 1) = (unsignedHarmonicStar n k : ℂ) := by
  rw [mvHarmonicStarSum_eq_sum_antitone (by simp), unsignedHarmonicStar_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp

end Definitions

section PolydiscSummability

private lemma strictAnti_fin_cons {α : Type*} [Preorder α] {r : ℕ} {head : α}
    {tail : Fin r → α} (hhead : ∀ i : Fin r, tail i < head) (htail : StrictAnti tail) :
    StrictAnti (Fin.cons head tail) := fun i₁ i₂ ↦ by
  refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact (lt_irrefl _ hi).elim
  · simpa using hhead i₂'
  · exact (not_lt_of_ge (Fin.zero_le _) hi).elim
  · simpa using htail (Fin.succ_lt_succ_iff.mp hi)

private lemma antitone_fin_cons {α : Type*} [Preorder α] {r : ℕ} {head : α}
    {tail : Fin r → α} (hhead : ∀ i : Fin r, tail i ≤ head) (htail : Antitone tail) :
    Antitone (Fin.cons head tail) := fun i₁ i₂ ↦ by
  refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact le_rfl
  · simpa using hhead i₂'
  · exact absurd hi (not_le_of_gt (Fin.succ_pos i₁'))
  · simpa using htail (Fin.succ_le_succ_iff.mp hi)

private lemma summable_strictAnti_of_antitone {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {r : ℕ} (f : (Fin r → ℕ) → α)
    (hf : Summable (fun u : {u : Fin r → ℕ // Antitone u} ↦ f u.val)) :
    Summable (fun u : {u : Fin r → ℕ // StrictAnti u} ↦ f u.val) := by
  let emb : {u : Fin r → ℕ // StrictAnti u} → {u : Fin r → ℕ // Antitone u} :=
    fun u ↦ ⟨u.val, u.property.antitone⟩
  exact (hf.comp_injective (i := emb) fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)).congr
    fun _ ↦ rfl

private lemma norm_nat_add_one_complex (n : ℕ) : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
  rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private lemma tendsto_sum_finSubtype_tsum {r : ℕ} (P_fin : ∀ n, (Fin r → Fin n) → Prop)
    [∀ n, DecidablePred (P_fin n)] (P_nat : (Fin r → ℕ) → Prop)
    (hiff : ∀ {n : ℕ} (u : Fin r → Fin n), P_fin n u ↔ P_nat (fun i ↦ (u i : ℕ)))
    {f : {v : Fin r → ℕ // P_nat v} → ℂ} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ∑ u : {u : Fin r → Fin n // P_fin n u},
      f ⟨fun i ↦ (u.val i : ℕ), (hiff u.val).mp u.property⟩) atTop (𝓝 (∑' v, f v)) := by
  let emb : ∀ n : ℕ, {u : Fin r → Fin n // P_fin n u} ↪ {v : Fin r → ℕ // P_nat v} :=
    fun n ↦ ⟨fun u ↦ ⟨fun i ↦ (u.val i : ℕ), (hiff u.val).mp u.property⟩,
      fun u₁ u₂ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (congrFun (Subtype.mk.inj h) i))⟩
  have hS : Tendsto (fun n : ℕ ↦ Finset.univ.map (emb n)) atTop atTop :=
    tendsto_atTop.mpr fun F ↦ eventually_atTop.mpr
      ⟨F.sup (fun v ↦ Finset.univ.sup (fun i ↦ v.val i + 1)), fun n hn v hv ↦ Finset.mem_map.mpr
        ⟨⟨fun i ↦ ⟨v.val i, by
          have h1 := Finset.le_sup (f := fun j ↦ v.val j + 1) (Finset.mem_univ i)
          have h2 := Finset.le_sup (f := fun w ↦ Finset.univ.sup (fun j ↦ w.val j + 1)) hv
          omega⟩, (hiff _).mpr v.property⟩, Finset.mem_univ _, rfl⟩⟩
  exact (hf.hasSum.comp hS).congr fun _ ↦ by
    dsimp only [Function.comp_def]; rw [Finset.sum_map]; rfl

private lemma tendsto_sum_finStrictAnti_tsum_complex {r : ℕ}
    {f : {v : Fin r → ℕ // StrictAnti v} → ℂ} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ∑ u : {u : Fin r → Fin n // StrictAnti u},
      f ⟨fun i ↦ (u.val i : ℕ), fun _ _ hij ↦ u.property hij⟩) atTop (𝓝 (∑' v, f v)) :=
  tendsto_sum_finSubtype_tsum (fun _ ↦ StrictAnti) StrictAnti
    (fun _ ↦ ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ Fin.lt_def.mpr (h hij)⟩) hf

private lemma tendsto_sum_finAntitone_tsum_complex {r : ℕ}
    {f : {v : Fin r → ℕ // Antitone v} → ℂ} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ∑ u : {u : Fin r → Fin n // Antitone u},
      f ⟨fun i ↦ (u.val i : ℕ), fun _ _ hij ↦ u.property hij⟩) atTop (𝓝 (∑' v, f v)) :=
  tendsto_sum_finSubtype_tsum (fun _ ↦ Antitone) Antitone
    (fun _ ↦ ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ Fin.le_def.mpr (h hij)⟩) hf

private lemma norm_list_prod (l : List ℂ) : ‖l.prod‖ = (l.map (‖·‖)).prod := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private lemma fin_prod_getElem_eq_prod (l : List ℝ) :
    (∏ i : Fin l.length, l[i]) = l.prod := by simp

private lemma prod_pow_antitone_le_pow_head :
    ∀ b : List ℝ, (∀ t ∈ b, 0 ≤ t) → ∀ (hne : b ≠ []) {M : ℝ}, 0 ≤ M →
      (∀ j < b.length, (b.take (j + 1)).prod ≤ M) →
      ∀ w : Fin b.length → ℕ, Antitone w →
        ∏ i : Fin b.length, b[i] ^ w i ≤ M ^ w ⟨0, List.length_pos_iff.mpr hne⟩ := by
  intro b; induction b using List.reverseRecOn with
  | nil => intro _ hne; contradiction
  | append_singleton bs b_last ih =>
    intro hb0 _ M hM0 hpref w hw
    rcases eq_or_ne bs [] with rfl | hbs
    · simp only [List.nil_append, List.length_singleton] at w hw hpref ⊢
      rw [Fin.prod_univ_one]
      exact pow_le_pow_left₀ (hb0 b_last (by simp)) (by simpa using hpref 0 (Nat.succ_pos 0)) _
    · have hlen : (bs ++ [b_last]).length = bs.length + 1 := by simp
      let lastIdx : Fin (bs ++ [b_last]).length := ⟨bs.length, by simp⟩
      have hw_ge : ∀ i : Fin bs.length, w lastIdx ≤ w ⟨i.val, by simp⟩ := fun i ↦
        hw (Fin.mk_le_mk.mpr (le_of_lt i.isLt))
      let w' : Fin bs.length → ℕ := fun i ↦ w ⟨i.val, by simp⟩ - w lastIdx
      have hih := ih (fun t ht ↦ hb0 t (List.mem_append_left _ ht)) hbs hM0
        (fun j hj ↦ by
          have h1 := hpref j (by simp; omega)
          rwa [List.take_append_of_le_length (by omega)] at h1)
        w' (fun _ _ hij ↦ Nat.sub_le_sub_right (hw hij) _)
      have hprod_all : (bs ++ [b_last]).prod ≤ M := by
        have h1 := hpref bs.length (by simp); rwa [← hlen, List.take_length] at h1
      have hprod_nonneg : 0 ≤ (bs ++ [b_last]).prod := List.prod_nonneg hb0
      have hsplit : (∏ i : Fin (bs ++ [b_last]).length, (bs ++ [b_last])[i] ^ w i) =
          (∏ i : Fin bs.length, bs[i] ^ w' i) * (bs ++ [b_last]).prod ^ w lastIdx := by
        rw [← (finCongr hlen.symm).prod_comp, Fin.prod_univ_castSucc]
        have hhead_prod : (∏ i : Fin bs.length,
            (bs ++ [b_last])[finCongr hlen.symm i.castSucc] ^ w (finCongr hlen.symm i.castSucc)) =
            (∏ i : Fin bs.length, bs[i] ^ w' i) * (∏ i : Fin bs.length, bs[i]) ^ w lastIdx := by
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hget : (bs ++ [b_last])[finCongr hlen.symm i.castSucc] = bs[i] := by
            simp [List.getElem_append_left i.isLt]
          have hw_eq : w (finCongr hlen.symm i.castSucc) = w' i + w lastIdx :=
            (Nat.sub_add_cancel (hw_ge i)).symm
          rw [hget, hw_eq, pow_add]
        have hlast_get : (bs ++ [b_last])[finCongr hlen.symm (Fin.last bs.length)] = b_last := by
          simp
        have hw_last : w (finCongr hlen.symm (Fin.last bs.length)) = w lastIdx := rfl
        rw [hhead_prod, hlast_get, hw_last, mul_assoc, ← mul_pow, List.prod_append,
          List.prod_singleton, fin_prod_getElem_eq_prod]
      rw [hsplit]
      have h0_ge : w lastIdx ≤ w ⟨0, by simp⟩ := hw (Fin.mk_le_mk.mpr (Nat.zero_le _))
      calc (∏ i : Fin bs.length, bs[i] ^ w' i) * (bs ++ [b_last]).prod ^ w lastIdx
          ≤ M ^ w' ⟨0, List.length_pos_iff.mpr hbs⟩ * M ^ w lastIdx :=
            mul_le_mul hih (pow_le_pow_left₀ hprod_nonneg hprod_all _)
              (pow_nonneg hprod_nonneg _) (pow_nonneg hM0 _)
        _ = M ^ w ⟨0, by simp⟩ := by rw [← pow_add, Nat.sub_add_cancel h0_ge]

private lemma norm_prod_mvTerm_le_pow {k : List ℕ} {x : List ℂ} (hlen : k.length = x.length)
    (hne : k ≠ []) {M : ℝ} (hM0 : 0 ≤ M)
    (hpref : ∀ j < x.length, ‖(x.take (j + 1)).prod‖ ≤ M)
    (u : Fin k.length → ℕ) (hu : Antitone u) :
    ‖∏ i : Fin k.length, x[i.cast hlen] ^ (u i + 1) / ((u i + 1 : ℂ) ^ k[i])‖ ≤
      M ^ (u ⟨0, List.length_pos_iff.mpr hne⟩ + 1) *
        ∏ i : Fin k.length, (1 / ((u i + 1 : ℝ) ^ k[i])) := by
  let b : List ℝ := x.map (‖·‖)
  have hb_len : b.length = k.length := by simp [b, hlen]
  have hb_ne : b ≠ [] := fun h ↦ hne (List.eq_nil_of_length_eq_zero
    (by simpa [b, hlen] using congrArg List.length h))
  have hpref_b : ∀ j < b.length, (b.take (j + 1)).prod ≤ M := fun j hj ↦ by
    have hjx : j < x.length := by simpa [b] using hj
    have hmap : (b.take (j + 1)).prod = ‖(x.take (j + 1)).prod‖ := by
      simp [b, ← List.map_take, norm_list_prod]
    rw [hmap]; exact hpref j hjx
  have hbound := prod_pow_antitone_le_pow_head b
    (fun t ht ↦ by rcases List.mem_map.mp ht with ⟨z, _, rfl⟩; exact norm_nonneg z)
    hb_ne hM0 hpref_b (fun i ↦ u (i.cast hb_len) + 1)
    (fun _ _ hij ↦ Nat.add_le_add_right (hu hij) 1)
  have hb_prod : (∏ j : Fin b.length, b[j] ^ (u (j.cast hb_len) + 1)) =
      ∏ i : Fin k.length, ‖x[i.cast hlen]‖ ^ (u i + 1) := by
    rw [← (finCongr hb_len.symm).prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [b]
  have hnorm_eq : ‖∏ i : Fin k.length, x[i.cast hlen] ^ (u i + 1) / ((u i + 1 : ℂ) ^ k[i])‖ =
      (∏ j : Fin b.length, b[j] ^ (u (j.cast hb_len) + 1)) *
        ∏ i : Fin k.length, (1 / ((u i + 1 : ℝ) ^ k[i])) := by
    rw [hb_prod, norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_div, norm_pow, norm_pow, norm_nat_add_one_complex, div_eq_mul_inv, one_div]
  rw [hnorm_eq]
  exact mul_le_mul_of_nonneg_right hbound (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma card_boundedAntitone_le (r n : ℕ) :
    (Fintype.card (BoundedAntitone r n) : ℝ) ≤ (n + 1 : ℝ) ^ r := by
  have hcard : Fintype.card (BoundedAntitone r n) ≤ (n + 1) ^ r :=
    (Fintype.card_subtype_le _).trans (by simp)
  exact_mod_cast hcard

/-- Open prefix-product absolute summability of the antitone multi-variable polylogarithm series
when all nonempty prefix products satisfy `‖(x.take (j + 1)).prod‖ < 1`. -/
theorem summable_norm_mvPolylogStar_of_norm_prod_take_lt_one {k : List ℕ} {x : List ℂ}
    (hlen : k.length = x.length) (hpref : ∀ j < x.length, ‖(x.take (j + 1)).prod‖ < 1) :
    Summable (fun u : {u : Fin k.length → ℕ // Antitone u} ↦
      ‖∏ i : Fin k.length, x[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ k[i])‖) := by
  rcases k with _ | ⟨k₁, ks⟩
  · dsimp only [List.length_nil]
    let : Fintype {u : Fin 0 → ℕ // Antitone u} := Fintype.ofEquiv Unit antitoneFinZeroEquiv.symm
    exact (hasSum_fintype _).summable
  · cases x with
    | nil => simp at hlen
    | cons x₁ xs =>
      let M : ℝ := (Finset.range (x₁ :: xs).length).sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun j ↦ ‖((x₁ :: xs).take (j + 1)).prod‖
      have hM_lt : M < 1 := (Finset.sup'_lt_iff _).mpr fun j hj ↦ hpref j (Finset.mem_range.mp hj)
      have hM0 : 0 ≤ M := le_trans (norm_nonneg _)
        (Finset.le_sup' (fun j ↦ ‖((x₁ :: xs).take (j + 1)).prod‖)
          (Finset.mem_range.mpr (Nat.succ_pos _)))
      have hpref_le : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ ≤ M :=
        fun j hj ↦ Finset.le_sup' (fun i ↦ ‖((x₁ :: xs).take (i + 1)).prod‖)
          (Finset.mem_range.mpr hj)
      let F : {u : Fin (ks.length + 1) → ℕ // Antitone u} → ℝ := fun u ↦
        ‖∏ i : Fin (k₁ :: ks).length,
          (x₁ :: xs)[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i])‖
      change Summable F
      rw [← (antitoneSuccEquiv ks.length).symm.summable_iff]
      refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
      have hdom : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ ks.length) * M ^ (n + 1)) := by
        have h1 := summable_pow_mul_geometric_of_norm_lt_one ks.length
          (by rwa [Real.norm_of_nonneg hM0] : ‖M‖ < 1)
        exact (h1.comp_injective (add_left_injective 1)).congr fun n ↦ by
          dsimp only [Function.comp_apply]; push_cast; rfl
      refine Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
      rw [tsum_fintype]
      have hterm_le : ∀ y : BoundedAntitone ks.length n,
          F ((antitoneSuccEquiv ks.length).symm ⟨n, y⟩) ≤ M ^ (n + 1) := fun y ↦ by
        have hb := norm_prod_mvTerm_le_pow hlen (List.cons_ne_nil k₁ ks) hM0 hpref_le
          ((antitoneSuccEquiv ks.length).symm ⟨n, y⟩).val
          ((antitoneSuccEquiv ks.length).symm ⟨n, y⟩).property
        have hhead_eq : ((antitoneSuccEquiv ks.length).symm ⟨n, y⟩).val ⟨0, Nat.succ_pos _⟩ = n :=
          rfl
        rw [hhead_eq] at hb
        have hprod_le1 : (∏ i : Fin (k₁ :: ks).length,
            (1 : ℝ) /
              ((((antitoneSuccEquiv ks.length).symm ⟨n, y⟩).val i + 1 : ℝ) ^ (k₁ :: ks)[i])) ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun i _ ↦
            div_le_one_of_le₀
              (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by positivity)
        exact hb.trans (mul_le_of_le_one_right (pow_nonneg hM0 _) hprod_le1)
      calc ∑ y : BoundedAntitone ks.length n, F ((antitoneSuccEquiv ks.length).symm ⟨n, y⟩)
          ≤ Finset.univ.card • M ^ (n + 1) := Finset.sum_le_card_nsmul _ _ _ fun y _ ↦ hterm_le y
        _ = (Fintype.card (BoundedAntitone ks.length n) : ℝ) * M ^ (n + 1) := by
            rw [Finset.card_univ, nsmul_eq_mul]
        _ ≤ (n + 1 : ℝ) ^ ks.length * M ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (card_boundedAntitone_le ks.length n) (pow_nonneg hM0 _)

/-- Open prefix-product summability of the antitone multi-variable polylogarithm series when all
nonempty prefix products satisfy `‖(x.take (j + 1)).prod‖ < 1`. -/
theorem summable_mvPolylogStar_of_norm_prod_take_lt_one {k : List ℕ} {x : List ℂ}
    (hlen : k.length = x.length) (hpref : ∀ j < x.length, ‖(x.take (j + 1)).prod‖ < 1) :
    Summable (fun u : {u : Fin k.length → ℕ // Antitone u} ↦
      ∏ i : Fin k.length, x[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ k[i])) :=
  (summable_norm_mvPolylogStar_of_norm_prod_take_lt_one hlen hpref).of_norm

/-- Open prefix-product absolute summability of the strictly antitone multi-variable polylogarithm
series when all nonempty prefix products satisfy `‖(x.take (j + 1)).prod‖ < 1`. -/
theorem summable_norm_mvPolylog_of_norm_prod_take_lt_one {k : List ℕ} {x : List ℂ}
    (hlen : k.length = x.length) (hpref : ∀ j < x.length, ‖(x.take (j + 1)).prod‖ < 1) :
    Summable (fun u : {u : Fin k.length → ℕ // StrictAnti u} ↦
      ‖∏ i : Fin k.length, x[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ k[i])‖) :=
  summable_strictAnti_of_antitone
    (fun v ↦ ‖∏ i : Fin k.length, x[i.cast hlen] ^ (v i + 1) / ((v i + 1 : ℂ) ^ k[i])‖)
    (summable_norm_mvPolylogStar_of_norm_prod_take_lt_one hlen hpref)

/-- Open prefix-product summability of the strictly antitone multi-variable polylogarithm series
when all nonempty prefix products satisfy `‖(x.take (j + 1)).prod‖ < 1`. -/
theorem summable_mvPolylog_of_norm_prod_take_lt_one {k : List ℕ} {x : List ℂ}
    (hlen : k.length = x.length) (hpref : ∀ j < x.length, ‖(x.take (j + 1)).prod‖ < 1) :
    Summable (fun u : {u : Fin k.length → ℕ // StrictAnti u} ↦
      ∏ i : Fin k.length, x[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ k[i])) :=
  (summable_norm_mvPolylog_of_norm_prod_take_lt_one hlen hpref).of_norm

/-- Open prefix-product convergence of `MultipleZeta.mvHarmonicSum` to
`MultipleZeta.mvPolylog`. -/
theorem tendsto_mvHarmonicSum_of_norm_prod_take_lt_one {k : List ℕ} {x : List ℂ}
    (hlen : k.length = x.length) (hpref : ∀ j < x.length, ‖(x.take (j + 1)).prod‖ < 1) :
    Tendsto (fun n ↦ mvHarmonicSum n k x) atTop (𝓝 (mvPolylog k x)) := by
  have ht : Tendsto (fun n ↦ mvHarmonicSum n k x) atTop
      (𝓝 (∑' u : {u : Fin k.length → ℕ // StrictAnti u},
        ∏ i : Fin k.length, x[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ k[i]))) :=
    (tendsto_sum_finStrictAnti_tsum_complex
      (summable_mvPolylog_of_norm_prod_take_lt_one hlen hpref)).congr fun _ ↦
        (mvHarmonicSum_eq_sum_strictAnti hlen).symm
  rwa [mvPolylog_def, ht.limUnder_eq]

/-- Open prefix-product convergence of `MultipleZeta.mvHarmonicStarSum` to
`MultipleZeta.mvPolylogStar`. -/
theorem tendsto_mvHarmonicStarSum_of_norm_prod_take_lt_one {k : List ℕ} {x : List ℂ}
    (hlen : k.length = x.length) (hpref : ∀ j < x.length, ‖(x.take (j + 1)).prod‖ < 1) :
    Tendsto (fun n ↦ mvHarmonicStarSum n k x) atTop (𝓝 (mvPolylogStar k x)) := by
  have ht : Tendsto (fun n ↦ mvHarmonicStarSum n k x) atTop
      (𝓝 (∑' u : {u : Fin k.length → ℕ // Antitone u},
        ∏ i : Fin k.length, x[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ k[i]))) :=
    (tendsto_sum_finAntitone_tsum_complex
      (summable_mvPolylogStar_of_norm_prod_take_lt_one hlen hpref)).congr fun _ ↦
        (mvHarmonicStarSum_eq_sum_antitone hlen).symm
  rwa [mvPolylogStar_def, ht.limUnder_eq]

private def strictAntiSuccSplitEquiv (r : ℕ) :
    {m : Fin (r + 1) → ℕ // StrictAnti m} ≃ Σ n : ℕ, {u : Fin r → Fin n // StrictAnti u} where
  toFun m := ⟨m.val 0, ⟨fun i ↦ ⟨m.val i.succ, m.property (Fin.succ_pos i)⟩,
    fun _ _ hij ↦ m.property (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
  invFun p := ⟨Fin.cons p.1 (fun i ↦ (p.2.val i).val),
    strictAnti_fin_cons (fun i ↦ (p.2.val i).isLt) fun _ _ hij ↦ p.2.property hij⟩
  left_inv _ := Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv _ := rfl

private lemma mvPolylog_cons_hasSum_of_summable_strictAnti {k₁ : ℕ} {ks : List ℕ} {x₁ : ℂ}
    {xs : List ℂ} (hlen : (k₁ :: ks).length = (x₁ :: xs).length)
    (hsum : Summable (fun u : {u : Fin (k₁ :: ks).length → ℕ // StrictAnti u} ↦
      ‖∏ i : Fin (k₁ :: ks).length,
        (x₁ :: xs)[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i])‖)) :
    HasSum (fun n : ℕ ↦ x₁ ^ (n + 1) / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks xs)
      (mvPolylog (k₁ :: ks) (x₁ :: xs)) := by
  have hlen' : ks.length = xs.length := by simpa using hlen
  let g : {u : Fin (ks.length + 1) → ℕ // StrictAnti u} → ℝ := fun u ↦
    ‖∏ i : Fin (k₁ :: ks).length,
      (x₁ :: xs)[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i])‖
  have hg : Summable g := hsum
  have hnorm_sum : Summable (fun n : ℕ ↦
      ‖x₁ ^ (n + 1) / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks xs‖) := by
    have hsigma : Summable (g ∘ (strictAntiSuccSplitEquiv ks.length).symm) :=
      ((strictAntiSuccSplitEquiv ks.length).symm.summable_iff (f := g)).mpr hg
    have hbase := ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp hsigma).2
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbase
    rw [tsum_fintype, mvHarmonicSum_eq_sum_strictAnti hlen', Finset.mul_sum]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun u _ ↦ ?_))
    congr 1
    change _ = ∏ i : Fin (ks.length + 1),
      (x₁ :: xs)[(i : Fin (k₁ :: ks).length).cast hlen] ^
        (((strictAntiSuccSplitEquiv ks.length).symm ⟨n, u⟩).val i + 1) /
      ((((strictAntiSuccSplitEquiv ks.length).symm ⟨n, u⟩).val i + 1 : ℂ) ^ (k₁ :: ks)[i])
    rw [Fin.prod_univ_succ]
    exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun _ _ ↦ rfl)
  have ht : Tendsto (fun n ↦ mvHarmonicSum n (k₁ :: ks) (x₁ :: xs)) atTop
      (𝓝 (∑' u : {u : Fin (k₁ :: ks).length → ℕ // StrictAnti u},
        ∏ i : Fin (k₁ :: ks).length,
          (x₁ :: xs)[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i]))) :=
    (tendsto_sum_finStrictAnti_tsum_complex hsum.of_norm).congr fun _ ↦
      (mvHarmonicSum_eq_sum_strictAnti hlen).symm
  have hlim : Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
      x₁ ^ (n + 1) / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks xs) atTop
      (𝓝 (mvPolylog (k₁ :: ks) (x₁ :: xs))) := by
    rw [mvPolylog_def, ht.limUnder_eq]
    refine ht.congr' (Eventually.of_forall fun N ↦ ?_)
    dsimp only
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ← ih, mvHarmonicSum_succ]
  exact (hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum).mpr hlim

/-- Outer single-series summability for `mvPolylog (k₁ :: ks) (x₁ :: xs)` on the open
prefix-product domain. -/
theorem summable_mvPolylog_cons_of_norm_prod_take_lt_one {k₁ : ℕ} {ks : List ℕ} {x₁ : ℂ}
    {xs : List ℂ} (hlen : (k₁ :: ks).length = (x₁ :: xs).length)
    (hpref : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ < 1) :
    Summable (fun n : ℕ ↦ x₁ ^ (n + 1) / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks xs) :=
  (mvPolylog_cons_hasSum_of_summable_strictAnti hlen
    (summable_norm_mvPolylog_of_norm_prod_take_lt_one hlen hpref)).summable

/-- Outer single-series expansion of `mvPolylog (k₁ :: ks) (x₁ :: xs)` on the open prefix-product
domain. -/
theorem mvPolylog_cons_eq_tsum_of_norm_prod_take_lt_one {k₁ : ℕ} {ks : List ℕ} {x₁ : ℂ}
    {xs : List ℂ} (hlen : (k₁ :: ks).length = (x₁ :: xs).length)
    (hpref : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ < 1) :
    mvPolylog (k₁ :: ks) (x₁ :: xs) =
      ∑' n : ℕ, x₁ ^ (n + 1) / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks xs :=
  (mvPolylog_cons_hasSum_of_summable_strictAnti hlen
    (summable_norm_mvPolylog_of_norm_prod_take_lt_one hlen hpref)).tsum_eq.symm

/-- Closed prefix-product absolute summability of the antitone multi-variable polylogarithm series
when $k_1 \ge 2$, all $c \in \mathrm{ks}$ satisfy $c \ge 1$, and all nonempty prefix products have
norm $\le 1$. -/
theorem summable_norm_mvPolylogStar_cons_of_two_le {k₁ : ℕ} {ks : List ℕ} {x₁ : ℂ} {xs : List ℂ}
    (hlen : (k₁ :: ks).length = (x₁ :: xs).length) (hk₁ : 2 ≤ k₁) (hks : ∀ c ∈ ks, 1 ≤ c)
    (hpref : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ ≤ 1) :
    Summable (fun u : {u : Fin (k₁ :: ks).length → ℕ // Antitone u} ↦
      ‖∏ i : Fin (k₁ :: ks).length,
        (x₁ :: xs)[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i])‖) := by
  have hk_pos : ∀ c ∈ k₁ :: ks, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_cons.mp hc with rfl | hc'
    · omega
    · exact hks c hc'
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ ?_)
    (summable_multipleZetaStar hk_pos (fun _ ↦ hk₁))
  have hb := norm_prod_mvTerm_le_pow hlen
      (List.cons_ne_nil k₁ ks) zero_le_one hpref u.val u.property
  simpa only [one_pow, one_mul] using hb

/-- Closed prefix-product summability of the antitone multi-variable polylogarithm series when
$k_1 \ge 2$, all $c \in \mathrm{ks}$ satisfy $c \ge 1$, and all nonempty prefix products have
norm $\le 1$. -/
theorem summable_mvPolylogStar_cons_of_two_le {k₁ : ℕ} {ks : List ℕ} {x₁ : ℂ} {xs : List ℂ}
    (hlen : (k₁ :: ks).length = (x₁ :: xs).length) (hk₁ : 2 ≤ k₁) (hks : ∀ c ∈ ks, 1 ≤ c)
    (hpref : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ ≤ 1) :
    Summable (fun u : {u : Fin (k₁ :: ks).length → ℕ // Antitone u} ↦
      ∏ i : Fin (k₁ :: ks).length,
        (x₁ :: xs)[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i])) :=
  (summable_norm_mvPolylogStar_cons_of_two_le hlen hk₁ hks hpref).of_norm

private lemma summable_norm_mvPolylog_cons_of_two_le {k₁ : ℕ} {ks : List ℕ} {x₁ : ℂ} {xs : List ℂ}
    (hlen : (k₁ :: ks).length = (x₁ :: xs).length) (hk₁ : 2 ≤ k₁) (hks : ∀ c ∈ ks, 1 ≤ c)
    (hpref : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ ≤ 1) :
    Summable (fun u : {u : Fin (k₁ :: ks).length → ℕ // StrictAnti u} ↦
      ‖∏ i : Fin (k₁ :: ks).length,
        (x₁ :: xs)[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i])‖) :=
  summable_strictAnti_of_antitone
    (fun v ↦ ‖∏ i : Fin (k₁ :: ks).length,
      (x₁ :: xs)[i.cast hlen] ^ (v i + 1) / ((v i + 1 : ℂ) ^ (k₁ :: ks)[i])‖)
    (summable_norm_mvPolylogStar_cons_of_two_le hlen hk₁ hks hpref)

/-- Closed prefix-product summability of the outer single series for
`mvPolylog (k₁ :: ks) (x₁ :: xs)` when $k_1 \ge 2$ and all $c \in \mathrm{ks}$ satisfy
$c \ge 1$. -/
theorem summable_mvPolylog_cons_of_two_le {k₁ : ℕ} {ks : List ℕ} {x₁ : ℂ} {xs : List ℂ}
    (hlen : (k₁ :: ks).length = (x₁ :: xs).length) (hk₁ : 2 ≤ k₁) (hks : ∀ c ∈ ks, 1 ≤ c)
    (hpref : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ ≤ 1) :
    Summable (fun n : ℕ ↦ x₁ ^ (n + 1) / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks xs) :=
  (mvPolylog_cons_hasSum_of_summable_strictAnti hlen
    (summable_norm_mvPolylog_cons_of_two_le hlen hk₁ hks hpref)).summable

/-- Closed prefix-product outer single-series expansion of `mvPolylog (k₁ :: ks) (x₁ :: xs)` when
$k_1 \ge 2$ and all $c \in \mathrm{ks}$ satisfy $c \ge 1$. -/
theorem mvPolylog_cons_eq_tsum_of_two_le {k₁ : ℕ} {ks : List ℕ} {x₁ : ℂ} {xs : List ℂ}
    (hlen : (k₁ :: ks).length = (x₁ :: xs).length) (hk₁ : 2 ≤ k₁) (hks : ∀ c ∈ ks, 1 ≤ c)
    (hpref : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ ≤ 1) :
    mvPolylog (k₁ :: ks) (x₁ :: xs) =
      ∑' n : ℕ, x₁ ^ (n + 1) / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks xs :=
  (mvPolylog_cons_hasSum_of_summable_strictAnti hlen
    (summable_norm_mvPolylog_cons_of_two_le hlen hk₁ hks hpref)).tsum_eq.symm

/-- Closed prefix-product convergence of `MultipleZeta.mvHarmonicSum` to `MultipleZeta.mvPolylog`
when $k_1 \ge 2$ and all $c \in \mathrm{ks}$ satisfy $c \ge 1$. -/
theorem tendsto_mvHarmonicSum_cons_of_two_le {k₁ : ℕ} {ks : List ℕ} {x₁ : ℂ} {xs : List ℂ}
    (hlen : (k₁ :: ks).length = (x₁ :: xs).length) (hk₁ : 2 ≤ k₁) (hks : ∀ c ∈ ks, 1 ≤ c)
    (hpref : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ ≤ 1) :
    Tendsto (fun n ↦ mvHarmonicSum n (k₁ :: ks) (x₁ :: xs)) atTop
      (𝓝 (mvPolylog (k₁ :: ks) (x₁ :: xs))) := by
  have ht : Tendsto (fun n ↦ mvHarmonicSum n (k₁ :: ks) (x₁ :: xs)) atTop
      (𝓝 (∑' u : {u : Fin (k₁ :: ks).length → ℕ // StrictAnti u},
        ∏ i : Fin (k₁ :: ks).length,
          (x₁ :: xs)[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i]))) :=
    (tendsto_sum_finStrictAnti_tsum_complex
      (summable_norm_mvPolylog_cons_of_two_le hlen hk₁ hks hpref).of_norm).congr fun _ ↦
        (mvHarmonicSum_eq_sum_strictAnti hlen).symm
  rwa [mvPolylog_def, ht.limUnder_eq]

/-- Closed prefix-product convergence of `MultipleZeta.mvHarmonicStarSum` to
`MultipleZeta.mvPolylogStar` when $k_1 \ge 2$ and all $c \in \mathrm{ks}$ satisfy $c \ge 1$. -/
theorem tendsto_mvHarmonicStarSum_cons_of_two_le {k₁ : ℕ} {ks : List ℕ} {x₁ : ℂ} {xs : List ℂ}
    (hlen : (k₁ :: ks).length = (x₁ :: xs).length) (hk₁ : 2 ≤ k₁) (hks : ∀ c ∈ ks, 1 ≤ c)
    (hpref : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ ≤ 1) :
    Tendsto (fun n ↦ mvHarmonicStarSum n (k₁ :: ks) (x₁ :: xs)) atTop
      (𝓝 (mvPolylogStar (k₁ :: ks) (x₁ :: xs))) := by
  have ht : Tendsto (fun n ↦ mvHarmonicStarSum n (k₁ :: ks) (x₁ :: xs)) atTop
      (𝓝 (∑' u : {u : Fin (k₁ :: ks).length → ℕ // Antitone u},
        ∏ i : Fin (k₁ :: ks).length,
          (x₁ :: xs)[i.cast hlen] ^ (u.val i + 1) / ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i]))) :=
    (tendsto_sum_finAntitone_tsum_complex
      (summable_mvPolylogStar_cons_of_two_le hlen hk₁ hks hpref)).congr fun _ ↦
        (mvHarmonicStarSum_eq_sum_antitone hlen).symm
  rwa [mvPolylogStar_def, ht.limUnder_eq]

/-- Bridge to `MultipleZeta.multiplePolylog`: when $x = z :: \{1\}^r$ with
$\mathrm{ks}.\mathrm{length} = r$, all entries of $\mathrm{ks}$ are $\ge 1$, and either
$2 \le k_1 \wedge \|z\| \le 1$ or $\|z\| < 1$,
`mvPolylog (k₁ :: ks) (z :: List.replicate r 1) = multiplePolylog (k₁ :: ks) z`. -/
theorem mvPolylog_cons_replicate_one_eq_multiplePolylog {k₁ r : ℕ} {ks : List ℕ} {z : ℂ}
    (hr : ks.length = r) (hks : ∀ c ∈ ks, 1 ≤ c)
    (hkz : (2 ≤ k₁ ∧ ‖z‖ ≤ 1) ∨ ‖z‖ < 1) :
    mvPolylog (k₁ :: ks) (z :: List.replicate r 1) = multiplePolylog (k₁ :: ks) z := by
  subst hr
  have hlen : (k₁ :: ks).length = (z :: List.replicate ks.length 1).length := by simp
  have hpref_eq : ∀ j < (z :: List.replicate ks.length 1).length,
      ((z :: List.replicate ks.length 1).take (j + 1)).prod = z := fun _ _ ↦ by
    simp [List.take_succ_cons]
  have hstrict : Summable (fun u : {u : Fin (k₁ :: ks).length → ℕ // StrictAnti u} ↦
      ∏ i : Fin (k₁ :: ks).length,
        (z :: List.replicate ks.length 1)[i.cast hlen] ^ (u.val i + 1) /
          ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i])) := by
    rcases hkz with ⟨hk₁, hz⟩ | hz
    · exact (summable_norm_mvPolylog_cons_of_two_le hlen hk₁ hks fun j hj ↦ by
        rw [hpref_eq j hj]; exact hz).of_norm
    · exact summable_mvPolylog_of_norm_prod_take_lt_one hlen fun j hj ↦ by
        rw [hpref_eq j hj]; exact hz
  have ht : Tendsto (fun n ↦ mvHarmonicSum n (k₁ :: ks) (z :: List.replicate ks.length 1)) atTop
      (𝓝 (∑' u : {u : Fin (k₁ :: ks).length → ℕ // StrictAnti u},
        ∏ i : Fin (k₁ :: ks).length,
          (z :: List.replicate ks.length 1)[i.cast hlen] ^ (u.val i + 1) /
            ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i]))) :=
    (tendsto_sum_finStrictAnti_tsum_complex hstrict).congr fun _ ↦
      (mvHarmonicSum_eq_sum_strictAnti hlen).symm
  rw [mvPolylog_def, ht.limUnder_eq, multiplePolylog_cons]
  refine tsum_congr fun u ↦ ?_
  change (∏ i : Fin (ks.length + 1),
      (z :: List.replicate ks.length 1)[(i : Fin (k₁ :: ks).length).cast hlen] ^ (u.val i + 1) /
        ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i])) =
    z ^ (u.val 0 + 1) * ∏ i : Fin (ks.length + 1), 1 / ((u.val i + 1 : ℂ) ^ (k₁ :: ks)[i])
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.getElem_fin, Fin.val_cast, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
    List.getElem_cons_succ, List.getElem_replicate, one_pow]
  ring

/-- Bridge to `MultipleZeta.multipleZeta` for admissible compositions ($k_i \ge 1$, and $k_1 \ge 2$
when nonempty). -/
theorem mvPolylog_replicate_one_eq_multipleZeta {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hhead : ∀ hne : k ≠ [], 2 ≤ k.head hne) :
    mvPolylog k (List.replicate k.length 1) = (multipleZeta k : ℂ) := by
  cases k with
  | nil => simp
  | cons k₁ ks =>
    have hk₁ : 2 ≤ k₁ := hhead (List.cons_ne_nil k₁ ks)
    rw [List.length_cons, List.replicate_succ,
      mvPolylog_cons_replicate_one_eq_multiplePolylog rfl
        (fun c hc ↦ hk c (List.mem_cons_of_mem k₁ hc))
        (Or.inl ⟨hk₁, by rw [norm_one]⟩),
      multiplePolylog_one]

/-- Bridge to `MultipleZeta.multipleZetaStar` for admissible compositions ($k_i \ge 1$, and
$k_1 \ge 2$ when nonempty). -/
theorem mvPolylogStar_replicate_one_eq_multipleZetaStar {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hhead : ∀ hne : k ≠ [], 2 ≤ k.head hne) :
    mvPolylogStar k (List.replicate k.length 1) = (multipleZetaStar k : ℂ) := by
  have ht : Tendsto (fun n ↦ mvHarmonicStarSum n k (List.replicate k.length 1)) atTop
      (𝓝 (multipleZetaStar k : ℂ)) := by
    simp_rw [mvHarmonicStarSum_replicate_one]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_unsignedHarmonicStar hk hhead)
  rw [mvPolylogStar_def, ht.limUnder_eq]

end PolydiscSummability

section ClosedPolydiscConvergence

/-- **Abel / Dirichlet Summation-by-Parts Convergence**: for $x_1 \in \mathbb{C}$ with
$\|x_1\| \le 1$, $x_1 \ne 1$, and $a : \mathbb{N} \to \mathbb{C}$ satisfying $a(n) \to 0$ and
$\sum_n \|a(n + 1) - a(n)\| < \infty$, the partial sums $\sum_{n=1}^N x_1^n a(n)$ converge. -/
theorem tendsto_sum_mul_pow_of_summable_diff {x₁ : ℂ} (hx_le : ‖x₁‖ ≤ 1) (hx_ne : x₁ ≠ 1)
    {a : ℕ → ℂ} (ha0 : Tendsto a atTop (𝓝 0))
    (hdiff : Summable (fun n ↦ ‖a (n + 1) - a n‖)) :
    ∃ L : ℂ, Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, x₁ ^ n * a n) atTop (𝓝 L) := by
  let S : ℕ → ℂ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, x₁ ^ n
  have hS_bound : ∀ N : ℕ, ‖S N‖ ≤ 2 / ‖x₁ - 1‖ := fun N ↦ by
    have hgeom : S N = x₁ * ((x₁ ^ N - 1) / (x₁ - 1)) := by
      have hIcc : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), add_left_injective 1⟩ := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
      rw [show S N = ∑ n ∈ Finset.Icc 1 N, x₁ ^ n from rfl, hIcc, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, pow_succ', ← Finset.mul_sum, geom_sum_eq hx_ne]
    rw [hgeom, norm_mul, norm_div]
    calc ‖x₁‖ * (‖x₁ ^ N - 1‖ / ‖x₁ - 1‖)
        ≤ 1 * ((‖x₁ ^ N‖ + ‖(1 : ℂ)‖) / ‖x₁ - 1‖) :=
          mul_le_mul hx_le (div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))
            (by positivity) zero_le_one
      _ ≤ 2 / ‖x₁ - 1‖ := by
          rw [one_mul, norm_pow, norm_one]
          exact div_le_div_of_nonneg_right
            (by linarith [pow_le_one₀ (norm_nonneg x₁) hx_le (n := N)]) (norm_nonneg _)
  have habp : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 (N + 1), x₁ ^ n * a n =
      S (N + 1) * a (N + 1) + ∑ k ∈ Finset.range N, S (k + 1) * (a (k + 1) - a (k + 2)) := by
    intro N; induction N with
    | zero => simp [S]
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos (N + 1)), ih, Finset.sum_range_succ]
      have hS_succ : S (N + 1 + 1) = S (N + 1) + x₁ ^ (N + 1 + 1) :=
        Finset.sum_Icc_succ_top (Nat.succ_pos (N + 1)) (fun n ↦ x₁ ^ n)
      rw [hS_succ]; ring
  have hsum_part : Summable (fun k : ℕ ↦ S (k + 1) * (a (k + 1) - a (k + 2))) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((hdiff.comp_injective (add_left_injective 1)).mul_left (2 / ‖x₁ - 1‖)))
    rw [norm_mul, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (hS_bound (k + 1)) (norm_nonneg _)
  have htail0 : Tendsto (fun N : ℕ ↦ S (N + 1) * a (N + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun N ↦ (2 / ‖x₁ - 1‖) * ‖a (N + 1)‖)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hS_bound (N + 1)) (norm_nonneg _)
    · simpa only [Function.comp_def, norm_zero, mul_zero] using
        ((ha0.comp (tendsto_add_atTop_nat 1)).norm).const_mul (2 / ‖x₁ - 1‖)
  refine ⟨∑' k : ℕ, S (k + 1) * (a (k + 1) - a (k + 2)), ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [habp, zero_add] using htail0.add hsum_part.hasSum.tendsto_sum_nat

private lemma sum_Icc_one_div_le_one_add_log (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / m ≤ 1 + Real.log (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos (n + 1))]
    have hpos1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((n + 1 : ℕ) + 1 : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
    have hsub : (n + 1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) - 1 = -(1 / ((n + 1 : ℕ) + 1 : ℝ)) := by
      push_cast; field_simp; ring
    have hc1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    have hc2 : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; rfl
    rw [hc2]; rw [hc1] at hlog hsub ⊢; linarith

private lemma unsignedHarmonicStar_replicate_one_le_log_pow (r n : ℕ) :
    unsignedHarmonicStar n (List.replicate r 1) ≤ (1 + Real.log (n + 1 : ℝ)) ^ r := by
  have h2 : ∀ d m : ℕ, unsignedHarmonicStar m (List.replicate d 1) ≤
      (∑ j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / j) ^ d := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      have hcons : ∀ m : ℕ, unsignedHarmonicStar m (1 :: List.replicate d 1) =
          ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) * unsignedHarmonicStar j (List.replicate d 1) := by
        intro m; induction m with
        | zero => rw [unsignedHarmonicStar_zero_of_ne_nil (List.cons_ne_nil _ _)]; simp
        | succ m ihm =>
          rw [unsignedHarmonicStar_cons (Nat.succ_pos m), Nat.succ_sub_one, ihm,
            Finset.sum_Icc_succ_top (Nat.succ_pos m), pow_one]
      intro m
      rw [List.replicate_succ, hcons m, pow_succ']
      have hsum_pos : 0 ≤ ∑ j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / j :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      calc ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) * unsignedHarmonicStar j (List.replicate d 1)
          ≤ ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) * unsignedHarmonicStar m (List.replicate d 1) :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (monotone_unsignedHarmonicStar _ (Finset.mem_Icc.mp hj).2) (by positivity)
        _ = (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / j) * unsignedHarmonicStar m (List.replicate d 1) := by
            rw [← Finset.sum_mul]
        _ ≤ (∑ j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / j) *
              (∑ j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / j) ^ d :=
            mul_le_mul
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (Nat.le_succ m)) fun _ _ _ ↦ by positivity)
              (ih m) (unsignedHarmonicStar_nonneg _ _) hsum_pos
  exact (h2 r n).trans (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (sum_Icc_one_div_le_one_add_log n) _)

private lemma norm_mul_pow_prod_mvTerm_le_prod_inv {ks : List ℕ} {x₁ : ℂ} {xs : List ℂ}
    (hlen : ks.length = xs.length) (hks : ∀ c ∈ ks, 1 ≤ c)
    (hpref : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ ≤ 1) (n : ℕ)
    (u : Fin ks.length → ℕ) (hu_top : ∀ i, u i ≤ n) (hu_anti : Antitone u) :
    ‖x₁ ^ (n + 1) * ∏ i : Fin ks.length,
        xs[i.cast hlen] ^ (u i + 1) / ((u i + 1 : ℂ) ^ ks[i])‖ ≤
      ∏ i : Fin ks.length, (1 : ℝ) / (u i + 1 : ℝ) := by
  have hlen_full : (1 :: ks).length = (x₁ :: xs).length := by simp [hlen]
  let w : Fin (ks.length + 1) → ℕ := Fin.cons n u
  have hw_anti : Antitone (fun i : Fin (1 :: ks).length ↦ w i) := antitone_fin_cons hu_top hu_anti
  have hb := norm_prod_mvTerm_le_pow hlen_full (List.cons_ne_nil 1 ks) zero_le_one hpref
    (fun i ↦ w i) hw_anti
  have hrew_lhs : ‖∏ i : Fin (1 :: ks).length,
      (x₁ :: xs)[i.cast hlen_full] ^ (w i + 1) / ((w i + 1 : ℂ) ^ (1 :: ks)[i])‖ =
      (1 / (n + 1 : ℝ)) * ‖x₁ ^ (n + 1) * ∏ i : Fin ks.length,
        xs[i.cast hlen] ^ (u i + 1) / ((u i + 1 : ℂ) ^ ks[i])‖ := by
    change ‖∏ i : Fin (ks.length + 1),
        (x₁ :: xs)[(i : Fin (1 :: ks).length).cast hlen_full] ^ (w i + 1) /
          ((w i + 1 : ℂ) ^ (1 :: ks)[i])‖ = _
    rw [Fin.prod_univ_succ, norm_mul, norm_div, norm_pow, norm_pow, norm_mul, norm_pow]
    have hhead : ‖(x₁ :: xs)[((0 : Fin (ks.length + 1)) : Fin (1 :: ks).length).cast hlen_full]‖ ^
        (w 0 + 1) / ‖(w 0 + 1 : ℂ)‖ ^ (1 :: ks)[(0 : Fin (ks.length + 1))] =
        (1 / (n + 1 : ℝ)) * ‖x₁‖ ^ (n + 1) := by
      simp only [Fin.getElem_fin, Fin.val_cast, Fin.val_zero, List.getElem_cons_zero, pow_one, w,
        Fin.cons_zero, norm_nat_add_one_complex]
      ring
    have htail : (∏ i : Fin ks.length,
        (x₁ :: xs)[(i.succ : Fin (1 :: ks).length).cast hlen_full] ^ (w i.succ + 1) /
          ((w i.succ + 1 : ℂ) ^ (1 :: ks)[i.succ])) =
        ∏ i : Fin ks.length, xs[i.cast hlen] ^ (u i + 1) / ((u i + 1 : ℂ) ^ ks[i]) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [w]
    rw [hhead, htail]; ring
  have hrew_rhs : (1 : ℝ) ^ (w ⟨0, Nat.succ_pos _⟩ + 1) *
      (∏ i : Fin (1 :: ks).length, 1 / ((w i + 1 : ℝ) ^ (1 :: ks)[i])) =
      (1 / (n + 1 : ℝ)) * ∏ i : Fin ks.length, 1 / ((u i + 1 : ℝ) ^ ks[i]) := by
    change (1 : ℝ) ^ _ * (∏ i : Fin (ks.length + 1), 1 / ((w i + 1 : ℝ) ^ (1 :: ks)[i])) = _
    rw [one_pow, one_mul, Fin.prod_univ_succ]; simp [w]
  rw [hrew_lhs, hrew_rhs] at hb
  refine (le_of_mul_le_mul_left hb (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).trans
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ one_div_le_one_div_of_le
      (by positivity) ?_)
  simpa only [pow_one] using pow_le_pow_right₀
    (le_add_of_nonneg_left (Nat.cast_nonneg (u i))) (hks ks[i] (List.getElem_mem _))

private lemma sum_strictAnti_le_sum_antitone {n r : ℕ} (f : (Fin r → Fin n) → ℝ)
    (hf : ∀ u, 0 ≤ f u) :
    (∑ u : {u : Fin r → Fin n // StrictAnti u}, f u.val) ≤
      ∑ u : {u : Fin r → Fin n // Antitone u}, f u.val := by
  let emb : {u : Fin r → Fin n // StrictAnti u} ↪ {u : Fin r → Fin n // Antitone u} :=
    ⟨fun u ↦ ⟨u.val, u.property.antitone⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  exact (Finset.sum_map Finset.univ emb (fun v ↦ f v.val)).symm.trans_le
    (Finset.sum_le_univ_sum_of_nonneg fun u ↦ hf u.val)

/-- Head-weighted logarithmic-power growth bound on `MultipleZeta.mvHarmonicSum`: whenever
$|\mathrm{ks}| = |\mathrm{xs}|$, all entries of $\mathrm{ks}$ are $\ge 1$, and all nonempty prefix
products of $x_1 :: \mathrm{xs}$ have norm $\le 1$,
$\|x_1^{n+1} Z_n(\mathrm{ks}; \mathrm{xs})\| \le (1 + \log(n + 1))^{|\mathrm{ks}|}$. -/
theorem norm_mul_pow_mvHarmonicSum_le_log_pow {ks : List ℕ} {x₁ : ℂ} {xs : List ℂ}
    (hlen : ks.length = xs.length) (hks : ∀ c ∈ ks, 1 ≤ c)
    (hpref : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ ≤ 1) (n : ℕ) :
    ‖x₁ ^ (n + 1) * mvHarmonicSum n ks xs‖ ≤ (1 + Real.log (n + 1 : ℝ)) ^ ks.length := by
  refine (?_ : ‖x₁ ^ (n + 1) * mvHarmonicSum n ks xs‖ ≤
      unsignedHarmonicStar n (List.replicate ks.length 1)).trans
    (unsignedHarmonicStar_replicate_one_le_log_pow ks.length n)
  have hlen_rep : ks.length = (List.replicate ks.length 1).length := by simp
  rw [mvHarmonicSum_eq_sum_strictAnti hlen, Finset.mul_sum, unsignedHarmonicStar_def]
  refine (norm_sum_le _ _).trans (((Finset.sum_le_sum fun u _ ↦
    norm_mul_pow_prod_mvTerm_le_prod_inv hlen hks hpref n (fun i ↦ (u.val i : ℕ))
      (fun i ↦ le_of_lt (u.val i).isLt) (fun _ _ hij ↦ u.property.antitone hij)).trans
    (sum_strictAnti_le_sum_antitone (fun u ↦ ∏ i, (1 : ℝ) / ((u i : ℕ) + 1 : ℝ))
      fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)).trans (le_of_eq ?_))
  rw [sum_antitone_fin_cast hlen_rep (fun _ m ↦ (1 : ℝ) / ((m : ℕ) + 1 : ℝ))]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Head-weighted logarithmic-power growth bound on `MultipleZeta.mvHarmonicStarSum`: whenever
$|\mathrm{ls}| = |\mathrm{ys}|$, all entries of $\mathrm{ls}$ are $\ge 1$, and all nonempty prefix
products of $y_1 :: \mathrm{ys}$ have norm $\le 1$,
$\|y_1^{n+1} Z_{n+1}^\star(\mathrm{ls}; \mathrm{ys})\| \le (1 + \log(n + 2))^{|\mathrm{ls}|}$. -/
theorem norm_mul_pow_mvHarmonicStarSum_le_log_pow {ls : List ℕ} {y₁ : ℂ} {ys : List ℂ}
    (hlen : ls.length = ys.length) (hls : ∀ d ∈ ls, 1 ≤ d)
    (hpref : ∀ j < (y₁ :: ys).length, ‖((y₁ :: ys).take (j + 1)).prod‖ ≤ 1) (n : ℕ) :
    ‖y₁ ^ (n + 1) * mvHarmonicStarSum (n + 1) ls ys‖ ≤
      (1 + Real.log ((n + 1 : ℕ) + 1 : ℝ)) ^ ls.length := by
  refine (?_ : ‖y₁ ^ (n + 1) * mvHarmonicStarSum (n + 1) ls ys‖ ≤
      unsignedHarmonicStar (n + 1) (List.replicate ls.length 1)).trans
    (unsignedHarmonicStar_replicate_one_le_log_pow ls.length (n + 1))
  have hlen_rep : ls.length = (List.replicate ls.length 1).length := by simp
  rw [mvHarmonicStarSum_eq_sum_antitone hlen, Finset.mul_sum, unsignedHarmonicStar_def]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ ↦
    norm_mul_pow_prod_mvTerm_le_prod_inv hlen hls hpref n (fun i ↦ (u.val i : ℕ))
      (fun i ↦ Nat.le_of_lt_succ (u.val i).isLt) (fun _ _ hij ↦ u.property hij)).trans
          (le_of_eq ?_))
  rw [sum_antitone_fin_cast hlen_rep (fun _ m ↦ (1 : ℝ) / ((m : ℕ) + 1 : ℝ))]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Logarithmic-power growth bound on `MultipleZeta.mvHarmonicStarSum`: whenever $|\mathbf{k}| =
|\mathbf{x}|$, all entries of $\mathbf{k}$ are $\ge 1$, and all nonempty prefix products of
$\mathbf{x}$ have norm $\le 1$,
$\|Z_n^\star(\mathbf{k}; \mathbf{x})\| \le (1 + \log(n + 1))^{|\mathbf{k}|}$. -/
theorem norm_mvHarmonicStarSum_le_log_pow {k : List ℕ} {x : List ℂ}
    (hlen : k.length = x.length) (hk : ∀ c ∈ k, 1 ≤ c)
    (hpref : ∀ j < x.length, ‖(x.take (j + 1)).prod‖ ≤ 1) (n : ℕ) :
    ‖mvHarmonicStarSum n k x‖ ≤ (1 + Real.log (n + 1 : ℝ)) ^ k.length := by
  cases n with
  | zero =>
    rcases eq_or_ne k [] with rfl | hne
    · simp
    · have hx_ne : x ≠ [] := fun hx0 ↦ hne (List.eq_nil_of_length_eq_zero (by simp [hlen, hx0]))
      rw [mvHarmonicStarSum_zero_of_ne_nil hne hx_ne, norm_zero]; positivity
  | succ m =>
    simpa only [one_pow, one_mul] using
      norm_mul_pow_mvHarmonicStarSum_le_log_pow (y₁ := 1) hlen hk (fun j hj ↦ by
        cases j with
        | zero => simp
        | succ j => simpa [List.take_succ_cons] using hpref j (Nat.lt_of_succ_lt_succ hj)) m

/-- Logarithmic-power growth bound on `MultipleZeta.mvHarmonicSum`: whenever $|\mathbf{k}| =
|\mathbf{x}|$, all entries of $\mathbf{k}$ are $\ge 1$, and all nonempty prefix products of
$\mathbf{x}$ have norm $\le 1$,
$\|Z_n(\mathbf{k}; \mathbf{x})\| \le (1 + \log(n + 1))^{|\mathbf{k}|}$. -/
theorem norm_mvHarmonicSum_le_log_pow {k : List ℕ} {x : List ℂ}
    (hlen : k.length = x.length) (hk : ∀ c ∈ k, 1 ≤ c)
    (hpref : ∀ j < x.length, ‖(x.take (j + 1)).prod‖ ≤ 1) (n : ℕ) :
    ‖mvHarmonicSum n k x‖ ≤ (1 + Real.log (n + 1 : ℝ)) ^ k.length := by
  simpa only [one_pow, one_mul] using
    norm_mul_pow_mvHarmonicSum_le_log_pow (x₁ := 1) hlen hk (fun j hj ↦ by
      cases j with
      | zero => simp
      | succ j => simpa [List.take_succ_cons] using hpref j (Nat.lt_of_succ_lt_succ hj)) n

/-- Sub-polynomial $O((n + 1)^{1/4})$ bound on $(1 + \log(n + 1))^d$. -/
theorem one_add_log_pow_le_rpow_quarter (d n : ℕ) :
    (1 + Real.log (n + 1 : ℝ)) ^ d ≤
      ((4 * (d + 1) + 1 : ℕ) : ℝ) ^ d * (n + 1 : ℝ) ^ (1 / 4 : ℝ) := by
  let M : ℕ := 4 * (d + 1)
  have hM_pos : (0 : ℝ) < M := by positivity
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hr_ge1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (1 / (M : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hlog_le : Real.log (n + 1 : ℝ) ≤ (M : ℝ) * (n + 1 : ℝ) ^ (1 / (M : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / (M : ℝ)))
    rw [Real.log_rpow hn_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hM_pos)
    have hcancel : (M : ℝ) * (1 / (M : ℝ) * Real.log (n + 1 : ℝ)) = Real.log (n + 1 : ℝ) := by
      field_simp [hM_pos.ne']
    linarith
  calc (1 + Real.log (n + 1 : ℝ)) ^ d
      ≤ (((M + 1 : ℕ) : ℝ) * (n + 1 : ℝ) ^ (1 / (M : ℝ))) ^ d :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg hn1]) (by push_cast; linarith) d
    _ = ((M + 1 : ℕ) : ℝ) ^ d * (n + 1 : ℝ) ^ ((d : ℝ) / (M : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((n + 1 : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hn_pos),
          one_div_mul_eq_div]
    _ ≤ ((M + 1 : ℕ) : ℝ) ^ d * (n + 1 : ℝ) ^ (1 / 4 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_) (by positivity)
        rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 4)]; dsimp only [M]; push_cast; linarith

private lemma list_prod_le_one {l : List ℝ} (h0 : ∀ t ∈ l, 0 ≤ t) (h1 : ∀ t ∈ l, t ≤ 1) :
    l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.prod_cons]
    exact (mul_le_mul (h1 a List.mem_cons_self)
      (ih (fun t ht ↦ h0 t (List.mem_cons_of_mem a ht))
        (fun t ht ↦ h1 t (List.mem_cons_of_mem a ht)))
      (List.prod_nonneg fun t ht ↦ h0 t (List.mem_cons_of_mem a ht)) zero_le_one).trans_eq
      (one_mul 1)

/-- If every entry of `x : List ℂ` has norm $\le 1$, then every nonempty prefix product of `x` has
norm $\le 1$. -/
theorem norm_prod_take_le_one_of_norm_le_one {x : List ℂ} (hx : ∀ z ∈ x, ‖z‖ ≤ 1) :
    ∀ j < x.length, ‖(x.take (j + 1)).prod‖ ≤ 1 := fun _ _ ↦ by
  rw [norm_list_prod]
  exact list_prod_le_one
    (fun t ht ↦ by rcases List.mem_map.mp ht with ⟨z, _, rfl⟩; exact norm_nonneg z)
    fun t ht ↦ by rcases List.mem_map.mp ht with ⟨z, hz, rfl⟩; exact hx z (List.mem_of_mem_take hz)

private lemma summable_rpow_quarter_div_sq :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) ^ 2) := by
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-7 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine (hs.comp_injective (add_left_injective 1)).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast _ 2,
    ← Real.rpow_sub (by positivity : (0 : ℝ) < n + 1)]
  norm_num

private lemma rpow_quarter_le_two_mul {m : ℕ} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 16 * (m + 1 : ℝ)) : x ^ (1 / 4 : ℝ) ≤ 2 * (m + 1 : ℝ) ^ (1 / 4 : ℝ) := by
  have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  calc x ^ (1 / 4 : ℝ)
      ≤ (16 * (m + 1 : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hx0 hx (by positivity)
    _ = (16 : ℝ) ^ (1 / 4 : ℝ) * (m + 1 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = 2 * (m + 1 : ℝ) ^ (1 / 4 : ℝ) := by rw [h16]

private lemma rpow_const_mono {a b : ℕ} (hab : a ≤ b) :
    ((4 * (a + 1) + 1 : ℕ) : ℝ) ^ a ≤ ((4 * (b + 1) + 1 : ℕ) : ℝ) ^ b :=
  (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (by omega : 4 * (a + 1) + 1 ≤ 4 * (b + 1) + 1)) a).trans
    (pow_le_pow_right₀ (by push_cast; linarith) hab)

private lemma tendsto_sum_mul_pow_div_of_rpow_bound {x₁ : ℂ} (hx₁_le : ‖x₁‖ ≤ 1)
    (hx₁_ne : x₁ ≠ 1) {F : ℕ → ℂ} {B : ℝ}
    (hF_bound : ∀ n : ℕ, ‖F (n + 1)‖ ≤ B * (n + 1 : ℝ) ^ (1 / 4 : ℝ))
    (hF_step : ∀ n : ℕ, ‖F (n + 2) - F (n + 1)‖ ≤ B * (n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ)) :
    ∃ L : ℂ,
      Tendsto (fun N ↦ ∑ m ∈ Finset.Icc (1 : ℕ) N, x₁ ^ m / (m : ℂ) * F m) atTop (𝓝 L) := by
  have hB : 0 ≤ B := by
    have h0 := (norm_nonneg (F 1)).trans (hF_bound 0); simpa using h0
  let a : ℕ → ℂ := fun m ↦ F m / (m : ℂ)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, ← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (g := fun n : ℕ ↦ B * (n + 1 : ℝ) ^ (-(3 / 4 : ℝ)))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · change ‖F (n + 1) / ((n + 1 : ℕ) : ℂ)‖ ≤ _
      rw [norm_div, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      refine (div_le_div_of_nonneg_right (hF_bound n) (by positivity)).trans_eq ?_
      rw [show -(3 / 4 : ℝ) = (1 / 4 : ℝ) - 1 by norm_num,
        Real.rpow_sub (by positivity : (0 : ℝ) < n + 1), Real.rpow_one, mul_div_assoc]
    · simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul B
  have hdiff : Summable (fun m ↦ ‖a (m + 1) - a m‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_rpow_quarter_div_sq.mul_left (2 * B))
    dsimp only [a]
    have hsplit : F (n + 1 + 1) / ((n + 1 + 1 : ℕ) : ℂ) - F (n + 1) / ((n + 1 : ℕ) : ℂ) =
        (F (n + 2) - F (n + 1)) / ((n + 1 + 1 : ℕ) : ℂ) -
          F (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1 + 1 : ℕ) : ℂ)) := by
      have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have h2 : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      change F (n + 2) / ((n + 1 + 1 : ℕ) : ℂ) - F (n + 1) / ((n + 1 : ℕ) : ℂ) = _
      field_simp; push_cast; ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hc1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    have hc2 : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hc1, hc2]
    have hp1 : ‖F (n + 2) - F (n + 1)‖ / ((n : ℝ) + 2) ≤
        B * ((n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) ^ 2) := by
      calc ‖F (n + 2) - F (n + 1)‖ / ((n : ℝ) + 2)
          ≤ (B * (n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ)) / (n + 1 : ℝ) :=
            (div_le_div_of_nonneg_right (hF_step n) (by positivity)).trans
              (div_le_div_of_nonneg_left
                (div_nonneg (mul_nonneg hB (by positivity)) (by positivity))
                (by positivity) (by linarith))
        _ = B * ((n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) ^ 2) := by
            rw [div_div, ← sq, mul_div_assoc]
    have hp2 : ‖F (n + 1)‖ / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
        B * ((n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) ^ 2) := by
      calc ‖F (n + 1)‖ / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          ≤ (B * (n + 1 : ℝ) ^ (1 / 4 : ℝ)) / ((n + 1 : ℝ) * (n + 1 : ℝ)) :=
            (div_le_div_of_nonneg_right (hF_bound n) (by positivity)).trans
              (div_le_div_of_nonneg_left (mul_nonneg hB (by positivity)) (by positivity)
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
        _ = B * ((n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) ^ 2) := by rw [← sq, mul_div_assoc]
    linarith
  obtain ⟨L, hL⟩ := tendsto_sum_mul_pow_of_summable_diff hx₁_le hx₁_ne ha0 hdiff
  refine ⟨L, hL.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ ?_⟩
  dsimp only [a]; ring

private lemma norm_pow_div_pow_mul_le {x₂ : ℂ} (hx₂ : ‖x₂‖ ≤ 1) {j k₂ n : ℕ} (hnj : n ≤ j)
    (hk₂ : 1 ≤ k₂) {t B : ℝ} (ht : 0 ≤ t) (ht_le : t ≤ B * (n + 1 : ℝ) ^ (1 / 4 : ℝ)) :
    ‖x₂ ^ (j + 1) / (j + 1 : ℂ) ^ k₂‖ * t ≤ B * (n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) := by
  rw [norm_div, norm_pow, norm_pow, norm_nat_add_one_complex]
  have hj_ge : (n + 1 : ℝ) ≤ (j + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hnj 1
  have hj_pow : (n + 1 : ℝ) ≤ (j + 1 : ℝ) ^ k₂ := hj_ge.trans
    (by simpa only [pow_one] using
      pow_le_pow_right₀ (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg n)) hj_ge) hk₂)
  calc ‖x₂‖ ^ (j + 1) / (j + 1 : ℝ) ^ k₂ * t
      ≤ (1 / (n + 1 : ℝ)) * (B * (n + 1 : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul ((div_le_div_of_nonneg_right
          (pow_le_one₀ (norm_nonneg x₂) hx₂) (by positivity)).trans
          (one_div_le_one_div_of_le (by positivity) hj_pow)) ht_le ht (by positivity)
    _ = B * (n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) := by ring

/-- **Closed-polydisc convergence of `MultipleZeta.mvHarmonicSum` to `MultipleZeta.mvPolylog`**
whenever $|\mathbf{k}| = |\mathbf{x}|$, $k_i \ge 1$, $\|x_i\| \le 1$, and
$(k_1, x_1) \ne (1, 1)$. -/
theorem tendsto_mvHarmonicSum_of_norm_le_one {k : List ℕ} {x : List ℂ}
    (hlen : k.length = x.length) (hk : ∀ c ∈ k, 1 ≤ c) (hx : ∀ z ∈ x, ‖z‖ ≤ 1)
    (hadm : k.head? ≠ some 1 ∨ x.head? ≠ some 1) :
    Tendsto (fun n ↦ mvHarmonicSum n k x) atTop (𝓝 (mvPolylog k x)) := by
  rcases k with _ | ⟨k₁, ks⟩
  · cases x with
    | nil => simp only [mvHarmonicSum_nil_left, mvPolylog_nil_left, tendsto_const_nhds]
    | cons _ _ => simp at hlen
  · cases x with
    | nil => simp at hlen
    | cons x₁ xs =>
      have hks : ∀ c ∈ ks, 1 ≤ c := fun c hc ↦ hk c (List.mem_cons_of_mem k₁ hc)
      have hxs : ∀ z ∈ xs, ‖z‖ ≤ 1 := fun z hz ↦ hx z (List.mem_cons_of_mem x₁ hz)
      by_cases hk₁ : 2 ≤ k₁
      · exact tendsto_mvHarmonicSum_cons_of_two_le hlen hk₁ hks
          (norm_prod_take_le_one_of_norm_le_one hx)
      · have hk1_eq : k₁ = 1 := by have hk1_ge := hk k₁ List.mem_cons_self; omega
        subst hk1_eq
        have hx₁_ne : x₁ ≠ 1 := by
          simp only [List.head?_cons, ne_eq, Option.some.injEq] at hadm; tauto
        have hlen' : ks.length = xs.length := by simpa using hlen
        let C : ℝ := ((4 * (ks.length + 1) + 1 : ℕ) : ℝ) ^ ks.length
        have hF_bound : ∀ n : ℕ, ‖mvHarmonicSum n ks xs‖ ≤ C * (n + 1 : ℝ) ^ (1 / 4 : ℝ) :=
          fun n ↦ (norm_mvHarmonicSum_le_log_pow hlen' hks
            (norm_prod_take_le_one_of_norm_le_one hxs) n).trans
            (one_add_log_pow_le_rpow_quarter ks.length n)
        have hF_step : ∀ n : ℕ, ‖mvHarmonicSum (n + 1) ks xs - mvHarmonicSum n ks xs‖ ≤
            C * (n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) := fun n ↦ by
          rcases ks with _ | ⟨k₂, ks'⟩
          · cases xs with
            | nil => simp only [mvHarmonicSum_nil_left, sub_self, norm_zero]; positivity
            | cons _ _ => simp at hlen'
          · cases xs with
            | nil => simp at hlen'
            | cons x₂ xs' =>
              have htail_le : ‖mvHarmonicSum n ks' xs'‖ ≤ C * (n + 1 : ℝ) ^ (1 / 4 : ℝ) :=
                ((norm_mvHarmonicSum_le_log_pow (by simpa using hlen')
                  (fun c hc ↦ hks c (List.mem_cons_of_mem k₂ hc))
                  (norm_prod_take_le_one_of_norm_le_one
                    fun z hz ↦ hxs z (List.mem_cons_of_mem x₂ hz)) n).trans
                  (one_add_log_pow_le_rpow_quarter ks'.length n)).trans
                  (mul_le_mul_of_nonneg_right (rpow_const_mono (Nat.le_succ _)) (by positivity))
              rw [mvHarmonicSum_succ, add_sub_cancel_left, norm_mul]
              exact norm_pow_div_pow_mul_le (hxs x₂ List.mem_cons_self) le_rfl
                (hks k₂ List.mem_cons_self) (norm_nonneg _) htail_le
        obtain ⟨L, hL⟩ := tendsto_sum_mul_pow_div_of_rpow_bound (hx x₁ List.mem_cons_self) hx₁_ne
          (F := fun m ↦ mvHarmonicSum (m - 1) ks xs) hF_bound hF_step
        have hL' : Tendsto (fun N ↦ mvHarmonicSum N (1 :: ks) (x₁ :: xs)) atTop (𝓝 L) :=
          hL.congr fun N ↦ by simp only [mvHarmonicSum_cons, pow_one]
        rwa [mvPolylog_def, hL'.limUnder_eq]

/-- **Closed-polydisc convergence of `MultipleZeta.mvHarmonicStarSum` to
`MultipleZeta.mvPolylogStar`** whenever $|\mathbf{k}| = |\mathbf{x}|$, $k_i \ge 1$, $\|x_i\| \le 1$,
and $(k_1, x_1) \ne (1, 1)$. -/
theorem tendsto_mvHarmonicStarSum_of_norm_le_one {k : List ℕ} {x : List ℂ}
    (hlen : k.length = x.length) (hk : ∀ c ∈ k, 1 ≤ c) (hx : ∀ z ∈ x, ‖z‖ ≤ 1)
    (hadm : k.head? ≠ some 1 ∨ x.head? ≠ some 1) :
    Tendsto (fun n ↦ mvHarmonicStarSum n k x) atTop (𝓝 (mvPolylogStar k x)) := by
  rcases k with _ | ⟨k₁, ks⟩
  · cases x with
    | nil => simp only [mvHarmonicStarSum_nil_left, mvPolylogStar_nil_left, tendsto_const_nhds]
    | cons _ _ => simp at hlen
  · cases x with
    | nil => simp at hlen
    | cons x₁ xs =>
      have hks : ∀ c ∈ ks, 1 ≤ c := fun c hc ↦ hk c (List.mem_cons_of_mem k₁ hc)
      have hxs : ∀ z ∈ xs, ‖z‖ ≤ 1 := fun z hz ↦ hx z (List.mem_cons_of_mem x₁ hz)
      by_cases hk₁ : 2 ≤ k₁
      · exact tendsto_mvHarmonicStarSum_cons_of_two_le hlen hk₁ hks
          (norm_prod_take_le_one_of_norm_le_one hx)
      · have hk1_eq : k₁ = 1 := by have hk1_ge := hk k₁ List.mem_cons_self; omega
        subst hk1_eq
        have hx₁_ne : x₁ ≠ 1 := by
          simp only [List.head?_cons, ne_eq, Option.some.injEq] at hadm; tauto
        have hlen' : ks.length = xs.length := by simpa using hlen
        let C : ℝ := ((4 * (ks.length + 1) + 1 : ℕ) : ℝ) ^ ks.length
        have hF_bound : ∀ n : ℕ, ‖mvHarmonicStarSum (n + 1) ks xs‖ ≤
            (2 * C) * (n + 1 : ℝ) ^ (1 / 4 : ℝ) := fun n ↦ by
          have h1 := (norm_mvHarmonicStarSum_le_log_pow hlen' hks
            (norm_prod_take_le_one_of_norm_le_one hxs) (n + 1)).trans
            (one_add_log_pow_le_rpow_quarter ks.length (n + 1))
          exact h1.trans ((mul_le_mul_of_nonneg_left
            (rpow_quarter_le_two_mul (by positivity) (by push_cast; linarith))
            (by positivity)).trans_eq (by ring))
        have hF_step : ∀ n : ℕ,
            ‖mvHarmonicStarSum (n + 2) ks xs - mvHarmonicStarSum (n + 1) ks xs‖ ≤
              (2 * C) * (n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) := fun n ↦ by
          rcases ks with _ | ⟨k₂, ks'⟩
          · cases xs with
            | nil => simp only [mvHarmonicStarSum_nil_left, sub_self, norm_zero]; positivity
            | cons _ _ => simp at hlen'
          · cases xs with
            | nil => simp at hlen'
            | cons x₂ xs' =>
              have htail_le : ‖mvHarmonicStarSum (n + 1 + 1) ks' xs'‖ ≤
                  (2 * C) * (n + 1 : ℝ) ^ (1 / 4 : ℝ) := by
                have h1 := (norm_mvHarmonicStarSum_le_log_pow (by simpa using hlen')
                  (fun c hc ↦ hks c (List.mem_cons_of_mem k₂ hc))
                  (norm_prod_take_le_one_of_norm_le_one
                    fun z hz ↦ hxs z (List.mem_cons_of_mem x₂ hz)) (n + 1 + 1)).trans
                  (one_add_log_pow_le_rpow_quarter ks'.length (n + 1 + 1))
                exact h1.trans ((mul_le_mul (rpow_const_mono (Nat.le_succ _) : _ ≤ C)
                  (rpow_quarter_le_two_mul (by positivity) (by push_cast; linarith))
                  (by positivity) (by positivity)).trans_eq (by ring))
              change ‖mvHarmonicStarSum ((n + 1) + 1) (k₂ :: ks') (x₂ :: xs') -
                mvHarmonicStarSum (n + 1) (k₂ :: ks') (x₂ :: xs')‖ ≤ _
              rw [mvHarmonicStarSum_succ, add_sub_cancel_left, norm_mul]
              exact norm_pow_div_pow_mul_le (hxs x₂ List.mem_cons_self) (Nat.le_succ n)
                (hks k₂ List.mem_cons_self) (norm_nonneg _) htail_le
        obtain ⟨L, hL⟩ := tendsto_sum_mul_pow_div_of_rpow_bound (hx x₁ List.mem_cons_self) hx₁_ne
          (F := fun m ↦ mvHarmonicStarSum m ks xs) hF_bound hF_step
        have hL' : Tendsto (fun N ↦ mvHarmonicStarSum N (1 :: ks) (x₁ :: xs)) atTop (𝓝 L) :=
          hL.congr fun N ↦ by simp only [mvHarmonicStarSum_cons, pow_one]
        rwa [mvPolylogStar_def, hL'.limUnder_eq]

end ClosedPolydiscConvergence

section Witnesses

/-- Concrete depth-$2$ evaluation witness over $\mathbb{C}$:
$Z_2([1, 1]; [i, -1]) = \frac{i^2}{2} \cdot \frac{-1}{1} = \frac{1}{2}$. -/
theorem mvHarmonicSum_two_pair_I_neg_one :
    mvHarmonicSum 2 [1, 1] [Complex.I, -1] = 1 / 2 := by
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := rfl
  rw [mvHarmonicSum_cons, hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Nat.sub_self, mvHarmonicSum_zero_of_ne_nil (List.cons_ne_nil _ _)
    (List.cons_ne_nil _ _), mul_zero, zero_add, Nat.reduceSub, mvHarmonicSum_singleton,
    Finset.Icc_self, Finset.sum_singleton, pow_one, Complex.I_sq, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Concrete depth-$2$ star evaluation witness over $\mathbb{C}$:
$Z_2^\star([1, 1]; [i, -1]) = -i + \frac{1}{2} - \frac{1}{4} = \frac{1}{4} - i$. -/
theorem mvHarmonicStarSum_two_pair_I_neg_one :
    mvHarmonicStarSum 2 [1, 1] [Complex.I, -1] = 1 / 4 - Complex.I := by
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := rfl
  rw [mvHarmonicStarSum_cons, hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [mvHarmonicStarSum_singleton, hIcc, Finset.Icc_self,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton, pow_one,
    Complex.I_sq, Nat.cast_one, Nat.cast_ofNat]
  ring

end Witnesses

end MultipleZeta
