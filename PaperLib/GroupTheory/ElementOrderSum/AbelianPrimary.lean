module

public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import Mathlib.Algebra.Polynomial.Monic

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Exact Element-Order Sums of Finite Abelian Prime-Power Groups

For a prime $p$ and exponent tuple $\alpha : \mathrm{Fin}\,k \to \mathbb{N}$ ($0 \le \alpha_0 \le
\dots \le \alpha_{k - 1}$), we formalize the Tărnăuceanu--Fodor closed-form theory of the
element-order sum $\psi\bigl(\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}\bigr)$ via the truncated
exponent weight `Nat.abelianPGroupOrderWeight`, exact torsion-ball cardinalities, telescoping and
summation-by-parts formulas, the universal monic integer polynomial
`Polynomial.abelianPGroupOrderPoly`, the elementary abelian evaluation
$\psi(C_p^k) = p^{k + 1} - p + 1$, and universal prime-power congruences modulo $p^{k + 1}$ and
$p^{k + 2}$.

## Main declarations

* `Nat.abelianPGroupOrderWeight`, `Nat.abelianPGroupOrderWeight_def`,
  `Nat.abelianPGroupOrderWeight_zero_right`, `Nat.abelianPGroupOrderWeight_of_le_one`,
  `Nat.abelianPGroupOrderWeight_pos`, `Nat.abelianPGroupOrderWeight_mono`,
  `Nat.abelianPGroupOrderWeight_eq_of_le_first`, `Nat.abelianPGroupOrderWeight_eq_of_mem_Icc`,
  `Nat.abelianPGroupOrderWeight_eq_of_first_le_of_le_second`,
  `Nat.abelianPGroupOrderWeight_eq_of_forall_le`,
  `Nat.abelianPGroupOrderWeight_eq_of_penultimate_le`: auxiliary weight
  $f_\alpha(m) = p^{\sum_{i + 1 < k} \min(m, \alpha_i)}$, monotonicity, and piecewise interval
  evaluations.
* `Monoid.orderOf_le_pow_iff_pow_eq_one_pi_zmod`, `Nat.card_pow_eq_one_pi_zmod_prime_pow`,
  `Nat.card_orderOf_le_pow_pi_zmod_prime_pow`,
  `Finset.card_filter_orderOf_le_pow_pi_zmod_prime_pow`,
  `Nat.card_pow_eq_one_pi_zmod_prime_pow_eq_mul_weight`,
  `Nat.card_orderOf_le_pow_pi_zmod_prime_pow_eq_mul_weight`: exact torsion-ball cardinalities on
  $\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}$.
* `Nat.pow_mul_abelianPGroupOrderWeight_pred_le`, `Monoid.elementOrderSum_pi_zmod_prime_pow`,
  `Nat.sub_one_mul_sum_abelianPGroupOrderWeight_lt`,
  `Monoid.elementOrderSum_pi_zmod_prime_pow_eq_sub`: Tărnăuceanu--Fodor telescoping formula and
  summation-by-parts closed form.
* `Polynomial.abelianPGroupOrderPoly`, `Polynomial.abelianPGroupOrderPoly_def`,
  `Polynomial.monic_abelianPGroupOrderPoly`, `Polynomial.degree_abelianPGroupOrderPoly`,
  `Polynomial.natDegree_abelianPGroupOrderPoly`, `Polynomial.abelianPGroupOrderPoly_ne_zero`,
  `Polynomial.eval_abelianPGroupOrderPoly`: universal monic polynomial $P_\alpha(X) \in
  \mathbb{Z}[X]$ evaluating at $p$ to $\psi\bigl(\prod_i C_{p^{\alpha_i}}\bigr)$.
* `Monoid.elementOrderSum_pi_zmod_prime`,
  `Monoid.elementOrderSum_pi_zmod_prime_pow_modEq_pow_add_two_of_one_le`,
  `Monoid.elementOrderSum_pi_zmod_prime_pow_modEq_pow_add_one`,
  `Monoid.elementOrderSum_pi_zmod_prime_pow_modEq_pow_add_two`: elementary abelian formula and
  congruences modulo $p^{k + 1}$ and $p^{k + 2}$.
* `Monoid.elementOrderSum_zmod_two_prod_zmod_four`, `Monoid.elementOrderSum_fin_two_zmod_three`:
  concrete `[Nontrivial]` evaluations $\psi(C_2 \times C_4) = 23$ and $\psi(C_3 \times C_3) = 25$.

## References

* Marius Tărnăuceanu, *Isolated subgroups of finite abelian groups*, arXiv:2102.04598 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Auxiliary Truncated-Exponent Weight and Piecewise Interval Formulas -/

section OrderWeight

private lemma filter_lt_eq_erase_last {k : ℕ} (hk : 0 < k) :
    Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k) =
      Finset.univ.erase ⟨k - 1, by omega⟩ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
    and_true]
  have := i.isLt
  omega

private lemma card_filter_lt {k : ℕ} (hk : 0 < k) :
    (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k)).card = k - 1 := by
  rw [filter_lt_eq_erase_last hk, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-- Auxiliary truncated-exponent weight
$f_\alpha(m) = p^{\sum_{i : \mathrm{Fin}\,k,\, i + 1 < k} \min(m, \alpha_i)}$ governing torsion-ball
cardinalities in $\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}$. -/
def Nat.abelianPGroupOrderWeight (p : ℕ) {k : ℕ} (α : Fin k → ℕ) (m : ℕ) : ℕ :=
  p ^ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), min m (α i)

/-- Definitional formula for `Nat.abelianPGroupOrderWeight`. -/
lemma Nat.abelianPGroupOrderWeight_def (p : ℕ) {k : ℕ} (α : Fin k → ℕ) (m : ℕ) :
    Nat.abelianPGroupOrderWeight p α m =
      p ^ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), min m (α i) := rfl

/-- At $m = 0$, `Nat.abelianPGroupOrderWeight p α 0 = 1`. -/
@[simp, grind =]
theorem Nat.abelianPGroupOrderWeight_zero_right (p : ℕ) {k : ℕ} (α : Fin k → ℕ) :
    Nat.abelianPGroupOrderWeight p α 0 = 1 := by
  simp [Nat.abelianPGroupOrderWeight_def]

/-- When $k \le 1$, the index set $\{i : \mathrm{Fin}\,k \mid i + 1 < k\}$ is empty, so
`Nat.abelianPGroupOrderWeight p α m = 1`. -/
@[simp]
theorem Nat.abelianPGroupOrderWeight_of_le_one (p : ℕ) {k : ℕ} (hk : k ≤ 1) (α : Fin k → ℕ)
    (m : ℕ) : Nat.abelianPGroupOrderWeight p α m = 1 := by
  rw [Nat.abelianPGroupOrderWeight_def]
  have hempty : Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := i.isLt; omega
  rw [hempty, Finset.sum_empty, pow_zero]

/-- For $0 < p$, `Nat.abelianPGroupOrderWeight p α m` is strictly positive. -/
theorem Nat.abelianPGroupOrderWeight_pos {p : ℕ} (hp : 0 < p) {k : ℕ} (α : Fin k → ℕ) (m : ℕ) :
    0 < Nat.abelianPGroupOrderWeight p α m :=
  pow_pos hp _

/-- For $0 < p$, `Nat.abelianPGroupOrderWeight p α` is monotone in $m$. -/
theorem Nat.abelianPGroupOrderWeight_mono {p : ℕ} (hp : 0 < p) {k : ℕ} (α : Fin k → ℕ) :
    Monotone (Nat.abelianPGroupOrderWeight p α) := fun _ _ hm ↦
  Nat.pow_le_pow_right hp (Finset.sum_le_sum fun i _ ↦ min_le_min_right (α i) hm)

/-- Initial interval evaluation: when $0 < k$, $\alpha$ is monotone, and $m \le \alpha_0$,
$f_\alpha(m) = p^{(k - 1) m}$. -/
theorem Nat.abelianPGroupOrderWeight_eq_of_le_first (p : ℕ) {k : ℕ} (hk : 0 < k)
    {α : Fin k → ℕ} (hmono : Monotone α) {m : ℕ} (hm : m ≤ α ⟨0, hk⟩) :
    Nat.abelianPGroupOrderWeight p α m = p ^ ((k - 1) * m) := by
  rw [Nat.abelianPGroupOrderWeight_def]
  congr 1
  rw [Finset.sum_congr rfl fun i _ ↦
      min_eq_left (hm.trans (hmono (Fin.le_def.mpr (Nat.zero_le _)))),
    Finset.sum_const, smul_eq_mul, card_filter_lt hk]

/-- Intermediate interval evaluation: when $\alpha$ is monotone and
$\alpha_j \le m \le \alpha_{j + 1}$ for $j : \mathrm{Fin}\,k$ with $j + 1 < k$,
$f_\alpha(m) = p^{(k - 2 - j) m + \sum_{i \le j} \alpha_i}$. -/
theorem Nat.abelianPGroupOrderWeight_eq_of_mem_Icc (p : ℕ) {k : ℕ} {α : Fin k → ℕ}
    (hmono : Monotone α) (j : Fin k) (hj : (j : ℕ) + 1 < k) {m : ℕ}
    (hlo : α j ≤ m) (hhi : m ≤ α ⟨(j : ℕ) + 1, hj⟩) :
    Nat.abelianPGroupOrderWeight p α m =
      p ^ ((k - 2 - (j : ℕ)) * m +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) ≤ (j : ℕ)), α i) := by
  have hk : 0 < k := by omega
  set S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k)
  rw [Nat.abelianPGroupOrderWeight_def]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i : Fin k ↦ (i : ℕ) ≤ (j : ℕ))]
  have hleft_set :
      S.filter (fun i : Fin k ↦ (i : ℕ) ≤ (j : ℕ)) =
        Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) ≤ (j : ℕ)) := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  have hleft_sum :
      ∑ i ∈ S.filter (fun i : Fin k ↦ (i : ℕ) ≤ (j : ℕ)), min m (α i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) ≤ (j : ℕ)), α i := by
    rw [hleft_set]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact min_eq_right ((hmono (Fin.le_def.mpr (Finset.mem_filter.mp hi).2)).trans hlo)
  have hcard_le :
      (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) ≤ (j : ℕ))).card = (j : ℕ) + 1 := by
    have himg :
        Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) ≤ (j : ℕ)) =
          Finset.univ.image (fun r : Fin ((j : ℕ) + 1) ↦ (⟨r.val, by omega⟩ : Fin k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ ⟨⟨i.val, by omega⟩, rfl⟩, by rintro ⟨r, rfl⟩; exact Nat.lt_succ_iff.mp r.isLt⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (Fin.mk.inj hab)),
      Finset.card_fin]
  have hcard_gt :
      (S.filter (fun i : Fin k ↦ ¬ (i : ℕ) ≤ (j : ℕ))).card = k - 2 - (j : ℕ) := by
    have htot :=
      Finset.sum_filter_add_sum_filter_not S (fun i : Fin k ↦ (i : ℕ) ≤ (j : ℕ)) (fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at htot
    rw [hleft_set, hcard_le, card_filter_lt hk] at htot
    omega
  have hright_sum :
      ∑ i ∈ S.filter (fun i : Fin k ↦ ¬ (i : ℕ) ≤ (j : ℕ)), min m (α i) =
        (k - 2 - (j : ℕ)) * m := by
    have heq : ∀ i ∈ S.filter (fun i : Fin k ↦ ¬ (i : ℕ) ≤ (j : ℕ)), min m (α i) = m := by
      rintro ⟨i, hi_lt⟩ hi
      have hji : (j : ℕ) + 1 ≤ i := by
        have hnot := (Finset.mem_filter.mp hi).2
        dsimp only at hnot
        omega
      exact min_eq_left (hhi.trans (hmono (Fin.mk_le_mk.mpr hji)))
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, hcard_gt]
  rw [hleft_sum, hright_sum, add_comm]

/-- First intermediate interval corollary ($j = 0$, $2 \le k$): when $\alpha$ is monotone and
$\alpha_0 \le m \le \alpha_1$, $f_\alpha(m) = p^{(k - 2) m + \alpha_0}$. -/
theorem Nat.abelianPGroupOrderWeight_eq_of_first_le_of_le_second (p : ℕ) {k : ℕ} (hk : 0 < k)
    (hk2 : 2 ≤ k) {α : Fin k → ℕ} (hmono : Monotone α) {m : ℕ}
    (hlo : α ⟨0, hk⟩ ≤ m) (hhi : m ≤ α ⟨1, hk2⟩) :
    Nat.abelianPGroupOrderWeight p α m = p ^ ((k - 2) * m + α ⟨0, hk⟩) := by
  rw [Nat.abelianPGroupOrderWeight_eq_of_mem_Icc p hmono ⟨0, hk⟩
    (show (0 : ℕ) + 1 < k by omega) hlo (by simpa using hhi)]
  have hsing : Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) ≤ 0) = {⟨0, hk⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hsing, Finset.sum_singleton]
  simp

/-- Terminal saturation evaluation: when $\alpha_i \le m$ for every $i$ with $i + 1 < k$,
$f_\alpha(m) = p^{\sum_{i + 1 < k} \alpha_i}$. -/
theorem Nat.abelianPGroupOrderWeight_eq_of_forall_le (p : ℕ) {k : ℕ} {α : Fin k → ℕ} {m : ℕ}
    (hm : ∀ i : Fin k, (i : ℕ) + 1 < k → α i ≤ m) :
    Nat.abelianPGroupOrderWeight p α m =
      p ^ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i := by
  rw [Nat.abelianPGroupOrderWeight_def]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ min_eq_right (hm i (Finset.mem_filter.mp hi).2)

/-- Penultimate-exponent saturation corollary: when $2 \le k$, $\alpha$ is monotone, and
$\alpha_{k - 2} \le m$, $f_\alpha(m) = p^{\sum_{i + 1 < k} \alpha_i}$. -/
theorem Nat.abelianPGroupOrderWeight_eq_of_penultimate_le (p : ℕ) {k : ℕ} (hk2 : 2 ≤ k)
    {α : Fin k → ℕ} (hmono : Monotone α) {m : ℕ} (hm : α ⟨k - 2, by omega⟩ ≤ m) :
    Nat.abelianPGroupOrderWeight p α m =
      p ^ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i :=
  Nat.abelianPGroupOrderWeight_eq_of_forall_le p fun i hi ↦
    (hmono (Fin.le_def.mpr (show (i : ℕ) ≤ k - 2 by omega))).trans hm

end OrderWeight

/-! ### Torsion-Ball Cardinalities and the Tărnăuceanu–Fodor Formulas -/

section TarnauceanuFodor

/-- In $\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}$ ($p$ prime), an element $x$ satisfies
$\mathrm{ord}(x) \le p^m$ if and only if $x^{p^m} = 1$. -/
theorem Monoid.orderOf_le_pow_iff_pow_eq_one_pi_zmod {p : ℕ} (hp : p.Prime) {k : ℕ}
    (α : Fin k → ℕ) (m : ℕ) (x : ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) :
    orderOf x ≤ p ^ m ↔ x ^ (p ^ m) = 1 := by
  have : ∀ i : Fin k, NeZero (p ^ α i) := fun i ↦ ⟨pow_ne_zero (α i) hp.ne_zero⟩
  have hcard :
      Nat.card (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) = p ^ ∑ i : Fin k, α i := by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard x)
  rw [← orderOf_dvd_iff_pow_eq_one, hr, Nat.pow_le_pow_iff_right hp.one_lt,
    Nat.pow_dvd_pow_iff_le_right hp.one_lt]

/-- Exact $p^m$-torsion cardinality: for prime $p$,
$|\{x \in \prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}} \mid x^{p^m} = 1\}|
= p^{\sum_i \min(m, \alpha_i)}$. -/
theorem Nat.card_pow_eq_one_pi_zmod_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ}
    (α : Fin k → ℕ) (m : ℕ) :
    Nat.card {x : ∀ i : Fin k, Multiplicative (ZMod (p ^ α i)) // x ^ (p ^ m) = 1} =
      p ^ ∑ i : Fin k, min m (α i) := by
  have : ∀ i : Fin k, NeZero (p ^ α i) := fun i ↦ ⟨pow_ne_zero (α i) hp.ne_zero⟩
  let e : {x : ∀ i : Fin k, Multiplicative (ZMod (p ^ α i)) // x ^ (p ^ m) = 1} ≃
      ∀ i : Fin k, ↥((powMonoidHom (p ^ m) :
        Multiplicative (ZMod (p ^ α i)) →* Multiplicative (ZMod (p ^ α i))).ker) :=
    { toFun := fun x i ↦ ⟨x.val i, by
        simpa only [MonoidHom.mem_ker, powMonoidHom_apply, Pi.pow_apply, Pi.one_apply] using
          congr_fun x.property i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).val, funext fun i ↦ (f i).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [IsCyclic.card_powMonoidHom_ker]
  have hcard : Nat.card (Multiplicative (ZMod (p ^ α i))) = p ^ α i := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [hcard]
  rcases le_total m (α i) with hle | hle
  · rw [min_eq_left hle, Nat.gcd_eq_right (Nat.pow_dvd_pow p hle)]
  · rw [min_eq_right hle, Nat.gcd_eq_left (Nat.pow_dvd_pow p hle)]

/-- Exact order-ball cardinality: for prime $p$,
$|\{x \in \prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}} \mid \mathrm{ord}(x) \le p^m\}|
= p^{\sum_i \min(m, \alpha_i)}$. -/
theorem Nat.card_orderOf_le_pow_pi_zmod_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ}
    (α : Fin k → ℕ) (m : ℕ) :
    Nat.card {x : ∀ i : Fin k, Multiplicative (ZMod (p ^ α i)) // orderOf x ≤ p ^ m} =
      p ^ ∑ i : Fin k, min m (α i) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (Monoid.orderOf_le_pow_iff_pow_eq_one_pi_zmod hp α m)),
    Nat.card_pow_eq_one_pi_zmod_prime_pow hp α m]

/-- `Finset` cardinality form of the order ball $\{x \mid \mathrm{ord}(x) \le p^m\}$ on
$\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}$. -/
theorem Finset.card_filter_orderOf_le_pow_pi_zmod_prime_pow {p : ℕ} [Fact p.Prime] {k : ℕ}
    (α : Fin k → ℕ) (m : ℕ)
    [DecidablePred (fun x : ∀ i : Fin k, Multiplicative (ZMod (p ^ α i)) ↦ orderOf x ≤ p ^ m)] :
    (Finset.univ.filter (fun x : ∀ i : Fin k, Multiplicative (ZMod (p ^ α i)) ↦
      orderOf x ≤ p ^ m)).card = p ^ ∑ i : Fin k, min m (α i) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_orderOf_le_pow_pi_zmod_prime_pow Fact.out α m]

/-- For prime $p$, $0 < k$, and $m \le \alpha_{k - 1}$, the $p^m$-torsion subgroup of
$\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}$ has cardinality $p^m f_\alpha(m)$. -/
theorem Nat.card_pow_eq_one_pi_zmod_prime_pow_eq_mul_weight {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : 0 < k) (α : Fin k → ℕ) {m : ℕ} (hm : m ≤ α ⟨k - 1, by omega⟩) :
    Nat.card {x : ∀ i : Fin k, Multiplicative (ZMod (p ^ α i)) // x ^ (p ^ m) = 1} =
      p ^ m * Nat.abelianPGroupOrderWeight p α m := by
  rw [Nat.card_pow_eq_one_pi_zmod_prime_pow hp α m, Nat.abelianPGroupOrderWeight_def, ← pow_add]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin k ↦ min m (α i))
    (Finset.mem_univ ⟨k - 1, by omega⟩), min_eq_left hm, filter_lt_eq_erase_last hk]

/-- For prime $p$, $0 < k$, and $m \le \alpha_{k - 1}$, the order ball
$\{x \mid \mathrm{ord}(x) \le p^m\}$ has cardinality $p^m f_\alpha(m)$. -/
theorem Nat.card_orderOf_le_pow_pi_zmod_prime_pow_eq_mul_weight {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : 0 < k) (α : Fin k → ℕ) {m : ℕ} (hm : m ≤ α ⟨k - 1, by omega⟩) :
    Nat.card {x : ∀ i : Fin k, Multiplicative (ZMod (p ^ α i)) // orderOf x ≤ p ^ m} =
      p ^ m * Nat.abelianPGroupOrderWeight p α m := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (Monoid.orderOf_le_pow_iff_pow_eq_one_pi_zmod hp α m)),
    Nat.card_pow_eq_one_pi_zmod_prime_pow_eq_mul_weight hp hk α hm]

/-- Termwise non-underflow bound: for $0 < p$ and $1 \le m$,
$p^{2 m - 1} f_\alpha(m - 1) \le p^{2 m} f_\alpha(m)$. -/
theorem Nat.pow_mul_abelianPGroupOrderWeight_pred_le {p : ℕ} (hp : 0 < p) {k : ℕ}
    (α : Fin k → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    p ^ (2 * m - 1) * Nat.abelianPGroupOrderWeight p α (m - 1) ≤
      p ^ (2 * m) * Nat.abelianPGroupOrderWeight p α m :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hp (by omega))
    (Nat.abelianPGroupOrderWeight_mono hp α (by omega))

/-- **Tărnăuceanu–Fodor telescoping formula** for the element-order sum of a finite abelian
$p$-group $\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}$ with monotone exponents $\alpha$:
$\psi(G) = 1 + \sum_{m = 1}^{\alpha_{k - 1}} \bigl(p^{2 m} f_\alpha(m) -
p^{2 m - 1} f_\alpha(m - 1)\bigr)$. -/
theorem Monoid.elementOrderSum_pi_zmod_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k)
    {α : Fin k → ℕ} (hmono : Monotone α) :
    Monoid.elementOrderSum (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) =
      1 + ∑ m ∈ Finset.Icc 1 (α ⟨k - 1, by omega⟩),
        (p ^ (2 * m) * Nat.abelianPGroupOrderWeight p α m -
          p ^ (2 * m - 1) * Nat.abelianPGroupOrderWeight p α (m - 1)) := by
  classical
  have : ∀ i : Fin k, NeZero (p ^ α i) := fun i ↦ ⟨pow_ne_zero (α i) hp.ne_zero⟩
  set G := ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))
  set M := α ⟨k - 1, by omega⟩
  have hexp : ∀ x : G, x ^ (p ^ M) = 1 := fun x ↦ funext fun i ↦ by
    have hi_le : α i ≤ M :=
      hmono (Fin.le_def.mpr (show (i : ℕ) ≤ k - 1 by have := i.isLt; omega))
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p hi_le
    have hcard_i : Fintype.card (Multiplicative (ZMod (p ^ α i))) = p ^ α i := by
      rw [Fintype.card_multiplicative, ZMod.card]
    have hx1 : (x i) ^ (p ^ α i) = 1 := by
      conv_lhs => rhs; rw [← hcard_i]
      exact pow_card_eq_one
    rw [Pi.pow_apply, Pi.one_apply, hc, pow_mul, hx1, one_pow]
  rw [Monoid.elementOrderSum_eq_sum]
  have hmaps : ∀ x ∈ (Finset.univ : Finset G),
      orderOf x ∈ (Finset.Icc 0 M).image (p ^ ·) := fun x _ ↦ by
    obtain ⟨m, hm_le, hm_eq⟩ :=
      (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one (hexp x))
    exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm_le⟩, hm_eq.symm⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,
    Finset.sum_image fun a _ b _ hab ↦ Nat.pow_right_injective hp.two_le hab]
  have hIcc : Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 M)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : G ↦ orderOf x = p ^ 0), orderOf x = 1 := by
    have h1 : Finset.univ.filter (fun x : G ↦ orderOf x = p ^ 0) = {(1 : G)} := by
      ext x; simp [pow_zero, orderOf_eq_one_iff]
    rw [h1, Finset.sum_singleton, orderOf_one]
  rw [hzero]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
  rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const, smul_eq_mul]
  set B : ℕ → Finset G := fun r ↦ Finset.univ.filter (fun x : G ↦ x ^ (p ^ r) = 1)
  have hB_card : ∀ r, r ≤ M → (B r).card = p ^ r * Nat.abelianPGroupOrderWeight p α r :=
    fun r hr ↦ by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Nat.card_pow_eq_one_pi_zmod_prime_pow_eq_mul_weight hp hk α hr]
  have hB_sub : B (m - 1) ⊆ B m := fun x hx ↦ by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [(by omega : m = (m - 1) + 1), pow_succ, pow_mul, hx, one_pow]
  have hfilt_eq : Finset.univ.filter (fun x : G ↦ orderOf x = p ^ m) = B m \ B (m - 1) := by
    ext x
    simp only [B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hord ↦ ⟨hord ▸ pow_orderOf_eq_one x, fun hprev ↦ ?_⟩, fun ⟨hcur, hprev⟩ ↦ ?_⟩
    · have hle := orderOf_le_of_pow_eq_one (pow_pos hp.pos _) hprev
      have hlt := Nat.pow_lt_pow_right hp.one_lt (by omega : m - 1 < m)
      omega
    · obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hcur)
      have hr_ge : m ≤ r := by
        by_contra hlt
        obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p (by omega : r ≤ m - 1)
        apply hprev
        rw [hc, pow_mul, ← hr_eq, pow_orderOf_eq_one, one_pow]
      rw [hr_eq, le_antisymm hr_le hr_ge]
  have hsdiff_card : (B m \ B (m - 1)).card = (B m).card - (B (m - 1)).card :=
    eq_tsub_of_add_eq (Finset.card_sdiff_add_card_eq_card hB_sub)
  rw [hfilt_eq, hsdiff_card, Nat.sub_mul, hB_card m hmM, hB_card (m - 1) (by omega),
    mul_right_comm (p ^ m) _ (p ^ m), ← pow_add, ← two_mul,
    mul_right_comm (p ^ (m - 1)) _ (p ^ m), ← pow_add, (by omega : m - 1 + m = 2 * m - 1)]

/-- Strict non-underflow bound for the summation-by-parts subtraction term: for $1 < p$ and $0 < k$,
$(p - 1)\sum_{m < \alpha_{k - 1}} p^{2 m} f_\alpha(m) <
p^{2 \alpha_{k - 1} + \sum_{i + 1 < k} \alpha_i}$. -/
theorem Nat.sub_one_mul_sum_abelianPGroupOrderWeight_lt {p : ℕ} (hp : 1 < p) {k : ℕ}
    (hk : 0 < k) (α : Fin k → ℕ) :
    (p - 1) *
        ∑ m ∈ Finset.range (α ⟨k - 1, by omega⟩),
          p ^ (2 * m) * Nat.abelianPGroupOrderWeight p α m <
      p ^ (2 * α ⟨k - 1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i) := by
  set S := ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i
  suffices ∀ M : ℕ,
      (p - 1) * ∑ m ∈ Finset.range M, p ^ (2 * m) * Nat.abelianPGroupOrderWeight p α m <
        p ^ (2 * M + S) from this (α ⟨k - 1, by omega⟩)
  intro M
  induction M with
  | zero => simp [pow_pos (by omega : 0 < p)]
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hW_le : Nat.abelianPGroupOrderWeight p α M ≤ p ^ S :=
      Nat.pow_le_pow_right (by omega) (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _)
    have hterm_le : p ^ (2 * M) * Nat.abelianPGroupOrderWeight p α M ≤ p ^ (2 * M + S) := by
      rw [pow_add]; exact Nat.mul_le_mul_left _ hW_le
    calc
      (p - 1) * ∑ m ∈ Finset.range M, p ^ (2 * m) * Nat.abelianPGroupOrderWeight p α m +
          (p - 1) * (p ^ (2 * M) * Nat.abelianPGroupOrderWeight p α M)
          < p ^ (2 * M + S) + (p - 1) * p ^ (2 * M + S) :=
            Nat.add_lt_add_of_lt_of_le ih (Nat.mul_le_mul_left _ hterm_le)
      _ = p * p ^ (2 * M + S) := by
            nth_rw 1 [← one_mul (p ^ (2 * M + S))]
            rw [← add_mul, Nat.add_sub_of_le (by omega : 1 ≤ p)]
      _ ≤ p ^ 2 * p ^ (2 * M + S) :=
            Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_self p)
      _ = p ^ (2 * (M + 1) + S) := by
            rw [← pow_add, (by omega : 2 + (2 * M + S) = 2 * (M + 1) + S)]

private lemma sum_by_parts_abelianPGroupOrderWeight_int {p : ℕ} (hp : 1 ≤ p) {k : ℕ}
    (α : Fin k → ℕ) (M : ℕ) :
    ((1 + ∑ m ∈ Finset.Icc 1 M,
        (p ^ (2 * m) * Nat.abelianPGroupOrderWeight p α m -
          p ^ (2 * m - 1) * Nat.abelianPGroupOrderWeight p α (m - 1)) : ℕ) : ℤ) =
      (p : ℤ) ^ (2 * M) * (Nat.abelianPGroupOrderWeight p α M : ℤ) -
        ((p : ℤ) - 1) * ∑ m ∈ Finset.range M,
          (p : ℤ) ^ (2 * m) * (Nat.abelianPGroupOrderWeight p α m : ℤ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : M + 1 ∉ Finset.Icc 1 M := by simp
    have hle := Nat.pow_mul_abelianPGroupOrderWeight_pred_le (by omega : 0 < p) α
      (by omega : 1 ≤ M + 1)
    rw [hIcc, Finset.sum_insert hnotMem, ← add_assoc, add_comm 1 _, add_assoc,
      Nat.cast_add, ih, Nat.cast_sub hle, Nat.add_sub_cancel, Finset.sum_range_succ]
    simp only [Nat.cast_mul, Nat.cast_pow, (by omega : 2 * (M + 1) - 1 = 2 * M + 1), pow_add,
      pow_one]
    ring

/-- **Summation-by-parts closed form** for the element-order sum of
$\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}$ ($p$ prime, $0 < k$, $\alpha$ monotone):
$\psi(G) = p^{2 \alpha_{k - 1} + \sum_{i + 1 < k} \alpha_i} -
(p - 1)\sum_{m = 0}^{\alpha_{k - 1} - 1} p^{2 m} f_\alpha(m)$. -/
theorem Monoid.elementOrderSum_pi_zmod_prime_pow_eq_sub {p : ℕ} (hp : p.Prime) {k : ℕ}
    (hk : 0 < k) {α : Fin k → ℕ} (hmono : Monotone α) :
    Monoid.elementOrderSum (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) =
      p ^ (2 * α ⟨k - 1, by omega⟩ +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i) -
        (p - 1) *
          ∑ m ∈ Finset.range (α ⟨k - 1, by omega⟩),
            p ^ (2 * m) * Nat.abelianPGroupOrderWeight p α m := by
  rw [Monoid.elementOrderSum_pi_zmod_prime_pow hp hk hmono]
  have hlt := Nat.sub_one_mul_sum_abelianPGroupOrderWeight_lt hp.one_lt hk α
  have hWM : Nat.abelianPGroupOrderWeight p α (α ⟨k - 1, by omega⟩) =
      p ^ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i :=
    Nat.abelianPGroupOrderWeight_eq_of_forall_le p fun i hi ↦
      hmono (Fin.le_def.mpr (show (i : ℕ) ≤ k - 1 by omega))
  apply Nat.cast_injective (R := ℤ)
  rw [sum_by_parts_abelianPGroupOrderWeight_int hp.one_le α (α ⟨k - 1, by omega⟩),
    Nat.cast_sub hlt.le, hWM, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_sum]
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_one, pow_add]

end TarnauceanuFodor

/-! ### Universal Monic Integer Polynomial, Elementary Abelian Sum, and Congruences -/

section PolynomialAndCongruences

/-- The universal monic polynomial $P_\alpha(X) \in \mathbb{Z}[X]$ of degree
$2 \alpha_{k - 1} + \sum_{i + 1 < k} \alpha_i$ whose value at any prime $p$ equals
$\psi\bigl(\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}\bigr)$ when $\alpha$ is monotone. -/
noncomputable def Polynomial.abelianPGroupOrderPoly {k : ℕ} (hk : 0 < k)
    (α : Fin k → ℕ) : Polynomial ℤ :=
  Polynomial.X ^ (2 * α ⟨k - 1, by omega⟩ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i) -
    (Polynomial.X - 1) *
      ∑ m ∈ Finset.range (α ⟨k - 1, by omega⟩),
        Polynomial.X ^ (2 * m +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), min m (α i))

/-- Definitional formula for `Polynomial.abelianPGroupOrderPoly`. -/
lemma Polynomial.abelianPGroupOrderPoly_def {k : ℕ} (hk : 0 < k) (α : Fin k → ℕ) :
    Polynomial.abelianPGroupOrderPoly hk α =
      Polynomial.X ^ (2 * α ⟨k - 1, by omega⟩ +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i) -
        (Polynomial.X - 1) *
          ∑ m ∈ Finset.range (α ⟨k - 1, by omega⟩),
            Polynomial.X ^ (2 * m +
              ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), min m (α i)) := rfl

private lemma degree_lower_part_abelianPGroupOrderPoly_lt {k : ℕ} (hk : 0 < k) (α : Fin k → ℕ) :
    (((Polynomial.X : Polynomial ℤ) - 1) *
        ∑ m ∈ Finset.range (α ⟨k - 1, by omega⟩),
          Polynomial.X ^ (2 * m +
            ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), min m (α i))).degree <
      ((2 * α ⟨k - 1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i : ℕ) : WithBot ℕ) := by
  set D := 2 * α ⟨k - 1, by omega⟩ +
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i
  rw [Finset.mul_sum]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe D)).mpr fun m hm ↦ ?_
  have hm_lt : m < α ⟨k - 1, by omega⟩ := Finset.mem_range.mp hm
  set E := 2 * m + ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), min m (α i)
  have hED : E + 1 < D := by
    have hsum_le :
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), min m (α i) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i :=
      Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    omega
  have hexpand : ((Polynomial.X : Polynomial ℤ) - 1) * Polynomial.X ^ E =
      Polynomial.X ^ (E + 1) - Polynomial.X ^ E := by rw [sub_mul, one_mul, pow_succ']
  rw [hexpand]
  refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) ?_
  rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]
  exact max_lt (Nat.cast_lt.mpr hED) (Nat.cast_lt.mpr (lt_trans (Nat.lt_succ_self E) hED))

/-- `Polynomial.abelianPGroupOrderPoly hk α` is monic in $\mathbb{Z}[X]$. -/
theorem Polynomial.monic_abelianPGroupOrderPoly {k : ℕ} (hk : 0 < k) (α : Fin k → ℕ) :
    (Polynomial.abelianPGroupOrderPoly hk α).Monic := by
  rw [Polynomial.abelianPGroupOrderPoly_def, sub_eq_add_neg]
  exact Polynomial.monic_X_pow_add
    (by rw [Polynomial.degree_neg]; exact degree_lower_part_abelianPGroupOrderPoly_lt hk α)

/-- `Polynomial.abelianPGroupOrderPoly hk α` has `Polynomial.degree` equal to
$2 \alpha_{k - 1} + \sum_{i + 1 < k} \alpha_i$. -/
theorem Polynomial.degree_abelianPGroupOrderPoly {k : ℕ} (hk : 0 < k) (α : Fin k → ℕ) :
    (Polynomial.abelianPGroupOrderPoly hk α).degree =
      ((2 * α ⟨k - 1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i : ℕ) : WithBot ℕ) := by
  rw [Polynomial.abelianPGroupOrderPoly_def, sub_eq_add_neg,
    Polynomial.degree_add_eq_left_of_degree_lt
      (by rw [Polynomial.degree_neg, Polynomial.degree_X_pow]
          exact degree_lower_part_abelianPGroupOrderPoly_lt hk α),
    Polynomial.degree_X_pow]

/-- `Polynomial.abelianPGroupOrderPoly hk α` has `Polynomial.natDegree` equal to
$2 \alpha_{k - 1} + \sum_{i + 1 < k} \alpha_i$. -/
theorem Polynomial.natDegree_abelianPGroupOrderPoly {k : ℕ} (hk : 0 < k) (α : Fin k → ℕ) :
    (Polynomial.abelianPGroupOrderPoly hk α).natDegree =
      2 * α ⟨k - 1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i :=
  Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_abelianPGroupOrderPoly hk α)

/-- `Polynomial.abelianPGroupOrderPoly hk α` is nonzero in $\mathbb{Z}[X]$. -/
theorem Polynomial.abelianPGroupOrderPoly_ne_zero {k : ℕ} (hk : 0 < k) (α : Fin k → ℕ) :
    Polynomial.abelianPGroupOrderPoly hk α ≠ 0 :=
  (Polynomial.monic_abelianPGroupOrderPoly hk α).ne_zero

/-- Evaluating `Polynomial.abelianPGroupOrderPoly hk α` at a prime $p$ recovers
$\psi\bigl(\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}\bigr)$ whenever $\alpha$ is monotone. -/
theorem Polynomial.eval_abelianPGroupOrderPoly {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k)
    {α : Fin k → ℕ} (hmono : Monotone α) :
    Polynomial.eval (p : ℤ) (Polynomial.abelianPGroupOrderPoly hk α) =
      (Monoid.elementOrderSum (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) : ℤ) := by
  rw [Monoid.elementOrderSum_pi_zmod_prime_pow_eq_sub hp hk hmono,
    Nat.cast_sub (Nat.sub_one_mul_sum_abelianPGroupOrderWeight_lt hp.one_lt hk α).le,
    Polynomial.abelianPGroupOrderPoly_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_finsetSum, Nat.cast_mul, Nat.cast_sub hp.one_le,
    Nat.cast_one, Nat.cast_sum, Nat.cast_pow, Nat.abelianPGroupOrderWeight_def, pow_add]

/-- Exact element-order sum for every finite elementary abelian $p$-group $C_p^k$ ($p$ prime,
$0 < k$): $\psi(C_p^k) = p^{k + 1} - p + 1$. -/
theorem Monoid.elementOrderSum_pi_zmod_prime {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    Monoid.elementOrderSum (Fin k → Multiplicative (ZMod p)) = p ^ (k + 1) - p + 1 := by
  let e : (Fin k → Multiplicative (ZMod p)) ≃*
      (∀ i : Fin k, Multiplicative (ZMod (p ^ (fun _ : Fin k ↦ 1) i))) :=
    MulEquiv.piCongrRight fun _ ↦
      (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv.toMultiplicative
  rw [Monoid.elementOrderSum_congr e,
    Monoid.elementOrderSum_pi_zmod_prime_pow_eq_sub hp hk monotone_const]
  have hsum : ∑ _i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), 1 = k - 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt hk]
  rw [hsum, (by omega : 2 * 1 + (k - 1) = k + 1), Finset.range_one, Finset.sum_singleton,
    mul_zero, pow_zero, Nat.abelianPGroupOrderWeight_zero_right, mul_one, mul_one]
  have hge : p ≤ p ^ (k + 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hp1 : 1 ≤ p := hp.one_le
  omega

/-- Strengthened modulo-$p^{k + 2}$ congruence: for prime $p$, $0 < k$, and monotone $\alpha$ with
$1 \le \alpha_i$ for all $i$,
$\psi\bigl(\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}\bigr) \equiv p^{k + 1} - p + 1
\pmod{p^{k + 2}}$. -/
theorem Monoid.elementOrderSum_pi_zmod_prime_pow_modEq_pow_add_two_of_one_le {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : 0 < k) {α : Fin k → ℕ} (hmono : Monotone α) (hpos : ∀ i, 1 ≤ α i) :
    (Monoid.elementOrderSum (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) : ℤ) ≡
      (p : ℤ) ^ (k + 1) - p + 1 [ZMOD (p : ℤ) ^ (k + 2)] := by
  rw [← Polynomial.eval_abelianPGroupOrderPoly hp hk hmono]
  set M := α ⟨k - 1, by omega⟩
  have hM1 : 1 ≤ M := hpos ⟨k - 1, by omega⟩
  rcases eq_or_lt_of_le hM1 with hMeq | hMgt
  · have hα1 : α = fun _ ↦ 1 := funext fun i ↦
      le_antisymm ((hmono (Fin.le_def.mpr
        (show (i : ℕ) ≤ k - 1 by have := i.isLt; omega))).trans hMeq.symm.le) (hpos i)
    subst hα1
    have hsum : ∑ _i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), 1 = k - 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt hk]
    rw [Polynomial.abelianPGroupOrderPoly_def, hsum, (by omega : 2 * 1 + (k - 1) = k + 1),
      Finset.range_one]
    simp only [Finset.sum_singleton, mul_zero, Nat.zero_min, Finset.sum_const_zero, add_zero,
      pow_zero, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, mul_one]
    exact (by ring : (p : ℤ) ^ (k + 1) - ((p : ℤ) - 1) = (p : ℤ) ^ (k + 1) - p + 1) ▸
      Int.ModEq.rfl
  · rw [Int.modEq_iff_dvd, Polynomial.abelianPGroupOrderPoly_def]
    set S := Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k)
    have hcardS : S.card = k - 1 := card_filter_lt hk
    have hrange : Finset.range M = insert 0 (insert 1 (Finset.Ico 2 M)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_finsetSum]
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h0 : 2 * 0 + ∑ i ∈ S, min 0 (α i) = 0 := by simp
    have h1 : 2 * 1 + ∑ i ∈ S, min 1 (α i) = k + 1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ min_eq_left (hpos i), Finset.sum_const, smul_eq_mul,
        mul_one, hcardS]
      omega
    rw [h0, pow_zero, h1]
    have hrew :
        ((p : ℤ) ^ (k + 1) - p + 1) -
          ((p : ℤ) ^ (2 * M + ∑ i ∈ S, α i) -
            ((p : ℤ) - 1) * (1 + ((p : ℤ) ^ (k + 1) +
              ∑ x ∈ Finset.Ico 2 M, (p : ℤ) ^ (2 * x + ∑ i ∈ S, min x (α i))))) =
          (p : ℤ) ^ (k + 2) - (p : ℤ) ^ (2 * M + ∑ i ∈ S, α i) +
            ((p : ℤ) - 1) * ∑ x ∈ Finset.Ico 2 M, (p : ℤ) ^ (2 * x + ∑ i ∈ S, min x (α i)) := by
      rw [(by rw [pow_succ'] : (p : ℤ) ^ (k + 2) = (p : ℤ) * (p : ℤ) ^ (k + 1))]
      ring
    rw [hrew]
    have hsum_ge : k - 1 ≤ ∑ i ∈ S, α i := by
      calc k - 1 = ∑ _i ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcardS]
        _ ≤ ∑ i ∈ S, α i := Finset.sum_le_sum fun i _ ↦ hpos i
    have hD_dvd : (p : ℤ) ^ (k + 2) ∣ (p : ℤ) ^ (2 * M + ∑ i ∈ S, α i) :=
      pow_dvd_pow (p : ℤ) (by omega)
    have hIco_dvd : (p : ℤ) ^ (k + 2) ∣
        ∑ x ∈ Finset.Ico 2 M, (p : ℤ) ^ (2 * x + ∑ i ∈ S, min x (α i)) := by
      refine Finset.dvd_sum fun x hx ↦ ?_
      have hx2 : 2 ≤ x := (Finset.mem_Ico.mp hx).1
      have hmin_ge : k - 1 ≤ ∑ i ∈ S, min x (α i) := by
        calc k - 1 = ∑ _i ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcardS]
          _ ≤ ∑ i ∈ S, min x (α i) :=
              Finset.sum_le_sum fun i _ ↦ le_min (by omega) (hpos i)
      exact pow_dvd_pow (p : ℤ) (by omega)
    exact dvd_add (dvd_sub dvd_rfl hD_dvd) (dvd_mul_of_dvd_right hIco_dvd _)

/-- Modulo-$p^{k + 1}$ congruence: for prime $p$, $0 < k$, and monotone $\alpha$ with
$1 \le \alpha_i$ for all $i$,
$\psi\bigl(\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}\bigr) \equiv 1 - p \pmod{p^{k + 1}}$. -/
theorem Monoid.elementOrderSum_pi_zmod_prime_pow_modEq_pow_add_one {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : 0 < k) {α : Fin k → ℕ} (hmono : Monotone α) (hpos : ∀ i, 1 ≤ α i) :
    (Monoid.elementOrderSum (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) : ℤ) ≡
      1 - p [ZMOD (p : ℤ) ^ (k + 1)] := by
  refine (Int.ModEq.of_dvd (pow_dvd_pow (p : ℤ) (Nat.le_succ (k + 1)))
    (Monoid.elementOrderSum_pi_zmod_prime_pow_modEq_pow_add_two_of_one_le hp hk hmono hpos)).trans
    ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨-1, by ring⟩

/-- Modulo-$p^{k + 2}$ congruence for rank $k \ge 2$ and exponents $\alpha_i \ge 2$:
$\psi\bigl(\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}\bigr) \equiv p^{k + 1} - p + 1
\pmod{p^{k + 2}}$. -/
theorem Monoid.elementOrderSum_pi_zmod_prime_pow_modEq_pow_add_two {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk2 : 2 ≤ k) {α : Fin k → ℕ} (hmono : Monotone α) (hgt : ∀ i, 2 ≤ α i) :
    (Monoid.elementOrderSum (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) : ℤ) ≡
      (p : ℤ) ^ (k + 1) - p + 1 [ZMOD (p : ℤ) ^ (k + 2)] :=
  Monoid.elementOrderSum_pi_zmod_prime_pow_modEq_pow_add_two_of_one_le hp (by omega) hmono
    fun i ↦ le_trans (by omega) (hgt i)

end PolynomialAndCongruences

/-! ### Concrete `[Nontrivial]` Benchmark Evaluations -/

section ConcreteWitnesses

/-- Concrete `[Nontrivial]` evaluation $\psi(C_2 \times C_4) = 23$. -/
theorem Monoid.elementOrderSum_zmod_two_prod_zmod_four :
    Monoid.elementOrderSum (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = 23 := by
  let α : Fin 2 → ℕ := fun i ↦ (i : ℕ) + 1
  have hmono : Monotone α := fun _ _ hij ↦ Nat.add_le_add_right hij 1
  let e : (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) ≃*
      (∀ i : Fin 2, Multiplicative (ZMod (2 ^ α i))) :=
    { toFun := fun x ↦ fun | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext ⟨i, hi⟩; interval_cases i <;> rfl
      map_mul' := fun _ _ ↦ by ext ⟨i, hi⟩; interval_cases i <;> rfl }
  rw [Monoid.elementOrderSum_congr e,
    Monoid.elementOrderSum_pi_zmod_prime_pow_eq_sub Nat.prime_two two_pos hmono]
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) + 1 < 2) = {(0 : Fin 2)} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hlast : α ⟨2 - 1, by omega⟩ = 2 := rfl
  rw [hlast]
  simp only [α, hfilt, Finset.sum_singleton, Fin.val_zero, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, Nat.abelianPGroupOrderWeight_def]
  norm_num

/-- Concrete `[Nontrivial]` elementary abelian evaluation $\psi(C_3 \times C_3) = 25$. -/
theorem Monoid.elementOrderSum_fin_two_zmod_three :
    Monoid.elementOrderSum (Fin 2 → Multiplicative (ZMod 3)) = 25 := by
  rw [Monoid.elementOrderSum_pi_zmod_prime Nat.prime_three two_pos]
  norm_num

end ConcreteWitnesses
