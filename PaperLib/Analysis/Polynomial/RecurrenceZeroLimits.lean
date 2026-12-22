module

public import PaperLib.Analysis.Polynomial.RecurrenceModulusTie

/-!
# Global Beraha--Kahane--Weiss Root-Limit Theorem for Polynomial Recurrences

For an order-$k$ polynomial recurrence sequence $P_n \in \mathbb{C}[X]$ defined by
`Polynomial.linearRecurrenceSeq f init`, this module proves the global Beraha--Kahane--Weiss
root-limit theorem (1978) strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `Polynomial.beraha_kahane_weiss_recurrence`: for $k \ge 2$, if $\{P_n\}$ satisfies no eventual
  polynomial recursion of order strictly less than $k$, its characteristic polynomial $\chi_f(z)$ is
  separable at some point, and no two characteristic root branches differ identically by a
  unimodular constant factor $\omega \ne 1$, then $x \in \mathbb{C}$ is a limit of zeros of
  $\{P_n\}$ if and only if either a unique strictly dominant characteristic root has vanishing
  dominant Binet coefficient `linearRecurrenceDominantCoeff f init x (lam j) = 0`, or at least two
  distinct characteristic roots tie for the maximum modulus at $x$.
* `Polynomial.beraha_kahane_weiss_recurrence_forall_roots`: root-ordering-invariant form
  quantifying over arbitrary root factorizations $\chi_f(x)(\lambda) = \prod_j (\lambda -
  \lambda_j)$.
* `Polynomial.beraha_kahane_weiss_recurrence_one_add_X_pow`,
  `Polynomial.not_beraha_kahane_weiss_recurrence_without_minimality`,
  `Polynomial.not_beraha_kahane_weiss_recurrence_without_nondeg`,
  `Polynomial.not_beraha_kahane_weiss_recurrence_k_one`: unconditional base case ($P_n = 1 + X^n$)
  and hypothesis-sharpness counterexamples.

## References

* Marilena Jianu, Leonard Daus, Vlad-Florin Dragoi, Valeriu Beiu, *Consecutive k-out-of-n:F
  Systems Have Unbounded Roots*, arXiv:2208.14173 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Polynomial Set
open scoped Polynomial Topology

namespace Polynomial

/-- **Beraha--Kahane--Weiss theorem for polynomial recurrences.** Let $k \ge 2$ and let $\{P_n\}$
be an order-$k$ polynomial recurrence `linearRecurrenceSeq f init` satisfying no eventual polynomial
recurrence of order $< k$, whose characteristic polynomial `linearRecurrenceCharPoly f z` is
separable at some $z \in \mathbb{C}$, and such that for every unimodular constant $\omega \ne 1$,
cofinitely many $z \in \mathbb{C}$ have $\chi_f(z)$ separable with no pair of nonzero roots $\mu$
and $\omega \mu$. Then $x \in \mathbb{C}$ is a limit of zeros of $\{P_n\}$ if and only if for some
ordering $\lambda_0, \dots, \lambda_{k-1}$ of the roots of $\chi_f(x)$, either a unique strictly
dominant root has vanishing dominant Binet coefficient `linearRecurrenceDominantCoeff f init x
(lam j) = 0`, or at least two distinct roots tie for the maximum modulus. -/
theorem beraha_kahane_weiss_recurrence {k : ℕ} (hk : 2 ≤ k) (f init : Fin k → ℂ[X])
    (hmin : ∀ m < k, ∀ q : Fin (m + 1) → ℂ[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * linearRecurrenceSeq f init (n + m - (j : ℕ)) ≠ 0)
    (hsep : ∃ z : ℂ, (linearRecurrenceCharPoly f z).Separable)
    (hnondeg : ∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ᶠ z in Filter.cofinite,
      (linearRecurrenceCharPoly f z).Separable ∧
        ∀ μ : ℂ, μ ≠ 0 → (linearRecurrenceCharPoly f z).IsRoot μ →
          ¬ (linearRecurrenceCharPoly f z).IsRoot (ω * μ))
    (x : ℂ) :
    IsLimitOfZeros (linearRecurrenceSeq f init) x ↔
      ∃ lam : Fin k → ℂ,
        linearRecurrenceCharPoly f x = ∏ j : Fin k, (X - C (lam j)) ∧
          ((∃ j : Fin k, (∀ i : Fin k, i ≠ j → ‖lam i‖ < ‖lam j‖) ∧
              linearRecurrenceDominantCoeff f init x (lam j) = 0) ∨
            (∃ i j : Fin k, i ≠ j ∧ ‖lam i‖ = ‖lam j‖ ∧
              ∀ l : Fin k, ‖lam l‖ ≤ ‖lam i‖)) := by
  constructor
  · intro hlim
    obtain ⟨lam, hsplit⟩ := PaperLib.Polynomial.exists_splitting_linearRecurrenceCharPoly f x
    refine ⟨lam, hsplit, ?_⟩
    by_cases htie : ∃ i j : Fin k, i ≠ j ∧ ‖lam i‖ = ‖lam j‖ ∧ ∀ l : Fin k, ‖lam l‖ ≤ ‖lam i‖
    · exact Or.inr htie
    · have huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨j₀, -, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖lam j‖) huniv
      have hdom : ∀ i : Fin k, i ≠ j₀ → ‖lam i‖ < ‖lam j₀‖ := fun i hij ↦ by
        refine lt_of_le_of_ne (hj₀_max i (Finset.mem_univ i)) fun heq ↦ htie ?_
        exact ⟨j₀, i, hij.symm, heq.symm, fun l ↦ hj₀_max l (Finset.mem_univ l)⟩
      have hα0 : linearRecurrenceDominantCoeff f init x (lam j₀) = 0 :=
        (isLimitOfZeros_iff_dominantCoeff_eq_zero_of_strict_dom hk f init hmin hsep x lam hsplit j₀
          hdom).mp hlim
      exact Or.inl ⟨j₀, hdom, hα0⟩
  · rintro ⟨lam, hsplit, ⟨j₀, hdom, hα0⟩ | ⟨i₀, j₀, hij₀, heq₀, hmax₀⟩⟩
    · exact isLimitOfZeros_of_strict_dom_dominantCoeff_eq_zero hk f init hmin hsep x lam hsplit j₀
        hdom hα0
    · exact isLimitOfZeros_of_max_modulus_tie hk f init hmin hsep hnondeg x lam hsplit hij₀ heq₀
        hmax₀

private lemma multiset_map_eq_of_prod_X_sub_C {k : ℕ} {lam lam' : Fin k → ℂ}
    (heq : (∏ j : Fin k, (X - C (lam j))) = ∏ j : Fin k, (X - C (lam' j))) :
    Finset.univ.val.map lam = Finset.univ.val.map lam' := by
  have hroots := congrArg roots heq
  have hcomp : ∀ f : Fin k → ℂ, (∏ j : Fin k, (X - C (f j))).roots = Finset.univ.val.map f :=
    fun f ↦ by
      have hne : (0 : ℂ[X]) ∉ Finset.univ.val.map (fun j : Fin k ↦ X - C (f j)) := by
        intro h0; obtain ⟨j, _, hj0⟩ := Multiset.mem_map.mp h0; exact X_sub_C_ne_zero (f j) hj0
      have hp : (∏ j : Fin k, (X - C (f j))) =
          (Finset.univ.val.map (fun j : Fin k ↦ X - C (f j))).prod := by
        simp [Finset.prod_eq_multiset_prod]
      rw [hp, roots_multiset_prod _ hne, Multiset.bind_map]
      simp_rw [roots_X_sub_C]
      exact Multiset.bind_singleton _ _
  rwa [hcomp lam, hcomp lam'] at hroots

/-- Root-ordering-invariant form of `Polynomial.beraha_kahane_weiss_recurrence`: under the same
global hypotheses, if `lam : Fin k → ℂ` is *any* enumeration of the roots of
`linearRecurrenceCharPoly f x` counted with multiplicity, then `IsLimitOfZeros` holds at `x`
if and only if `lam` satisfies either strict dominance with vanishing
`linearRecurrenceDominantCoeff` or a maximum-modulus tie. -/
theorem beraha_kahane_weiss_recurrence_forall_roots {k : ℕ} (hk : 2 ≤ k) (f init : Fin k → ℂ[X])
    (hmin : ∀ m < k, ∀ q : Fin (m + 1) → ℂ[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * linearRecurrenceSeq f init (n + m - (j : ℕ)) ≠ 0)
    (hsep : ∃ z : ℂ, (linearRecurrenceCharPoly f z).Separable)
    (hnondeg : ∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ᶠ z in Filter.cofinite,
      (linearRecurrenceCharPoly f z).Separable ∧
        ∀ μ : ℂ, μ ≠ 0 → (linearRecurrenceCharPoly f z).IsRoot μ →
          ¬ (linearRecurrenceCharPoly f z).IsRoot (ω * μ))
    (x : ℂ) (lam : Fin k → ℂ)
    (hsplit : linearRecurrenceCharPoly f x = ∏ j : Fin k, (X - C (lam j))) :
    IsLimitOfZeros (linearRecurrenceSeq f init) x ↔
      (∃ j : Fin k, (∀ i : Fin k, i ≠ j → ‖lam i‖ < ‖lam j‖) ∧
          linearRecurrenceDominantCoeff f init x (lam j) = 0) ∨
        (∃ i j : Fin k, i ≠ j ∧ ‖lam i‖ = ‖lam j‖ ∧ ∀ l : Fin k, ‖lam l‖ ≤ ‖lam i‖) := by
  rw [beraha_kahane_weiss_recurrence hk f init hmin hsep hnondeg x]
  constructor
  · rintro ⟨lam', hsplit', hcond'⟩
    have hm : Finset.univ.val.map lam' = Finset.univ.val.map lam :=
      multiset_map_eq_of_prod_X_sub_C (hsplit'.symm.trans hsplit)
    rcases hcond' with ⟨j', hdom', hα0'⟩ | ⟨i', j', hij', heq', hmax'⟩
    · left
      have hjmem : lam' j' ∈ Finset.univ.val.map lam := by
        rw [← hm]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j')
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hjmem
      refine ⟨j, fun i hij ↦ ?_, by rwa [hj]⟩
      have hine : lam i ≠ lam j := by
        intro heq_ij
        have hcnt_le : 2 ≤ Multiset.count (lam j) (Finset.univ.val.map lam) := by
          rw [Multiset.count_map, ← Finset.filter_val]
          have hsub : {i, j} ⊆ Finset.univ.filter (fun r : Fin k ↦ lam j = lam r) := by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hr with rfl | rfl <;> [exact heq_ij.symm; rfl]
          calc 2 = ({i, j} : Finset (Fin k)).card := (Finset.card_pair hij).symm
            _ ≤ _ := Finset.card_le_card hsub
        rw [← hm, Multiset.count_map, ← Finset.filter_val, hj] at hcnt_le
        change 2 ≤ (Finset.univ.filter fun r : Fin k ↦ lam' j' = lam' r).card at hcnt_le
        have hex_ne : ∃ r : Fin k, r ≠ j' ∧ lam' j' = lam' r := by
          by_contra hnone; push Not at hnone
          have hsub : Finset.univ.filter (fun r : Fin k ↦ lam' j' = lam' r) ⊆ {j'} :=
            fun r hr ↦ Finset.mem_singleton.mpr (by_contra fun hne ↦
              hnone r hne (Finset.mem_filter.mp hr).2)
          have := (Finset.card_le_card hsub).trans (Finset.card_singleton j').le
          omega
        obtain ⟨r, hr_ne, hr_eq⟩ := hex_ne
        exact (hdom' r hr_ne).ne (congrArg norm hr_eq).symm
      have himem : lam i ∈ Finset.univ.val.map lam' := by
        rw [hm]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      obtain ⟨i', -, hi'⟩ := Multiset.mem_map.mp himem
      have hi'ne : i' ≠ j' := fun h ↦ hine (by rw [← hi', h, ← hj])
      rw [← hi', hj]
      exact hdom' i' hi'ne
    · right
      let M : ℝ := ‖lam' i'‖
      have hcnt' : 2 ≤ (Finset.univ.filter fun r : Fin k ↦ ‖lam' r‖ = M).card := by
        have hsub : {i', j'} ⊆ Finset.univ.filter fun r : Fin k ↦ ‖lam' r‖ = M := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hr with rfl | rfl <;> [rfl; exact heq'.symm]
        exact (Finset.card_pair hij').symm.trans_le (Finset.card_le_card hsub)
      have hflt : (Finset.univ.val.map lam').filter (fun z ↦ ‖z‖ = M) =
          (Finset.univ.val.map lam).filter (fun z ↦ ‖z‖ = M) := by rw [hm]
      have hcard_eq : ∀ f : Fin k → ℂ,
          ((Finset.univ.val.map f).filter (fun z ↦ ‖z‖ = M)).card =
            (Finset.univ.filter fun r : Fin k ↦ ‖f r‖ = M).card := fun f ↦ by
        rw [Multiset.filter_map, Multiset.card_map]
        exact congrArg Multiset.card
          (Finset.filter_val (fun r : Fin k ↦ ‖f r‖ = M) Finset.univ).symm
      have hcnt : 1 < (Finset.univ.filter fun r : Fin k ↦ ‖lam r‖ = M).card := by
        have h := congrArg Multiset.card hflt
        rw [hcard_eq lam', hcard_eq lam] at h
        omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcnt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      refine ⟨i, j, hij, hi.trans hj.symm, fun l ↦ ?_⟩
      have hlmem : lam l ∈ Finset.univ.val.map lam' := by
        rw [hm]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ l)
      obtain ⟨l', -, hl'⟩ := Multiset.mem_map.mp hlmem
      rw [← hl', hi]
      exact hmax' l'
  · intro hcond
    exact ⟨lam, hsplit, hcond⟩

private lemma linearRecurrenceSeq_one_add_X_pow (n : ℕ) :
    linearRecurrenceSeq (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X])
      (![2, Polynomial.X + 1] : Fin 2 → ℂ[X]) n = 1 + Polynomial.X ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [linearRecurrenceSeq_of_lt]; norm_num
  | one => simp [linearRecurrenceSeq_of_lt]; ring
  | more n ih0 ih1 =>
    rw [linearRecurrenceSeq_of_le _ _ (by omega : 2 ≤ n + 2), Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h1 : n + 2 - 1 = n + 1 := by omega
    have h2 : n + 1 - 1 = n := by omega
    rw [h1, h2, ih1, ih0]
    ring

private lemma linearRecurrenceSeq_X_pow_two (n : ℕ) :
    linearRecurrenceSeq (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X])
      (![1, Polynomial.X] : Fin 2 → ℂ[X]) n = Polynomial.X ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [linearRecurrenceSeq_of_lt]
  | one => simp [linearRecurrenceSeq_of_lt]
  | more n ih0 ih1 =>
    rw [linearRecurrenceSeq_of_le _ _ (by omega : 2 ≤ n + 2), Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, show n + 2 - 1 - 0 = n + 1 by omega,
      show n + 2 - 1 - 1 = n by omega, Matrix.cons_val_zero, Matrix.cons_val_one, ih1, ih0]
    ring

private lemma linearRecurrenceSeq_alt_X_pow (n : ℕ) :
    linearRecurrenceSeq (![0, Polynomial.X] : Fin 2 → ℂ[X]) (![1, 1] : Fin 2 → ℂ[X]) (2 * n) =
        Polynomial.X ^ n ∧
      linearRecurrenceSeq (![0, Polynomial.X] : Fin 2 → ℂ[X]) (![1, 1] : Fin 2 → ℂ[X]) (2 * n + 1) =
        Polynomial.X ^ n := by
  induction n with
  | zero =>
    constructor
    · simp [linearRecurrenceSeq_of_lt]
    · simp [linearRecurrenceSeq_of_lt]
  | succ n ih =>
    constructor
    · rw [show 2 * (n + 1) = 2 * n + 2 by omega,
        linearRecurrenceSeq_of_le _ _ (by omega : 2 ≤ 2 * n + 2), Fin.sum_univ_two]
      simp [ih.1, pow_succ']
    · rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
        linearRecurrenceSeq_of_le _ _ (by omega : 2 ≤ 2 * n + 3), Fin.sum_univ_two]
      simp [ih.2, pow_succ']

private lemma linearRecurrenceCharPoly_one_add_neg_X (z : ℂ) :
    linearRecurrenceCharPoly (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X]) z =
      (X - 1) * (X - C z) := by
  rw [linearRecurrenceCharPoly_def, Fin.sum_univ_two]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, C_add]
  ring

private lemma isCoprime_X_sub_C_of_ne {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (X - C a : ℂ[X]) (X - C b) := by
  refine ⟨C ((b - a)⁻¹), C (-(b - a)⁻¹), ?_⟩
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc C ((b - a)⁻¹) * (X - C a) + C (-(b - a)⁻¹) * (X - C b)
      = C ((b - a)⁻¹) * C (b - a) := by rw [C_neg, C_sub]; ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hne, C_1]

private lemma charPoly_one_add_neg_X_hyps :
    (∃ z : ℂ,
      (linearRecurrenceCharPoly (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X]) z).Separable) ∧
    (∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ᶠ z in Filter.cofinite,
      (linearRecurrenceCharPoly (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X]) z).Separable ∧
        ∀ μ : ℂ, μ ≠ 0 →
          (linearRecurrenceCharPoly (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X]) z).IsRoot
            μ →
          ¬ (linearRecurrenceCharPoly (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X]) z).IsRoot
              (ω * μ)) := by
  have hsep_of_ne : ∀ z : ℂ, z ≠ 1 →
      (linearRecurrenceCharPoly (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X]) z).Separable :=
    fun z hz ↦ by
      rw [linearRecurrenceCharPoly_one_add_neg_X]
      simpa only [C_1] using
        (separable_X_sub_C (x := (1 : ℂ))).mul (separable_X_sub_C (x := z))
          (isCoprime_X_sub_C_of_ne hz.symm)
  refine ⟨⟨0, hsep_of_ne 0 zero_ne_one⟩, fun ω hω hω1 ↦ ?_⟩
  have hfin : {z : ℂ | ¬ z ∉ ({1, ω, ω⁻¹} : Set ℂ)}.Finite := by
    simp only [not_not]
    exact ({1, ω, ω⁻¹} : Set ℂ).toFinite
  refine ((Filter.eventually_cofinite.mpr hfin).mono fun z hz ↦ ?_).frequently
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  obtain ⟨hz1, hzω, hzωinv⟩ := hz
  refine ⟨hsep_of_ne z hz1, fun μ hμ0 hμ_root hωμ_root ↦ ?_⟩
  simp only [linearRecurrenceCharPoly_one_add_neg_X, IsRoot.def, eval_mul, eval_sub, eval_X,
    eval_one, eval_C, mul_eq_zero, sub_eq_zero] at hμ_root hωμ_root
  rcases hμ_root with rfl | rfl
  · rcases hωμ_root with h1 | h2
    · exact hω1 (by simpa using h1)
    · exact hzω (by simpa using h2.symm)
  · rcases hωμ_root with h1 | h2
    · have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
      exact hzωinv (mul_left_cancel₀ hω0 (h1.trans (mul_inv_cancel₀ hω0).symm))
    · exact hω1 (mul_right_cancel₀ hμ0 (h2.trans (one_mul _).symm))

private lemma not_isLimitOfZeros_of_roots_eq_zero {P : ℕ → ℂ[X]} {x : ℂ} (hx : x ≠ 0)
    (hroots : ∀ᶠ n in atTop, ∀ z : ℂ, (P n).IsRoot z → z = 0) :
    ¬ IsLimitOfZeros P x := by
  intro hlim
  rw [isLimitOfZeros_iff_eventually_exists_isRoot_ball] at hlim
  have hx_pos : 0 < ‖x‖ / 2 := half_pos (norm_pos_iff.mpr hx)
  obtain ⟨n, hn_root, hn_ball⟩ := (hroots.and (hlim (‖x‖ / 2) hx_pos)).exists
  obtain ⟨z, hz_ball, hz_root⟩ := hn_ball
  have hz0 : z = 0 := hn_root z hz_root
  rw [hz0, mem_ball, dist_zero_left] at hz_ball
  linarith

/-- Unconditional order-$2$ witness for `Polynomial.beraha_kahane_weiss_recurrence`: for $k = 2$,
$f = ![X + 1, -X]$, and $\mathrm{init} = ![2, X + 1]$, we have $P_n = 1 + X^n$, all three global
BKW hypotheses hold, and $x \in \mathbb{C}$ is a limit of zeros of $\{P_n\}$ if and only if
$\|x\| = 1$, matching the root-modulus criterion at every $x \in \mathbb{C}$. -/
theorem beraha_kahane_weiss_recurrence_one_add_X_pow :
    let f : Fin 2 → ℂ[X] := ![Polynomial.X + 1, -Polynomial.X]
    let init : Fin 2 → ℂ[X] := ![2, Polynomial.X + 1]
    (∀ n, linearRecurrenceSeq f init n = 1 + Polynomial.X ^ n) ∧
    (∀ m < 2, ∀ q : Fin (m + 1) → ℂ[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * linearRecurrenceSeq f init (n + m - (j : ℕ)) ≠ 0) ∧
    (∃ z : ℂ, (linearRecurrenceCharPoly f z).Separable) ∧
    (∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ᶠ z in Filter.cofinite,
      (linearRecurrenceCharPoly f z).Separable ∧
        ∀ μ : ℂ, μ ≠ 0 → (linearRecurrenceCharPoly f z).IsRoot μ →
          ¬ (linearRecurrenceCharPoly f z).IsRoot (ω * μ)) ∧
    (∀ x : ℂ, IsLimitOfZeros (linearRecurrenceSeq f init) x ↔ ‖x‖ = 1) := by
  dsimp only
  refine ⟨linearRecurrenceSeq_one_add_X_pow, ?_, charPoly_one_add_neg_X_hyps.1,
    charPoly_one_add_neg_X_hyps.2, fun x ↦ ?_⟩
  · intro m hm q ⟨j₀, hj₀⟩ N
    interval_cases m
    · refine ⟨N, le_rfl, ?_⟩
      rw [Fin.sum_univ_one]
      have hsub : N + 0 - ((0 : Fin 1) : ℕ) = N := by simp
      rw [hsub, linearRecurrenceSeq_one_add_X_pow N]
      have h1_ne : (1 + Polynomial.X ^ N : ℂ[X]) ≠ 0 := fun h0 ↦ by
        have hev := congrArg (eval 1) h0
        norm_num at hev
      have hj0_eq : j₀ = 0 := Fin.ext (by omega)
      subst hj0_eq
      exact mul_ne_zero hj₀ h1_ne
    · by_contra hzero
      push Not at hzero
      have hN := hzero N le_rfl
      have hN1 := hzero (N + 1) (by omega)
      rw [Fin.sum_univ_two] at hN hN1
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_one, Nat.add_sub_cancel] at hN hN1
      rw [linearRecurrenceSeq_one_add_X_pow, linearRecurrenceSeq_one_add_X_pow] at hN hN1
      have hN1' : q 0 * (1 + X ^ (N + 2)) + q 1 * (1 + X ^ (N + 1)) = 0 := by
        simpa [show N + 1 + 1 = N + 2 by omega] using hN1
      have hcomb : q 0 * (X ^ N * (X - 1) ^ 2) = 0 := by
        have hid : (1 + X ^ N) * (q 0 * (1 + X ^ (N + 2)) + q 1 * (1 + X ^ (N + 1))) -
            (1 + X ^ (N + 1)) * (q 0 * (1 + X ^ (N + 1)) + q 1 * (1 + X ^ N)) =
            q 0 * (X ^ N * (X - 1) ^ 2) := by
          rw [show N + 2 = N + 1 + 1 by omega, pow_succ, pow_succ]
          ring
        rw [← hid, hN1', hN, mul_zero, mul_zero, sub_self]
      have hX_ne : (X ^ N * (X - 1) ^ 2 : ℂ[X]) ≠ 0 := by
        refine mul_ne_zero (pow_ne_zero N X_ne_zero) (pow_ne_zero 2 ?_)
        simpa only [C_1] using X_sub_C_ne_zero (1 : ℂ)
      have hq0 : q 0 = 0 := (mul_eq_zero.mp hcomb).resolve_right hX_ne
      rw [hq0, zero_mul, zero_add] at hN
      have h1_ne : (1 + X ^ N : ℂ[X]) ≠ 0 := fun h0 ↦ by
        have hev := congrArg (eval 1) h0; norm_num at hev
      have hq1 : q 1 = 0 := (mul_eq_zero.mp hN).resolve_right h1_ne
      fin_cases j₀ <;> [exact hj₀ hq0; exact hj₀ hq1]
  · rw [show linearRecurrenceSeq (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X])
        (![2, Polynomial.X + 1] : Fin 2 → ℂ[X]) = fun n ↦ 1 + (Polynomial.X : ℂ[X]) ^ n from
        _root_.funext linearRecurrenceSeq_one_add_X_pow]
    exact isLimitOfZeros_one_add_X_pow_iff x

/-- Sharpness witness for minimality: for $k = 2$, $f = ![X + 1, -X]$, and $\mathrm{init} =
![1, X]$, we have $P_n = X^n$ (not minimal of order $2$); separability and non-proportionality
hold and condition~(i) holds at $x = 1/2$, yet $1/2$ is not a limit of zeros. -/
theorem not_beraha_kahane_weiss_recurrence_without_minimality :
    let f : Fin 2 → ℂ[X] := ![Polynomial.X + 1, -Polynomial.X]
    let init : Fin 2 → ℂ[X] := ![1, Polynomial.X]
    (∀ n, linearRecurrenceSeq f init n = Polynomial.X ^ n) ∧
    (∃ z : ℂ, (linearRecurrenceCharPoly f z).Separable) ∧
    (∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ᶠ z in Filter.cofinite,
      (linearRecurrenceCharPoly f z).Separable ∧
        ∀ μ : ℂ, μ ≠ 0 → (linearRecurrenceCharPoly f z).IsRoot μ →
          ¬ (linearRecurrenceCharPoly f z).IsRoot (ω * μ)) ∧
    (∃ lam : Fin 2 → ℂ,
      linearRecurrenceCharPoly f (1 / 2) = ∏ j : Fin 2, (X - C (lam j)) ∧
        (∃ j : Fin 2, (∀ i : Fin 2, i ≠ j → ‖lam i‖ < ‖lam j‖) ∧
          linearRecurrenceDominantCoeff f init (1 / 2) (lam j) = 0)) ∧
    ¬ IsLimitOfZeros (linearRecurrenceSeq f init) (1 / 2) := by
  dsimp only
  refine ⟨linearRecurrenceSeq_X_pow_two, charPoly_one_add_neg_X_hyps.1,
    charPoly_one_add_neg_X_hyps.2, ?_, ?_⟩
  · let lam : Fin 2 → ℂ := ![1, 1 / 2]
    have hsplit : linearRecurrenceCharPoly (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X])
        (1 / 2) = ∏ j : Fin 2, (X - C (lam j)) := by
      rw [linearRecurrenceCharPoly_one_add_neg_X, Fin.prod_univ_two]
      simp [lam]
    have hinj : Function.Injective lam := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
    let α : Fin 2 → ℂ := ![0, 1]
    have hinit : ∀ i : Fin 2,
        ∑ j : Fin 2, α j * (lam j) ^ (i : ℕ) = (![(1 : ℂ[X]), Polynomial.X] i).eval (1 / 2) :=
      fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two, α, lam]
    have hα0 : linearRecurrenceDominantCoeff
        (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X])
        (![1, Polynomial.X] : Fin 2 → ℂ[X]) (1 / 2) (lam 0) = 0 :=
      (linearRecurrenceDominantCoeff_eq_binetCoeff (by omega) _ _ (1 / 2) α lam hsplit hinj
        hinit 0).trans (by simp [α])
    refine ⟨lam, hsplit, ⟨0, fun i hi ↦ ?_, hα0⟩⟩
    fin_cases i
    · exact absurd rfl hi
    · simp only [lam, Matrix.cons_val_zero, norm_one]
      norm_num
  · rw [show linearRecurrenceSeq (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X])
        (![1, Polynomial.X] : Fin 2 → ℂ[X]) = fun n ↦ (Polynomial.X : ℂ[X]) ^ n from
        _root_.funext linearRecurrenceSeq_X_pow_two]
    refine not_isLimitOfZeros_of_roots_eq_zero (by norm_num) ?_
    refine eventually_atTop.mpr ⟨1, fun n hn z hz ↦ ?_⟩
    rw [IsRoot.def, eval_pow, eval_X] at hz
    by_contra h0
    exact pow_ne_zero n h0 hz

/-- Sharpness witness for non-proportionality: for $k = 2$, $f = ![0, X]$, and $\mathrm{init} =
![1, 1]$, we have $P_{2m} = P_{2m+1} = X^m$; minimality and separability hold while
non-proportionality fails ($\omega = -1$), condition~(ii) holds at $x = 1$, yet $1$ is not a limit
of zeros. -/
theorem not_beraha_kahane_weiss_recurrence_without_nondeg :
    let f : Fin 2 → ℂ[X] := ![0, Polynomial.X]
    let init : Fin 2 → ℂ[X] := ![1, 1]
    (∀ m, linearRecurrenceSeq f init (2 * m) = Polynomial.X ^ m ∧
      linearRecurrenceSeq f init (2 * m + 1) = Polynomial.X ^ m) ∧
    (∀ m < 2, ∀ q : Fin (m + 1) → ℂ[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * linearRecurrenceSeq f init (n + m - (j : ℕ)) ≠ 0) ∧
    (∃ z : ℂ, (linearRecurrenceCharPoly f z).Separable) ∧
    (∃ lam : Fin 2 → ℂ,
      linearRecurrenceCharPoly f 1 = ∏ j : Fin 2, (X - C (lam j)) ∧
        (∃ i j : Fin 2, i ≠ j ∧ ‖lam i‖ = ‖lam j‖ ∧ ∀ l : Fin 2, ‖lam l‖ ≤ ‖lam i‖)) ∧
    ¬ IsLimitOfZeros (linearRecurrenceSeq f init) 1 := by
  dsimp only
  have hchar1 :
      linearRecurrenceCharPoly (![0, Polynomial.X] : Fin 2 → ℂ[X]) 1 =
        (X - 1) * (X - C (-1)) := by
    rw [linearRecurrenceCharPoly_def, Fin.sum_univ_two]
    simp; ring
  refine ⟨linearRecurrenceSeq_alt_X_pow, ?_, ?_, ?_, ?_⟩
  · intro m hm q ⟨j₀, hj₀⟩ N
    interval_cases m
    · refine ⟨2 * N, by omega, ?_⟩
      rw [Fin.sum_univ_one]
      have hsub : 2 * N + 0 - ((0 : Fin 1) : ℕ) = 2 * N := by simp
      rw [hsub, (linearRecurrenceSeq_alt_X_pow N).1]
      have hj0_eq : j₀ = 0 := Fin.ext (by omega)
      subst hj0_eq
      exact mul_ne_zero hj₀ (pow_ne_zero N X_ne_zero)
    · by_contra hzero
      push Not at hzero
      have h_ev := hzero (2 * N) (by omega)
      have h_odd := hzero (2 * N + 1) (by omega)
      rw [Fin.sum_univ_two] at h_ev h_odd
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_one, Nat.add_sub_cancel] at h_ev h_odd
      rw [show 2 * N + 1 + 1 = 2 * (N + 1) by omega,
        (linearRecurrenceSeq_alt_X_pow (N + 1)).1,
        (linearRecurrenceSeq_alt_X_pow N).2] at h_odd
      rw [(linearRecurrenceSeq_alt_X_pow N).2, (linearRecurrenceSeq_alt_X_pow N).1] at h_ev
      have hsum0 : q 0 + q 1 = 0 := (mul_eq_zero.mp (by
        calc (q 0 + q 1) * X ^ N = q 0 * X ^ N + q 1 * X ^ N := by ring
          _ = 0 := h_ev)).resolve_right (pow_ne_zero N X_ne_zero)
      have hq1_eq : q 1 = -q 0 := eq_neg_of_add_eq_zero_right hsum0
      have hq0_mul : q 0 * (X ^ N * (X - 1)) = 0 := by
        rw [hq1_eq] at h_odd
        calc q 0 * (X ^ N * (X - 1)) = q 0 * X ^ (N + 1) + -q 0 * X ^ N := by
              rw [pow_succ]; ring
          _ = 0 := h_odd
      have hX_ne : (X ^ N * (X - 1) : ℂ[X]) ≠ 0 :=
        mul_ne_zero (pow_ne_zero N X_ne_zero) (by simpa only [C_1] using X_sub_C_ne_zero (1 : ℂ))
      have hq0 : q 0 = 0 := (mul_eq_zero.mp hq0_mul).resolve_right hX_ne
      have hq1 : q 1 = 0 := by rw [hq1_eq, hq0, neg_zero]
      fin_cases j₀ <;> [exact hj₀ hq0; exact hj₀ hq1]
  · refine ⟨1, ?_⟩
    rw [hchar1]
    simpa only [C_1] using
      (separable_X_sub_C (x := (1 : ℂ))).mul (separable_X_sub_C (x := (-1 : ℂ)))
        (isCoprime_X_sub_C_of_ne (by norm_num))
  · refine ⟨![1, -1], ?_, ⟨0, 1, by decide, by simp, fun l ↦ by fin_cases l <;> simp⟩⟩
    rw [hchar1, Fin.prod_univ_two]
    simp
  · refine not_isLimitOfZeros_of_roots_eq_zero one_ne_zero ?_
    refine eventually_atTop.mpr ⟨2, fun n hn z hz ↦ ?_⟩
    have hseq : linearRecurrenceSeq (![0, Polynomial.X] : Fin 2 → ℂ[X])
        (![1, 1] : Fin 2 → ℂ[X]) n = Polynomial.X ^ (n / 2) := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · simpa [Nat.mul_div_right m (by omega : 0 < 2)] using
          (linearRecurrenceSeq_alt_X_pow m).1
      · simpa [show (2 * m + 1) / 2 = m by omega] using (linearRecurrenceSeq_alt_X_pow m).2
    rw [hseq, IsRoot.def, eval_pow, eval_X] at hz
    by_contra h0
    exact pow_ne_zero (n / 2) h0 hz

private lemma linearRecurrenceSeq_X_pow_one (n : ℕ) :
    linearRecurrenceSeq (![Polynomial.X] : Fin 1 → ℂ[X]) (![1] : Fin 1 → ℂ[X]) n =
      Polynomial.X ^ n := by
  induction n with
  | zero => simp [linearRecurrenceSeq_of_lt]
  | succ n ih =>
    rw [linearRecurrenceSeq_of_le _ _ (by omega : 1 ≤ n + 1), Fin.sum_univ_one]
    simp [ih, pow_succ']

/-- Sharpness witness for $k \ge 2$: for $k = 1$, $f = ![X]$, and $\mathrm{init} = ![1]$, we have
$P_n = X^n$; minimality, separability, and non-proportionality hold and $0$ is a limit of zeros,
yet neither~(i) nor~(ii) holds at $x = 0$. -/
theorem not_beraha_kahane_weiss_recurrence_k_one :
    let f : Fin 1 → ℂ[X] := ![Polynomial.X]
    let init : Fin 1 → ℂ[X] := ![1]
    (∀ n, linearRecurrenceSeq f init n = Polynomial.X ^ n) ∧
    (∀ m < 1, ∀ q : Fin (m + 1) → ℂ[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * linearRecurrenceSeq f init (n + m - (j : ℕ)) ≠ 0) ∧
    (∃ z : ℂ, (linearRecurrenceCharPoly f z).Separable) ∧
    (∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 →
      ∃ᶠ z in cofinite, (linearRecurrenceCharPoly f z).Separable ∧
        ∀ μ ≠ 0, (linearRecurrenceCharPoly f z).IsRoot μ →
          ¬ (linearRecurrenceCharPoly f z).IsRoot (ω * μ)) ∧
    IsLimitOfZeros (linearRecurrenceSeq f init) 0 ∧
    ¬ (∃ lam : Fin 1 → ℂ,
        linearRecurrenceCharPoly f 0 = ∏ j : Fin 1, (X - C (lam j)) ∧
          ((∃ j : Fin 1, (∀ i : Fin 1, i ≠ j → ‖lam i‖ < ‖lam j‖) ∧
              linearRecurrenceDominantCoeff f init 0 (lam j) = 0) ∨
            (∃ i j : Fin 1, i ≠ j ∧ ‖lam i‖ = ‖lam j‖ ∧
              ∀ l : Fin 1, ‖lam l‖ ≤ ‖lam i‖))) := by
  dsimp only
  have hchar : ∀ z : ℂ,
      linearRecurrenceCharPoly (![Polynomial.X] : Fin 1 → ℂ[X]) z = X - C z := fun z ↦ by
    rw [linearRecurrenceCharPoly_def, Fin.sum_univ_one]
    simp
  refine ⟨linearRecurrenceSeq_X_pow_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm q ⟨j₀, hj₀⟩ N
    interval_cases m
    refine ⟨N, le_rfl, ?_⟩
    rw [Fin.sum_univ_one]
    have hsub : N + 0 - ((0 : Fin 1) : ℕ) = N := by simp
    rw [hsub, linearRecurrenceSeq_X_pow_one N]
    have hj0_eq : j₀ = 0 := Fin.ext (by omega)
    subst hj0_eq
    exact mul_ne_zero hj₀ (pow_ne_zero N X_ne_zero)
  · refine ⟨0, ?_⟩; rw [hchar 0]; exact separable_X_sub_C
  · intro ω _ hω1
    refine Filter.Eventually.frequently (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [hchar z]
    refine ⟨separable_X_sub_C, fun μ hμ0 hμ hωμ ↦ ?_⟩
    rw [IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero] at hμ hωμ
    exact hω1 (mul_right_cancel₀ hμ0 (by rw [hωμ, hμ, one_mul]))
  · rw [show linearRecurrenceSeq (![Polynomial.X] : Fin 1 → ℂ[X]) (![1] : Fin 1 → ℂ[X]) =
        fun n ↦ (Polynomial.X : ℂ[X]) ^ n from _root_.funext linearRecurrenceSeq_X_pow_one]
    exact isLimitOfZeros_X_pow_zero
  · rintro ⟨lam, hsplit, ⟨j, -, hα0⟩ | ⟨i, j, hij, -⟩⟩
    · have hj_eq : j = 0 := Subsingleton.elim j 0
      subst hj_eq
      have hinj : Function.Injective lam := fun a b _ ↦ Subsingleton.elim a b
      have hinit : ∀ i : Fin 1,
          ∑ r : Fin 1, (![(1 : ℂ)] r) * (lam r) ^ (i : ℕ) = (![(1 : ℂ[X])] i).eval 0 :=
        fun i ↦ by fin_cases i; simp
      have hdom1 : linearRecurrenceDominantCoeff (![Polynomial.X] : Fin 1 → ℂ[X])
          (![1] : Fin 1 → ℂ[X]) 0 (lam 0) = 1 :=
        (linearRecurrenceDominantCoeff_eq_binetCoeff (by omega) _ _ 0 ![1] lam hsplit hinj
          hinit 0)
      exact one_ne_zero (hdom1.symm.trans hα0)
    · exact hij (Subsingleton.elim i j)

end Polynomial
