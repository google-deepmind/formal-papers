module

public import PaperLib.Analysis.QCalculus.QBinomial

import PaperLib.NumberTheory.QSeries.A2Rational
import PaperLib.NumberTheory.QSeries.MacdonaldA2
import PaperLib.NumberTheory.QSeries.WarnaarSums
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Warnaar's $\mathrm{A}_2$ Andrews--Gordon Identities

This module proves Warnaar's positive and negative $\mathrm{A}_2$ Andrews--Gordon $q$-series
identities (Warnaar, *Trans. Amer. Math. Soc. Ser. B* 10 (2023), 715--765) across the entire open
unit disk $\lVert q \rVert < 1$ in $\mathbb{C}$ under standard Lean axioms, combining the rational
$\mathrm{A}_2^{(1)}$ Rogers--Ramanujan multisum identity, the rank-$3$ Gessel--Krattenthaler
cylindric partition determinant (Gessel--Krattenthaler, *Trans. Amer. Math. Soc.* 349 (1997),
429--479), the $N \to \infty$ Macdonald $\mathrm{A}_2^{(1)}$ theta limit (Macdonald, *Invent.
Math.* 15 (1972), 91--143), and Warnaar's positive- and negative-sign multisum transformations.

## Main declarations

* `QSeries.warnaarA2PlusTerm`, `QSeries.warnaarA2PlusTermOfPos`: summands of the positive
  $\mathrm{A}_2$ Andrews--Gordon multisum in both `Fin (k₀ + 1) → ℕ` and `Fin k → ℕ` (`1 ≤ k`)
  indexings, with unfolding, antitone-support, and `zpow` equivalence lemmas.
* `QSeries.warnaarA2MinusTerm`, `QSeries.warnaarA2MinusTermOfGeTwo`: summands of the negative
  $\mathrm{A}_2$ Andrews--Gordon multisum in both `Fin (k₀ + 2) → ℕ` / `Fin (k₀ + 1) → ℕ` and
  `Fin k → ℕ` / `Fin (k - 1) → ℕ` (`2 ≤ k`) indexings, with unfolding, antitone-support, and
  `zpow` equivalence lemmas.
* `QSeries.summable_norm_warnaarA2PlusTerm_prod`, `QSeries.summable_norm_warnaarA2PlusTerm_right`,
  `QSeries.tsum_warnaarA2Plus`, `QSeries.tsum_warnaarA2Plus_prod`,
  `QSeries.tsum_warnaarA2PlusOfPos`, `QSeries.tsum_warnaarA2PlusOfPos_prod`: absolute convergence
  and evaluation of the positive $\mathrm{A}_2$ Andrews--Gordon multisum at modulus $3 k + 4$
  ($k \ge 1$) for all $\lVert q \rVert < 1$.
* `QSeries.summable_norm_warnaarA2MinusTerm_prod`,
  `QSeries.summable_norm_warnaarA2MinusTerm_right`, `QSeries.tsum_warnaarA2Minus`,
  `QSeries.tsum_warnaarA2Minus_prod`, `QSeries.tsum_warnaarA2MinusOfGeTwo`,
  `QSeries.tsum_warnaarA2MinusOfGeTwo_prod`: absolute convergence and evaluation of the negative
  $\mathrm{A}_2$ Andrews--Gordon multisum at modulus $3 k + 2$ ($k \ge 2$) for all
  $\lVert q \rVert < 1$.

## References

* Kenny Lau, Ken Ono, *Modularity of Point Counts for the Curves $X^a=Y^b$: New
  Rogers--Ramanujan Identities*, arXiv:2608.05480 (2026) (source licensed under CC0 1.0).
-/

namespace QSeries

/-! ### Part 1: Summands and Algebraic Equivalences -/

section Summands

private lemma nat_mul_le_sq_add_sq (a b : ℕ) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h <;> nlinarith

private lemma nat_quad_cast_int (a b : ℕ) :
    ((a ^ 2 + b ^ 2 - a * b : ℕ) : ℤ) = (a : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 := by
  rw [Nat.cast_sub (nat_mul_le_sq_add_sq a b)]
  push_cast
  ring

/-- Summand of Warnaar's positive $\mathrm{A}_2$ Andrews--Gordon multisum at rank
$k = k_0 + 1 \ge 1$ over any field `K`. -/
@[expose] public def warnaarA2PlusTerm {K : Type*} [Field K] (q : K) {k₀ : ℕ}
    (r m : Fin (k₀ + 1) → ℕ) : K :=
  q ^ (∑ i : Fin (k₀ + 1), ((r i) ^ 2 + (m i) ^ 2 - r i * m i)) *
    (TauCeti.qPochhammer q q (r 0))⁻¹ *
    (∏ i : Fin k₀, QAnalogue.qBinom q (r i.castSucc) (r i.succ)) *
    QAnalogue.qBinom q (2 * r (Fin.last k₀)) (m (Fin.last k₀)) *
    ∏ i : Fin k₀, QAnalogue.qBinom q (r i.castSucc - r i.succ + m i.succ) (m i.castSucc)

/-- Explicit unfolding of `QSeries.warnaarA2PlusTerm`. -/
theorem warnaarA2PlusTerm_def {K : Type*} [Field K] (q : K) {k₀ : ℕ}
    (r m : Fin (k₀ + 1) → ℕ) :
    warnaarA2PlusTerm q r m =
      q ^ (∑ i : Fin (k₀ + 1), ((r i) ^ 2 + (m i) ^ 2 - r i * m i)) *
        (TauCeti.qPochhammer q q (r 0))⁻¹ *
        (∏ i : Fin k₀, QAnalogue.qBinom q (r i.castSucc) (r i.succ)) *
        QAnalogue.qBinom q (2 * r (Fin.last k₀)) (m (Fin.last k₀)) *
        ∏ i : Fin k₀, QAnalogue.qBinom q (r i.castSucc - r i.succ + m i.succ) (m i.castSucc) :=
  rfl

/-- Evaluation of `warnaarA2PlusTerm` at `(0, 0)`. -/
@[simp, grind =]
theorem warnaarA2PlusTerm_zero {K : Type*} [Field K] (q : K) (k₀ : ℕ) :
    warnaarA2PlusTerm q (0 : Fin (k₀ + 1) → ℕ) 0 = 1 := by
  simp [warnaarA2PlusTerm_def]

/-- Vanishing of `warnaarA2PlusTerm q r m` whenever `r` is not antitone. -/
theorem warnaarA2PlusTerm_of_not_antitone {K : Type*} [Field K] (q : K) {k₀ : ℕ}
    {r : Fin (k₀ + 1) → ℕ} (hr : ¬ Antitone r) (m : Fin (k₀ + 1) → ℕ) :
    warnaarA2PlusTerm q r m = 0 := by
  rw [warnaarA2PlusTerm_def, WarnaarSums.prod_qBinom_eq_zero_of_not_antitone q hr]
  ring

/-- Equivalence of `warnaarA2PlusTerm` with integer-exponent `zpow` quadratic form. -/
theorem warnaarA2PlusTerm_eq_zpow {K : Type*} [Field K] (q : K) {k₀ : ℕ}
    (r m : Fin (k₀ + 1) → ℕ) :
    warnaarA2PlusTerm q r m =
      q ^ (∑ i : Fin (k₀ + 1), ((r i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ) + (m i : ℤ) ^ 2)) *
        (TauCeti.qPochhammer q q (r 0))⁻¹ *
        (∏ i : Fin k₀, QAnalogue.qBinom q (r i.castSucc) (r i.succ)) *
        QAnalogue.qBinom q (2 * r (Fin.last k₀)) (m (Fin.last k₀)) *
        ∏ i : Fin k₀, QAnalogue.qBinom q (r i.castSucc - r i.succ + m i.succ) (m i.castSucc) := by
  rw [warnaarA2PlusTerm_def, ← zpow_natCast q]
  congr 5
  push_cast
  exact Finset.sum_congr rfl fun i _ ↦ nat_quad_cast_int (r i) (m i)

/-- Summand of Warnaar's positive $\mathrm{A}_2$ Andrews--Gordon multisum indexed directly on
`Fin k → ℕ` for any `1 ≤ k`. -/
def warnaarA2PlusTermOfPos {K : Type*} [Field K] (q : K) {k : ℕ} (hk : 1 ≤ k)
    (r m : Fin k → ℕ) : K :=
  q ^ (∑ i : Fin k, ((r i) ^ 2 + (m i) ^ 2 - r i * m i)) *
    (TauCeti.qPochhammer q q (r ⟨0, hk⟩))⁻¹ *
    (∏ i : Fin (k - 1),
      QAnalogue.qBinom q (r ⟨i.val, by omega⟩) (r ⟨i.val + 1, by omega⟩)) *
    QAnalogue.qBinom q (2 * r ⟨k - 1, by omega⟩) (m ⟨k - 1, by omega⟩) *
    ∏ i : Fin (k - 1),
      QAnalogue.qBinom q
        (r ⟨i.val, by omega⟩ - r ⟨i.val + 1, by omega⟩ + m ⟨i.val + 1, by omega⟩)
        (m ⟨i.val, by omega⟩)

/-- Explicit unfolding of `QSeries.warnaarA2PlusTermOfPos`. -/
theorem warnaarA2PlusTermOfPos_def {K : Type*} [Field K] (q : K) {k : ℕ} (hk : 1 ≤ k)
    (r m : Fin k → ℕ) :
    warnaarA2PlusTermOfPos q hk r m =
      q ^ (∑ i : Fin k, ((r i) ^ 2 + (m i) ^ 2 - r i * m i)) *
        (TauCeti.qPochhammer q q (r ⟨0, hk⟩))⁻¹ *
        (∏ i : Fin (k - 1),
          QAnalogue.qBinom q (r ⟨i.val, by omega⟩) (r ⟨i.val + 1, by omega⟩)) *
        QAnalogue.qBinom q (2 * r ⟨k - 1, by omega⟩) (m ⟨k - 1, by omega⟩) *
        ∏ i : Fin (k - 1),
          QAnalogue.qBinom q
            (r ⟨i.val, by omega⟩ - r ⟨i.val + 1, by omega⟩ + m ⟨i.val + 1, by omega⟩)
            (m ⟨i.val, by omega⟩) :=
  rfl

/-- Agreement of `warnaarA2PlusTermOfPos` at `k = k₀ + 1` with `warnaarA2PlusTerm`. -/
@[simp, grind =]
theorem warnaarA2PlusTermOfPos_succ {K : Type*} [Field K] (q : K) {k₀ : ℕ}
    (hk : 1 ≤ k₀ + 1) (r m : Fin (k₀ + 1) → ℕ) :
    warnaarA2PlusTermOfPos q hk r m = warnaarA2PlusTerm q r m :=
  rfl

/-- Summand of Warnaar's negative $\mathrm{A}_2$ Andrews--Gordon multisum at rank
$k = k_0 + 2 \ge 2$ over any field `K`. -/
def warnaarA2MinusTerm {K : Type*} [Field K] (q : K) {k₀ : ℕ}
    (r : Fin (k₀ + 2) → ℕ) (m : Fin (k₀ + 1) → ℕ) : K :=
  q ^ ((r (Fin.last (k₀ + 1))) ^ 2 +
        ∑ i : Fin (k₀ + 1), ((r i.castSucc) ^ 2 + (m i) ^ 2 - r i.castSucc * m i)) *
    (TauCeti.qPochhammer q q (r 0))⁻¹ *
    (∏ i : Fin (k₀ + 1), QAnalogue.qBinom q (r i.castSucc) (r i.succ)) *
    QAnalogue.qBinom q (r (Fin.last k₀).castSucc + r (Fin.last (k₀ + 1))) (m (Fin.last k₀)) *
    ∏ i : Fin k₀,
      QAnalogue.qBinom q (r i.castSucc.castSucc - r i.succ.castSucc + m i.succ) (m i.castSucc)

/-- Explicit unfolding of `QSeries.warnaarA2MinusTerm`. -/
theorem warnaarA2MinusTerm_def {K : Type*} [Field K] (q : K) {k₀ : ℕ}
    (r : Fin (k₀ + 2) → ℕ) (m : Fin (k₀ + 1) → ℕ) :
    warnaarA2MinusTerm q r m =
      q ^ ((r (Fin.last (k₀ + 1))) ^ 2 +
            ∑ i : Fin (k₀ + 1), ((r i.castSucc) ^ 2 + (m i) ^ 2 - r i.castSucc * m i)) *
        (TauCeti.qPochhammer q q (r 0))⁻¹ *
        (∏ i : Fin (k₀ + 1), QAnalogue.qBinom q (r i.castSucc) (r i.succ)) *
        QAnalogue.qBinom q (r (Fin.last k₀).castSucc + r (Fin.last (k₀ + 1))) (m (Fin.last k₀)) *
        ∏ i : Fin k₀,
          QAnalogue.qBinom q (r i.castSucc.castSucc - r i.succ.castSucc + m i.succ)
            (m i.castSucc) :=
  rfl

/-- Evaluation of `warnaarA2MinusTerm` at `(0, 0)`. -/
@[simp, grind =]
theorem warnaarA2MinusTerm_zero {K : Type*} [Field K] (q : K) (k₀ : ℕ) :
    warnaarA2MinusTerm q (0 : Fin (k₀ + 2) → ℕ) 0 = 1 := by
  simp [warnaarA2MinusTerm_def]

/-- Vanishing of `warnaarA2MinusTerm q r m` whenever `r` is not antitone. -/
theorem warnaarA2MinusTerm_of_not_antitone {K : Type*} [Field K] (q : K) {k₀ : ℕ}
    {r : Fin (k₀ + 2) → ℕ} (hr : ¬ Antitone r) (m : Fin (k₀ + 1) → ℕ) :
    warnaarA2MinusTerm q r m = 0 := by
  rw [warnaarA2MinusTerm_def, WarnaarSums.prod_qBinom_eq_zero_of_not_antitone q hr]
  ring

/-- Equivalence of `warnaarA2MinusTerm` with integer-exponent `zpow` quadratic form. -/
theorem warnaarA2MinusTerm_eq_zpow {K : Type*} [Field K] (q : K) {k₀ : ℕ}
    (r : Fin (k₀ + 2) → ℕ) (m : Fin (k₀ + 1) → ℕ) :
    warnaarA2MinusTerm q r m =
      q ^ ((r (Fin.last (k₀ + 1)) : ℤ) ^ 2 +
            ∑ i : Fin (k₀ + 1),
              ((r i.castSucc : ℤ) ^ 2 - (r i.castSucc : ℤ) * (m i : ℤ) + (m i : ℤ) ^ 2)) *
        (TauCeti.qPochhammer q q (r 0))⁻¹ *
        (∏ i : Fin (k₀ + 1), QAnalogue.qBinom q (r i.castSucc) (r i.succ)) *
        QAnalogue.qBinom q (r (Fin.last k₀).castSucc + r (Fin.last (k₀ + 1))) (m (Fin.last k₀)) *
        ∏ i : Fin k₀,
          QAnalogue.qBinom q (r i.castSucc.castSucc - r i.succ.castSucc + m i.succ)
            (m i.castSucc) := by
  rw [warnaarA2MinusTerm_def, ← zpow_natCast q]
  congr 5
  push_cast
  exact congrArg ((r (Fin.last (k₀ + 1)) : ℤ) ^ 2 + ·)
    (Finset.sum_congr rfl fun i _ ↦ nat_quad_cast_int (r i.castSucc) (m i))

/-- Summand of Warnaar's negative $\mathrm{A}_2$ Andrews--Gordon multisum indexed directly on
`Fin k → ℕ` and `Fin (k - 1) → ℕ` for any `2 ≤ k`. -/
def warnaarA2MinusTermOfGeTwo {K : Type*} [Field K] (q : K) {k : ℕ} (hk : 2 ≤ k)
    (r : Fin k → ℕ) (m : Fin (k - 1) → ℕ) : K :=
  q ^ ((r ⟨k - 1, by omega⟩) ^ 2 +
        ∑ i : Fin (k - 1), ((r ⟨i.val, by omega⟩) ^ 2 + (m i) ^ 2 - r ⟨i.val, by omega⟩ * m i)) *
    (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
    (∏ i : Fin (k - 1),
      QAnalogue.qBinom q (r ⟨i.val, by omega⟩) (r ⟨i.val + 1, by omega⟩)) *
    QAnalogue.qBinom q (r ⟨k - 2, by omega⟩ + r ⟨k - 1, by omega⟩) (m ⟨k - 2, by omega⟩) *
    ∏ i : Fin (k - 2),
      QAnalogue.qBinom q
        (r ⟨i.val, by omega⟩ - r ⟨i.val + 1, by omega⟩ + m ⟨i.val + 1, by omega⟩)
        (m ⟨i.val, by omega⟩)

/-- Explicit unfolding of `QSeries.warnaarA2MinusTermOfGeTwo`. -/
theorem warnaarA2MinusTermOfGeTwo_def {K : Type*} [Field K] (q : K) {k : ℕ} (hk : 2 ≤ k)
    (r : Fin k → ℕ) (m : Fin (k - 1) → ℕ) :
    warnaarA2MinusTermOfGeTwo q hk r m =
      q ^ ((r ⟨k - 1, by omega⟩) ^ 2 +
            ∑ i : Fin (k - 1),
              ((r ⟨i.val, by omega⟩) ^ 2 + (m i) ^ 2 - r ⟨i.val, by omega⟩ * m i)) *
        (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
        (∏ i : Fin (k - 1),
          QAnalogue.qBinom q (r ⟨i.val, by omega⟩) (r ⟨i.val + 1, by omega⟩)) *
        QAnalogue.qBinom q (r ⟨k - 2, by omega⟩ + r ⟨k - 1, by omega⟩) (m ⟨k - 2, by omega⟩) *
        ∏ i : Fin (k - 2),
          QAnalogue.qBinom q
            (r ⟨i.val, by omega⟩ - r ⟨i.val + 1, by omega⟩ + m ⟨i.val + 1, by omega⟩)
            (m ⟨i.val, by omega⟩) :=
  rfl

/-- Agreement of `warnaarA2MinusTermOfGeTwo` at `k = k₀ + 2` with `warnaarA2MinusTerm`. -/
@[simp, grind =]
theorem warnaarA2MinusTermOfGeTwo_add_two {K : Type*} [Field K] (q : K) {k₀ : ℕ}
    (hk : 2 ≤ k₀ + 2) (r : Fin (k₀ + 2) → ℕ) (m : Fin (k₀ + 1) → ℕ) :
    warnaarA2MinusTermOfGeTwo q hk r m = warnaarA2MinusTerm q r m :=
  rfl

end Summands

/-! ### Part 2: Geometric Majorants and the Unified Analytic Limit -/

section AnalyticLimit

private lemma add_le_quad_succ (a b : ℕ) : a + b ≤ a ^ 2 + b ^ 2 - a * b + 1 := by
  have hsub := nat_mul_le_sq_add_sq a b
  have hsq : 0 ≤ ((a : ℤ) - b) ^ 2 + ((a : ℤ) - 1) ^ 2 + ((b : ℤ) - 1) ^ 2 := by positivity
  zify [hsub]
  linarith

private lemma nat_quad_pos_of_ne_zero {a b : ℕ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < a ^ 2 + b ^ 2 - a * b := by
  rcases le_total a b with hab | hba
  · have hle : a * b ≤ b ^ 2 := by nlinarith
    rcases eq_or_ne a 0 with rfl | ha
    · have hb : b ≠ 0 := h.resolve_left (by decide)
      have hb2 : 0 < b ^ 2 := by positivity
      omega
    · have ha2 : 0 < a ^ 2 := by positivity
      omega
  · have hle : a * b ≤ a ^ 2 := by nlinarith
    rcases eq_or_ne b 0 with rfl | hb
    · have ha : a ≠ 0 := h.resolve_right (by decide)
      have ha2 : 0 < a ^ 2 := by positivity
      omega
    · have hb2 : 0 < b ^ 2 := by positivity
      omega

private lemma norm_pow_le_geom {q : ℂ} (hq : ‖q‖ < 1) {e K S : ℕ} (hS : S ≤ e + K) :
    ‖q ^ e‖ ≤ ((max ‖q‖ (1 / 2))⁻¹) ^ K * (max ‖q‖ (1 / 2)) ^ S := by
  set r₀ : ℝ := max ‖q‖ (1 / 2)
  have hr0 : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r₀ < 1 := max_lt hq (by norm_num)
  calc
    ‖q ^ e‖ = ‖q‖ ^ e := norm_pow q e
    _ ≤ r₀ ^ e := pow_le_pow_left₀ (norm_nonneg q) (le_max_left _ _) e
    _ = (r₀⁻¹) ^ K * r₀ ^ (e + K) := by
      rw [pow_add, inv_pow]
      field_simp [hr0.ne']
    _ ≤ (r₀⁻¹) ^ K * r₀ ^ S :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hS) (by positivity)

private lemma summable_prod_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d₁ d₂ : ℕ) :
    Summable fun p : (Fin d₁ → ℕ) × (Fin d₂ → ℕ) ↦
      r ^ ((∑ i : Fin d₁, p.1 i) + ∑ j : Fin d₂, p.2 j) := by
  have hs1 := WarnaarSums.summable_pi_fin_geom hr0 hr1 d₁
  have hs2 := WarnaarSums.summable_pi_fin_geom hr0 hr1 d₂
  let g : ((Fin d₁ → ℕ) × (Fin d₂ → ℕ)) → ℝ :=
    fun p ↦ r ^ (∑ i : Fin d₁, p.1 i) * r ^ (∑ j : Fin d₂, p.2 j)
  have hg : Summable g :=
    (summable_prod_of_nonneg (f := g) fun _ ↦
      mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)).mpr
      ⟨fun u ↦ hs2.mul_left (r ^ (∑ i : Fin d₁, u i)), by
        dsimp only [g]
        simp_rw [tsum_mul_left]
        exact hs1.mul_right _⟩
  exact hg.congr fun p ↦ (pow_add r _ _).symm

private lemma tendsto_finset_sum_complex {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun N ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def a2InfTerm (q : ℂ) {k : ℕ} (ε : ℤ) (m r : Fin (k + 1) → ℕ) : ℂ :=
  q ^ ((ε * (ε - 1)).toNat * m (Fin.last k) * r (Fin.last k) +
        ∑ i : Fin (k + 1), ((m i) ^ 2 + (r i) ^ 2 - m i * r i)) *
    (TauCeti.qPochhammer q q (m 0))⁻¹ *
    (TauCeti.qPochhammer q q (r 0))⁻¹ *
    (TauCeti.qPochhammer q q (m (Fin.last k) + r (Fin.last k)))⁻¹ *
    A2Rational.qBinomChain q m *
    A2Rational.qBinomChain q r

private lemma summable_norm_a2InfTerm_prod {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) (ε : ℤ) :
    Summable fun p : (Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ) ↦ ‖a2InfTerm q ε p.2 p.1‖ := by
  obtain ⟨C, B, hCpos, hBpos, hC, hB⟩ := WarnaarSums.exists_qPoch_qBinom_bounds hq
  set r₀ : ℝ := max ‖q‖ (1 / 2)
  have hr0 : 0 ≤ r₀ := le_trans (by norm_num) (le_max_right _ _)
  have hr1 : r₀ < 1 := max_lt hq (by norm_num)
  have hgeom := (summable_prod_geom hr0 hr1 (k + 1) (k + 1)).mul_left
    (((r₀⁻¹) ^ (k + 1)) * C ^ 3 * (B ^ k) ^ 2)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  dsimp only [a2InfTerm]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  have hS : (∑ i : Fin (k + 1), p.1 i) + ∑ i : Fin (k + 1), p.2 i ≤
      ((ε * (ε - 1)).toNat * p.2 (Fin.last k) * p.1 (Fin.last k) +
        ∑ i : Fin (k + 1), ((p.2 i) ^ 2 + (p.1 i) ^ 2 - p.2 i * p.1 i)) + (k + 1) := by
    have hsum : ∑ i : Fin (k + 1), (p.2 i + p.1 i) ≤
        ∑ i : Fin (k + 1), ((p.2 i) ^ 2 + (p.1 i) ^ 2 - p.2 i * p.1 i + 1) :=
      Finset.sum_le_sum fun i _ ↦ add_le_quad_succ (p.2 i) (p.1 i)
    rw [Finset.sum_add_distrib] at hsum
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsum
    omega
  have hpow := norm_pow_le_geom hq hS
  have hchain : ∀ v : Fin (k + 1) → ℕ, ‖A2Rational.qBinomChain q v‖ ≤ B ^ k := fun v ↦ by
    rw [A2Rational.qBinomChain_def, norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hB _ _).trans_eq (by simp)
  have h1 := mul_le_mul hpow (hC (p.2 0)) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul h1 (hC (p.1 0)) (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul h2 (hC (p.2 (Fin.last k) + p.1 (Fin.last k))) (norm_nonneg _)
    (by positivity)
  have h4 := mul_le_mul h3 (hchain p.2) (norm_nonneg _) (by positivity)
  have h5 := mul_le_mul h4 (hchain p.1) (norm_nonneg _) (by positivity)
  exact h5.trans_eq (by dsimp only [r₀]; ring)

private lemma sAux_summand_eq_a2InfTerm {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} {ε : ℤ}
    (hε : ε = -1 ∨ ε = 1) (M N : ℕ) (m r : Fin (k + 1) → ℕ) :
    (1 - q ^ (A2Rational.entryOrBound M (k + 1) m + A2Rational.entryOrBound N (k + 1) r + 1)) *
        A2Rational.a2CoreTerm q ε (k + 1) (k + 1) m r =
      a2InfTerm q ε m r := by
  have hq1 : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0 := WarnaarSums.one_sub_pow_succ_ne_zero hq
  have hm_eb : A2Rational.entryOrBound M (k + 1) m = m (Fin.last k) := by
    rw [A2Rational.entryOrBound_of_pos (Nat.succ_pos k) (le_refl (k + 1)) M m]
    exact congrArg m (Fin.ext (by simp))
  have hr_eb : A2Rational.entryOrBound N (k + 1) r = r (Fin.last k) := by
    rw [A2Rational.entryOrBound_of_pos (Nat.succ_pos k) (le_refl (k + 1)) N r]
    exact congrArg r (Fin.ext (by simp))
  have hquad : A2Rational.a2QuadExp ε (k + 1) (k + 1) m r =
      (ε * (ε - 1)).toNat * m (Fin.last k) * r (Fin.last k) +
        ∑ i : Fin (k + 1), ((m i) ^ 2 + (r i) ^ 2 - m i * r i) := by
    rw [A2Rational.a2QuadExp_def]
    have h0 : ∀ v : Fin (k + 1) → ℕ, (∑ i : Fin (k + 1), if k + 1 ≤ i.val then v i else 0) = 0 :=
      fun v ↦ Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr i.isLt)
    rw [h0 m, h0 r, add_zero, add_zero]
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hsucc :
      (1 - q ^ (m (Fin.last k) + r (Fin.last k) + 1)) *
          A2Bailey.invQPoch q ((m (Fin.last k) + r (Fin.last k) + 1 : ℕ) : ℤ) =
        (TauCeti.qPochhammer q q (m (Fin.last k) + r (Fin.last k)))⁻¹ := by
    set u : ℕ := m (Fin.last k) + r (Fin.last k)
    have hstep := A2Bailey.one_sub_mul_invQPoch_succ hq1 (u : ℤ)
    rw [← Nat.cast_succ, zpow_natCast, A2Bailey.invQPoch_natCast] at hstep
    exact hstep
  rw [hm_eb, hr_eb, A2Rational.a2CoreTerm_def, hquad,
    A2Rational.omegaFactor_of_ne_zero q hε0, A2Bailey.invQPoch_natCast,
    A2Bailey.invQPoch_natCast]
  dsimp only [a2InfTerm]
  linear_combination
    q ^ ((ε * (ε - 1)).toNat * m (Fin.last k) * r (Fin.last k) +
          ∑ i : Fin (k + 1), ((m i) ^ 2 + (r i) ^ 2 - m i * r i)) *
      (TauCeti.qPochhammer q q (m 0))⁻¹ *
      (TauCeti.qPochhammer q q (r 0))⁻¹ *
      A2Rational.qBinomChain q m *
      A2Rational.qBinomChain q r * hsucc

private lemma invQPoch_mul_chain_eq_zero_of_not_mem {q : ℂ} {k : ℕ} (B : ℕ)
    {v : Fin (k + 1) → ℕ}
    (hv : v ∉ Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (B + 1)) :
    A2Bailey.invQPoch q ((B : ℤ) - v 0) * A2Rational.qBinomChain q v = 0 := by
  by_cases hant : Antitone v
  · rw [Fintype.mem_piFinset] at hv
    push Not at hv
    obtain ⟨i, hi⟩ := hv
    rw [Finset.mem_range, not_lt] at hi
    have hv0 : B < v 0 := lt_of_lt_of_le hi (hant (Fin.zero_le i))
    rw [A2Bailey.invQPoch_of_neg q (by omega), zero_mul]
  · rw [A2Rational.qBinomChain_eq_zero_of_not_antitone q hant, mul_zero]

private lemma tsum_a2InfTerm_eq_gk_limit {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℕ) {ε : ℤ}
    (hε : ε = -1 ∨ ε = 1) {c₀ : ℕ}
    (hd : ((c₀ + (k + 1) + (k + 1) : ℕ) : ℤ) = 3 * ((k + 1 : ℕ) : ℤ) + ε) :
    (∑' r : Fin (k + 1) → ℕ,
        TauCeti.qPochhammerInf q q * ∑' m : Fin (k + 1) → ℕ, a2InfTerm q ε m r) =
      (TauCeti.qPochhammerInf (q ^ (c₀ + (k + 1) + (k + 1) + 3))
          (q ^ (c₀ + (k + 1) + (k + 1) + 3))) ^ 2 /
        (TauCeti.qPochhammerInf q q) ^ 2 *
      TauCeti.qTheta (q ^ (c₀ + (k + 1) + (k + 1) + 3)) (q ^ (c₀ + 1)) *
      TauCeti.qTheta (q ^ (c₀ + (k + 1) + (k + 1) + 3)) (q ^ (k + 2)) *
      TauCeti.qTheta (q ^ (c₀ + (k + 1) + (k + 1) + 3)) (q ^ (k + 2)) := by
  have hne_inf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq1 : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0 := WarnaarSums.one_sub_pow_succ_ne_zero hq
  obtain ⟨C, _, hCpos, _, hC_inv, _⟩ := WarnaarSums.exists_qPoch_qBinom_bounds hq
  have hinv_bound : ∀ z : ℤ, ‖A2Bailey.invQPoch q z‖ ≤ C := fun z ↦ by
    by_cases hz : 0 ≤ z
    · rw [A2Bailey.invQPoch_of_nonneg q hz]; exact hC_inv z.toNat
    · rw [A2Bailey.invQPoch_of_neg q (not_le.mp hz), norm_zero]; exact hCpos.le
  have hinv_shift : ∀ s : ℤ,
      Filter.Tendsto (fun K : ℕ ↦ TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((K : ℤ) + s))
        Filter.atTop (nhds 1) := fun s ↦ by
    let m₀ : ℕ := s.natAbs
    have hshift := (TauCeti.tendsto_qPochhammer hq q).comp
      (Filter.tendsto_add_atTop_nat (s + (m₀ : ℤ)).toNat)
    have hsub := ((hshift.comp (Filter.tendsto_sub_atTop_nat m₀)).inv₀ hne_inf).const_mul
      (TauCeti.qPochhammerInf q q)
    rw [mul_inv_cancel₀ hne_inf] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m₀] with K hK
    dsimp only [Function.comp_def]
    rw [A2Bailey.invQPoch_of_nonneg q (by omega)]
    congr 3; omega
  have hprod_norm := summable_norm_a2InfTerm_prod hq k ε
  have hiter_norm := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hprod_norm
  have hgk_eq : ∀ N : ℕ,
      PaperLib.CylindricPartition.gkBounded (![c₀, k + 1, k + 1] : Fin 3 → ℕ) N q =
        ∑' r : Fin (k + 1) → ℕ,
          (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((N : ℤ) - r 0)) *
            ∑' m : Fin (k + 1) → ℕ, a2InfTerm q ε m r := fun N ↦ by
    let sN := Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (N + 1)
    have hM_term : ∀ r ∈ sN,
        Filter.Tendsto
          (fun M : ℕ ↦
            (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((N : ℤ) - r 0)) *
              ∑' m : Fin (k + 1) → ℕ,
                (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((M + N : ℕ) : ℤ)) *
                  (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((M : ℤ) - m 0)) *
                  a2InfTerm q ε m r)
          Filter.atTop
          (nhds ((TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((N : ℤ) - r 0)) *
            ∑' m : Fin (k + 1) → ℕ, a2InfTerm q ε m r)) := fun r _ ↦ by
      refine Filter.Tendsto.const_mul _ ?_
      have hbound : Summable fun m : Fin (k + 1) → ℕ ↦
          (‖TauCeti.qPochhammerInf q q‖ * C) ^ 2 * ‖a2InfTerm q ε m r‖ :=
        (hiter_norm.1 r).mul_left _
      refine tendsto_tsum_of_dominated_convergence hbound (fun m ↦ ?_) ?_
      · have h1 : Filter.Tendsto
            (fun M : ℕ ↦ TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((M + N : ℕ) : ℤ))
            Filter.atTop (nhds 1) :=
          (hinv_shift (N : ℤ)).congr fun M ↦ by push_cast; rfl
        have h2 : Filter.Tendsto
            (fun M : ℕ ↦ TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((M : ℤ) - m 0))
            Filter.atTop (nhds 1) :=
          (hinv_shift (-(m 0 : ℤ))).congr fun M ↦ by rw [← sub_eq_add_neg]
        simpa using (h1.mul h2).mul_const (a2InfTerm q ε m r)
      · refine Filter.Eventually.of_forall fun M m ↦ ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        have hb1 : ‖TauCeti.qPochhammerInf q q‖ * ‖A2Bailey.invQPoch q ((M + N : ℕ) : ℤ)‖ ≤
            ‖TauCeti.qPochhammerInf q q‖ * C :=
          mul_le_mul_of_nonneg_left (hinv_bound _) (norm_nonneg _)
        have hb2 : ‖TauCeti.qPochhammerInf q q‖ * ‖A2Bailey.invQPoch q ((M : ℤ) - m 0)‖ ≤
            ‖TauCeti.qPochhammerInf q q‖ * C :=
          mul_le_mul_of_nonneg_left (hinv_bound _) (norm_nonneg _)
        have hb12 := mul_le_mul hb1 hb2 (by positivity) (by positivity)
        exact (mul_le_mul_of_nonneg_right hb12 (norm_nonneg _)).trans_eq (by ring)
    have hM_sum := tendsto_finset_sum_complex sN hM_term
    have hM_eq : ∀ M : ℕ,
        (∑ r ∈ sN,
          (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((N : ℤ) - r 0)) *
            ∑' m : Fin (k + 1) → ℕ,
              (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((M + N : ℕ) : ℤ)) *
                (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((M : ℤ) - m 0)) *
                a2InfTerm q ε m r) =
          (TauCeti.qPochhammerInf q q) ^ 3 * A2Rational.sAux q c₀ (k + 1) (k + 1) M N :=
      fun M ↦ by
        let sM := Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (M + 1)
        have hε3 : ε = -1 ∨ ε = 0 ∨ ε = 1 := by rcases hε with rfl | rfl <;> simp
        rw [A2Rational.sAux_eq_sAuxMultisum hq0 hq1 k hε3 hd (le_refl _) (le_refl _) M N,
          A2Rational.sAuxMultisum_def, Finset.sum_comm]
        symm
        calc
          (TauCeti.qPochhammerInf q q) ^ 3 *
              (A2Bailey.invQPoch q ((M + N : ℕ) : ℤ) *
                ∑ r ∈ sN, ∑ m ∈ sM,
                  A2Bailey.invQPoch q ((M : ℤ) - m 0) * A2Bailey.invQPoch q ((N : ℤ) - r 0) *
                    (1 - q ^ (A2Rational.entryOrBound M (k + 1) m +
                      A2Rational.entryOrBound N (k + 1) r + 1)) *
                    A2Rational.a2CoreTerm q ε (k + 1) (k + 1) m r)
            = ∑ r ∈ sN,
                (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((N : ℤ) - r 0)) *
                  ∑ m ∈ sM,
                    (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((M + N : ℕ) : ℤ)) *
                      (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((M : ℤ) - m 0)) *
                      a2InfTerm q ε m r := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [mul_assoc (A2Bailey.invQPoch q ((M : ℤ) - m 0) *
                A2Bailey.invQPoch q ((N : ℤ) - r 0)),
                sAux_summand_eq_a2InfTerm hq hε M N m r]
              ring
          _ = _ := Finset.sum_congr rfl fun r _ ↦ congrArg (_ * ·) <|
              (tsum_eq_sum (s := sM) fun m hm ↦ by
                have hz := invQPoch_mul_chain_eq_zero_of_not_mem (q := q) M hm
                dsimp only [a2InfTerm]
                linear_combination
                  (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((M + N : ℕ) : ℤ)) *
                    TauCeti.qPochhammerInf q q *
                    q ^ ((ε * (ε - 1)).toNat * m (Fin.last k) * r (Fin.last k) +
                      ∑ i : Fin (k + 1), ((m i) ^ 2 + (r i) ^ 2 - m i * r i)) *
                    (TauCeti.qPochhammer q q (m 0))⁻¹ *
                    (TauCeti.qPochhammer q q (r 0))⁻¹ *
                    (TauCeti.qPochhammer q q (m (Fin.last k) + r (Fin.last k)))⁻¹ *
                    A2Rational.qBinomChain q r * hz).symm
    simp_rw [hM_eq] at hM_sum
    have huniq := tendsto_nhds_unique
      (PaperLib.CylindricPartition.tendsto_sAux_eq_gkBounded hq0 hq c₀ (k + 1) (k + 1) N) hM_sum
    rw [huniq]
    exact (tsum_eq_sum (s := sN) fun r hr ↦ by
      have hz := invQPoch_mul_chain_eq_zero_of_not_mem (q := q) N hr
      have htsum_eq :
          (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((N : ℤ) - r 0)) *
            (∑' m : Fin (k + 1) → ℕ, a2InfTerm q ε m r) =
          ∑' m : Fin (k + 1) → ℕ,
            (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((N : ℤ) - r 0)) *
              a2InfTerm q ε m r := (tsum_mul_left).symm
      rw [htsum_eq]
      refine (tsum_congr fun m ↦ ?_).trans tsum_zero
      dsimp only [a2InfTerm]
      linear_combination
        TauCeti.qPochhammerInf q q *
          q ^ ((ε * (ε - 1)).toNat * m (Fin.last k) * r (Fin.last k) +
            ∑ i : Fin (k + 1), ((m i) ^ 2 + (r i) ^ 2 - m i * r i)) *
          (TauCeti.qPochhammer q q (m 0))⁻¹ *
          (TauCeti.qPochhammer q q (r 0))⁻¹ *
          (TauCeti.qPochhammer q q (m (Fin.last k) + r (Fin.last k)))⁻¹ *
          A2Rational.qBinomChain q m * hz).symm
  have hN_bound : Summable fun r : Fin (k + 1) → ℕ ↦
      (‖TauCeti.qPochhammerInf q q‖ * C) * ∑' m : Fin (k + 1) → ℕ, ‖a2InfTerm q ε m r‖ :=
    hiter_norm.2.mul_left _
  have hN_lim :
      Filter.Tendsto
        (fun N : ℕ ↦
          ∑' r : Fin (k + 1) → ℕ,
            (TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((N : ℤ) - r 0)) *
              ∑' m : Fin (k + 1) → ℕ, a2InfTerm q ε m r)
        Filter.atTop
        (nhds (∑' r : Fin (k + 1) → ℕ, ∑' m : Fin (k + 1) → ℕ, a2InfTerm q ε m r)) := by
    refine tendsto_tsum_of_dominated_convergence hN_bound (fun r ↦ ?_) ?_
    · have h1 : Filter.Tendsto
          (fun N : ℕ ↦ TauCeti.qPochhammerInf q q * A2Bailey.invQPoch q ((N : ℤ) - r 0))
          Filter.atTop (nhds 1) :=
        (hinv_shift (-(r 0 : ℤ))).congr fun N ↦ by rw [← sub_eq_add_neg]
      simpa using h1.mul_const (∑' m : Fin (k + 1) → ℕ, a2InfTerm q ε m r)
    · refine Filter.Eventually.of_forall fun N r ↦ ?_
      rw [norm_mul, norm_mul]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hinv_bound _) (norm_nonneg _))
        (norm_tsum_le_tsum_norm (hiter_norm.1 r))
        (norm_nonneg _)
        (by positivity)
  simp_rw [← hgk_eq] at hN_lim
  have hgk_lim := tendsto_gkBounded_rank3 hq c₀ (k + 1) (k + 1)
  have hlim_eq := tendsto_nhds_unique hN_lim hgk_lim
  rw [tsum_mul_left, hlim_eq]
  field_simp [hne_inf]

end AnalyticLimit

/-! ### Part 3: Warnaar's Positive $\mathrm{A}_2$ Andrews--Gordon Identity ($k \ge 1$) -/

section PlusIdentity

/-- Joint absolute summability of `warnaarA2PlusTerm q` over
`(Fin (k₀ + 1) → ℕ) × (Fin (k₀ + 1) → ℕ)` for all $\lVert q \rVert < 1$. -/
theorem summable_norm_warnaarA2PlusTerm_prod {q : ℂ} (hq : ‖q‖ < 1) (k₀ : ℕ) :
    Summable fun p : (Fin (k₀ + 1) → ℕ) × (Fin (k₀ + 1) → ℕ) ↦
      ‖warnaarA2PlusTerm q p.1 p.2‖ := by
  obtain ⟨C, B, hCpos, hBpos, hC, hB⟩ := WarnaarSums.exists_qPoch_qBinom_bounds hq
  set r₀ : ℝ := max ‖q‖ (1 / 2)
  have hr0 : 0 ≤ r₀ := le_trans (by norm_num) (le_max_right _ _)
  have hr1 : r₀ < 1 := max_lt hq (by norm_num)
  have hgeom := (summable_prod_geom hr0 hr1 (k₀ + 1) (k₀ + 1)).mul_left
    (((r₀⁻¹) ^ (k₀ + 1)) * C * B * (B ^ k₀) ^ 2)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [warnaarA2PlusTerm_def, norm_mul, norm_mul, norm_mul, norm_mul]
  have hS : (∑ i : Fin (k₀ + 1), p.1 i) + ∑ i : Fin (k₀ + 1), p.2 i ≤
      (∑ i : Fin (k₀ + 1), ((p.1 i) ^ 2 + (p.2 i) ^ 2 - p.1 i * p.2 i)) + (k₀ + 1) := by
    have hsum : ∑ i : Fin (k₀ + 1), (p.1 i + p.2 i) ≤
        ∑ i : Fin (k₀ + 1), ((p.1 i) ^ 2 + (p.2 i) ^ 2 - p.1 i * p.2 i + 1) :=
      Finset.sum_le_sum fun i _ ↦ add_le_quad_succ (p.1 i) (p.2 i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    exact hsum
  have hpow := norm_pow_le_geom hq hS
  have hp1 : ‖∏ i : Fin k₀, QAnalogue.qBinom q (p.1 i.castSucc) (p.1 i.succ)‖ ≤ B ^ k₀ := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hB _ _).trans_eq (by simp)
  have hp2 : ‖∏ i : Fin k₀,
      QAnalogue.qBinom q (p.1 i.castSucc - p.1 i.succ + p.2 i.succ) (p.2 i.castSucc)‖ ≤
      B ^ k₀ := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hB _ _).trans_eq (by simp)
  have h1 := mul_le_mul hpow (hC (p.1 0)) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul h1 hp1 (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul h2 (hB (2 * p.1 (Fin.last k₀)) (p.2 (Fin.last k₀))) (norm_nonneg _)
    (by positivity)
  have h4 := mul_le_mul h3 hp2 (norm_nonneg _) (by positivity)
  exact h4.trans_eq (by dsimp only [r₀]; ring)

/-- Inner absolute summability of `warnaarA2PlusTerm q r` in `m` for fixed `r` and
$\lVert q \rVert < 1$. -/
theorem summable_norm_warnaarA2PlusTerm_right {q : ℂ} (hq : ‖q‖ < 1) {k₀ : ℕ}
    (r : Fin (k₀ + 1) → ℕ) :
    Summable fun m : Fin (k₀ + 1) → ℕ ↦ ‖warnaarA2PlusTerm q r m‖ :=
  ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp
    (summable_norm_warnaarA2PlusTerm_prod hq k₀)).1 r

/-- Warnaar's positive $\mathrm{A}_2$ Andrews--Gordon identity ($k = k_0 + 1 \ge 1$, modulus
$3 k_0 + 7 = 3 k + 4$) in iterated `tsum` form for all $\lVert q \rVert < 1$. -/
theorem tsum_warnaarA2Plus {q : ℂ} (hq : ‖q‖ < 1) (k₀ : ℕ) :
    (∑' r : Fin (k₀ + 1) → ℕ, ∑' m : Fin (k₀ + 1) → ℕ, warnaarA2PlusTerm q r m) =
      (TauCeti.qPochhammerInf (q ^ (3 * k₀ + 7)) (q ^ (3 * k₀ + 7))) ^ 2 /
          (TauCeti.qPochhammerInf q q) ^ 2 *
        TauCeti.qTheta (q ^ (3 * k₀ + 7)) (q ^ (k₀ + 2)) *
        TauCeti.qTheta (q ^ (3 * k₀ + 7)) (q ^ (k₀ + 2)) *
        TauCeti.qTheta (q ^ (3 * k₀ + 7)) (q ^ (k₀ + 3)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hvan : ∀ r m : Fin (k₀ + 1) → ℕ, (r ≠ 0 ∨ m ≠ 0) →
        warnaarA2PlusTerm (0 : ℂ) r m = 0 := fun r m hne ↦ by
      have ⟨i, hi⟩ : ∃ i : Fin (k₀ + 1), r i ≠ 0 ∨ m i ≠ 0 := by
        rcases hne with hr | hm
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp hr; exact ⟨i, Or.inl hi⟩
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp hm; exact ⟨i, Or.inr hi⟩
      have hpos : 0 < ∑ j : Fin (k₀ + 1), ((r j) ^ 2 + (m j) ^ 2 - r j * m j) :=
        lt_of_lt_of_le (nat_quad_pos_of_ne_zero hi)
          (Finset.single_le_sum (f := fun j : Fin (k₀ + 1) ↦ (r j) ^ 2 + (m j) ^ 2 - r j * m j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      rw [warnaarA2PlusTerm_def, zero_pow hpos.ne']
      simp
    have hθ0 : TauCeti.qTheta (0 : ℂ) 0 = 1 := by
      rw [TauCeti.qTheta_eq_qPochhammerInf_mul (by norm_num : ‖(0 : ℂ)‖ < 1) 0, zero_mul,
        TauCeti.qPochhammerInf_zero_left, mul_one]
    rw [tsum_eq_single 0 fun r hr ↦
      (tsum_congr fun m ↦ hvan r m (Or.inl hr)).trans tsum_zero]
    rw [tsum_eq_single 0 fun m hm ↦ hvan 0 m (Or.inr hm), warnaarA2PlusTerm_zero,
      zero_pow (by positivity), zero_pow (by positivity), zero_pow (by positivity),
      TauCeti.qPochhammerInf_zero_left, hθ0]
    norm_num
  · have hlim := tsum_a2InfTerm_eq_gk_limit hq0 hq k₀ (ε := 1) (c₀ := k₀ + 2) (Or.inr rfl)
      (by push_cast; ring)
    have hexp : (k₀ + 2) + (k₀ + 1) + (k₀ + 1) + 3 = 3 * k₀ + 7 := by omega
    rw [hexp] at hlim
    have hstep : ∀ r : Fin (k₀ + 1) → ℕ,
        TauCeti.qPochhammerInf q q * (∑' m : Fin (k₀ + 1) → ℕ, a2InfTerm q 1 m r) =
          ∑' m : Fin (k₀ + 1) → ℕ, warnaarA2PlusTerm q r m := fun r ↦ by
      by_cases hr : Antitone r
      · have hwar := WarnaarSums.warnaar_lemma_pos hq 0 r hr
        simp only [zero_mul, add_zero] at hwar
        have hlhs :
            TauCeti.qPochhammerInf q q * (∑' m : Fin (k₀ + 1) → ℕ, a2InfTerm q 1 m r) =
              (TauCeti.qPochhammer q q (r 0))⁻¹ * A2Rational.qBinomChain q r *
                (TauCeti.qPochhammerInf q q *
                  ∑' m : Fin (k₀ + 1) → ℕ,
                    q ^ (∑ i : Fin (k₀ + 1), ((m i) ^ 2 + (r i) ^ 2 - m i * r i)) *
                      (TauCeti.qPochhammer q q (m 0))⁻¹ *
                      (TauCeti.qPochhammer q q (m (Fin.last k₀) + r (Fin.last k₀)))⁻¹ *
                      ∏ i : Fin k₀, QAnalogue.qBinom q (m i.castSucc) (m i.succ)) := by
          rw [show TauCeti.qPochhammerInf q q * (∑' m : Fin (k₀ + 1) → ℕ, a2InfTerm q 1 m r) =
              TauCeti.qPochhammerInf q q *
                (((TauCeti.qPochhammer q q (r 0))⁻¹ * A2Rational.qBinomChain q r) *
                  ∑' m : Fin (k₀ + 1) → ℕ,
                    q ^ (∑ i : Fin (k₀ + 1), ((m i) ^ 2 + (r i) ^ 2 - m i * r i)) *
                      (TauCeti.qPochhammer q q (m 0))⁻¹ *
                      (TauCeti.qPochhammer q q (m (Fin.last k₀) + r (Fin.last k₀)))⁻¹ *
                      ∏ i : Fin k₀, QAnalogue.qBinom q (m i.castSucc) (m i.succ)) by
            congr 1
            rw [← tsum_mul_left]
            refine tsum_congr fun m ↦ ?_
            dsimp only [a2InfTerm]
            rw [A2Rational.qBinomChain_def q m]
            norm_num
            ring]
          ring
        rw [hlhs, hwar, ← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [warnaarA2PlusTerm_def, A2Rational.qBinomChain_def]
        have hq_eq :
            (∑ i : Fin (k₀ + 1), ((m i) ^ 2 + (r i) ^ 2 - m i * r i)) =
              ∑ i : Fin (k₀ + 1), ((r i) ^ 2 + (m i) ^ 2 - r i * m i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [add_comm ((m i) ^ 2), mul_comm (m i)]
        rw [hq_eq]
        ring
      · have h0a : ∀ m : Fin (k₀ + 1) → ℕ, a2InfTerm q 1 m r = 0 := fun m ↦ by
          dsimp only [a2InfTerm]
          rw [A2Rational.qBinomChain_eq_zero_of_not_antitone q hr, mul_zero]
        simp_rw [h0a, warnaarA2PlusTerm_of_not_antitone q hr, tsum_zero, mul_zero]
    simp_rw [hstep] at hlim
    rw [hlim]
    ring

/-- Warnaar's positive $\mathrm{A}_2$ Andrews--Gordon identity ($k = k_0 + 1 \ge 1$, modulus
$3 k_0 + 7$) in joint product `tsum` form for all $\lVert q \rVert < 1$. -/
theorem tsum_warnaarA2Plus_prod {q : ℂ} (hq : ‖q‖ < 1) (k₀ : ℕ) :
    (∑' p : (Fin (k₀ + 1) → ℕ) × (Fin (k₀ + 1) → ℕ), warnaarA2PlusTerm q p.1 p.2) =
      (TauCeti.qPochhammerInf (q ^ (3 * k₀ + 7)) (q ^ (3 * k₀ + 7))) ^ 2 /
          (TauCeti.qPochhammerInf q q) ^ 2 *
        TauCeti.qTheta (q ^ (3 * k₀ + 7)) (q ^ (k₀ + 2)) *
        TauCeti.qTheta (q ^ (3 * k₀ + 7)) (q ^ (k₀ + 2)) *
        TauCeti.qTheta (q ^ (3 * k₀ + 7)) (q ^ (k₀ + 3)) := by
  rw [(summable_norm_warnaarA2PlusTerm_prod hq k₀).of_norm.tsum_prod, tsum_warnaarA2Plus hq k₀]

/-- Warnaar's positive $\mathrm{A}_2$ Andrews--Gordon identity indexed on `Fin k → ℕ` for any
`1 ≤ k` (modulus $3 k + 4$, iterated `tsum` form). -/
theorem tsum_warnaarA2PlusOfPos {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' r : Fin k → ℕ, ∑' m : Fin k → ℕ, warnaarA2PlusTermOfPos q hk r m) =
      (TauCeti.qPochhammerInf (q ^ (3 * k + 4)) (q ^ (3 * k + 4))) ^ 2 /
          (TauCeti.qPochhammerInf q q) ^ 2 *
        TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 1)) *
        TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 1)) *
        TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 2)) := by
  obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℕ, k = k₀ + 1 := ⟨k - 1, by omega⟩
  simp only [warnaarA2PlusTermOfPos_succ, show 3 * (k₀ + 1) + 4 = 3 * k₀ + 7 by omega,
    show k₀ + 1 + 1 = k₀ + 2 by omega, show k₀ + 1 + 2 = k₀ + 3 by omega]
  exact tsum_warnaarA2Plus hq k₀

/-- Warnaar's positive $\mathrm{A}_2$ Andrews--Gordon identity indexed on `Fin k → ℕ` for any
`1 ≤ k` (modulus $3 k + 4$, joint product `tsum` form). -/
theorem tsum_warnaarA2PlusOfPos_prod {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' p : (Fin k → ℕ) × (Fin k → ℕ), warnaarA2PlusTermOfPos q hk p.1 p.2) =
      (TauCeti.qPochhammerInf (q ^ (3 * k + 4)) (q ^ (3 * k + 4))) ^ 2 /
          (TauCeti.qPochhammerInf q q) ^ 2 *
        TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 1)) *
        TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 1)) *
        TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 2)) := by
  obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℕ, k = k₀ + 1 := ⟨k - 1, by omega⟩
  simp only [warnaarA2PlusTermOfPos_succ, show 3 * (k₀ + 1) + 4 = 3 * k₀ + 7 by omega,
    show k₀ + 1 + 1 = k₀ + 2 by omega, show k₀ + 1 + 2 = k₀ + 3 by omega]
  exact tsum_warnaarA2Plus_prod hq k₀

end PlusIdentity

/-! ### Part 4: Warnaar's Negative $\mathrm{A}_2$ Andrews--Gordon Identity ($k \ge 2$) -/

section MinusIdentity

/-- Joint absolute summability of `warnaarA2MinusTerm q` over
`(Fin (k₀ + 2) → ℕ) × (Fin (k₀ + 1) → ℕ)` for all $\lVert q \rVert < 1$. -/
theorem summable_norm_warnaarA2MinusTerm_prod {q : ℂ} (hq : ‖q‖ < 1) (k₀ : ℕ) :
    Summable fun p : (Fin (k₀ + 2) → ℕ) × (Fin (k₀ + 1) → ℕ) ↦
      ‖warnaarA2MinusTerm q p.1 p.2‖ := by
  obtain ⟨C, B, hCpos, hBpos, hC, hB⟩ := WarnaarSums.exists_qPoch_qBinom_bounds hq
  set r₀ : ℝ := max ‖q‖ (1 / 2)
  have hr0 : 0 ≤ r₀ := le_trans (by norm_num) (le_max_right _ _)
  have hr1 : r₀ < 1 := max_lt hq (by norm_num)
  have hgeom := (summable_prod_geom hr0 hr1 (k₀ + 2) (k₀ + 1)).mul_left
    (((r₀⁻¹) ^ (k₀ + 2)) * C * B * B ^ (k₀ + 1) * B ^ k₀)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [warnaarA2MinusTerm_def, norm_mul, norm_mul, norm_mul, norm_mul]
  have hS : (∑ i : Fin (k₀ + 2), p.1 i) + ∑ i : Fin (k₀ + 1), p.2 i ≤
      ((p.1 (Fin.last (k₀ + 1))) ^ 2 +
        ∑ i : Fin (k₀ + 1), ((p.1 i.castSucc) ^ 2 + (p.2 i) ^ 2 - p.1 i.castSucc * p.2 i)) +
        (k₀ + 2) := by
    rw [Fin.sum_univ_castSucc (n := k₀ + 1)]
    have hsum : ∑ i : Fin (k₀ + 1), (p.1 i.castSucc + p.2 i) ≤
        ∑ i : Fin (k₀ + 1),
          ((p.1 i.castSucc) ^ 2 + (p.2 i) ^ 2 - p.1 i.castSucc * p.2 i + 1) :=
      Finset.sum_le_sum fun i _ ↦ add_le_quad_succ (p.1 i.castSucc) (p.2 i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    have hlast : p.1 (Fin.last (k₀ + 1)) ≤ (p.1 (Fin.last (k₀ + 1))) ^ 2 + 1 := by
      nlinarith
    omega
  have hpow := norm_pow_le_geom hq hS
  have hp1 : ‖∏ i : Fin (k₀ + 1), QAnalogue.qBinom q (p.1 i.castSucc) (p.1 i.succ)‖ ≤
      B ^ (k₀ + 1) := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hB _ _).trans_eq (by simp)
  have hp2 : ‖∏ i : Fin k₀,
      QAnalogue.qBinom q
        (p.1 i.castSucc.castSucc - p.1 i.succ.castSucc + p.2 i.succ) (p.2 i.castSucc)‖ ≤
      B ^ k₀ := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hB _ _).trans_eq (by simp)
  have h1 := mul_le_mul hpow (hC (p.1 0)) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul h1 hp1 (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul h2
    (hB (p.1 (Fin.last k₀).castSucc + p.1 (Fin.last (k₀ + 1))) (p.2 (Fin.last k₀)))
    (norm_nonneg _) (by positivity)
  have h4 := mul_le_mul h3 hp2 (norm_nonneg _) (by positivity)
  exact h4.trans_eq (by dsimp only [r₀]; ring)

/-- Inner absolute summability of `warnaarA2MinusTerm q r` in `m` for fixed `r` and
$\lVert q \rVert < 1$. -/
theorem summable_norm_warnaarA2MinusTerm_right {q : ℂ} (hq : ‖q‖ < 1) {k₀ : ℕ}
    (r : Fin (k₀ + 2) → ℕ) :
    Summable fun m : Fin (k₀ + 1) → ℕ ↦ ‖warnaarA2MinusTerm q r m‖ :=
  ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp
    (summable_norm_warnaarA2MinusTerm_prod hq k₀)).1 r

/-- Warnaar's negative $\mathrm{A}_2$ Andrews--Gordon identity ($k = k_0 + 2 \ge 2$, modulus
$3 k_0 + 8 = 3 k + 2$) in iterated `tsum` form for all $\lVert q \rVert < 1$. -/
theorem tsum_warnaarA2Minus {q : ℂ} (hq : ‖q‖ < 1) (k₀ : ℕ) :
    (∑' r : Fin (k₀ + 2) → ℕ, ∑' m : Fin (k₀ + 1) → ℕ, warnaarA2MinusTerm q r m) =
      (TauCeti.qPochhammerInf (q ^ (3 * k₀ + 8)) (q ^ (3 * k₀ + 8))) ^ 2 /
          (TauCeti.qPochhammerInf q q) ^ 2 *
        TauCeti.qTheta (q ^ (3 * k₀ + 8)) (q ^ (k₀ + 2)) *
        TauCeti.qTheta (q ^ (3 * k₀ + 8)) (q ^ (k₀ + 3)) *
        TauCeti.qTheta (q ^ (3 * k₀ + 8)) (q ^ (k₀ + 3)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hvan : ∀ (r : Fin (k₀ + 2) → ℕ) (m : Fin (k₀ + 1) → ℕ), (r ≠ 0 ∨ m ≠ 0) →
        warnaarA2MinusTerm (0 : ℂ) r m = 0 := fun r m hne ↦ by
      have hpos :
          0 < (r (Fin.last (k₀ + 1))) ^ 2 +
            ∑ j : Fin (k₀ + 1), ((r j.castSucc) ^ 2 + (m j) ^ 2 - r j.castSucc * m j) := by
        by_cases hlast : r (Fin.last (k₀ + 1)) = 0
        · have ⟨i, hi⟩ : ∃ i : Fin (k₀ + 1), r i.castSucc ≠ 0 ∨ m i ≠ 0 := by
            by_contra hall
            push Not at hall
            have hr0 : r = 0 := funext fun x ↦ Fin.lastCases hlast (fun j ↦ (hall j).1) x
            have hm0 : m = 0 := funext fun j ↦ (hall j).2
            exact hne.elim (fun h ↦ h hr0) (fun h ↦ h hm0)
          have hqpos := lt_of_lt_of_le (nat_quad_pos_of_ne_zero hi)
            (Finset.single_le_sum
              (f := fun j : Fin (k₀ + 1) ↦ (r j.castSucc) ^ 2 + (m j) ^ 2 - r j.castSucc * m j)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
          omega
        · have hlpos : 0 < (r (Fin.last (k₀ + 1))) ^ 2 := by positivity
          omega
      rw [warnaarA2MinusTerm_def, zero_pow hpos.ne']
      simp
    have hθ0 : TauCeti.qTheta (0 : ℂ) 0 = 1 := by
      rw [TauCeti.qTheta_eq_qPochhammerInf_mul (by norm_num : ‖(0 : ℂ)‖ < 1) 0, zero_mul,
        TauCeti.qPochhammerInf_zero_left, mul_one]
    rw [tsum_eq_single 0 fun r hr ↦
      (tsum_congr fun m ↦ hvan r m (Or.inl hr)).trans tsum_zero]
    rw [tsum_eq_single 0 fun m hm ↦ hvan 0 m (Or.inr hm), warnaarA2MinusTerm_zero,
      zero_pow (by positivity), zero_pow (by positivity), zero_pow (by positivity),
      TauCeti.qPochhammerInf_zero_left, hθ0]
    norm_num
  · have hlim := tsum_a2InfTerm_eq_gk_limit hq0 hq (k₀ + 1) (ε := -1) (c₀ := k₀ + 1) (Or.inl rfl)
      (by push_cast; ring)
    have hexp : (k₀ + 1) + (k₀ + 1 + 1) + (k₀ + 1 + 1) + 3 = 3 * k₀ + 8 := by omega
    rw [hexp] at hlim
    have hstep : ∀ r : Fin (k₀ + 2) → ℕ,
        TauCeti.qPochhammerInf q q * (∑' m : Fin (k₀ + 2) → ℕ, a2InfTerm q (-1) m r) =
          ∑' m : Fin (k₀ + 1) → ℕ, warnaarA2MinusTerm q r m := fun r ↦ by
      by_cases hr : Antitone r
      · have hwar := WarnaarSums.warnaar_lemma_neg hq 0 r hr
        simp only [zero_mul, add_zero] at hwar
        have hlhs :
            TauCeti.qPochhammerInf q q * (∑' m : Fin (k₀ + 2) → ℕ, a2InfTerm q (-1) m r) =
              (TauCeti.qPochhammer q q (r 0))⁻¹ * A2Rational.qBinomChain q r *
                (TauCeti.qPochhammerInf q q *
                  ∑' m : Fin (k₀ + 2) → ℕ,
                    q ^ (2 * m (Fin.last (k₀ + 1)) * r (Fin.last (k₀ + 1)) +
                          ∑ i : Fin (k₀ + 2), ((m i) ^ 2 + (r i) ^ 2 - m i * r i)) *
                      (TauCeti.qPochhammer q q (m 0))⁻¹ *
                      (TauCeti.qPochhammer q q
                        (m (Fin.last (k₀ + 1)) + r (Fin.last (k₀ + 1))))⁻¹ *
                      ∏ i : Fin (k₀ + 1), QAnalogue.qBinom q (m i.castSucc) (m i.succ)) := by
          rw [show TauCeti.qPochhammerInf q q * (∑' m : Fin (k₀ + 2) → ℕ, a2InfTerm q (-1) m r) =
              TauCeti.qPochhammerInf q q *
                (((TauCeti.qPochhammer q q (r 0))⁻¹ * A2Rational.qBinomChain q r) *
                  ∑' m : Fin (k₀ + 2) → ℕ,
                    q ^ (2 * m (Fin.last (k₀ + 1)) * r (Fin.last (k₀ + 1)) +
                          ∑ i : Fin (k₀ + 2), ((m i) ^ 2 + (r i) ^ 2 - m i * r i)) *
                      (TauCeti.qPochhammer q q (m 0))⁻¹ *
                      (TauCeti.qPochhammer q q
                        (m (Fin.last (k₀ + 1)) + r (Fin.last (k₀ + 1))))⁻¹ *
                      ∏ i : Fin (k₀ + 1), QAnalogue.qBinom q (m i.castSucc) (m i.succ)) by
            congr 1
            rw [← tsum_mul_left]
            refine tsum_congr fun m ↦ ?_
            dsimp only [a2InfTerm]
            rw [A2Rational.qBinomChain_def q m, show ((-1 : ℤ) * (-1 - 1)).toNat = 2 by decide]
            ring]
          ring
        rw [hlhs, hwar, ← mul_assoc, ← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [warnaarA2MinusTerm_def, A2Rational.qBinomChain_def, pow_add]
        have hq_eq :
            (∑ i : Fin (k₀ + 1),
                ((m i) ^ 2 + (r i.castSucc) ^ 2 - m i * r i.castSucc)) =
              ∑ i : Fin (k₀ + 1),
                ((r i.castSucc) ^ 2 + (m i) ^ 2 - r i.castSucc * m i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [add_comm ((m i) ^ 2), mul_comm (m i)]
        rw [hq_eq]
        ring
      · have h0a : ∀ m : Fin (k₀ + 2) → ℕ, a2InfTerm q (-1) m r = 0 := fun m ↦ by
          dsimp only [a2InfTerm]
          rw [A2Rational.qBinomChain_eq_zero_of_not_antitone q hr, mul_zero]
        simp_rw [h0a, warnaarA2MinusTerm_of_not_antitone q hr, tsum_zero, mul_zero]
    simp_rw [hstep] at hlim
    exact hlim

/-- Warnaar's negative $\mathrm{A}_2$ Andrews--Gordon identity ($k = k_0 + 2 \ge 2$, modulus
$3 k_0 + 8$) in joint product `tsum` form for all $\lVert q \rVert < 1$. -/
theorem tsum_warnaarA2Minus_prod {q : ℂ} (hq : ‖q‖ < 1) (k₀ : ℕ) :
    (∑' p : (Fin (k₀ + 2) → ℕ) × (Fin (k₀ + 1) → ℕ), warnaarA2MinusTerm q p.1 p.2) =
      (TauCeti.qPochhammerInf (q ^ (3 * k₀ + 8)) (q ^ (3 * k₀ + 8))) ^ 2 /
          (TauCeti.qPochhammerInf q q) ^ 2 *
        TauCeti.qTheta (q ^ (3 * k₀ + 8)) (q ^ (k₀ + 2)) *
        TauCeti.qTheta (q ^ (3 * k₀ + 8)) (q ^ (k₀ + 3)) *
        TauCeti.qTheta (q ^ (3 * k₀ + 8)) (q ^ (k₀ + 3)) := by
  rw [(summable_norm_warnaarA2MinusTerm_prod hq k₀).of_norm.tsum_prod, tsum_warnaarA2Minus hq k₀]

/-- Warnaar's negative $\mathrm{A}_2$ Andrews--Gordon identity indexed on `Fin k → ℕ` and
`Fin (k - 1) → ℕ` for any `2 ≤ k` (modulus $3 k + 2$, iterated `tsum` form). -/
theorem tsum_warnaarA2MinusOfGeTwo {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 2 ≤ k) :
    (∑' r : Fin k → ℕ, ∑' m : Fin (k - 1) → ℕ, warnaarA2MinusTermOfGeTwo q hk r m) =
      (TauCeti.qPochhammerInf (q ^ (3 * k + 2)) (q ^ (3 * k + 2))) ^ 2 /
          (TauCeti.qPochhammerInf q q) ^ 2 *
        TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ k) *
        TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ (k + 1)) *
        TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ (k + 1)) := by
  obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℕ, k = k₀ + 2 := ⟨k - 2, by omega⟩
  simp only [warnaarA2MinusTermOfGeTwo_add_two, show 3 * (k₀ + 2) + 2 = 3 * k₀ + 8 by omega,
    show k₀ + 2 + 1 = k₀ + 3 by omega]
  exact tsum_warnaarA2Minus hq k₀

/-- Warnaar's negative $\mathrm{A}_2$ Andrews--Gordon identity indexed on `Fin k → ℕ` and
`Fin (k - 1) → ℕ` for any `2 ≤ k` (modulus $3 k + 2$, joint product `tsum` form). -/
theorem tsum_warnaarA2MinusOfGeTwo_prod {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 2 ≤ k) :
    (∑' p : (Fin k → ℕ) × (Fin (k - 1) → ℕ), warnaarA2MinusTermOfGeTwo q hk p.1 p.2) =
      (TauCeti.qPochhammerInf (q ^ (3 * k + 2)) (q ^ (3 * k + 2))) ^ 2 /
          (TauCeti.qPochhammerInf q q) ^ 2 *
        TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ k) *
        TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ (k + 1)) *
        TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ (k + 1)) := by
  obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℕ, k = k₀ + 2 := ⟨k - 2, by omega⟩
  simp only [warnaarA2MinusTermOfGeTwo_add_two, show 3 * (k₀ + 2) + 2 = 3 * k₀ + 8 by omega,
    show k₀ + 2 + 1 = k₀ + 3 by omega]
  exact tsum_warnaarA2Minus_prod hq k₀

end MinusIdentity

/-! ### Part 5: Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma qTheta_ne_zero_of_lt {Q w : ℂ} (hQ : ‖Q‖ < 1) (hw : ‖w‖ < 1) (hQw : ‖Q * w⁻¹‖ < 1) :
    TauCeti.qTheta Q w ≠ 0 := by
  rw [TauCeti.qTheta_eq_qPochhammerInf_mul hQ w]
  exact mul_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hw)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQw)

/-- Concrete non-vacuity witness for `tsum_warnaarA2Plus` at $q = 1 / 2 \in \mathbb{C}$ and
$k_0 = 0$ ($k = 1$, modulus $7$), together with verified nonvanishing of the sum. -/
theorem tsum_warnaarA2Plus_witness :
    (∑' r : Fin 1 → ℕ, ∑' m : Fin 1 → ℕ, warnaarA2PlusTerm (1 / 2 : ℂ) r m) =
      (TauCeti.qPochhammerInf (1 / 128 : ℂ) (1 / 128)) ^ 2 /
          (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2)) ^ 2 *
        TauCeti.qTheta (1 / 128 : ℂ) (1 / 4) *
        TauCeti.qTheta (1 / 128 : ℂ) (1 / 4) *
        TauCeti.qTheta (1 / 128 : ℂ) (1 / 8) ∧
    (∑' r : Fin 1 → ℕ, ∑' m : Fin 1 → ℕ, warnaarA2PlusTerm (1 / 2 : ℂ) r m) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hQ : ‖(1 / 128 : ℂ)‖ < 1 := by norm_num
  have heq := tsum_warnaarA2Plus hq 0
  norm_num at heq
  refine ⟨heq, heq ▸ ?_⟩
  have hnum : (TauCeti.qPochhammerInf (1 / 128 : ℂ) (1 / 128)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ)
  have hden : (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have hθ4 : TauCeti.qTheta (1 / 128 : ℂ) (1 / 4) ≠ 0 :=
    qTheta_ne_zero_of_lt hQ (by norm_num) (by norm_num)
  have hθ8 : TauCeti.qTheta (1 / 128 : ℂ) (1 / 8) ≠ 0 :=
    qTheta_ne_zero_of_lt hQ (by norm_num) (by norm_num)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hnum hden) hθ4) hθ4) hθ8

/-- Concrete non-vacuity witness for `tsum_warnaarA2Minus` at $q = 1 / 2 \in \mathbb{C}$ and
$k_0 = 0$ ($k = 2$, modulus $8$), together with verified nonvanishing of the sum. -/
theorem tsum_warnaarA2Minus_witness :
    (∑' r : Fin 2 → ℕ, ∑' m : Fin 1 → ℕ, warnaarA2MinusTerm (1 / 2 : ℂ) r m) =
      (TauCeti.qPochhammerInf (1 / 256 : ℂ) (1 / 256)) ^ 2 /
          (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2)) ^ 2 *
        TauCeti.qTheta (1 / 256 : ℂ) (1 / 4) *
        TauCeti.qTheta (1 / 256 : ℂ) (1 / 8) *
        TauCeti.qTheta (1 / 256 : ℂ) (1 / 8) ∧
    (∑' r : Fin 2 → ℕ, ∑' m : Fin 1 → ℕ, warnaarA2MinusTerm (1 / 2 : ℂ) r m) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hQ : ‖(1 / 256 : ℂ)‖ < 1 := by norm_num
  have heq := tsum_warnaarA2Minus hq 0
  norm_num at heq
  refine ⟨heq, heq ▸ ?_⟩
  have hnum : (TauCeti.qPochhammerInf (1 / 256 : ℂ) (1 / 256)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ)
  have hden : (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have hθ4 : TauCeti.qTheta (1 / 256 : ℂ) (1 / 4) ≠ 0 :=
    qTheta_ne_zero_of_lt hQ (by norm_num) (by norm_num)
  have hθ8 : TauCeti.qTheta (1 / 256 : ℂ) (1 / 8) ≠ 0 :=
    qTheta_ne_zero_of_lt hQ (by norm_num) (by norm_num)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hnum hden) hθ4) hθ8) hθ8

end Witnesses

end QSeries
