module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.RepresentationTheory.Character.GroupFourier
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Diaconis–Shahshahani Random Transpositions Walk on the Symmetric Group

This module formalizes the random transpositions walk on $\mathfrak{S}_n = \mathrm{Equiv.Perm}
(\mathrm{Fin}\,n)$ and proves the Diaconis–Shahshahani (1981) quantitative mixing upper bound
(the complementary fixed-point lower bound and Aldous–Diaconis cut-off at $t_n = \frac{1}{2} n
\log n$ live in `PaperLib.RepresentationTheory.SymmetricGroup.RandomTranspositionsCutoff`):

1. **Random-transpositions driving distribution**: `TauCeti.randomTranspositionDist` ($\nu_n(1) =
   1 / n$, $\nu_n(\tau) = 2 / n^2$ for every transposition $\tau$, and $0$ otherwise), probability
   distribution property, symmetry, and conjugation invariance (reusing convolution-power
   monotonicity `ProbabilityTheory.tvDistVec_groupConvPow_antitone` from
   `PaperLib.Probability.MarkovChain.GroupWalkMixing`).
2. **Exact character-ratio and central Plancherel upper bound**: connection between the complex
   Specht modules `TauCeti.spechtModuleℂ` and `TauCeti.diaconis_shahshahani_upper_bound_central`,
   yielding
   $$4\,\|\nu_n^{\star k} - U_{\mathfrak{S}_n}\|_{\mathrm{TV}}^2 \le
   \sum_{\lambda \neq (n)} (f^\lambda)^2\,\theta(\lambda)^{2k}.$$
3. **Diaconis–Shahshahani (1981) quantitative upper bound**: conjugate symmetry
   $\theta(\lambda^{\mathsf{T}}) = 2 / n - \theta(\lambda)$, hook-length fixed-first-row bound
   $\sum_{\lambda_1 = m} (f^\lambda)^2 \le \binom{n}{m}^2 (n - m)!$, quadratic content bound, and
   the universal-constant bound $\|\nu_n^{\star k} - U_{\mathfrak{S}_n}\|_{\mathrm{TV}} \le
   a\,e^{-2c}$ for $k \ge \frac{1}{2} n \log n + c n$ ($c > 0$).
4. **Concrete witnesses**: explicit evaluations of `randomTranspositionDist` on $\mathfrak{S}_2$
   and $\mathfrak{S}_3$.

## Main declarations

- `TauCeti.randomTranspositionDist`, `TauCeti.isProbDist_randomTranspositionDist`,
  `TauCeti.randomTranspositionDist_inv`, `TauCeti.randomTranspositionDist_conj`.
- `TauCeti.sum_randomTranspositionDist_mul_spechtChar`,
  `TauCeti.diaconis_shahshahani_randomTranspositions_plancherel`.
- `TauCeti.randomTranspositionMultiplier_conjugate`,
  `TauCeti.randomTranspositionMultiplier_le_rowLen_div`,
  `TauCeti.randomTranspositionMultiplier_abs_le`,
  `TauCeti.randomTranspositionMultiplier_abs_le_one_sub_two_div`,
  `TauCeti.diaconis_shahshahani_upper_bound_randomTranspositions`.
- `TauCeti.randomTranspositionDist_two_witness`, `TauCeti.randomTranspositionDist_three_witness`.
-/

@[expose] public section

open Filter ProbabilityTheory
open scoped BigOperators Nat Topology

/-! ### 1. Random-Transpositions Distribution on $\mathfrak{S}_n$ -/

namespace TauCeti

/-- The **random-transpositions driving distribution** $\nu_n$ on $\mathfrak{S}_n$:
$\nu_n(1) = 1 / n$, $\nu_n(\tau) = 2 / n^2$ for every transposition $\tau \in \mathfrak{S}_n$, and
$\nu_n(\sigma) = 0$ otherwise. -/
@[nolint unusedArguments]
noncomputable def randomTranspositionDist (n : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n)) : ℝ :=
  if σ = 1 then 1 / (n : ℝ) else if σ.cycleType = {2} then 2 / (n : ℝ) ^ 2 else 0

/-- Unfolding formula for `TauCeti.randomTranspositionDist`. -/
theorem randomTranspositionDist_def (n : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n)) :
    randomTranspositionDist n σ =
      if σ = 1 then 1 / (n : ℝ) else if σ.cycleType = {2} then 2 / (n : ℝ) ^ 2 else 0 := rfl

/-- Evaluation of `TauCeti.randomTranspositionDist` at the identity permutation. -/
@[simp, grind =]
theorem randomTranspositionDist_one (n : ℕ) [NeZero n] :
    randomTranspositionDist n (1 : Equiv.Perm (Fin n)) = 1 / (n : ℝ) := by
  simp [randomTranspositionDist_def]

/-- Evaluation of `TauCeti.randomTranspositionDist` at a transposition `(i j)` with `i ≠ j`. -/
@[simp, grind =]
theorem randomTranspositionDist_swap {n : ℕ} [NeZero n] {i j : Fin n} (hij : i ≠ j) :
    randomTranspositionDist n (Equiv.swap i j) = 2 / (n : ℝ) ^ 2 := by
  have hne1 : Equiv.swap i j ≠ 1 := fun h ↦ hij (Equiv.swap_eq_refl_iff.mp h)
  have hct : (Equiv.swap i j).cycleType = {2} :=
    Equiv.Perm.isSwap_iff_cycleType.mp ⟨i, j, hij, rfl⟩
  rw [randomTranspositionDist_def, ite_eq_right hne1, ite_eq_left hct]

/-- Evaluation of `TauCeti.randomTranspositionDist` at any permutation satisfying `IsSwap`. -/
theorem randomTranspositionDist_of_isSwap {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)}
    (hσ : σ.IsSwap) : randomTranspositionDist n σ = 2 / (n : ℝ) ^ 2 := by
  rcases hσ with ⟨i, j, hij, rfl⟩; exact randomTranspositionDist_swap hij

/-- Evaluation of `TauCeti.randomTranspositionDist` outside `{1}` and transpositions. -/
theorem randomTranspositionDist_eq_zero {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)}
    (h1 : σ ≠ 1) (hsw : ¬ σ.IsSwap) : randomTranspositionDist n σ = 0 := by
  rw [randomTranspositionDist_def, ite_eq_right h1,
    ite_eq_right (fun h ↦ hsw (Equiv.Perm.isSwap_iff_cycleType.mpr h))]

/-- `TauCeti.randomTranspositionDist` is everywhere nonnegative. -/
theorem randomTranspositionDist_nonneg {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    0 ≤ randomTranspositionDist n σ := by
  rw [randomTranspositionDist_def]; split_ifs <;> positivity

private lemma ne_one_of_isSwap {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} (hσ : σ.IsSwap) :
    σ ≠ 1 := by
  rcases hσ with ⟨i, j, hij, rfl⟩; exact fun h ↦ hij (Equiv.swap_eq_refl_iff.mp h)

/-- Support characterization of `TauCeti.randomTranspositionDist`. -/
theorem randomTranspositionDist_ne_zero_iff {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)} :
    randomTranspositionDist n σ ≠ 0 ↔ σ = 1 ∨ σ.IsSwap := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [randomTranspositionDist_def, Equiv.Perm.isSwap_iff_cycleType]
  by_cases h1 : σ = 1
  · simp [h1, hn]
  · by_cases hct : σ.cycleType = {2} <;> simp [h1, hct, hn]

private lemma sum_isSwap_eq_sum_transpositionPairs {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Equiv.Perm (Fin n) → M) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.cycleType = {2}), f σ =
      ∑ p ∈ Equiv.Perm.transpositionPairs n, f (Equiv.swap p.1 p.2) := by
  refine (Finset.sum_bij (fun p _ ↦ Equiv.swap p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.isSwap_iff_cycleType.mp
      ⟨p.1, p.2, (Equiv.Perm.mem_transpositionPairs_iff.mp hp).ne, rfl⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Equiv.Perm.mem_transpositionPairs_iff.mp hp₁
    have h2 := Equiv.Perm.mem_transpositionPairs_iff.mp hp₂
    have hsupp : ({p₁.1, p₁.2} : Finset (Fin n)) = {p₂.1, p₂.2} := by
      rw [← Equiv.Perm.supportFinset_swap h1.ne, heq, Equiv.Perm.supportFinset_swap h2.ne]
    have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := hsupp ▸ by simp
    have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := hsupp ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
    · exact absurd (h11.trans h21.symm) h1.ne
    · exact Prod.ext h11 h22
    · exact absurd (lt_trans (h12 ▸ h1) (h21 ▸ h2)) (lt_irrefl _)
    · exact absurd (h12.trans h22.symm) h1.ne
  · intro σ hσ
    rcases Equiv.Perm.isSwap_iff_cycleType.mpr (Finset.mem_filter.mp hσ).2 with ⟨i, j, hij, rfl⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨(i, j), Equiv.Perm.mem_transpositionPairs_iff.mpr hlt, rfl⟩
    · exact ⟨(j, i), Equiv.Perm.mem_transpositionPairs_iff.mpr hgt, Equiv.swap_comm j i⟩

private lemma sum_randomTranspositionDist_mul {R : Type*} [Field R] [CharZero R]
    {n : ℕ} [NeZero n] (f : Equiv.Perm (Fin n) → R) :
    ∑ σ : Equiv.Perm (Fin n),
        (if σ = 1 then (1 : R) / (n : R)
          else if σ.cycleType = {2} then (2 : R) / (n : R) ^ 2 else 0) * f σ =
      ((1 : R) / (n : R) ^ 2) * ∑ p : Fin n × Fin n, f (Equiv.swap p.1 p.2) := by
  have hn : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let S_sw : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ ↦ σ.cycleType = {2}
  have hlhs : ∑ σ : Equiv.Perm (Fin n),
        (if σ = 1 then (1 : R) / (n : R)
          else if σ.cycleType = {2} then (2 : R) / (n : R) ^ 2 else 0) * f σ =
      ((1 : R) / (n : R)) * f 1 +
        ((2 : R) / (n : R) ^ 2) *
          ∑ p ∈ Equiv.Perm.transpositionPairs n, f (Equiv.swap p.1 p.2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n))), ite_eq_left rfl]
    congr 1
    rw [← sum_isSwap_eq_sum_transpositionPairs, Finset.mul_sum,
      ← Finset.sum_subset (s₁ := S_sw) (s₂ := Finset.univ.erase 1)
        (fun σ hσ ↦ Finset.mem_erase.mpr
          ⟨ne_one_of_isSwap (Equiv.Perm.isSwap_iff_cycleType.mpr (Finset.mem_filter.mp hσ).2),
           Finset.mem_univ σ⟩)]
    · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have hct := (Finset.mem_filter.mp hσ).2
      rw [ite_eq_right (ne_one_of_isSwap (Equiv.Perm.isSwap_iff_cycleType.mpr hct)),
        ite_eq_left hct]
    · intro σ hσ hnot
      rw [ite_eq_right (Finset.mem_erase.mp hσ).1,
        ite_eq_right (fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, h⟩)), zero_mul]
  have hrhs_split : ∑ p : Fin n × Fin n, f (Equiv.swap p.1 p.2) =
      (n : R) * f 1 + 2 * ∑ p ∈ Equiv.Perm.transpositionPairs n, f (Equiv.swap p.1 p.2) := by
    let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
    let L : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
    let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
    have hunion : (Finset.univ : Finset (Fin n × Fin n)) = D ∪ (L ∪ U) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, D, L, U]
      rcases lt_trichotomy i j with h | h | h <;> simp [h]
    have hD : ∑ p ∈ D, f (Equiv.swap p.1 p.2) = (n : R) * f 1 := by
      have hbij : ∑ p ∈ D, f (Equiv.swap p.1 p.2) = ∑ _ : Fin n, f 1 :=
        Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
            ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
          (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2, Equiv.swap_self]; rfl)
      rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hU : ∑ p ∈ U, f (Equiv.swap p.1 p.2) = ∑ p ∈ L, f (Equiv.swap p.1 p.2) :=
      Finset.sum_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hq).2⟩, rfl⟩)
        (fun p _ ↦ by rw [Equiv.swap_comm])
    have hL : L = Equiv.Perm.transpositionPairs n := by
      ext p; simp [L, Equiv.Perm.mem_transpositionPairs_iff]
    rw [hunion, Finset.sum_union (Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.ne h1,
         Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.ne' h1⟩),
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2),
      hD, hU, ← two_mul]
    rw [← hL]
  rw [hlhs, hrhs_split]; field_simp [hn]

/-- Real-valued average-over-swaps identity for `TauCeti.randomTranspositionDist`:
$\sum_{\sigma \in \mathfrak{S}_n} \nu_n(\sigma)\,f(\sigma) =
n^{-2} \sum_{(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n} f((i\, j))$. -/
theorem sum_randomTranspositionDist_mul_real {n : ℕ} [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), randomTranspositionDist n σ * f σ =
      (1 / (n : ℝ) ^ 2) * ∑ p : Fin n × Fin n, f (Equiv.swap p.1 p.2) :=
  sum_randomTranspositionDist_mul (R := ℝ) f

/-- `TauCeti.randomTranspositionDist n` is a probability distribution on $\mathfrak{S}_n$. -/
theorem isProbDist_randomTranspositionDist (n : ℕ) [NeZero n] :
    IsProbDist (randomTranspositionDist n) := by
  rw [isProbDist_iff]
  refine ⟨randomTranspositionDist_nonneg, ?_⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h := sum_randomTranspositionDist_mul_real (n := n) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] at h
  rw [h]; field_simp [hn]

/-- `TauCeti.randomTranspositionDist` is symmetric: $\nu_n(\sigma^{-1}) = \nu_n(\sigma)$. -/
@[simp, grind =]
theorem randomTranspositionDist_inv {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    randomTranspositionDist n σ⁻¹ = randomTranspositionDist n σ := by
  simp only [randomTranspositionDist_def, inv_eq_one, Equiv.Perm.cycleType_inv]

/-- `TauCeti.randomTranspositionDist` is conjugation-invariant (a class function on
$\mathfrak{S}_n$). -/
theorem randomTranspositionDist_conj {n : ℕ} [NeZero n] (σ τ : Equiv.Perm (Fin n)) :
    randomTranspositionDist n (τ * σ * τ⁻¹) = randomTranspositionDist n σ := by
  have h1 : τ * σ * τ⁻¹ = 1 ↔ σ = 1 :=
    ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun g ↦ τ⁻¹ * g * τ) h, fun h ↦ by simp [h]⟩
  simp only [randomTranspositionDist_def, h1, Equiv.Perm.cycleType_conj]

/-! ### 2. Exact Fourier Multipliers and Central Plancherel Bound on $\mathfrak{S}_n$ -/

/-- Exact character-ratio evaluation for `TauCeti.randomTranspositionDist`: for $n \ge 2$ and
every partition $\lambda \vdash n$,
$$(\dim_{\mathbb{C}} S^\lambda_{\mathbb{C}})^{-1}
\sum_{\sigma \in \mathfrak{S}_n} \nu_n(\sigma)\,\chi^\lambda(\sigma) = \theta(\lambda).$$ -/
theorem sum_randomTranspositionDist_mul_spechtChar {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition) :
    have : NeZero n := ⟨by omega⟩
    (∑ σ : Equiv.Perm (Fin n),
        (randomTranspositionDist n σ : ℂ) * (spechtModuleℂ lam).character σ) /
        (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) =
      (randomTranspositionMultiplier lam : ℂ) := by
  intro
  let u : Fin n := ⟨0, by omega⟩; let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  have hcast : ∀ σ : Equiv.Perm (Fin n), (randomTranspositionDist n σ : ℂ) =
      if σ = 1 then (1 : ℂ) / (n : ℂ)
      else if σ.cycleType = {2} then (2 : ℂ) / (n : ℂ) ^ 2 else 0 := fun σ ↦ by
    rw [randomTranspositionDist_def]; split_ifs <;> push_cast <;> rfl
  simp_rw [hcast, character_spechtModuleℂ_intCast]
  rw [sum_randomTranspositionDist_mul (R := ℂ) (fun σ ↦ (spechtChar lam σ : ℂ))]
  have hsum_pairs : ∑ p : Fin n × Fin n, (spechtChar lam (Equiv.swap p.1 p.2) : ℂ) =
      (n : ℂ) * (Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℂ) +
        (n : ℂ) * ((n : ℂ) - 1) * (spechtChar lam (Equiv.swap u v) : ℂ) := by
    let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
    let O : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hdisj : Disjoint D O := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : (Finset.univ : Finset (Fin n × Fin n)) = D ∪ O := by ext p; simp [D, O, em]
    have hcardD : D.card = n := by
      have heq : D = Finset.univ.image (fun i : Fin n ↦ (i, i)) := by ext ⟨a, b⟩; simp [D, eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hD : ∑ p ∈ D, (spechtChar lam (Equiv.swap p.1 p.2) : ℂ) =
        (n : ℂ) * (Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℂ) := by
      have h1 : (spechtChar lam (1 : Equiv.Perm (Fin n)) : ℂ) =
          (Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℂ) := by
        have hq : ((spechtChar lam (1 : Equiv.Perm (Fin n)) : ℤ) : ℚ) =
            (Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℚ) := by
          rw [spechtChar_cast, FDRep.char_one]
        exact_mod_cast hq
      have hterm : ∀ p ∈ D, (spechtChar lam (Equiv.swap p.1 p.2) : ℂ) =
          (Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℂ) := fun p hp ↦ by
        rw [(Finset.mem_filter.mp hp).2, Equiv.swap_self]; exact h1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcardD, nsmul_eq_mul]
    have hO : ∑ p ∈ O, (spechtChar lam (Equiv.swap p.1 p.2) : ℂ) =
        (n : ℂ) * ((n : ℂ) - 1) * (spechtChar lam (Equiv.swap u v) : ℂ) := by
      have htot : D.card + O.card = n * n := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hunion, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin]
      have hcardO : (O.card : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
        rw [show O.card = n * n - n by omega, Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]; ring
      rw [Finset.sum_congr rfl fun p hp ↦ by
          rw [spechtChar_eq_of_isConj lam (Equiv.Perm.isConj_swap (Finset.mem_filter.mp hp).2 huv)],
        Finset.sum_const, nsmul_eq_mul, hcardO]
    rw [hunion, Finset.sum_union hdisj, hD, hO]
  rw [hsum_pairs, finrank_spechtModuleℂ]
  have hid := congrArg (Rat.cast (K := ℂ))
    (one_div_add_mul_spechtChar_swap_div_eq_randomTranspositionMultiplier lam huv)
  push_cast at hid; rw [← hid]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtModule_pos (R := ℚ) lam).ne'
  field_simp [hn_ne, hd_ne]

/-- **Diaconis–Shahshahani central Plancherel bound on $\mathfrak{S}_n$**: for every $n \ge 2$ and
$k \in \mathbb{N}$,
$$4\,\|\nu_n^{\star k} - U_{\mathfrak{S}_n}\|_{\mathrm{TV}}^2 \le
\sum_{\lambda \neq (n)} (f^\lambda)^2\,\theta(\lambda)^{2k}.$$ -/
theorem diaconis_shahshahani_randomTranspositions_plancherel {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    have : NeZero n := ⟨by omega⟩
    4 * tvDistVec (groupConvPow (randomTranspositionDist n) k)
        (uniformProb (Equiv.Perm (Fin n))) ^ 2 ≤
      ∑ lam ∈ (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n),
        (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
          (randomTranspositionMultiplier lam : ℝ) ^ (2 * k) := by
  intro
  let ρ : ∀ lam : n.Partition, Representation ℂ (Equiv.Perm (Fin n)) (spechtModuleℂ lam) :=
    fun lam ↦ (spechtModuleℂ lam).ρ
  have : ∀ lam : n.Partition, (ρ lam).IsIrreducible := fun lam ↦
    (FDRep.simple_iff_isIrreducible (spechtModuleℂ lam)).mp inferInstance
  have hind : Pairwise fun lam κ : n.Partition ↦ IsEmpty ((ρ lam).Equiv (ρ κ)) := fun lam κ hne ↦
    ⟨fun e ↦ hne ((spechtModuleℂ_iso_iff lam κ).mp (nonempty_fdRepIso_iff.mpr ⟨e⟩))⟩
  have hcard : Nat.card n.Partition = Nat.card (ConjClasses (Equiv.Perm (Fin n))) :=
    Nat.card_congr (partitionEquivConjClasses n)
  have hi₀ : Nonempty ((ρ (Nat.Partition.indiscrete n)).Equiv
      (Representation.trivial ℂ (Equiv.Perm (Fin n)) ℂ)) := by
    have htriv_c : ∀ σ : Equiv.Perm (Fin n),
        ρ (Nat.Partition.indiscrete n) σ = LinearMap.id := fun σ ↦ by
      change (spechtModuleℂ (Nat.Partition.indiscrete n)).ρ σ = LinearMap.id
      rw [spechtModuleℂ_def, spechtModule_indiscrete_ρ_eq_trivial n, FDRep.of_ρ',
        Representation.baseChange_apply]
      exact LinearMap.baseChange_id
    have hdim1 : Module.finrank ℂ (spechtModuleℂ (Nat.Partition.indiscrete n)) = 1 := by
      rw [finrank_spechtModuleℂ, finrank_spechtModule_indiscrete]
    have hb_c : Module.Basis (Fin 1) ℂ (spechtModuleℂ (Nat.Partition.indiscrete n)) :=
      (Module.finBasis ℂ _).reindex (finCongr hdim1)
    exact ⟨Representation.Equiv.mk
      (hb_c.equivFun.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ))
      fun σ ↦ by ext v; simp [htriv_c σ]⟩
  have hbound := diaconis_shahshahani_upper_bound_central ρ hind hcard hi₀
    (isProbDist_randomTranspositionDist n) (randomTranspositionDist_conj (n := n)) k
  rw [tvDistVec_apply]; simp_rw [uniformProb_apply]
  refine hbound.trans_eq (Finset.sum_congr rfl fun lam _ ↦ ?_)
  congr 1
  have hval : (∑ σ : Equiv.Perm (Fin n), (randomTranspositionDist n σ : ℂ) * (ρ lam).character σ) /
        (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) =
      ((randomTranspositionMultiplier lam : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_ratCast, FDRep.character, Representation.character, ρ] using
      sum_randomTranspositionDist_mul_spechtChar hn lam
  rw [hval, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]

/-! ### 3. Diaconis–Shahshahani (1981) Quantitative Upper Bound -/

/-- Conjugate symmetry of the random-transpositions Fourier multiplier:
$\theta(\lambda^{\mathsf{T}}) = 2 / n - \theta(\lambda)$. -/
theorem randomTranspositionMultiplier_conjugate {n : ℕ} [NeZero n] (lam : n.Partition) :
    randomTranspositionMultiplier lam.conjugate =
      2 / (n : ℚ) - randomTranspositionMultiplier lam := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [randomTranspositionMultiplier_def, randomTranspositionMultiplier_def,
    YoungDiagram.ofPartition_conjugate, YoungDiagram.contentSum_transpose]
  push_cast; field_simp [hn]; ring

private lemma rowLen_zero_le_card (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  rw [μ.rowLen_eq_card (i := 0)]
  exact Finset.card_le_card fun c hc ↦ (YoungDiagram.mem_cells c).mpr (μ.mem_row_iff.mp hc).1

private lemma colLen_zero_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [μ.colLen_eq_card]
  exact Finset.card_le_card fun c hc ↦ (YoungDiagram.mem_cells c).mpr (μ.mem_col_iff.mp hc).1

private lemma two_mul_contentSum_le_card_mul_rowLen_sub_one (μ : YoungDiagram) :
    2 * μ.contentSum ≤ (μ.card : ℤ) * ((μ.rowLen 0 : ℤ) - 1) := by
  have hcol := colLen_zero_le_card μ
  rw [YoungDiagram.two_mul_contentSum_eq_sum_range hcol]
  conv_rhs => rw [YoungDiagram.card_eq_sum_range_rowLen μ hcol, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hri : (μ.rowLen i : ℤ) ≤ (μ.rowLen 0 : ℤ) :=
    Nat.cast_le.mpr (μ.rowLen_anti 0 i (Nat.zero_le i))
  have hnn : (0 : ℤ) ≤ (μ.rowLen i : ℤ) := Nat.cast_nonneg _
  nlinarith

private lemma two_mul_contentSum_le_quad (μ : YoungDiagram) :
    2 * μ.contentSum ≤
      (μ.rowLen 0 : ℤ) * ((μ.rowLen 0 : ℤ) - 1) +
        ((μ.card : ℤ) - (μ.rowLen 0 : ℤ)) * (((μ.card : ℤ) - (μ.rowLen 0 : ℤ)) - 3) := by
  have hcol := colLen_zero_le_card μ
  rcases Nat.eq_zero_or_pos μ.card with h0 | hpos
  · have hbot : μ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp h0)
    subst hbot; simp [h0]
  rw [YoungDiagram.two_mul_contentSum_eq_sum_range hcol]
  have hsplit : ∑ i ∈ Finset.range μ.card,
        (μ.rowLen i : ℤ) * ((μ.rowLen i : ℤ) - 1 - 2 * (i : ℤ)) =
      (μ.rowLen 0 : ℤ) * ((μ.rowLen 0 : ℤ) - 1) +
        ∑ i ∈ Finset.range (μ.card - 1),
          (μ.rowLen (i + 1) : ℤ) * ((μ.rowLen (i + 1) : ℤ) - 1 - 2 * ((i + 1 : ℕ) : ℤ)) := by
    conv_lhs => rw [show μ.card = (μ.card - 1) + 1 by omega, Finset.sum_range_succ']
    simp [add_comm]
  have hrem_sum : ∑ i ∈ Finset.range (μ.card - 1), (μ.rowLen (i + 1) : ℤ) =
      (μ.card : ℤ) - (μ.rowLen 0 : ℤ) := by
    have h1 : (μ.card : ℤ) = ∑ i ∈ Finset.range μ.card, (μ.rowLen i : ℤ) := by
      exact_mod_cast YoungDiagram.card_eq_sum_range_rowLen μ hcol
    conv_rhs at h1 => rw [show μ.card = (μ.card - 1) + 1 by omega, Finset.sum_range_succ']
    linarith
  rw [hsplit]
  have hsum_le : ∑ i ∈ Finset.range (μ.card - 1),
        (μ.rowLen (i + 1) : ℤ) * ((μ.rowLen (i + 1) : ℤ) - 1 - 2 * ((i + 1 : ℕ) : ℤ)) ≤
      ∑ i ∈ Finset.range (μ.card - 1),
        (μ.rowLen (i + 1) : ℤ) * (((μ.card : ℤ) - (μ.rowLen 0 : ℤ)) - 3) :=
    Finset.sum_le_sum fun i hi ↦ by
      have hri : (μ.rowLen (i + 1) : ℤ) ≤ (μ.card : ℤ) - (μ.rowLen 0 : ℤ) := by
        rw [← hrem_sum]
        exact Finset.single_le_sum (f := fun j ↦ (μ.rowLen (j + 1) : ℤ))
          (fun _ _ ↦ Nat.cast_nonneg _) hi
      have hnn : (0 : ℤ) ≤ (μ.rowLen (i + 1) : ℤ) := Nat.cast_nonneg _
      have hi1 : (1 : ℤ) ≤ ((i + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos i
      nlinarith
  rw [← Finset.sum_mul, hrem_sum] at hsum_le; linarith

/-- Linear upper bound on the random-transpositions Fourier multiplier in terms of the first row
length: $\theta(\lambda) \le \lambda_1 / n$. -/
theorem randomTranspositionMultiplier_le_rowLen_div {n : ℕ} [NeZero n] (lam : n.Partition) :
    (randomTranspositionMultiplier lam : ℝ) ≤
      ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [randomTranspositionMultiplier_def]; push_cast
  have hc := two_mul_contentSum_le_card_mul_rowLen_sub_one (YoungDiagram.ofPartition lam)
  rw [YoungDiagram.card_ofPartition] at hc
  have hcr : (2 : ℝ) * ((YoungDiagram.ofPartition lam).contentSum : ℝ) ≤
      (n : ℝ) * (((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) - 1) := by exact_mod_cast hc
  rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith

/-- Uniform bound $|\theta(\lambda)| \le 1$ for every partition $\lambda \vdash n$ ($n \ge 1$). -/
theorem randomTranspositionMultiplier_abs_le {n : ℕ} [NeZero n] (lam : n.Partition) :
    |(randomTranspositionMultiplier lam : ℝ)| ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hup (κ : n.Partition) : (randomTranspositionMultiplier κ : ℝ) ≤ 1 :=
    (randomTranspositionMultiplier_le_rowLen_div κ).trans ((div_le_one hn_pos).mpr (by
      exact_mod_cast (rowLen_zero_le_card (YoungDiagram.ofPartition κ)).trans_eq
        (YoungDiagram.card_ofPartition κ)))
  have hconj := congrArg (Rat.cast (K := ℝ)) (randomTranspositionMultiplier_conjugate lam)
  push_cast at hconj
  have h2n : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith [hup lam.conjugate], hup lam⟩

private lemma randomTranspositionMultiplier_le_quad {n : ℕ} [NeZero n] (lam : n.Partition) :
    (randomTranspositionMultiplier lam : ℝ) ≤
      1 - 2 * ((n : ℝ) - ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ)) *
        (((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) + 1) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [randomTranspositionMultiplier_def]; push_cast
  have hc := two_mul_contentSum_le_quad (YoungDiagram.ofPartition lam)
  rw [YoungDiagram.card_ofPartition] at hc
  have hcr : (2 : ℝ) * ((YoungDiagram.ofPartition lam).contentSum : ℝ) ≤
      ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) *
          (((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) - 1) +
        ((n : ℝ) - ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ)) *
          (((n : ℝ) - ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ)) - 3) := by exact_mod_cast hc
  rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]; nlinarith

private lemma rowLen_zero_lt_of_ne_indiscrete {n : ℕ} {lam : n.Partition}
    (hne : lam ≠ Nat.Partition.indiscrete n) :
    (YoungDiagram.ofPartition lam).rowLen 0 < n := by
  have hle : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n :=
    (rowLen_zero_le_card _).trans_eq (YoungDiagram.card_ofPartition lam)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso; apply hne; apply YoungDiagram.ofPartition_injective
    have hcard : (YoungDiagram.ofPartition lam).card = n := YoungDiagram.card_ofPartition lam
    have hcol1 : (YoungDiagram.ofPartition lam).colLen 0 ≤ 1 := by
      by_contra hgt
      have hsub : (YoungDiagram.ofPartition lam).row 0 ⊂ (YoungDiagram.ofPartition lam).cells := by
        rw [Finset.ssubset_iff_of_subset fun c hc ↦
          (YoungDiagram.mem_cells c).mpr ((YoungDiagram.mem_row_iff.mp hc).1)]
        exact ⟨(1, 0),
          (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr (by omega)),
          fun h ↦ by have := (YoungDiagram.mem_row_iff.mp h).2; omega⟩
      have hlt := Finset.card_lt_card hsub
      rw [← YoungDiagram.rowLen_eq_card, heq] at hlt; exact lt_irrefl n (hlt.trans_eq hcard)
    apply YoungDiagram.ext
    rw [YoungDiagram.cells_eq_of_colLen_le_one hcol1,
      YoungDiagram.cells_eq_of_colLen_le_one (YoungDiagram.colLen_ofPartition_indiscrete_le_one n),
      heq, ← YoungDiagram.card_eq_rowLen_of_colLen_le_one
        (YoungDiagram.colLen_ofPartition_indiscrete_le_one n),
      YoungDiagram.card_ofPartition]

private lemma rowLen_zero_pos_of_pos {n : ℕ} (hn : 0 < n) (lam : n.Partition) :
    0 < (YoungDiagram.ofPartition lam).rowLen 0 := by
  by_contra h0
  have hrow0 : (YoungDiagram.ofPartition lam).rowLen 0 = 0 := by omega
  have hsum := YoungDiagram.card_eq_sum_range_rowLen _
    (colLen_zero_le_card (YoungDiagram.ofPartition lam))
  rw [YoungDiagram.card_ofPartition, Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero
    (((YoungDiagram.ofPartition lam).rowLen_anti 0 i (Nat.zero_le i)).trans_eq hrow0)] at hsum
  omega

/-- Spectral gap bound: for $n \ge 2$ and every nontrivial partition $\lambda \neq (n)$,
$|\theta(\lambda)| \le 1 - 2 / n$. -/
theorem randomTranspositionMultiplier_abs_le_one_sub_two_div {n : ℕ} (hn : 2 ≤ n)
    {lam : n.Partition} (hne : lam ≠ Nat.Partition.indiscrete n) :
    have : NeZero n := ⟨by omega⟩
    |(randomTranspositionMultiplier lam : ℝ)| ≤ 1 - 2 / (n : ℝ) := by
  intro
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) := by
    exact_mod_cast rowLen_zero_pos_of_pos (by omega) lam
  have hm_le : ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast (rowLen_zero_lt_of_ne_indiscrete hne :
      (YoungDiagram.ofPartition lam).rowLen 0 + 1 ≤ n)
  have hprod : (n : ℝ) ≤ ((n : ℝ) - ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ)) *
      (((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) + 1) := by nlinarith
  have hup : (randomTranspositionMultiplier lam : ℝ) ≤ 1 - 2 / (n : ℝ) := by
    refine (randomTranspositionMultiplier_le_quad lam).trans ?_
    have hdiv : 2 / (n : ℝ) ≤ 2 * ((n : ℝ) - ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ)) *
        (((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) + 1) / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]; nlinarith
    linarith
  have hconj := congrArg (Rat.cast (K := ℝ)) (randomTranspositionMultiplier_conjugate lam)
  push_cast at hconj
  exact abs_le.mpr
    ⟨by linarith [(abs_le.mp (randomTranspositionMultiplier_abs_le lam.conjugate)).2], hup⟩

private lemma card_dropRows_one (μ : YoungDiagram) :
    (μ.dropRows 1).card + μ.rowLen 0 = μ.card := by
  have hcol : (μ.dropRows 1).colLen 0 ≤ μ.colLen 0 := by
    rw [YoungDiagram.colLen_dropRows]; exact Nat.sub_le _ _
  rw [YoungDiagram.card_eq_sum_range_rowLen (μ.dropRows 1) hcol,
    YoungDiagram.card_eq_sum_range_rowLen μ (Nat.le_succ (μ.colLen 0)),
    Finset.sum_range_succ']
  simp_rw [YoungDiagram.rowLen_dropRows, Nat.add_comm 1]

private lemma standardCount_le_choose_mul_dropRows_one (μ : YoungDiagram) :
    standardCount μ ≤ μ.card.choose (μ.rowLen 0) * standardCount (μ.dropRows 1) := by
  have hkm := card_dropRows_one μ
  have hrow0 : (μ.rowLen 0)! ≤ ∏ c ∈ μ.row 0, μ.hookLength c := by
    have hbij : ∏ c ∈ μ.row 0, μ.hookLength c =
        ∏ j ∈ Finset.range (μ.rowLen 0), μ.hookLength (0, j) :=
      (Finset.prod_bij (fun j _ ↦ (0, j))
        (fun j hj ↦ μ.mem_row_iff.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj),
          rfl⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
        (fun ⟨i, j⟩ hc ↦ by
          have ⟨hm, hi⟩ := μ.mem_row_iff.mp hc; subst hi
          exact ⟨j, Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp hm), rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hbij, ← Finset.prod_range_add_one_eq_factorial]
    have hrev : ∏ j ∈ Finset.range (μ.rowLen 0), (j + 1) =
        ∏ j ∈ Finset.range (μ.rowLen 0), (μ.rowLen 0 - j) :=
      Finset.prod_bij (fun j _ ↦ μ.rowLen 0 - 1 - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j₁ h₁ j₂ h₂ h ↦ by
          have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
        (fun j hj ↦ ⟨μ.rowLen 0 - 1 - j, Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
        (fun j hj ↦ by have := Finset.mem_range.mp hj; omega)
    rw [hrev]
    exact Finset.prod_le_prod fun j hj ↦ by
      rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def]
      dsimp only
      have := Finset.mem_range.mp hj; omega
  have hlower : ∏ c ∈ (μ.dropRows 1).cells, (μ.dropRows 1).hookLength c =
      ∏ c ∈ μ.cells.filter (fun c ↦ 0 < c.1), μ.hookLength c := by
    refine Finset.prod_bij (fun c _ ↦ (1 + c.1, c.2))
      (fun c hc ↦ Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_dropRows.mp ((YoungDiagram.mem_cells c).mp hc)), by omega⟩)
      (fun c₁ _ c₂ _ h ↦ Prod.ext (by have := (Prod.mk.inj h).1; omega) (Prod.mk.inj h).2)
      (fun ⟨i, j⟩ hc ↦ by
        have ⟨hm, hi⟩ := Finset.mem_filter.mp hc
        exact ⟨(i - 1, j), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_dropRows_sub ((YoungDiagram.mem_cells _).mp hm) hi),
          Prod.ext (by omega) rfl⟩)
      (fun c _ ↦ ?_)
    rw [YoungDiagram.hookLength_def, YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
      YoungDiagram.armLength_def, YoungDiagram.legLength_def, YoungDiagram.legLength_def,
      YoungDiagram.rowLen_dropRows, YoungDiagram.colLen_dropRows]
    dsimp only
    omega
  have hpart : μ.cells = μ.row 0 ∪ (μ.cells.filter fun c ↦ 0 < c.1) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_union, YoungDiagram.mem_row_iff,
      Finset.mem_filter]
    exact ⟨fun h ↦ by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        exacts [Or.inl ⟨h, rfl⟩, Or.inr ⟨h, hi⟩],
      fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hdisj : Disjoint (μ.row 0) (μ.cells.filter fun c ↦ 0 < c.1) :=
    Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
      have := (YoungDiagram.mem_row_iff.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hprod_mul : (μ.rowLen 0)! * ∏ c ∈ (μ.dropRows 1).cells, (μ.dropRows 1).hookLength c ≤
      ∏ c ∈ μ.cells, μ.hookLength c := by
    rw [hpart, Finset.prod_union hdisj, ← hlower]; exact Nat.mul_le_mul_right _ hrow0
  have hpos_er := YoungDiagram.prod_hookLength_pos (μ.dropRows 1)
  have hch_eq :
      μ.card ! = μ.card.choose (μ.rowLen 0) * (μ.rowLen 0)! * (μ.dropRows 1).card ! := by
    have := Nat.choose_mul_factorial_mul_factorial (rowLen_zero_le_card μ)
    rw [show μ.card - μ.rowLen 0 = (μ.dropRows 1).card by omega] at this
    exact this.symm
  have hmul : standardCount μ * ((μ.rowLen 0)! * ∏ c ∈ (μ.dropRows 1).cells,
        (μ.dropRows 1).hookLength c) ≤
      (μ.card.choose (μ.rowLen 0) * standardCount (μ.dropRows 1)) *
        ((μ.rowLen 0)! * ∏ c ∈ (μ.dropRows 1).cells, (μ.dropRows 1).hookLength c) := by
    calc _ ≤ standardCount μ * ∏ c ∈ μ.cells, μ.hookLength c := Nat.mul_le_mul_left _ hprod_mul
      _ = μ.card ! := standardCount_mul_prod_hookLength μ
      _ = μ.card.choose (μ.rowLen 0) * (μ.rowLen 0)! *
            (standardCount (μ.dropRows 1) *
              ∏ c ∈ (μ.dropRows 1).cells, (μ.dropRows 1).hookLength c) := by
          rw [hch_eq, standardCount_mul_prod_hookLength]
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.factorial_pos _) hpos_er)

private lemma sum_sq_finrank_filter_rowLen_eq (n m : ℕ) :
    ∑ lam ∈ Finset.univ.filter
        (fun lam : n.Partition ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m),
        (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 ≤
      ((n.choose m : ℝ) ^ 2) * ((n - m)! : ℝ) := by
  let S := Finset.univ.filter fun lam : n.Partition ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m
  have hsum_nat : ∑ lam ∈ S, (Module.finrank ℂ (spechtModuleℂ lam) : ℕ) ^ 2 ≤
      n.choose m ^ 2 * (n - m)! := by
    calc ∑ lam ∈ S, (Module.finrank ℂ (spechtModuleℂ lam) : ℕ) ^ 2
        ≤ ∑ lam ∈ S, n.choose m ^ 2 *
            standardCount ((YoungDiagram.ofPartition lam).dropRows 1) ^ 2 :=
          Finset.sum_le_sum fun lam hlam ↦ by
            rw [finrank_spechtModuleℂ, finrank_spechtModule]
            have hle := standardCount_le_choose_mul_dropRows_one (YoungDiagram.ofPartition lam)
            rw [YoungDiagram.card_ofPartition, (Finset.mem_filter.mp hlam).2] at hle
            exact (Nat.pow_le_pow_left hle 2).trans_eq (by ring)
      _ = n.choose m ^ 2 * ∑ lam ∈ S,
            standardCount ((YoungDiagram.ofPartition lam).dropRows 1) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ n.choose m ^ 2 * (n - m)! := by
          refine Nat.mul_le_mul_left _ ?_; rw [← sum_sq_standardCount (n - m)]
          let ψ : n.Partition → (n - m).Partition := fun lam ↦
            if h : ((YoungDiagram.ofPartition lam).dropRows 1).card = n - m then
              Equiv.cast (congrArg Nat.Partition h)
                (shapePartition ((YoungDiagram.ofPartition lam).dropRows 1))
            else Nat.Partition.indiscrete (n - m)
          have hof_ψ : ∀ lam ∈ S, YoungDiagram.ofPartition (ψ lam) =
              (YoungDiagram.ofPartition lam).dropRows 1 := fun lam hlam ↦ by
            have hcard : ((YoungDiagram.ofPartition lam).dropRows 1).card = n - m := by
              have h1 := card_dropRows_one (YoungDiagram.ofPartition lam)
              rw [YoungDiagram.card_ofPartition, (Finset.mem_filter.mp hlam).2] at h1; omega
            have hcast : ∀ {a b : ℕ} (hab : a = b) (p : a.Partition),
                YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition hab) p) =
                  YoungDiagram.ofPartition p := by rintro a _ rfl p; rfl
            rw [show ψ lam = Equiv.cast (congrArg Nat.Partition hcard)
              (shapePartition ((YoungDiagram.ofPartition lam).dropRows 1)) from
                dite_eq_left hcard,
              hcast hcard, ofPartition_shapePartition]
          have hψ_inj : Set.InjOn ψ S := fun lam₁ h₁ lam₂ h₂ heq ↦ by
            have her : (YoungDiagram.ofPartition lam₁).dropRows 1 =
                (YoungDiagram.ofPartition lam₂).dropRows 1 := by
              rw [← hof_ψ lam₁ h₁, heq, hof_ψ lam₂ h₂]
            apply YoungDiagram.ofPartition_injective; ext ⟨i, j⟩
            simp only [YoungDiagram.mem_cells]
            rcases i with _ | i
            · simp only [YoungDiagram.mem_iff_lt_rowLen]
              rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
            · rw [Nat.add_comm i 1, ← YoungDiagram.mem_dropRows (q := 1),
                ← YoungDiagram.mem_dropRows (q := 1), her]
          calc ∑ lam ∈ S, standardCount ((YoungDiagram.ofPartition lam).dropRows 1) ^ 2
              = ∑ κ ∈ S.image ψ, standardCount (YoungDiagram.ofPartition κ) ^ 2 := by
                rw [Finset.sum_image hψ_inj]
                exact Finset.sum_congr rfl fun lam hlam ↦ by rw [hof_ψ lam hlam]
            _ ≤ ∑ κ : (n - m).Partition, standardCount (YoungDiagram.ofPartition κ) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  exact_mod_cast hsum_nat

private lemma one_sub_pow_le_exp {x : ℝ} (hx : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x) :=
  (pow_le_pow_left₀ (by linarith)
    (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)) m).trans_eq
    (by rw [← Real.exp_natCast_mul]; congr 1; ring)

private lemma choose_sq_mul_factorial_le (n r : ℕ) :
    (n.choose r : ℝ) ^ 2 * (r ! : ℝ) ≤ (n : ℝ) ^ (2 * r) / (r ! : ℝ) := by
  have hrf_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hch_nat : n.choose r * r ! ≤ n ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n r
  have hch : (n.choose r : ℝ) * (r ! : ℝ) ≤ (n : ℝ) ^ r := by exact_mod_cast hch_nat
  rw [le_div_iff₀ hrf_pos]
  calc (n.choose r : ℝ) ^ 2 * (r ! : ℝ) * (r ! : ℝ) = ((n.choose r : ℝ) * (r ! : ℝ)) ^ 2 := by ring
    _ ≤ ((n : ℝ) ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) hch 2
    _ = (n : ℝ) ^ (2 * r) := by rw [← pow_mul, mul_comm]

private lemma inv_factorial_le_exp_div_pow (r : ℕ) (hr : 1 ≤ r) :
    (1 : ℝ) / (r ! : ℝ) ≤ (Real.exp 1 / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrf_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hterm : (r : ℝ) ^ r / (r ! : ℝ) ≤ (Real.exp 1) ^ r := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self r))).trans
      (Real.sum_le_exp_of_nonneg hr_pos.le (r + 1))
  rw [div_le_iff₀ hrf_pos] at hterm
  rw [div_pow, div_le_div_iff₀ hrf_pos (pow_pos hr_pos r), one_mul]; exact hterm

private lemma quarter_lt_log_four_thirds : (1 / 4 : ℝ) < Real.log (4 / 3) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hpow : Real.exp (1 / 4 : ℝ) ^ 4 < (4 / 3 : ℝ) ^ 4 := by
    rw [← Real.exp_natCast_mul, show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num]
    exact Real.exp_one_lt_three.trans (by norm_num)
  by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ (by norm_num) hle 4]

private lemma sum_sq_finrank_le_factorial {n : ℕ} (S : Finset n.Partition) :
    ∑ lam ∈ S, (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 ≤ (n ! : ℝ) := by
  have hall : ∑ lam : n.Partition, (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 = (n ! : ℝ) := by
    have hnat : ∑ lam : n.Partition, (Module.finrank ℂ (spechtModuleℂ lam)) ^ 2 = n ! := by
      rw [← sum_sq_standardCount n]
      exact Finset.sum_congr rfl fun lam _ ↦ by rw [finrank_spechtModuleℂ, finrank_spechtModule]
    exact_mod_cast hnat
  rw [← hall]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

private lemma sum_erased_le_sign_plus_two_mul_nonneg {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    have : NeZero n := ⟨by omega⟩
    ∑ lam ∈ (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n),
        (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
          (randomTranspositionMultiplier lam : ℝ) ^ (2 * k) ≤
      (1 - 2 / (n : ℝ)) ^ (2 * k) +
        2 * ∑ lam ∈ ((Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)).filter
            (fun lam ↦ 0 ≤ (randomTranspositionMultiplier lam : ℝ)),
          (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
            (randomTranspositionMultiplier lam : ℝ) ^ (2 * k) := by
  intro
  let E := (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)
  let P := E.filter fun lam ↦ 0 ≤ (randomTranspositionMultiplier lam : ℝ)
  let N := E.filter fun lam ↦ ¬ 0 ≤ (randomTranspositionMultiplier lam : ℝ)
  let f : n.Partition → ℝ := fun lam ↦
    (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
      (randomTranspositionMultiplier lam : ℝ) ^ (2 * k)
  have hsplit : ∑ lam ∈ E, f lam = ∑ lam ∈ P, f lam + ∑ lam ∈ N, f lam :=
    (Finset.sum_filter_add_sum_filter_not E _ f).symm
  let sgn : n.Partition := (Nat.Partition.indiscrete n).conjugate
  have hN_split : ∑ lam ∈ N, f lam ≤ f sgn + ∑ lam ∈ N.erase sgn, f lam := by
    by_cases hsgn : sgn ∈ N
    · rw [Finset.add_sum_erase _ _ hsgn]
    · rw [Finset.erase_eq_of_notMem hsgn]
      have : 0 ≤ f sgn := by dsimp [f]; rw [pow_mul]; positivity
      linarith
  have hfsgn : f sgn ≤ (1 - 2 / (n : ℝ)) ^ (2 * k) := by
    have hdim : Module.finrank ℂ (spechtModuleℂ sgn) = 1 := by
      rw [finrank_spechtModuleℂ, finrank_spechtModule, YoungDiagram.ofPartition_conjugate,
        standardCount_transpose, ← finrank_spechtModule, finrank_spechtModule_indiscrete]
    have hsgn_ne : sgn ≠ Nat.Partition.indiscrete n := fun h ↦ by
      have hc := congrArg (fun p : n.Partition ↦ (YoungDiagram.ofPartition p).colLen 0) h
      rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose] at hc
      have hcol1 := YoungDiagram.colLen_ofPartition_indiscrete_le_one n
      have hrow_ind : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen 0 = n := by
        rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol1, YoungDiagram.card_ofPartition]
      omega
    dsimp [f]; rw [hdim, Nat.cast_one, one_pow, one_mul, pow_mul, ← sq_abs, ← pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (randomTranspositionMultiplier_abs_le_one_sub_two_div hn hsgn_ne) (2 * k)
  have hNer_le : ∑ lam ∈ N.erase sgn, f lam ≤ ∑ lam ∈ P, f lam := by
    have hmaps : ∀ lam ∈ N.erase sgn, lam.conjugate ∈ P := fun lam hlam ↦ by
      have hlt0 : (randomTranspositionMultiplier lam : ℝ) < 0 :=
        lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_erase.mp hlam).2).2
      have hconj := congrArg (Rat.cast (K := ℝ)) (randomTranspositionMultiplier_conjugate lam)
      push_cast at hconj
      have hpos_c : 0 ≤ (randomTranspositionMultiplier lam.conjugate : ℝ) := by
        have h2n : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hlam).1
        (by rw [← Nat.Partition.conjugate_conjugate lam, h]), Finset.mem_univ _⟩, hpos_c⟩
    have hinj : Set.InjOn (Nat.Partition.conjugate (n := n)) ↑(N.erase sgn) :=
      fun a _ b _ h ↦ by
        simpa [Nat.Partition.conjugate_conjugate] using congrArg Nat.Partition.conjugate h
    calc ∑ lam ∈ N.erase sgn, f lam
        ≤ ∑ lam ∈ N.erase sgn, f lam.conjugate := Finset.sum_le_sum fun lam hlam ↦ by
          have hlt0 : (randomTranspositionMultiplier lam : ℝ) < 0 :=
            lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_erase.mp hlam).2).2
          have hconj := congrArg (Rat.cast (K := ℝ)) (randomTranspositionMultiplier_conjugate lam)
          push_cast at hconj
          have habs_le : |(randomTranspositionMultiplier lam : ℝ)| ≤
              (randomTranspositionMultiplier lam.conjugate : ℝ) := by
            rw [abs_of_neg hlt0]
            have h2n : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
            linarith
          have hdim_eq : Module.finrank ℂ (spechtModuleℂ lam.conjugate) =
              Module.finrank ℂ (spechtModuleℂ lam) := by
            rw [finrank_spechtModuleℂ, finrank_spechtModuleℂ, finrank_spechtModule,
              finrank_spechtModule, YoungDiagram.ofPartition_conjugate, standardCount_transpose]
          dsimp only [f]; rw [hdim_eq]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [pow_mul, ← sq_abs, ← pow_mul]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_le (2 * k)
      _ = ∑ κ ∈ (N.erase sgn).image Nat.Partition.conjugate, f κ := (Finset.sum_image hinj).symm
      _ ≤ ∑ κ ∈ P, f κ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps) fun _ _ _ ↦ by
            dsimp only [f]; rw [pow_mul]; positivity
  linarith

private lemma upper_bound_regime1 {n k : ℕ} [NeZero n] (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (h2k : (n : ℝ) * Real.log n + 2 * c * (n : ℝ) ≤ (2 * k : ℕ))
    (P1 : Finset n.Partition)
    (hP1 : ∀ lam ∈ P1, 0 ≤ (randomTranspositionMultiplier lam : ℝ) ∧
      3 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) :
    ∑ lam ∈ P1, (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
        (randomTranspositionMultiplier lam : ℝ) ^ (2 * k) ≤ Real.exp (-4 * c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h13_pow : (1 / 3 : ℝ) ^ (2 * k) ≤ (n : ℝ) ^ (-(n : ℝ)) * Real.exp (-4 * c) := by
    rw [show (1 / 3 : ℝ) = Real.exp (-Real.log 3) by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div],
      ← Real.exp_natCast_mul, show (n : ℝ) ^ (-(n : ℝ)) = Real.exp (-(n : ℝ) * Real.log n) by
        rw [Real.rpow_def_of_pos hn_pos]; ring_nf, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog3 : (1 : ℝ) < Real.log 3 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_log : (n : ℝ) * Real.log n ≤ (n : ℝ) * Real.log n * Real.log 3 :=
      le_mul_of_one_le_right (mul_nonneg hn_pos.le (Real.log_nonneg (by linarith))) hlog3.le
    have hmul := mul_le_mul_of_nonneg_right h2k (zero_le_one.trans hlog3.le)
    nlinarith
  have hfact_le : (n ! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc ∑ lam ∈ P1, (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
          (randomTranspositionMultiplier lam : ℝ) ^ (2 * k)
      ≤ (∑ lam ∈ P1, (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2) * (1 / 3 : ℝ) ^ (2 * k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun lam hlam ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (hP1 lam hlam).1 ((randomTranspositionMultiplier_le_rowLen_div lam).trans
            ((div_le_div_iff₀ hn_pos (by norm_num)).mpr (by
              have : (3 : ℝ) * ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (hP1 lam hlam).2
              linarith))) (2 * k)) (sq_nonneg _)
    _ ≤ (n : ℝ) ^ n * ((n : ℝ) ^ (-(n : ℝ)) * Real.exp (-4 * c)) :=
        mul_le_mul ((sum_sq_finrank_le_factorial P1).trans hfact_le) h13_pow (by positivity)
          (by positivity)
    _ = Real.exp (-4 * c) := by
        rw [← mul_assoc, ← Real.rpow_natCast (n : ℝ) n, ← Real.rpow_add hn_pos,
          add_neg_cancel, Real.rpow_zero, one_mul]

private lemma upper_bound_regime2 {n k : ℕ} [NeZero n] (hn8 : 8 ≤ n) {c : ℝ} (hc : 0 < c)
    (h2k : (n : ℝ) * Real.log n + 2 * c * (n : ℝ) ≤ (2 * k : ℕ))
    (hreg2 : -(Real.log (4 / 3) - 1 / 4) * Real.log (n : ℝ) + Real.log (4 * Real.exp 1) ≤ -1)
    (hn_exp : (n : ℝ) * Real.exp (-(n : ℝ)) < 1)
    (P2 : Finset n.Partition)
    (hP2 : ∀ lam ∈ P2, 0 ≤ (randomTranspositionMultiplier lam : ℝ) ∧
      n < 3 * (YoungDiagram.ofPartition lam).rowLen 0 ∧
      4 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ 3 * n) :
    ∑ lam ∈ P2, (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
        (randomTranspositionMultiplier lam : ℝ) ^ (2 * k) ≤ Real.exp (-4 * c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let f : n.Partition → ℝ := fun lam ↦
    (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
      (randomTranspositionMultiplier lam : ℝ) ^ (2 * k)
  let M2 := (Finset.range n).filter fun m ↦ n < 3 * m ∧ 4 * m ≤ 3 * n
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun lam : n.Partition ↦
      (YoungDiagram.ofPartition lam).rowLen 0) (t := M2) (fun lam hlam ↦ by
    have ⟨_, h3, h4⟩ := hP2 lam hlam
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3, h4⟩)]
  have hterm2 : ∀ m ∈ M2,
      ∑ lam ∈ P2.filter (fun lam ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m), f lam ≤
        Real.exp (-(n : ℝ)) * Real.exp (-4 * c) := fun m hm ↦ by
    have hm_lt : m < n := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    have ⟨h3m, h4m⟩ := (Finset.mem_filter.mp hm).2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    let r : ℕ := n - m
    have hr_pos : 1 ≤ r := by omega
    have hr_real : (r : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_lt.le
    have hr_ge : (n : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * r)
    have hsum_d : ∑ lam ∈ P2.filter (fun lam ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m),
          (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 ≤ (4 * Real.exp 1 * (n : ℝ)) ^ r := by
      have hsub : P2.filter (fun lam ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m) ⊆
          Finset.univ.filter
            (fun lam : n.Partition ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m) :=
        fun lam hlam ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hlam).2⟩
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
        (sum_sq_finrank_filter_rowLen_eq n m)
      rw [show n.choose m = n.choose r from (Nat.choose_symm hm_lt.le).symm] at h1
      have h2 := h1.trans (choose_sq_mul_factorial_le n r)
      have h4r : Real.exp 1 / (r : ℝ) ≤ 4 * Real.exp 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast hr_pos) hn_pos]; nlinarith [Real.exp_pos 1]
      calc _ ≤ (n : ℝ) ^ (2 * r) * (1 / (r ! : ℝ)) := by rw [div_eq_mul_one_div] at h2; exact h2
        _ ≤ (n : ℝ) ^ (2 * r) * (4 * Real.exp 1 / (n : ℝ)) ^ r :=
            mul_le_mul_of_nonneg_left ((inv_factorial_le_exp_div_pow r hr_pos).trans
              (pow_le_pow_left₀ (by positivity) h4r r)) (by positivity)
        _ = (4 * Real.exp 1 * (n : ℝ)) ^ r := by
            rw [pow_mul, ← mul_pow]; congr 1; field_simp [hn_pos.ne']
    have h4m_r : 4 * (m : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h4m
    have hlog_nm_ge : Real.log (4 / 3) ≤ Real.log ((n : ℝ) / (m : ℝ)) :=
      Real.log_le_log (by norm_num) ((div_le_div_iff₀ (by norm_num) hm_pos).mpr (by linarith))
    have hgap : Real.log (4 / 3) - 1 / 4 ≤ Real.log ((n : ℝ) / (m : ℝ)) - (r : ℝ) / (n : ℝ) := by
      have h43a := Real.log_le_sub_one_of_pos (show 0 < 4 * ((m : ℝ) / (n : ℝ)) / 3 by positivity)
      have hlog_eq : Real.log (4 * ((m : ℝ) / (n : ℝ)) / 3) =
          Real.log (4 / 3) - Real.log ((n : ℝ) / (m : ℝ)) := by
        rw [show 4 * ((m : ℝ) / (n : ℝ)) / 3 = (4 / 3 : ℝ) / ((n : ℝ) / (m : ℝ)) by
          field_simp [hn_pos.ne', hm_pos.ne']]
        exact Real.log_div (by norm_num) (by positivity)
      have hr_div : (r : ℝ) / (n : ℝ) = 1 - (m : ℝ) / (n : ℝ) := by
        rw [hr_real, sub_div, div_self hn_pos.ne']
      linarith
    have hprod_le : (4 * Real.exp 1 * (n : ℝ)) ^ r * ((m : ℝ) / (n : ℝ)) ^ (2 * k) ≤
        Real.exp (-(n : ℝ)) * Real.exp (-4 * c) := by
      rw [← Real.exp_log (show 0 < 4 * Real.exp 1 * (n : ℝ) by positivity),
        ← Real.exp_log (div_pos hm_pos hn_pos), ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
        ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_mul (by positivity) hn_pos.ne',
        show Real.log ((m : ℝ) / (n : ℝ)) = -Real.log ((n : ℝ) / (m : ℝ)) by
          rw [Real.log_div hm_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hm_pos.ne']; ring]
      have hlog_nm_pos : 0 < Real.log ((n : ℝ) / (m : ℝ)) :=
        (lt_trans (by norm_num) quarter_lt_log_four_thirds).trans_le hlog_nm_ge
      have h2k_mul := mul_le_mul_of_nonneg_right h2k hlog_nm_pos.le
      have hc_term : 4 * c ≤ 2 * c * (n : ℝ) * Real.log ((n : ℝ) / (m : ℝ)) := by
        have h1 : (8 : ℝ) * (1 / 4 : ℝ) ≤ (n : ℝ) * Real.log ((n : ℝ) / (m : ℝ)) :=
          mul_le_mul (by exact_mod_cast hn8) (quarter_lt_log_four_thirds.le.trans hlog_nm_ge)
            (by norm_num) hn_pos.le
        nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * c by positivity)]
      have hr_log4e := mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ (n : ℝ) by linarith)
        (Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)] : 1 ≤ 4 * Real.exp 1))
      have hgap_mul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hn_pos.le)
        hlog_pos.le
      have hr_cancel : (n : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) - (r : ℝ) / (n : ℝ)) *
          Real.log (n : ℝ) = (n : ℝ) * Real.log (n : ℝ) * Real.log ((n : ℝ) / (m : ℝ)) -
            (r : ℝ) * Real.log (n : ℝ) := by field_simp [hn_pos.ne']
      have hreg2_n := mul_le_mul_of_nonneg_left hreg2 hn_pos.le
      linarith
    calc ∑ lam ∈ P2.filter (fun lam ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m), f lam
        ≤ (∑ lam ∈ P2.filter (fun lam ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m),
            (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2) * ((m : ℝ) / (n : ℝ)) ^ (2 * k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun lam hlam ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hP2 lam (Finset.mem_filter.mp hlam).1).1 (by
              rw [← (Finset.mem_filter.mp hlam).2]
              exact randomTranspositionMultiplier_le_rowLen_div lam) (2 * k)) (sq_nonneg _)
      _ ≤ (4 * Real.exp 1 * (n : ℝ)) ^ r * ((m : ℝ) / (n : ℝ)) ^ (2 * k) :=
          mul_le_mul_of_nonneg_right hsum_d (by positivity)
      _ ≤ Real.exp (-(n : ℝ)) * Real.exp (-4 * c) := hprod_le
  calc ∑ m ∈ M2, ∑ lam ∈ P2.filter (fun lam ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m), f lam
      ≤ (M2.card : ℝ) * (Real.exp (-(n : ℝ)) * Real.exp (-4 * c)) :=
        (Finset.sum_le_sum hterm2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (n : ℝ) * Real.exp (-(n : ℝ)) * Real.exp (-4 * c) := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
    _ ≤ Real.exp (-4 * c) := by
        simpa using mul_le_mul_of_nonneg_right hn_exp.le (Real.exp_pos _).le

private lemma upper_bound_regime3 {n k : ℕ} [NeZero n] (hn8 : 8 ≤ n) {c : ℝ} (hc : 0 < c)
    (h2k : (n : ℝ) * Real.log n + 2 * c * (n : ℝ) ≤ (2 * k : ℕ))
    (hreg3 : 4 * Real.exp 1 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) < 1 / 2)
    (P3 : Finset n.Partition)
    (hP3 : ∀ lam ∈ P3, 0 ≤ (randomTranspositionMultiplier lam : ℝ) ∧
      lam ≠ Nat.Partition.indiscrete n ∧
      3 * n < 4 * (YoungDiagram.ofPartition lam).rowLen 0) :
    ∑ lam ∈ P3, (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
        (randomTranspositionMultiplier lam : ℝ) ^ (2 * k) ≤
      (1 + Real.exp (Real.exp (1 / 2)) + 2) * Real.exp (-4 * c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let f : n.Partition → ℝ := fun lam ↦
    (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
      (randomTranspositionMultiplier lam : ℝ) ^ (2 * k)
  let R3 : Finset ℕ := (Finset.Icc 1 (n - 1)).filter fun r ↦ 4 * r < n
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun lam : n.Partition ↦
      n - (YoungDiagram.ofPartition lam).rowLen 0) (t := R3) (fun lam hlam ↦ by
    have ⟨_, hne, h4m⟩ := hP3 lam hlam; have := rowLen_zero_lt_of_ne_indiscrete hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)]
  let g : ℕ → ℝ := fun r ↦
    (1 / (r ! : ℝ)) * Real.exp (2 * (r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ))
  have hslice : ∀ r ∈ R3,
      ∑ lam ∈ P3.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r), f lam ≤
        g r * Real.exp (-4 * c) := fun r hr ↦ by
    have ⟨hr1, _⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    have h4r : 4 * r < n := (Finset.mem_filter.mp hr).2
    have hsum_d : ∑ lam ∈ P3.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r),
          (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * r) / (r ! : ℝ) := by
      have hsub : P3.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r) ⊆
          Finset.univ.filter (fun lam : n.Partition ↦
            (YoungDiagram.ofPartition lam).rowLen 0 = n - r) := fun lam hlam ↦ by
        have := rowLen_zero_lt_of_ne_indiscrete (hP3 lam (Finset.mem_filter.mp hlam).1).2.1
        have := (Finset.mem_filter.mp hlam).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
        (sum_sq_finrank_filter_rowLen_eq n (n - r))
      rw [Nat.sub_sub_self (by omega : r ≤ n),
        show n.choose (n - r) = n.choose r from Nat.choose_symm (by omega)] at h1
      exact h1.trans (choose_sq_mul_factorial_le n r)
    have hx_le1 : 2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 4 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4r.le
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      nlinarith
    have hn2r : (n : ℝ) ^ (2 * r) = Real.exp (2 * (r : ℝ) * Real.log (n : ℝ)) := by
      conv_lhs => rw [← Real.exp_log hn_pos]
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc ∑ lam ∈ P3.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r), f lam
        ≤ (∑ lam ∈ P3.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r),
            (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2) *
            (1 - 2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / (n : ℝ) ^ 2) ^ (2 * k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun lam hlam ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (hP3 lam (Finset.mem_filter.mp hlam).1).1 (by
              have := rowLen_zero_lt_of_ne_indiscrete (hP3 lam (Finset.mem_filter.mp hlam).1).2.1
              have := (Finset.mem_filter.mp hlam).2
              have hm_eq : ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) = (n : ℝ) - (r : ℝ) := by
                rw [show (YoungDiagram.ofPartition lam).rowLen 0 = n - r by omega,
                  Nat.cast_sub (by omega)]
              have hq := randomTranspositionMultiplier_le_quad lam
              rw [hm_eq, sub_sub_cancel] at hq; exact hq) (2 * k)) (sq_nonneg _)
      _ ≤ (n : ℝ) ^ (2 * r) / (r ! : ℝ) *
            Real.exp (-((2 * k : ℕ) : ℝ) *
              (2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / (n : ℝ) ^ 2)) :=
          mul_le_mul hsum_d (one_sub_pow_le_exp hx_le1 (2 * k)) (by rw [pow_mul]; positivity)
            (by positivity)
      _ = (1 / (r ! : ℝ)) * Real.exp (2 * (r : ℝ) * Real.log (n : ℝ) -
            ((2 * k : ℕ) : ℝ) * (2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / (n : ℝ) ^ 2)) := by
          rw [div_eq_mul_one_div, mul_comm ((n : ℝ) ^ (2 * r)), mul_assoc, hn2r, ← Real.exp_add]
          congr 2; ring
      _ ≤ g r * Real.exp (-4 * c) := by
          rw [show g r * Real.exp (-4 * c) = (1 / (r ! : ℝ)) *
            Real.exp (2 * (r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ) + (-4 * c)) by
            dsimp [g]; rw [Real.exp_add, mul_assoc]]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          have hr_le : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : r ≤ n)
          have h2k_mul := mul_le_mul_of_nonneg_right h2k
            (show 0 ≤ 2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / (n : ℝ) ^ 2 by positivity)
          have hc_ge : (1 : ℝ) ≤ (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / (n : ℝ) := by
            rw [one_le_div hn_pos]; nlinarith
          have h2k_exp : ((n : ℝ) * Real.log n + 2 * c * (n : ℝ)) *
              (2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / (n : ℝ) ^ 2) =
              2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) * Real.log (n : ℝ) / (n : ℝ) +
                4 * c * ((r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / (n : ℝ)) := by
            field_simp [hn_pos.ne']; ring
          have hdiff : 2 * (r : ℝ) * Real.log (n : ℝ) -
              2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) * Real.log (n : ℝ) / (n : ℝ) =
              2 * (r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ) := by
            field_simp [hn_pos.ne']; ring
          nlinarith
  let R3a : Finset ℕ := R3.filter fun r ↦ r = 1
  let R3b : Finset ℕ := R3.filter fun r : ℕ ↦ 2 ≤ r ∧ 4 * (r : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ)
  let R3c : Finset ℕ := R3.filter fun r : ℕ ↦ 2 ≤ r ∧ (n : ℝ) < 4 * (r : ℝ) * Real.log (n : ℝ)
  have hsub3 : R3 ⊆ R3a ∪ (R3b ∪ R3c) := fun r hr ↦ by
    have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    simp only [Finset.mem_union, Finset.mem_filter, R3a, R3b, R3c]
    rcases eq_or_lt_of_le hr1 with rfl | hgt
    · exact Or.inl ⟨hr, rfl⟩
    · by_cases hle : 4 * (r : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ)
      · exact Or.inr (Or.inl ⟨hr, hgt, hle⟩)
      · exact Or.inr (Or.inr ⟨hr, hgt, lt_of_not_ge hle⟩)
  have hR3a : ∑ r ∈ R3a, g r ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun r hr ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ ↦ by dsimp [g]; positivity)).trans_eq (by simp [g])
  have hR3b : ∑ r ∈ R3b, g r ≤ Real.exp (Real.exp (1 / 2)) := by
    have hsub : R3b ⊆ Finset.range n := fun r hr ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).2; omega)
    calc ∑ r ∈ R3b, g r ≤ ∑ r ∈ R3b, (Real.exp (1 / 2)) ^ r / (r ! : ℝ) :=
          Finset.sum_le_sum fun r hr ↦ by
            dsimp [g]; rw [one_div_mul_eq_div, ← Real.exp_natCast_mul]
            refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
            rw [div_le_iff₀ hn_pos]
            have := (Finset.mem_filter.mp hr).2.2; have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            nlinarith
      _ ≤ ∑ r ∈ Finset.range n, (Real.exp (1 / 2)) ^ r / (r ! : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ Real.exp (Real.exp (1 / 2)) := Real.sum_le_exp_of_nonneg (Real.exp_pos _).le n
  have hR3c : ∑ r ∈ R3c, g r ≤ 2 := by
    have hsub : R3c ⊆ Finset.range n := fun r hr ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).2; omega)
    calc ∑ r ∈ R3c, g r ≤ ∑ r ∈ R3c, (1 / 2 : ℝ) ^ r := Finset.sum_le_sum fun r hr ↦ by
          have h4r_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
          have ⟨hr2, hgt⟩ := (Finset.mem_filter.mp hr).2
          have hr1 : 1 ≤ r := by omega
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
          have hexp_le : Real.exp (2 * (r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ)) ≤
              (Real.sqrt (n : ℝ)) ^ r := by
            rw [← Real.exp_log (Real.sqrt_pos.mpr hn_pos), ← Real.exp_natCast_mul,
              Real.log_sqrt hn_pos.le]
            refine Real.exp_le_exp.mpr ?_; rw [div_le_iff₀ hn_pos]
            have h4r : 4 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4r_lt.le
            nlinarith [mul_nonneg hr_pos.le hlog_pos.le]
          have hratio : Real.exp 1 * Real.sqrt (n : ℝ) / (r : ℝ) ≤ 1 / 2 :=
            ((div_le_div_iff₀ hr_pos (Real.sqrt_pos.mpr hn_pos)).mpr (by
              have := mul_le_mul_of_nonneg_left hgt.le (Real.exp_pos 1).le
              nlinarith [Real.mul_self_sqrt hn_pos.le])).trans hreg3.le
          calc g r ≤ (Real.exp 1 / (r : ℝ)) ^ r * (Real.sqrt (n : ℝ)) ^ r :=
                mul_le_mul (inv_factorial_le_exp_div_pow r hr1) hexp_le (Real.exp_pos _).le
                  (by positivity)
            _ = (Real.exp 1 * Real.sqrt (n : ℝ) / (r : ℝ)) ^ r := by
                rw [← mul_pow, div_mul_eq_mul_div]
            _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hratio r
      _ ≤ ∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (1 - (1 / 2 : ℝ) ^ n) / (1 - 1 / 2 : ℝ) := by rw [geom_sum_eq (by norm_num)]; ring
      _ ≤ 2 := by
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
          linarith
  have hsplit3 : ∑ r ∈ R3, g r ≤ ∑ r ∈ R3a, g r + ∑ r ∈ R3b, g r + ∑ r ∈ R3c, g r := by
    have hgn : ∀ r : ℕ, 0 ≤ g r := fun _ ↦ by dsimp only [g]; positivity
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun r _ _ ↦ hgn r
    have h2 : ∑ r ∈ R3a ∪ (R3b ∪ R3c), g r ≤ ∑ r ∈ R3a, g r + ∑ r ∈ R3b ∪ R3c, g r := by
      have hu := Finset.sum_union_inter (s₁ := R3a) (s₂ := R3b ∪ R3c) (f := g)
      have hi : 0 ≤ ∑ r ∈ R3a ∩ (R3b ∪ R3c), g r := Finset.sum_nonneg fun r _ ↦ hgn r
      linarith
    have h3 : ∑ r ∈ R3b ∪ R3c, g r ≤ ∑ r ∈ R3b, g r + ∑ r ∈ R3c, g r := by
      have hu := Finset.sum_union_inter (s₁ := R3b) (s₂ := R3c) (f := g)
      have hi : 0 ≤ ∑ r ∈ R3b ∩ R3c, g r := Finset.sum_nonneg fun r _ ↦ hgn r
      linarith
    linarith
  calc ∑ r ∈ R3, ∑ lam ∈ P3.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r),
          f lam
      ≤ (∑ r ∈ R3, g r) * Real.exp (-4 * c) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hslice
    _ ≤ (1 + Real.exp (Real.exp (1 / 2)) + 2) * Real.exp (-4 * c) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **Diaconis–Shahshahani (1981) quantitative upper bound for random transpositions**: there exists
a universal positive constant $a > 0$ such that for all $n \ge 2$, all $c > 0$, and all $k \in
\mathbb{N}$ with $k \ge \frac{1}{2} n \log n + c n$,
$$\|\nu_n^{\star k} - U_{\mathfrak{S}_n}\|_{\mathrm{TV}} \le a\,e^{-2c}.$$ -/
theorem diaconis_shahshahani_upper_bound_randomTranspositions :
    ∃ a : ℝ, 0 < a ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (c : ℝ), 0 < c → ∀ (k : ℕ),
      ((n : ℝ) * Real.log n) / 2 + c * (n : ℝ) ≤ (k : ℝ) →
      have : NeZero n := ⟨by omega⟩
      tvDistVec (groupConvPow (randomTranspositionDist n) k)
        (uniformProb (Equiv.Perm (Fin n))) ≤ a * Real.exp (-2 * c) := by
  have hlim1 : Tendsto (fun n : ℕ ↦
      -(Real.log (4 / 3) - 1 / 4) * Real.log (n : ℝ) + Real.log (4 * Real.exp 1)) atTop atBot :=
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr quarter_lt_log_four_thirds))
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atBot_add tendsto_const_nhds
  have hlim2 : Tendsto (fun n : ℕ ↦ 4 * Real.exp 1 * Real.log (n : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop).congr' (by
          filter_upwards [eventually_ge_atTop 1] with n _; simp [Real.sqrt_eq_rpow])
    simpa [mul_div_assoc] using hnat.const_mul (4 * Real.exp 1)
  have hlim3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 8).and
    ((hlim1.eventually (eventually_le_atBot (-1))).and
      ((hlim2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (hlim3.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))))))
  let C_large : ℝ := 1 + 2 * (1 + 1 + (1 + Real.exp (Real.exp (1 / 2)) + 2))
  let A : ℝ := max (N₀ ! : ℝ) C_large
  have hA_pos : 0 < A := lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.factorial_pos N₀)) (le_max_left _ _)
  refine ⟨Real.sqrt A, Real.sqrt_pos.mpr hA_pos, fun n hn c hc k hk ↦ ?_⟩
  intro
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2k : (n : ℝ) * Real.log n + 2 * c * (n : ℝ) ≤ (2 * k : ℕ) := by push_cast; linarith
  suffices hsq : 4 * tvDistVec (groupConvPow (randomTranspositionDist n) k)
      (uniformProb (Equiv.Perm (Fin n))) ^ 2 ≤ A * Real.exp (-4 * c) by
    have htv_sq_nn : 0 ≤ tvDistVec (groupConvPow (randomTranspositionDist n) k)
        (uniformProb (Equiv.Perm (Fin n))) ^ 2 := sq_nonneg _
    have hle_sq : tvDistVec (groupConvPow (randomTranspositionDist n) k)
        (uniformProb (Equiv.Perm (Fin n))) ^ 2 ≤ (Real.sqrt A * Real.exp (-2 * c)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA_pos.le, ← Real.exp_natCast_mul,
        show (2 : ℕ) * (-2 * c) = -4 * c by ring]
      linarith
    have hsqrt := Real.sqrt_le_sqrt hle_sq
    rwa [Real.sqrt_sq (tvDistVec_nonneg _ _), Real.sqrt_sq (by positivity)] at hsqrt
  have hpow_sgn : (1 - 2 / (n : ℝ)) ^ (2 * k) ≤ Real.exp (-4 * c) := by
    refine (one_sub_pow_le_exp ((div_le_one hn_pos).mpr (by exact_mod_cast hn)) (2 * k)).trans
      (Real.exp_le_exp.mpr ?_)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h4kn : 4 * c ≤ ((2 * k : ℕ) : ℝ) * (2 / (n : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hn_pos]; nlinarith
    linarith
  by_cases hn_small : n < N₀
  · refine (diaconis_shahshahani_randomTranspositions_plancherel hn k).trans ?_
    calc ∑ lam ∈ (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n),
            (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
              (randomTranspositionMultiplier lam : ℝ) ^ (2 * k)
        ≤ (∑ lam ∈ (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n),
            (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2) * (1 - 2 / (n : ℝ)) ^ (2 * k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun lam hlam ↦ mul_le_mul_of_nonneg_left (by
            rw [pow_mul, ← sq_abs, ← pow_mul]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (randomTranspositionMultiplier_abs_le_one_sub_two_div hn
                (Finset.mem_erase.mp hlam).1) _) (sq_nonneg _)
      _ ≤ (n ! : ℝ) * Real.exp (-4 * c) :=
          mul_le_mul (sum_sq_finrank_le_factorial _) hpow_sgn (by rw [pow_mul]; positivity)
            (by positivity)
      _ ≤ A * Real.exp (-4 * c) := mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (Nat.factorial_le hn_small.le)).trans (le_max_left _ _))
          (Real.exp_pos _).le
  · push Not at hn_small
    obtain ⟨hn8, hreg2_ineq, hreg3_ineq, hn_exp_lt⟩ := hN₀ n hn_small
    refine (diaconis_shahshahani_randomTranspositions_plancherel hn k).trans
      ((sum_erased_le_sign_plus_two_mul_nonneg hn k).trans ?_)
    let P := ((Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)).filter
      fun lam ↦ 0 ≤ (randomTranspositionMultiplier lam : ℝ)
    let f : n.Partition → ℝ := fun lam ↦
      (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
        (randomTranspositionMultiplier lam : ℝ) ^ (2 * k)
    let P1 := P.filter fun lam ↦ 3 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ n
    let P2 := P.filter fun lam ↦ n < 3 * (YoungDiagram.ofPartition lam).rowLen 0 ∧
      4 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ 3 * n
    let P3 := P.filter fun lam ↦ 3 * n < 4 * (YoungDiagram.ofPartition lam).rowLen 0
    have hP_split : ∑ lam ∈ P, f lam ≤
        ∑ lam ∈ P1, f lam + ∑ lam ∈ P2, f lam + ∑ lam ∈ P3, f lam := by
      have hsub : P ⊆ P1 ∪ (P2 ∪ P3) := fun lam hlam ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, P1, P2, P3]
        by_cases h1 : 3 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ n
        · exact Or.inl ⟨hlam, h1⟩
        · by_cases h2 : 4 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ 3 * n
          · exact Or.inr (Or.inl ⟨hlam, by omega, h2⟩)
          · exact Or.inr (Or.inr ⟨hlam, by omega⟩)
      have hfn : ∀ lam : n.Partition, 0 ≤ f lam := fun _ ↦ by
        dsimp only [f]; rw [pow_mul]; positivity
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun lam _ _ ↦ hfn lam
      have h2 : ∑ lam ∈ P1 ∪ (P2 ∪ P3), f lam ≤ ∑ lam ∈ P1, f lam + ∑ lam ∈ P2 ∪ P3, f lam := by
        have hu := Finset.sum_union_inter (s₁ := P1) (s₂ := P2 ∪ P3) (f := f)
        have hi : 0 ≤ ∑ lam ∈ P1 ∩ (P2 ∪ P3), f lam := Finset.sum_nonneg fun lam _ ↦ hfn lam
        linarith
      have h3 : ∑ lam ∈ P2 ∪ P3, f lam ≤ ∑ lam ∈ P2, f lam + ∑ lam ∈ P3, f lam := by
        have hu := Finset.sum_union_inter (s₁ := P2) (s₂ := P3) (f := f)
        have hi : 0 ≤ ∑ lam ∈ P2 ∩ P3, f lam := Finset.sum_nonneg fun lam _ ↦ hfn lam
        linarith
      linarith
    have hP1 := upper_bound_regime1 hn hc h2k P1 fun lam hlam ↦
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hlam).1).2, (Finset.mem_filter.mp hlam).2⟩
    have hP2 := upper_bound_regime2 hn8 hc h2k hreg2_ineq hn_exp_lt P2 fun lam hlam ↦
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hlam).1).2, (Finset.mem_filter.mp hlam).2⟩
    have hP3 := upper_bound_regime3 hn8 hc h2k hreg3_ineq P3 fun lam hlam ↦
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hlam).1).2,
       (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hlam).1).1).1,
       (Finset.mem_filter.mp hlam).2⟩
    have htot : (1 - 2 / (n : ℝ)) ^ (2 * k) + 2 * ∑ lam ∈ P, f lam ≤
        C_large * Real.exp (-4 * c) := by dsimp only [C_large]; linarith
    exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-! ### 4. Concrete `[Nontrivial]` Witnesses on $\mathfrak{S}_2$ and $\mathfrak{S}_3$ -/

/-- Concrete witness on $\mathfrak{S}_2$: `randomTranspositionDist 2` coincides with the uniform
distribution (`1 / 2` on both `1` and `(0 1)`), so mixing is exact in one step. -/
theorem randomTranspositionDist_two_witness :
    randomTranspositionDist 2 (1 : Equiv.Perm (Fin 2)) = 1 / 2 ∧
      randomTranspositionDist 2 (Equiv.swap (0 : Fin 2) 1) = 1 / 2 ∧
      tvDistVec (groupConvPow (randomTranspositionDist 2) 1)
        (uniformProb (Equiv.Perm (Fin 2))) = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨by simp, by rw [randomTranspositionDist_swap h01]; norm_num, ?_⟩
  rw [groupConvPow_one, tvDistVec_eq_zero_iff]; funext σ
  rw [uniformProb_apply, Fintype.card_perm, Fintype.card_fin]
  have hcases : σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
    by_cases h0 : σ 0 = 0
    · left; ext i; fin_cases i
      · simpa using h0
      · have h1 : σ 1 ≠ 0 := fun h ↦ h01.symm (σ.injective (h.trans h0.symm))
        have := (σ 1).isLt; have : (σ 1).val ≠ 0 := fun h ↦ h1 (Fin.ext h)
        change (σ 1).val = 1; omega
    · right; ext i; fin_cases i
      · have := (σ 0).isLt; have : (σ 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        change (σ 0).val = 1; omega
      · have hval0 : σ 0 = 1 := Fin.ext (by
          have := (σ 0).isLt; have : (σ 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h); omega)
        have h1 : σ 1 ≠ 1 := fun h ↦ h01.symm (σ.injective (h.trans hval0.symm))
        have := (σ 1).isLt; have : (σ 1).val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        change (σ 1).val = 0; omega
  rcases hcases with rfl | rfl
  · simp
  · rw [randomTranspositionDist_swap h01]; norm_num

/-- Concrete separating witness on $\mathfrak{S}_3$: `randomTranspositionDist 3` evaluates to
$1 / 3$ at `1`, $2 / 9$ at transpositions, and $0$ at the $3$-cycle `(0 1) * (1 2)`. -/
theorem randomTranspositionDist_three_witness :
    randomTranspositionDist 3 (1 : Equiv.Perm (Fin 3)) = 1 / 3 ∧
      randomTranspositionDist 3 (Equiv.swap (0 : Fin 3) 1) = 2 / 9 ∧
      randomTranspositionDist 3 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨by simp, by rw [randomTranspositionDist_swap h01]; norm_num, ?_⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  refine randomTranspositionDist_eq_zero (fun h ↦ by
      have h0 := congrArg (fun g : Equiv.Perm (Fin 3) ↦ g 0) h; simp at h0)
    (fun hsw ↦ by
      have hsgn := hsw.sign_eq
      have hσsgn : Equiv.Perm.sign σ = 1 := by
        simp [σ, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
      rw [hσsgn] at hsgn; exact absurd hsgn (by decide))

end TauCeti
