module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.PluckerConvexHull
public import PaperLib.Analysis.TotalPositivity.BidiagonalOscillatory
public import PaperLib.Analysis.TotalPositivity.JacobiInverse
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.TotalPositivity.OscillatorySpectral
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sign Variations, Eigenvector Oscillation, and Strict Interlacing for Oscillatory Matrices

This module establishes the Gantmacher–Krein sign-variation theory, eigenvector oscillation and
endpoint-sign theorems, the diagonal adjugate spectral formula, and strict eigenvalue interlacing
for real oscillatory matrices and their leading and trailing principal submatrices, entirely under
standard Lean axioms.

## References

* F. R. Gantmacher and M. G. Krein, *Oscillation Matrices and Kernels and Small Vibrations
  of Mechanical Systems*, Revised ed., AMS Chelsea Publishing, 2002.
* A. Pinkus, *Totally Positive Matrices*, Cambridge University Press, 2010.
* S. M. Fallat and C. R. Johnson, *Totally Nonnegative Matrices*, Princeton University Press,
  2011.
* Amílcar Branquinho, Ana Foulquié-Moreno, Manuel Mañas, *Spectral theory for Markov chains with
  transition matrix admitting a stochastic bidiagonal factorization*, arXiv:2601.10890 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix BigOperators
open TauCeti.AlgebraicGeometry.KempfFlag

namespace Matrix

/-! ### 1. Sign variations of finite real vectors -/

section SignVariation

/-- The number of strict adjacent sign changes in a finite real vector `y : Fin n → ℝ`. -/
noncomputable def signVarStrict {n : ℕ} (y : Fin n → ℝ) : ℕ :=
  (@Finset.filter (Fin (n - 1))
    (fun i : Fin (n - 1) ↦ y ⟨i.val, by omega⟩ * y ⟨i.val + 1, by omega⟩ < 0)
    (Classical.decPred _) Finset.univ).card

/-- Definitional characterization of `signVarStrict`. -/
theorem signVarStrict_def {n : ℕ} (y : Fin n → ℝ) :
    signVarStrict y = (@Finset.filter (Fin (n - 1))
      (fun i : Fin (n - 1) ↦ y ⟨i.val, by omega⟩ * y ⟨i.val + 1, by omega⟩ < 0)
      (Classical.decPred _) Finset.univ).card := by rfl

/-- A totally nonzero real vector `y` is a real sign completion of `u` if it agrees with `u` on
every nonzero entry of `u`. -/
def IsRealSignCompletion {n : ℕ} (u y : Fin n → ℝ) : Prop :=
  (∀ i, y i ≠ 0) ∧ (∀ i, u i ≠ 0 → y i = u i)

/-- Characterization of `IsRealSignCompletion`. -/
@[simp] theorem isRealSignCompletion_iff {n : ℕ} {u y : Fin n → ℝ} :
    IsRealSignCompletion u y ↔ (∀ i, y i ≠ 0) ∧ (∀ i, u i ≠ 0 → y i = u i) := by rfl

/-- The minimum number of sign variations `S^-(u)` of a real vector `u`. -/
noncomputable def signVarMin {n : ℕ} (u : Fin n → ℝ) : ℕ :=
  sInf {k : ℕ | ∃ y, IsRealSignCompletion u y ∧ signVarStrict y = k}

/-- Definitional characterization of `signVarMin`. -/
theorem signVarMin_def {n : ℕ} (u : Fin n → ℝ) :
    signVarMin u = sInf {k : ℕ | ∃ y, IsRealSignCompletion u y ∧ signVarStrict y = k} := by rfl

/-- The maximum number of sign variations `S^+(u)` of a real vector `u`. -/
noncomputable def signVarMax {n : ℕ} (u : Fin n → ℝ) : ℕ :=
  sSup {k : ℕ | ∃ y, IsRealSignCompletion u y ∧ signVarStrict y = k}

/-- Definitional characterization of `signVarMax`. -/
theorem signVarMax_def {n : ℕ} (u : Fin n → ℝ) :
    signVarMax u = sSup {k : ℕ | ∃ y, IsRealSignCompletion u y ∧ signVarStrict y = k} := by rfl

/-- The number of strict adjacent sign changes in a vector of length `n` is at most `n - 1`. -/
theorem signVarStrict_le {n : ℕ} (y : Fin n → ℝ) : signVarStrict y ≤ n - 1 := by
  classical
  rw [signVarStrict_def]; exact (Finset.card_filter_le _ _).trans (by simp)

private lemma exists_isRealSignCompletion {n : ℕ} (u : Fin n → ℝ) :
    ∃ y, IsRealSignCompletion u y := by
  classical
  exact ⟨fun i ↦ if u i = 0 then 1 else u i,
    fun i ↦ by dsimp only; split_ifs with h; exacts [one_ne_zero, h],
    fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi⟩

private lemma signVarSet_nonempty {n : ℕ} (u : Fin n → ℝ) :
    {k : ℕ | ∃ y, IsRealSignCompletion u y ∧ signVarStrict y = k}.Nonempty :=
  let ⟨y, hy⟩ := exists_isRealSignCompletion u; ⟨signVarStrict y, y, hy, rfl⟩

private lemma signVarSet_bddAbove {n : ℕ} (u : Fin n → ℝ) :
    BddAbove {k : ℕ | ∃ y, IsRealSignCompletion u y ∧ signVarStrict y = k} :=
  ⟨n - 1, fun _ ⟨y, _, hy⟩ ↦ hy ▸ signVarStrict_le y⟩

/-- Any real sign completion `y` of `u` gives an upper bound on `signVarMin u`. -/
theorem signVarMin_le_of_isRealSignCompletion {n : ℕ} {u y : Fin n → ℝ}
    (h : IsRealSignCompletion u y) : signVarMin u ≤ signVarStrict y := by
  rw [signVarMin_def]; exact Nat.sInf_le ⟨y, h, rfl⟩

/-- Any real sign completion `y` of `u` gives a lower bound on `signVarMax u`. -/
theorem le_signVarMax_of_isRealSignCompletion {n : ℕ} {u y : Fin n → ℝ}
    (h : IsRealSignCompletion u y) : signVarStrict y ≤ signVarMax u := by
  rw [signVarMax_def]; exact le_csSup (signVarSet_bddAbove u) ⟨y, h, rfl⟩

private lemma exists_isRealSignCompletion_signVarMin {n : ℕ} (u : Fin n → ℝ) :
    ∃ y, IsRealSignCompletion u y ∧ signVarStrict y = signVarMin u := by
  rw [signVarMin_def]; exact Nat.sInf_mem (signVarSet_nonempty u)

private lemma exists_isRealSignCompletion_signVarMax {n : ℕ} (u : Fin n → ℝ) :
    ∃ y, IsRealSignCompletion u y ∧ signVarStrict y = signVarMax u := by
  rw [signVarMax_def]; exact Nat.sSup_mem (signVarSet_nonempty u) (signVarSet_bddAbove u)

/-- For every finite real vector `u`, `signVarMin u ≤ signVarMax u`. -/
theorem signVarMin_le_signVarMax {n : ℕ} (u : Fin n → ℝ) : signVarMin u ≤ signVarMax u :=
  let ⟨_, hy, hymin⟩ := exists_isRealSignCompletion_signVarMin u
  hymin ▸ le_signVarMax_of_isRealSignCompletion hy

private lemma altSignMatrix_mulVec_apply {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    (altSignMatrix n ℝ *ᵥ y) i = (-1 : ℝ) ^ i.val * y i := by
        rw [altSignMatrix_def, mulVec_diagonal]

private lemma altSignMatrix_mulVec_involutive {n : ℕ} (y : Fin n → ℝ) :
    altSignMatrix n ℝ *ᵥ (altSignMatrix n ℝ *ᵥ y) = y := by
  rw [mulVec_mulVec, altSignMatrix_mul_self, one_mulVec]

private lemma isRealSignCompletion_altSign_iff {n : ℕ} {u y : Fin n → ℝ} :
    IsRealSignCompletion (altSignMatrix n ℝ *ᵥ u) (altSignMatrix n ℝ *ᵥ y) ↔
      IsRealSignCompletion u y := by
  simp only [isRealSignCompletion_iff, altSignMatrix_mulVec_apply]
  refine ⟨fun ⟨hy, huy⟩ ↦ ⟨fun i ↦ right_ne_zero_of_mul (hy i), fun i hi ↦
    mul_left_cancel₀ (pow_ne_zero i.val (by norm_num))
      (huy i (mul_ne_zero (pow_ne_zero _ (by norm_num)) hi))⟩,
    fun ⟨hy, huy⟩ ↦ ⟨fun i ↦ mul_ne_zero (pow_ne_zero _ (by norm_num)) (hy i),
      fun i hi ↦ by rw [huy i (right_ne_zero_of_mul hi)]⟩⟩

/-- For a totally nonzero real vector `y`, the strict sign variations of `y` and of the
alternating-sign image `altSignMatrix n ℝ *ᵥ y` sum to `n - 1`. -/
theorem signVarStrict_add_altSign {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, y i ≠ 0) :
    signVarStrict y + signVarStrict (altSignMatrix n ℝ *ᵥ y) = n - 1 := by
  classical
  rw [signVarStrict_def, signVarStrict_def]
  have hfilter :
      (Finset.univ.filter fun i : Fin (n - 1) ↦
          (altSignMatrix n ℝ *ᵥ y) ⟨i.val, by omega⟩ *
            (altSignMatrix n ℝ *ᵥ y) ⟨i.val + 1, by omega⟩ < 0) =
        Finset.univ.filter fun i : Fin (n - 1) ↦
          ¬ (y ⟨i.val, by omega⟩ * y ⟨i.val + 1, by omega⟩ < 0) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, altSignMatrix_mulVec_apply]
    have hsq : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1 := by rw [← mul_pow]; norm_num
    have hprod :
        ((-1 : ℝ) ^ i.val * y ⟨i.val, by omega⟩) * ((-1 : ℝ) ^ (i.val + 1) * y ⟨i.val +
            1, by omega⟩) =
        -(y ⟨i.val, by omega⟩ * y ⟨i.val + 1, by omega⟩) := by
      calc _ = -(((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val) *
              (y ⟨i.val, by omega⟩ * y ⟨i.val + 1, by omega⟩)) := by rw [pow_succ]; ring
        _ = _ := by rw [hsq, one_mul]
    rw [hprod]
    have hne : y ⟨i.val, by omega⟩ * y ⟨i.val + 1, by omega⟩ ≠ 0 := mul_ne_zero (hy _) (hy _)
    exact ⟨fun h1 h2 ↦ by linarith, fun h1 ↦ by
      have := lt_of_le_of_ne (not_lt.mp h1) hne.symm; linarith⟩
  rw [hfilter, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Complementarity between minimum and maximum sign variations under alternating sign reversal:
`signVarMin u + signVarMax (altSignMatrix n ℝ *ᵥ u) = n - 1`. -/
theorem signVarMin_add_signVarMax_altSign {n : ℕ} (u : Fin n → ℝ) :
    signVarMin u + signVarMax (altSignMatrix n ℝ *ᵥ u) = n - 1 := by
  apply le_antisymm
  · obtain ⟨y, hy, hymax⟩ := exists_isRealSignCompletion_signVarMax (altSignMatrix n ℝ *ᵥ u)
    set z : Fin n → ℝ := altSignMatrix n ℝ *ᵥ y
    have hzy : altSignMatrix n ℝ *ᵥ z = y := altSignMatrix_mulVec_involutive y
    have hz : IsRealSignCompletion u z := by
      rw [← isRealSignCompletion_altSign_iff, hzy]; exact hy
    have := signVarMin_le_of_isRealSignCompletion hz
    have := signVarStrict_add_altSign hz.1; rw [hzy] at this; omega
  · obtain ⟨z, hz, hzmin⟩ := exists_isRealSignCompletion_signVarMin u
    have := le_signVarMax_of_isRealSignCompletion (isRealSignCompletion_altSign_iff.mpr hz)
    have := signVarStrict_add_altSign hz.1; omega

/-- Scaling a vector by a nonzero real scalar preserves `signVarStrict`. -/
theorem signVarStrict_smul_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0) (y : Fin n → ℝ) :
    signVarStrict (c • y) = signVarStrict y := by
  classical
  rw [signVarStrict_def, signVarStrict_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
  have hsq : 0 < c * c := mul_self_pos.mpr hc
  have hmul : (c * y ⟨i.val, by omega⟩) * (c * y ⟨i.val + 1, by omega⟩) =
      (c * c) * (y ⟨i.val, by omega⟩ * y ⟨i.val + 1, by omega⟩) := by ring
  rw [hmul, mul_neg_iff]
  exact ⟨fun h ↦ h.elim And.right fun ⟨h1, _⟩ ↦ by linarith, fun h ↦ Or.inl ⟨hsq, h⟩⟩

/-- Scaling a vector by a nonzero real scalar preserves `signVarMin`. -/
theorem signVarMin_smul_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0) (u : Fin n → ℝ) :
    signVarMin (c • u) = signVarMin u := by
  have hset :
      {k : ℕ | ∃ y, IsRealSignCompletion (c • u) y ∧ signVarStrict y = k} =
        {k : ℕ | ∃ y, IsRealSignCompletion u y ∧ signVarStrict y = k} := by
    ext k; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨c⁻¹ • y, ⟨fun i ↦ mul_ne_zero (inv_ne_zero hc) (hy.1 i), fun i hi ↦ ?_⟩,
        signVarStrict_smul_of_ne_zero (inv_ne_zero hc) y⟩
      have heq := hy.2 i (mul_ne_zero hc hi)
      simp only [Pi.smul_apply, smul_eq_mul] at heq ⊢; rw [heq, inv_mul_cancel_left₀ hc]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨c • y, ⟨fun i ↦ mul_ne_zero hc (hy.1 i), fun i hi ↦ ?_⟩,
        signVarStrict_smul_of_ne_zero hc y⟩
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢; rw [hy.2 i (right_ne_zero_of_mul hi)]
  rw [signVarMin_def, signVarMin_def, hset]

/-- Scaling a vector by a nonzero real scalar preserves `signVarMax`. -/
theorem signVarMax_smul_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0) (u : Fin n → ℝ) :
    signVarMax (c • u) = signVarMax u := by
  have h1 := signVarMin_add_signVarMax_altSign (altSignMatrix n ℝ *ᵥ (c • u))
  have h2 := signVarMin_add_signVarMax_altSign (altSignMatrix n ℝ *ᵥ u)
  rw [altSignMatrix_mulVec_involutive] at h1; rw [altSignMatrix_mulVec_involutive] at h2
  rw [mulVec_smul, signVarMin_smul_of_ne_zero hc] at h1; omega

private lemma signVarStrict_ne_of_update_neg_at {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hy : ∀ i, y i ≠ 0) (i₀ : Fin n) (hbdry : i₀.val = 0 ∨ i₀.val = n - 1) :
    signVarStrict (Function.update y i₀ (-y i₀)) ≠ signVarStrict y := by
  classical
  let y' : Fin n → ℝ := Function.update y i₀ (-y i₀)
  let P : Fin (n - 1) → Prop := fun i ↦ y ⟨i.val, by omega⟩ * y ⟨i.val + 1, by omega⟩ < 0
  let Q : Fin (n - 1) → Prop := fun i ↦ y' ⟨i.val, by omega⟩ * y' ⟨i.val + 1, by omega⟩ < 0
  let j₀ : Fin (n - 1) := if i₀.val = 0 then ⟨0, by omega⟩ else ⟨n - 2, by omega⟩
  have hagree : ∀ j : Fin (n - 1), j ≠ j₀ → (Q j ↔ P j) := fun j hj ↦ by
    have h1 : (⟨j.val, by omega⟩ : Fin n) ≠ i₀ := fun heq ↦ by
      have hval : j.val = i₀.val := congrArg Fin.val heq
      rcases hbdry with h0 | hlast
      · exact hj (Fin.ext (by simp [j₀, h0, hval]))
      · omega
    have h2 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ i₀ := fun heq ↦ by
      have hval : j.val + 1 = i₀.val := congrArg Fin.val heq
      rcases hbdry with h0 | hlast
      · omega
      · exact hj (Fin.ext (by simp [j₀, show i₀.val ≠ 0 by omega]; omega))
    simp only [Q, P, y', Function.update_of_ne h1, Function.update_of_ne h2]
  have hflip : Q j₀ ↔ ¬ P j₀ := by
    have hneg : y' ⟨j₀.val, by omega⟩ * y' ⟨j₀.val + 1, by omega⟩ =
        -(y ⟨j₀.val, by omega⟩ * y ⟨j₀.val + 1, by omega⟩) := by
      rcases hbdry with h0 | hlast
      · have hj0 : j₀.val = 0 := by simp [j₀, h0]
        simp only [y', show (⟨j₀.val, by omega⟩ : Fin n) = i₀ from Fin.ext (by dsimp; omega),
          Function.update_self, Function.update_of_ne (show (⟨j₀.val + 1, by omega⟩ : Fin n) ≠ i₀
            from fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]; ring
      · have hj0 : j₀.val = n - 2 := by simp [j₀, show i₀.val ≠ 0 by omega]
        simp only [y', show (⟨j₀.val + 1, by omega⟩ : Fin n) = i₀ from Fin.ext (by dsimp; omega),
          Function.update_self, Function.update_of_ne (show (⟨j₀.val, by omega⟩ : Fin n) ≠ i₀
            from fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]; ring
    simp only [Q, P, hneg]
    have hne : y ⟨j₀.val, by omega⟩ * y ⟨j₀.val + 1, by omega⟩ ≠ 0 := mul_ne_zero (hy _) (hy _)
    exact ⟨fun h1 h2 ↦ by linarith, fun h1 ↦ by
      have := lt_of_le_of_ne (not_lt.mp h1) hne.symm; linarith⟩
  have hset_eq : (Finset.univ.filter Q).erase j₀ = (Finset.univ.filter P).erase j₀ := by
    ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j = j₀ <;> simp [hj, hagree]
  rw [signVarStrict_def, signVarStrict_def]
  change (Finset.univ.filter Q).card ≠ (Finset.univ.filter P).card
  by_cases hP : P j₀
  · have h1 := Finset.card_erase_add_one (a := j₀) (s := Finset.univ.filter P) (by simp [hP])
    rw [← hset_eq, Finset.erase_eq_of_notMem (by simp [hflip, hP])] at h1; omega
  · have h1 := Finset.card_erase_add_one (a := j₀) (s := Finset.univ.filter Q)
      (by simp [hflip.mpr hP])
    rw [hset_eq, Finset.erase_eq_of_notMem (by simp [hP])] at h1; omega

/-- If a nonzero real vector `u` of positive length has equal minimum and maximum sign variations,
then both its first and last entries are nonzero. -/
theorem ne_zero_boundary_of_signVarMin_eq_signVarMax {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ}
    (hu : u ≠ 0) (heq : signVarMin u = signVarMax u) :
    u ⟨0, hn⟩ ≠ 0 ∧ u ⟨n - 1, by omega⟩ ≠ 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    have h0 : u ⟨0, hn⟩ ≠ 0 := fun h0 ↦ hu (by
      ext i; rw [show i = ⟨0, hn⟩ from Fin.ext (by omega), h0]; rfl)
    exact ⟨h0, h0⟩
  · obtain ⟨y, hy⟩ := exists_isRealSignCompletion u
    have hconst : ∀ y', IsRealSignCompletion u y' → signVarStrict y' = signVarStrict y := by
      intro y' hy'
      have := signVarMin_le_of_isRealSignCompletion hy
      have := le_signVarMax_of_isRealSignCompletion hy
      have := signVarMin_le_of_isRealSignCompletion hy'
      have := le_signVarMax_of_isRealSignCompletion hy'; omega
    have hbdry : ∀ i₀ : Fin n, (i₀.val = 0 ∨ i₀.val = n - 1) → u i₀ ≠ 0 := fun i₀ hi₀ hu0 ↦ by
      refine signVarStrict_ne_of_update_neg_at (by omega) hy.1 i₀ hi₀
        (hconst _ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩)
      · by_cases h : i = i₀
        · subst h; simp [hy.1 i]
        · simp [h, hy.1 i]
      · simp [Function.update_of_ne (show i ≠ i₀ from fun h ↦ hi (h ▸ hu0)), hy.2 i hi]
    exact ⟨hbdry ⟨0, hn⟩ (Or.inl rfl), hbdry ⟨n - 1, by omega⟩ (Or.inr rfl)⟩

private lemma pos_of_mul_chain {a b c : ℝ} (hb : b ≠ 0) (hab : 0 < a * b) (hbc : 0 < b * c) :
    0 < a * c :=
  pos_of_mul_pos_right (by nlinarith [mul_pos hab hbc]) (mul_self_pos.mpr hb).le

private lemma neg_of_mul_chain {a b c : ℝ} (hb : b ≠ 0) (hab : a * b < 0) (hbc : 0 < b * c) :
    a * c < 0 :=
  neg_of_mul_neg_right (by nlinarith [mul_neg_of_neg_of_pos hab hbc]) (mul_self_pos.mpr hb).le

private lemma sign_const_of_no_change {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, y i ≠ 0)
    {a b : ℕ} (hab : a ≤ b) (hb : b < n)
    (hno : ∀ j : ℕ, a ≤ j → (hj : j < b) → 0 < y ⟨j, by omega⟩ * y ⟨j + 1, by omega⟩) :
    0 < y ⟨a, by omega⟩ * y ⟨b, hb⟩ := by
  have hrun : ∀ d : ℕ, (hd : a + d ≤ b) → 0 < y ⟨a, by omega⟩ * y ⟨a + d, by omega⟩ := by
    intro d; induction d with
    | zero => intro _; exact mul_self_pos.mpr (hy _)
    | succ d ih =>
      intro hd; exact pos_of_mul_chain (hy _) (ih (by omega)) (hno _ (by omega) (by omega))
  have h := hrun (b - a) (by omega)
  rwa [show (⟨a + (b - a), by omega⟩ : Fin n) = ⟨b, hb⟩ from Fin.ext (by dsimp; omega)] at h

private lemma exists_alternating_subseq_aux {n k : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, y i ≠ 0) (hk : signVarStrict y = k) :
    ∃ f : Fin (k + 1) ↪o Fin n, f ⟨k, Nat.lt_succ_self k⟩ = ⟨n - 1, by omega⟩ ∧
      0 < y ⟨0, hn⟩ * y (f 0) ∧
      ∀ r : Fin (k + 1), 0 < (-1 : ℝ) ^ (k - r.val) * (y (f r) * y ⟨n - 1, by omega⟩) := by
  classical
  let S : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i : Fin (n - 1) ↦ y ⟨i.val, by omega⟩ * y ⟨i.val + 1, by omega⟩ < 0
  have hScard : S.card = k := by rw [← signVarStrict_def]; exact hk
  let lift : Fin (n - 1) → Fin n := fun i ↦ ⟨i.val, by omega⟩
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hnotmem : lastIdx ∉ S.image lift := by
    simp only [Finset.mem_image]; rintro ⟨i, _, hi⟩
    have := congrArg Fin.val hi; dsimp only [lift, lastIdx] at this; omega
  let T : Finset (Fin n) := insert lastIdx (S.image lift)
  have hTcard : T.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _
      (fun _ _ h ↦ Fin.ext (by simpa [lift] using congrArg Fin.val h)), hScard]
  let f : Fin (k + 1) ↪o Fin n := T.orderEmbOfFin hTcard
  have hrange : Set.range f = (T : Set (Fin n)) := Finset.range_orderEmbOfFin T hTcard
  have hf_last : f ⟨k, Nat.lt_succ_self k⟩ = lastIdx := by
    obtain ⟨r₀, hr₀⟩ : lastIdx ∈ Set.range f := by rw [hrange]; exact Finset.mem_insert_self _ _
    exact le_antisymm (Fin.mk_le_mk.mpr (by omega))
      (hr₀ ▸ f.monotone (Fin.mk_le_mk.mpr (by omega)))
  have hmem_range_S : ∀ j : ℕ, (hj : j < n - 1) → (⟨j, hj⟩ : Fin (n - 1)) ∈ S →
      ∃ q : Fin (k + 1), f q = ⟨j, by omega⟩ := fun j hj hjS ↦ by
    have hjT : (⟨j, by omega⟩ : Fin n) ∈ (T : Set (Fin n)) :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨j, hj⟩, hjS, rfl⟩)
    rwa [← hrange] at hjT
  have hpos_notS : ∀ j : ℕ, (hj : j < n - 1) → (⟨j, hj⟩ : Fin (n - 1)) ∉ S →
      0 < y ⟨j, by omega⟩ * y ⟨j + 1, by omega⟩ := fun j hj hnot ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact lt_of_le_of_ne hnot (mul_ne_zero (hy _) (hy _)).symm
  have h0_sign : 0 < y ⟨0, hn⟩ * y (f 0) :=
    sign_const_of_no_change hy (Nat.zero_le _) (f 0).isLt fun j _ hj ↦
      hpos_notS j (by have := (f 0).isLt; omega) fun hjS ↦ by
        obtain ⟨q, hq⟩ := hmem_range_S j (by have := (f 0).isLt; omega) hjS
        have hle := f.monotone (Fin.zero_le q); rw [hq] at hle; exact absurd hle (by simp; omega)
  have hadj : ∀ r : Fin k, y (f r.castSucc) * y (f r.succ) < 0 := fun r ↦ by
    have hlt_f : (f r.castSucc).val < (f r.succ).val := f.strictMono Fin.castSucc_lt_succ
    have hlt_last : (f r.castSucc).val < n - 1 := by have := (f r.succ).isLt; omega
    have hmemS : (⟨(f r.castSucc).val, hlt_last⟩ : Fin (n - 1)) ∈ S := by
      have hmemT : f r.castSucc ∈ T := Finset.orderEmbOfFin_mem T hTcard r.castSucc
      simp only [T, Finset.mem_insert, Finset.mem_image] at hmemT
      rcases hmemT with heq | ⟨i, hiS, hi⟩
      · exfalso; have := congrArg Fin.val heq; dsimp only [lastIdx] at this; omega
      · exact (show i = ⟨(f r.castSucc).val, hlt_last⟩ from
          Fin.ext (by simpa [lift] using congrArg Fin.val hi)) ▸ hiS
    have hsame : 0 < y ⟨(f r.castSucc).val + 1, by omega⟩ * y (f r.succ) :=
      sign_const_of_no_change hy (by omega) (f r.succ).isLt fun j hj1 hj2 ↦
        hpos_notS j (by have := (f r.succ).isLt; omega) fun hjS ↦ by
          obtain ⟨q, hq⟩ := hmem_range_S j (by have := (f r.succ).isLt; omega) hjS
          have hq1 : r.val < q.val := by
            by_contra hle; have h := f.monotone (show q ≤ r.castSucc by simp [Fin.le_def]; omega)
            rw [hq] at h; exact absurd h (by simp [Fin.le_def]; omega)
          have hq2 : q.val < r.val + 1 := by
            by_contra hle; have h := f.monotone (show r.succ ≤ q by simp [Fin.le_def]; omega)
            rw [hq] at h; exact absurd h (by simp [Fin.le_def]; omega)
          omega
    exact neg_of_mul_chain (hy _) (Finset.mem_filter.mp hmemS).2 hsame
  refine ⟨f, hf_last, h0_sign, ?_⟩
  have hrev : ∀ d : ℕ, (hd : d ≤ k) →
      0 < (-1 : ℝ) ^ d * (y (f ⟨k - d, by omega⟩) * y lastIdx) := by
    intro d; induction d with
    | zero => intro _; simp [hf_last, mul_self_pos.mpr (hy _)]
    | succ d ih =>
      intro hd; let r : Fin k := ⟨k - (d + 1), by omega⟩
      have hneg : y (f ⟨k - (d + 1), by omega⟩) * y (f ⟨k - d, by omega⟩) < 0 := by
        have h := hadj r
        rwa [show r.castSucc = (⟨k - (d + 1), by omega⟩ : Fin (k + 1)) from Fin.ext rfl,
          show r.succ = (⟨k - d, by omega⟩ : Fin (k + 1)) from Fin.ext (by dsimp [r]; omega)] at h
      have h3 := pos_of_mul_chain (hy _) (show 0 < (-y (f ⟨k - (d + 1), by omega⟩)) *
        y (f ⟨k - d, by omega⟩) by linarith)
        (show 0 < y (f ⟨k - d, by omega⟩) * ((-1 : ℝ) ^ d * y lastIdx) by linarith [ih (by omega)])
      rw [pow_succ]; linarith
  intro r; have h := hrev (k - r.val) (Nat.sub_le k r.val)
  rwa [show (⟨k - (k - r.val), by omega⟩ : Fin (k + 1)) = r from Fin.ext (by dsimp; omega)] at h

/-- Any totally nonzero vector `y : Fin n → ℝ` (`n > 0`) with `signVarStrict y = k` admits a
strictly increasing subsequence `f : Fin (k + 1) ↪o Fin n` ending at `n - 1` whose entries
strictly alternate signs relative to `y (n - 1)`. -/
theorem exists_alternating_subseq_of_signVarStrict {n k : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, y i ≠ 0) (hk : signVarStrict y = k) :
    ∃ f : Fin (k + 1) ↪o Fin n, f ⟨k, Nat.lt_succ_self k⟩ = ⟨n - 1, by omega⟩ ∧
      ∀ r : Fin (k + 1), 0 < (-1 : ℝ) ^ (k - r.val) * (y (f r) * y ⟨n - 1, by omega⟩) :=
  let ⟨f, hlast, _, halt⟩ := exists_alternating_subseq_aux hn hy hk; ⟨f, hlast, halt⟩

/-- If a nonzero real vector `u` of positive length satisfies `signVarMin u = k` and
`signVarMax u = k`, then the product of its endpoints has sign `(-1)^k`. -/
theorem endpoint_sign_of_signVarMin_eq_signVarMax {n k : ℕ} (hn : 0 < n) {u : Fin n → ℝ}
    (hu : u ≠ 0) (hmin : signVarMin u = k) (hmax : signVarMax u = k) :
    0 < (-1 : ℝ) ^ k * (u ⟨0, hn⟩ * u ⟨n - 1, by omega⟩) := by
  have ⟨h0, hlast⟩ := ne_zero_boundary_of_signVarMin_eq_signVarMax hn hu (hmin.trans hmax.symm)
  obtain ⟨y, hy⟩ := exists_isRealSignCompletion u
  have hsy : signVarStrict y = k := by
    have := signVarMin_le_of_isRealSignCompletion hy
    have := le_signVarMax_of_isRealSignCompletion hy; omega
  obtain ⟨f, _, h0f, halt⟩ := exists_alternating_subseq_aux hn hy.1 hsy
  have h2 : 0 < y (f 0) * ((-1 : ℝ) ^ k * y ⟨n - 1, by omega⟩) := by
    have := halt 0; simp only [Fin.val_zero, Nat.sub_zero] at this; linarith
  have h3 := pos_of_mul_chain (hy.1 _) h0f h2
  rw [← hy.2 ⟨0, hn⟩ h0, ← hy.2 ⟨n - 1, by omega⟩ hlast]; linarith

end SignVariation

/-! ### 2. Plücker sign-variation bounds and eigenvector oscillation -/

section EigenvectorOscillation

open Polynomial

private def pluckerOfStrictMono {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    PluckerIdx n k :=
  ⟨Finset.univ.image f, by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]⟩

private lemma pluckerOfStrictMono_emb {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    (pluckerOfStrictMono hf).emb = f := by
  have heq : OrderEmbedding.ofStrictMono f hf = (pluckerOfStrictMono hf).emb :=
    Finset.orderEmbOfFin_unique' (pluckerOfStrictMono hf).property fun i ↦ by
      simp [pluckerOfStrictMono, OrderEmbedding.ofStrictMono]
  ext1 r; exact (congrFun (congrArg DFunLike.coe heq) r).symm

private lemma eq_zero_of_det_ne_zero_mulVec_eq_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hdet : M.det ≠ 0) {w : Fin m → ℝ} (hMw : M *ᵥ w = 0) : w = 0 := by
  have hmul : M⁻¹ *ᵥ (M *ᵥ w) = w := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  rw [hMw, mulVec_zero] at hmul; exact hmul.symm

/-- **Chebyshev / Plücker upper bound on sign variations**: if `u_cols` is an `n × (k + 1)` real
matrix (`k < n`) whose Plücker vector is everywhere strictly positive, then every nonzero vector
`v = u_cols *ᵥ c` in its column span satisfies `signVarMax v ≤ k`. -/
theorem signVarMax_le_of_pluckerVec_pos {n k : ℕ} (hkn : k < n)
    {u_cols : Matrix (Fin n) (Fin (k + 1)) ℝ}
    (hpos : ∀ I : PluckerIdx n (k + 1), 0 < pluckerVec u_cols I)
    {c : Fin (k + 1) → ℝ} (hv : u_cols *ᵥ c ≠ 0) :
    signVarMax (u_cols *ᵥ c) ≤ k := by
  set v : Fin n → ℝ := u_cols *ᵥ c
  obtain ⟨y, hy, hymax⟩ := exists_isRealSignCompletion_signVarMax v
  rw [← hymax]; by_contra hgt; push Not at hgt
  set m : ℕ := signVarStrict y
  obtain ⟨f, _, hf_alt⟩ := exists_alternating_subseq_of_signVarStrict (by omega) hy.1 rfl
  let g : Fin (k + 2) → Fin n := fun r ↦ f ⟨r.val, by omega⟩
  have hg_mono : StrictMono g := fun a b hab ↦ f.strictMono (Fin.mk_lt_mk.mpr hab)
  set s₀ : ℝ := (-1 : ℝ) ^ m * y ⟨n - 1, by omega⟩
  have hs₀_ne : s₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (hy.1 _)
  have hsign_v : ∀ r : Fin (k + 2), 0 ≤ (-1 : ℝ) ^ r.val * (s₀ * v (g r)) := fun r ↦ by
    by_cases hv0 : v (g r) = 0
    · simp [hv0]
    · rw [← hy.2 (g r) hv0]
      have hpow : (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - r.val) := by
        rw [← pow_add, show r.val + m = (m - r.val) + 2 * r.val by omega, pow_add,
          (even_two_mul r.val).neg_one_pow, mul_one]
      have h := hf_alt ⟨r.val, by omega⟩
      have heq : (-1 : ℝ) ^ r.val * (s₀ * y (g r)) =
          (-1 : ℝ) ^ (m - r.val) * (y (g r) * y ⟨n - 1, by omega⟩) := by
        rw [← hpow]; dsimp only [s₀]; ring
      linarith
  let M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
    of fun r j ↦ Fin.cases (v (g r)) (fun j' ↦ u_cols (g r) j') j
  have hMdet : M.det = 0 := by
    let w : Fin (k + 2) → ℝ := Fin.cases (-1) c
    have hw_ne : w ≠ 0 := fun hw0 ↦ by have := congrFun hw0 0; simp [w] at this
    have hMw : M *ᵥ w = 0 := by
      ext r; change ∑ j : Fin (k + 2), M r j * w j = 0; rw [Fin.sum_univ_succ]
      simp only [M, w, of_apply, Fin.cases_zero, Fin.cases_succ]
      have hvc : ∑ j : Fin (k + 1), u_cols (g r) j * c j = v (g r) := rfl
      linarith
    by_contra hdet_ne; exact hw_ne (eq_zero_of_det_ne_zero_mulVec_eq_zero hdet_ne hMw)
  have hexpand := det_succ_column_zero M; rw [hMdet] at hexpand
  have hminor_eq : ∀ r : Fin (k + 2),
      (M.submatrix r.succAbove Fin.succ).det =
        pluckerVec u_cols (pluckerOfStrictMono (hg_mono.comp r.strictMono_succAbove)) := fun r ↦ by
    change (M.submatrix r.succAbove Fin.succ).det =
      (u_cols.submatrix (pluckerOfStrictMono (hg_mono.comp r.strictMono_succAbove)).emb id).det
    rw [pluckerOfStrictMono_emb]; rfl
  have hsum_zero :
      ∑ r : Fin (k + 2), ((-1 : ℝ) ^ r.val * (s₀ * v (g r))) *
        pluckerVec u_cols (pluckerOfStrictMono (hg_mono.comp r.strictMono_succAbove)) = 0 := by
    have h0 : ∑ i : Fin (k + 2), s₀ * ((-1 : ℝ) ^ (i : ℕ) * M i 0 *
        (M.submatrix i.succAbove Fin.succ).det) = 0 := by
      rw [← Finset.mul_sum, ← hexpand, mul_zero]
    rw [← h0]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hminor_eq r]; simp only [M, of_apply, Fin.cases_zero]; ring
  have hall_zero : ∀ r : Fin (k + 2), v (g r) = 0 := fun r ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg (hsign_v r) (hpos _).le).mp hsum_zero r (Finset.mem_univ r)
    rcases mul_eq_zero.mp hterm with h1 | h2
    · exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
        (pow_ne_zero _ (by norm_num)))).resolve_left hs₀_ne
    · exact absurd h2 (hpos _).ne'
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := u_cols.submatrix (g ∘ Fin.succ) id
  have hN_det : N.det ≠ 0 := by
    have hsucc : StrictMono (g ∘ Fin.succ) :=
      hg_mono.comp (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)
    have hNeq : N.det = pluckerVec u_cols (pluckerOfStrictMono hsucc) := by
      change (u_cols.submatrix (g ∘ Fin.succ) id).det =
        (u_cols.submatrix (pluckerOfStrictMono hsucc).emb id).det
      rw [pluckerOfStrictMono_emb]
    rw [hNeq]; exact (hpos _).ne'
  have hc0 : c = 0 := eq_zero_of_det_ne_zero_mulVec_eq_zero hN_det (funext fun a ↦ hall_zero a.succ)
  exact hv (show v = 0 by dsimp only [v]; rw [hc0, mulVec_zero])

/-- Variant of `signVarMax_le_of_pluckerVec_pos` allowing the Plücker vector to be either
everywhere strictly positive or everywhere strictly negative. -/
theorem signVarMax_le_of_pluckerVec_pos_or_neg {n k : ℕ} (hkn : k < n)
    {u_cols : Matrix (Fin n) (Fin (k + 1)) ℝ}
    (hsign : (∀ I : PluckerIdx n (k + 1), 0 < pluckerVec u_cols I) ∨
      (∀ I : PluckerIdx n (k + 1), pluckerVec u_cols I < 0))
    {c : Fin (k + 1) → ℝ} (hv : u_cols *ᵥ c ≠ 0) :
    signVarMax (u_cols *ᵥ c) ≤ k := by
  rcases hsign with hpos | hneg
  · exact signVarMax_le_of_pluckerVec_pos hkn hpos hv
  · let D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      diagonal (fun j : Fin (k + 1) ↦ if j = 0 then (-1 : ℝ) else 1)
    have hD_det : D.det = -1 := by rw [det_diagonal, Fin.prod_univ_succ]; simp
    have hD_sq : D * D = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; split_ifs <;> norm_num
    have hpos' : ∀ I : PluckerIdx n (k + 1), 0 < pluckerVec (u_cols * D) I := fun I ↦ by
      rw [pluckerVec_mul, hD_det, Pi.smul_apply, smul_eq_mul]; linarith [hneg I]
    have hvc : (u_cols * D) *ᵥ (D *ᵥ c) = u_cols *ᵥ c := by
      rw [mulVec_mulVec, Matrix.mul_assoc, hD_sq, Matrix.mul_one]
    rw [← hvc] at hv ⊢
    exact signVarMax_le_of_pluckerVec_pos hkn hpos' hv

private lemma eq_of_strictAnti_prod_X_sub_C {n : ℕ} {lam lam' : Fin n → ℝ}
    (hanti : StrictAnti lam) (hanti' : StrictAnti lam')
    (heq : ∏ j : Fin n, (X - C (lam j)) = ∏ j : Fin n, (X - C (lam' j))) :
    lam = lam' := by
  have hmem : ∀ {f g : Fin n → ℝ},
      (∏ j : Fin n, (X - C (f j)) = ∏ j : Fin n, (X - C (g j))) →
      ∀ i, ∃ j, g j = f i := fun {f g} h i ↦ by
    have hroot : (∏ j : Fin n, (X - C (g j))).eval (f i) = 0 := by
      rw [← h, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [eval_prod] at hroot
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hroot
    exact ⟨j, (sub_eq_zero.mp (by simpa using hj)).symm⟩
  have hset : Finset.univ.image lam = Finset.univ.image lam' := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hmem heq i, fun ⟨j, hj⟩ ↦ hj ▸ hmem heq.symm j⟩
  have hcard : (Finset.univ.image lam).card = n := by
    rw [Finset.card_image_of_injective _ hanti.injective, Finset.card_univ, Fintype.card_fin]
  have hf1 : OrderEmbedding.ofStrictMono (lam ∘ Fin.rev)
      (fun _ _ h ↦ hanti (Fin.rev_lt_rev.mpr h)) = (Finset.univ.image lam).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard fun i ↦ Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, rfl⟩
  have hf2 : OrderEmbedding.ofStrictMono (lam' ∘ Fin.rev)
      (fun _ _ h ↦ hanti' (Fin.rev_lt_rev.mpr h)) = (Finset.univ.image lam).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard fun i ↦ by
      rw [hset]; exact Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, rfl⟩
  ext i; simpa [OrderEmbedding.ofStrictMono] using
    congrFun (congrArg DFunLike.coe (hf1.trans hf2.symm)) i.rev

private lemma exists_smul_of_eigenvector {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} {u w : Fin n → Fin n → ℝ}
    (hanti : StrictAnti lam)
    (hwA : ∀ j, w j ᵥ* A = lam j • w j)
    (hUW : (of fun i j ↦ u j i) * (of fun j i ↦ w j i) = 1)
    {k : Fin n} {v : Fin n → ℝ} (hAv : A *ᵥ v = lam k • v) :
    v = (w k ⬝ᵥ v) • u k := by
  have hcoeff : ∀ j : Fin n, j ≠ k → w j ⬝ᵥ v = 0 := fun j hjk ↦ by
    have h1 : lam j * (w j ⬝ᵥ v) = lam k * (w j ⬝ᵥ v) := by
      calc lam j * (w j ⬝ᵥ v) = (lam j • w j) ⬝ᵥ v := by rw [smul_dotProduct, smul_eq_mul]
        _ = (w j ᵥ* A) ⬝ᵥ v := by rw [hwA j]
        _ = w j ⬝ᵥ (A *ᵥ v) := (dotProduct_mulVec (w j) A v).symm
        _ = lam k * (w j ⬝ᵥ v) := by rw [hAv, dotProduct_smul, smul_eq_mul]
    exact (mul_eq_zero.mp (by linarith : (lam j - lam k) * (w j ⬝ᵥ v) = 0)).resolve_left
      (sub_ne_zero.mpr (hanti.injective.ne hjk))
  have hv_eq : v = (of fun i j ↦ u j i) *ᵥ ((of fun j i ↦ w j i) *ᵥ v) := by
    rw [mulVec_mulVec, hUW, one_mulVec]
  ext i; rw [congrFun hv_eq i]
  simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · ring
  · intro j _ hjk; rw [show ∑ x, w j x * v x = 0 from hcoeff j hjk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma right_eigenvector_signVarMin_ge {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsOscillatory)
    {lam : Fin n → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin n, (X - C (lam j)))
    {k : Fin n} {v : Fin n → ℝ} (hv : v ≠ 0) (hAv : A *ᵥ v = lam k • v) :
    k.val ≤ signVarMin v := by
  obtain ⟨lam', u, w, hanti', hlam_pos, hcp', _, hwA, hwu, _, _, _, _, hUW, hWU, hpow⟩ :=
    hA.exists_oriented_spectral_decomposition hn
  have hlam : lam = lam' := eq_of_strictAnti_prod_X_sub_C hanti hanti' (hcp.symm.trans hcp')
  subst hlam
  have hv_smul : v = (w k ⬝ᵥ v) • u k := exists_smul_of_eigenvector hanti hwA hUW hAv
  have hc_ne : w k ⬝ᵥ v ≠ 0 := fun h0 ↦ hv (by rw [hv_smul, h0, zero_smul])
  rw [hv_smul, signVarMin_smul_of_ne_zero hc_ne]
  obtain ⟨_, m, hm1, hTPm⟩ := isOscillatory_iff.mp hA
  let U : Matrix (Fin n) (Fin n) ℝ := of fun i j ↦ u j i
  let W : Matrix (Fin n) (Fin n) ℝ := of fun j i ↦ w j i
  let Dinv : Matrix (Fin n) (Fin n) ℝ := diagonal (fun j ↦ ((lam j) ^ m)⁻¹)
  have hAm_inv : (A ^ m)⁻¹ = U * Dinv * W := by
    apply Matrix.inv_eq_right_inv
    have hdiag : diagonal (fun j ↦ (lam j) ^ m) * Dinv = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j
      exact mul_inv_cancel₀ (pow_ne_zero m (hlam_pos j).ne')
    calc A ^ m * (U * Dinv * W)
        = U * (diagonal (fun j ↦ (lam j) ^ m) * (W * U) * Dinv) * W := by
          rw [hpow m]; simp only [U, W, Matrix.mul_assoc]
      _ = U * (diagonal (fun j ↦ (lam j) ^ m) * Dinv) * W := by rw [hWU, Matrix.mul_one]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hUW]
  let S : Matrix (Fin n) (Fin n) ℝ := altSignMatrix n ℝ
  let B : Matrix (Fin n) (Fin n) ℝ := S * (A ^ m)⁻¹ * S
  have hB_osc : B.IsOscillatory := (hTPm.altSign_inv).isOscillatory
  let μ : Fin n → ℝ := fun j ↦ ((lam j.rev) ^ m)⁻¹
  have hμ_pos : ∀ j, 0 < μ j := fun j ↦ inv_pos.mpr (pow_pos (hlam_pos _) m)
  have hμ_anti : StrictAnti μ := fun a b hab ↦
    inv_strictAnti₀ (pow_pos (hlam_pos _) m)
      (pow_lt_pow_left₀ (hanti (Fin.rev_lt_rev.mpr hab)) (hlam_pos _).le (by omega))
  have hS2 : S * S = 1 := altSignMatrix_mul_self n ℝ
  have hB_cp : B.charpoly = ∏ j : Fin n, (X - C (μ j)) := by
    have hWSU : (W * S) * (S * U) = 1 := by
      calc (W * S) * (S * U) = W * (S * S) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hS2, Matrix.mul_one, hWU]
    calc B.charpoly = ((S * U) * Dinv * (W * S)).charpoly := by
          simp only [B, hAm_inv, Matrix.mul_assoc]
      _ = ((W * S) * ((S * U) * Dinv)).charpoly := charpoly_mul_comm _ _
      _ = (((W * S) * (S * U)) * Dinv).charpoly := by simp only [Matrix.mul_assoc]
      _ = Dinv.charpoly := by rw [hWSU, Matrix.one_mul]
      _ = ∏ j : Fin n, (X - C (((lam j) ^ m)⁻¹)) := charpoly_diagonal _
      _ = ∏ j : Fin n, (X - C (μ j)) :=
        (Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ by simp [μ]).symm
  let r' : ℕ := n - 1 - k.val
  let V : Matrix (Fin n) (Fin (r' + 1)) ℝ :=
    of fun i a ↦ (S *ᵥ u (⟨a.val, by omega⟩ : Fin n).rev) i
  have hBV_col : ∀ j : Fin n, B *ᵥ (S *ᵥ u j.rev) = μ j • (S *ᵥ u j.rev) := fun j ↦ by
    have hWu : W *ᵥ u j.rev = Pi.single j.rev 1 := by
      ext l; simpa [W, mulVec, dotProduct, Pi.single_apply, eq_comm] using hwu l j.rev
    have hDinv_s : Dinv *ᵥ Pi.single j.rev (1 : ℝ) = μ j • Pi.single j.rev (1 : ℝ) := by
      ext l; simp only [Dinv, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with hl
      · subst hl; simp [μ]
      · simp
    have hUs : U *ᵥ Pi.single j.rev (1 : ℝ) = u j.rev := by
      ext i; simp [U, mulVec, dotProduct, Pi.single_apply]
    calc B *ᵥ (S *ᵥ u j.rev) = (S * (A ^ m)⁻¹ * (S * S)) *ᵥ u j.rev := by
          rw [mulVec_mulVec]; simp only [B, Matrix.mul_assoc]
      _ = S *ᵥ (U *ᵥ (Dinv *ᵥ (W *ᵥ u j.rev))) := by
          rw [hS2, Matrix.mul_one, hAm_inv, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = μ j • (S *ᵥ u j.rev) := by rw [hWu, hDinv_s, mulVec_smul, hUs, mulVec_smul]
  have hBV : B * V = V * diagonal (fun a : Fin (r' + 1) ↦ μ ⟨a.val, by omega⟩) := by
    ext i a
    rw [show (B * V) i a = (B *ᵥ (S *ᵥ u (⟨a.val, by omega⟩ : Fin n).rev)) i by
      simp [V, Matrix.mul_apply, mulVec, dotProduct], hBV_col, Pi.smul_apply, smul_eq_mul]
    simp [V, Matrix.mul_diagonal, mul_comm]
  have hV_inj : Function.Injective V.mulVec := fun c₁ c₂ hceq ↦ by
    have hSdiff :
        S *ᵥ (∑ a : Fin (r' + 1), (c₁ a - c₂ a) • u (⟨a.val, by omega⟩ : Fin n).rev) = 0 := by
      rw [mulVec_sum, show (0 : Fin n → ℝ) = V *ᵥ (c₁ - c₂) by rw [mulVec_sub, hceq, sub_self]]
      ext i; simp only [Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, V, mulVec,
        dotProduct, of_apply, Pi.sub_apply]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    have hlin : ∑ a : Fin (r' + 1), (c₁ a - c₂ a) • u (⟨a.val, by omega⟩ : Fin n).rev = 0 := by
      have := congrArg (S *ᵥ ·) hSdiff; rwa [altSignMatrix_mulVec_involutive, mulVec_zero] at this
    ext a₀
    have hdot := congrArg (w (⟨a₀.val, by omega⟩ : Fin n).rev ⬝ᵥ ·) hlin
    rw [dotProduct_zero, dotProduct_sum, Finset.sum_eq_single a₀] at hdot
    · rw [dotProduct_smul, smul_eq_mul, hwu, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        mul_one] at hdot
      exact sub_eq_zero.mp hdot
    · intro a _ ha
      have hne : (⟨a₀.val, by omega⟩ : Fin n).rev ≠ (⟨a.val, by omega⟩ : Fin n).rev := fun heq ↦
        ha (Fin.ext (congrArg Fin.val (Fin.rev_injective heq)).symm)
      rw [dotProduct_smul, smul_eq_mul, hwu, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hV_sign := hB_osc.exists_pluckerVec_pos_or_neg hμ_anti hμ_pos hB_cp (by omega) (by omega)
    (pluckerVec_ne_zero_of_injective_mulVec hV_inj) hBV
  have hVe : V *ᵥ Pi.single (Fin.last r') (1 : ℝ) = S *ᵥ u k := by
    ext i
    simp only [V, mulVec, dotProduct, of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show (⟨(Fin.last r').val, by omega⟩ : Fin n).rev = k by
      ext; simp only [Fin.val_rev, Fin.val_last, r']; omega]
  have hSuk_ne : S *ᵥ u k ≠ 0 := fun h0 ↦ by
    have hu0 : u k = 0 := by
      have := congrArg (S *ᵥ ·) h0; rwa [altSignMatrix_mulVec_involutive, mulVec_zero] at this
    have h1 := hwu k k
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hu0, dotProduct_zero] at h1; norm_num at h1
  have hmax_le : signVarMax (altSignMatrix n ℝ *ᵥ u k) ≤ r' := by
    change signVarMax (S *ᵥ u k) ≤ r'; rw [← hVe] at hSuk_ne ⊢
    exact signVarMax_le_of_pluckerVec_pos_or_neg (by omega) hV_sign hSuk_ne
  have hsum := signVarMin_add_signVarMax_altSign (u k); omega

private lemma last_entry_pos_of_plucker_pos {n : ℕ} (hn : 0 < n)
    {u : Fin n → Fin n → ℝ}
    (hu_plucker : ∀ (k : Fin n) (I : PluckerIdx n (k.val + 1)),
      0 < pluckerVec (of fun i (r : Fin (k.val + 1)) ↦ u ⟨r.val, by omega⟩ i) I)
    (k : Fin n) (huk_ne : u k ≠ 0)
    (hmin : signVarMin (u k) = k.val) (hmax : signVarMax (u k) = k.val) :
    0 < u k ⟨n - 1, by omega⟩ := by
  have ⟨_, hlast_ne⟩ :=
    ne_zero_boundary_of_signVarMin_eq_signVarMax hn huk_ne (hmin.trans hmax.symm)
  cases hk : k.val with
  | zero =>
    have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk; subst hk_eq
    let I0 : PluckerIdx n 1 :=
      pluckerOfStrictMono (f := fun _ : Fin 1 ↦ ⟨n - 1, by omega⟩) (fun a b hab ↦ by omega)
    have hpos := hu_plucker ⟨0, hn⟩ I0
    change 0 < ((of fun i (r : Fin 1) ↦ u ⟨r.val, by omega⟩ i).submatrix I0.emb id).det at hpos
    rw [det_fin_one, submatrix_apply, id_eq, of_apply] at hpos
    rwa [show I0.emb 0 = ⟨n - 1, by omega⟩ from congrFun (pluckerOfStrictMono_emb
      (f := fun _ : Fin 1 ↦ ⟨n - 1, by omega⟩) (fun a b hab ↦ by omega)) 0] at hpos
  | succ m =>
    obtain ⟨y, hy⟩ := exists_isRealSignCompletion (u k)
    have hsy : signVarStrict y = k.val := by
      have := signVarMin_le_of_isRealSignCompletion hy
      have := le_signVarMax_of_isRealSignCompletion hy; omega
    obtain ⟨f, hf_last, hf_alt⟩ := exists_alternating_subseq_of_signVarStrict hn hy.1 hsy
    let B : Matrix (Fin n) (Fin (k.val + 1)) ℝ :=
      of fun i (r : Fin (k.val + 1)) ↦ u ⟨r.val, by omega⟩ i
    let M : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) ℝ := B.submatrix f id
    have hM_pos : 0 < M.det := by
      have hMeq : M.det = pluckerVec B (pluckerOfStrictMono f.strictMono) := by
        change (B.submatrix f id).det =
          (B.submatrix (pluckerOfStrictMono f.strictMono).emb id).det
        rw [pluckerOfStrictMono_emb]
      rw [hMeq]; exact hu_plucker k _
    have hminor_pos : ∀ r : Fin (k.val + 1),
        0 < (M.submatrix r.succAbove (Fin.last k.val).succAbove).det := fun r ↦ by
      let kprev : Fin n := ⟨m, by omega⟩
      have hkm : kprev.val + 1 = k.val := by dsimp [kprev]; omega
      let g : Fin (kprev.val + 1) → Fin n := fun a ↦ f (r.succAbove ⟨a.val, by omega⟩)
      have hg_mono : StrictMono g := fun _ _ hab ↦
        f.strictMono (r.strictMono_succAbove (Fin.mk_lt_mk.mpr hab))
      have hdet_eq :
          (M.submatrix r.succAbove (Fin.last k.val).succAbove).det =
            pluckerVec (of fun i (c : Fin (kprev.val + 1)) ↦ u ⟨c.val, by omega⟩ i)
              (pluckerOfStrictMono hg_mono) := by
        change _ = ((of fun i (c : Fin (kprev.val + 1)) ↦ u ⟨c.val, by omega⟩ i).submatrix
          (pluckerOfStrictMono hg_mono).emb id).det
        rw [pluckerOfStrictMono_emb, ← det_reindex_self (finCongr hkm.symm)]
        congr 1; ext a b; simp only [reindex_apply, submatrix_apply, id_eq, M, B, g, of_apply,
          Fin.succAbove_last, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castSucc]
        rfl
      rw [hdet_eq]; exact hu_plucker kprev _
    have hy_last : y ⟨n - 1, by omega⟩ = u k ⟨n - 1, by omega⟩ := hy.2 _ hlast_ne
    have hsum_pos : 0 < M.det * u k ⟨n - 1, by omega⟩ := by
      rw [det_succ_column M (Fin.last k.val), Finset.sum_mul]
      refine Finset.sum_pos' (fun r _ ↦ ?_) ⟨Fin.last k.val, Finset.mem_univ _, ?_⟩
      · have hpow : (-1 : ℝ) ^ (r.val + k.val) = (-1 : ℝ) ^ (k.val - r.val) := by
          rw [show r.val + k.val = (k.val - r.val) + 2 * r.val by omega, pow_add,
            (even_two_mul r.val).neg_one_pow, mul_one]
        have hterm_nn : 0 ≤ (-1 : ℝ) ^ (k.val - r.val) * (u k (f r) * u k ⟨n - 1, by omega⟩) := by
          by_cases h0 : u k (f r) = 0
          · simp [h0]
          · rw [← hy.2 (f r) h0, ← hy_last]; exact (hf_alt r).le
        have hrw :
            (-1 : ℝ) ^ ((r : ℕ) + ((Fin.last k.val : Fin (k.val + 1)) : ℕ)) * M r (Fin.last k.val) *
              (M.submatrix r.succAbove (Fin.last k.val).succAbove).det * u k ⟨n - 1, by omega⟩ =
            ((-1 : ℝ) ^ (k.val - r.val) * (u k (f r) * u k ⟨n - 1, by omega⟩)) *
              (M.submatrix r.succAbove (Fin.last k.val).succAbove).det := by
          simp only [M, B, submatrix_apply, id_eq, of_apply, Fin.val_last, hpow]; ring
        rw [hrw]; exact mul_nonneg hterm_nn (hminor_pos r).le
      · have heven : (-1 : ℝ) ^ (((Fin.last k.val : Fin (k.val + 1)) : ℕ) +
            ((Fin.last k.val : Fin (k.val + 1)) : ℕ)) = 1 := by
          rw [Fin.val_last, ← two_mul]; exact (even_two_mul k.val).neg_one_pow
        have hcol : M (Fin.last k.val) (Fin.last k.val) = u k ⟨n - 1, by omega⟩ := by
          simp only [M, B, submatrix_apply, id_eq, of_apply, Fin.val_last]
          rw [show f (Fin.last k.val) = ⟨n - 1, by omega⟩ from hf_last]
        rw [heven, one_mul, hcol]
        have := mul_pos (mul_self_pos.mpr hlast_ne) (hminor_pos (Fin.last k.val)); linarith
    exact pos_of_mul_pos_right hsum_pos hM_pos.le

/-- **Eigenvector Oscillation Theorem for oriented spectral decompositions**: for an `n × n`
real oscillatory matrix (`n > 0`) with oriented biorthogonal spectral decomposition `(lam, u, w)`,
the `k`-th right and left eigenvectors each have exact sign variation count `k` (both minimum and
maximum), strictly positive last entry, and first entry of sign `(-1)^k`. -/
theorem IsOscillatory.eigenvector_signVar_and_endpoints {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsOscillatory)
    {lam : Fin n → ℝ} {u w : Fin n → Fin n → ℝ}
    (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin n, (X - C (lam j)))
    (hAu : ∀ k, A *ᵥ u k = lam k • u k)
    (hwA : ∀ k, w k ᵥ* A = lam k • w k)
    (hwu : ∀ k l, w k ⬝ᵥ u l = if k = l then 1 else 0)
    (hu_plucker : ∀ (k : Fin n) (I : PluckerIdx n (k.val + 1)),
      0 < pluckerVec (of fun i (r : Fin (k.val + 1)) ↦ u ⟨r.val, by omega⟩ i) I)
    (hw_plucker : ∀ (k : Fin n) (I : PluckerIdx n (k.val + 1)),
      0 < pluckerVec (of fun i (r : Fin (k.val + 1)) ↦ w ⟨r.val, by omega⟩ i) I)
    (k : Fin n) :
    signVarMin (u k) = k.val ∧ signVarMax (u k) = k.val ∧
    signVarMin (w k) = k.val ∧ signVarMax (w k) = k.val ∧
    0 < u k ⟨n - 1, by omega⟩ ∧ 0 < w k ⟨n - 1, by omega⟩ ∧
    0 < (-1 : ℝ) ^ k.val * u k ⟨0, hn⟩ ∧ 0 < (-1 : ℝ) ^ k.val * w k ⟨0, hn⟩ := by
  have huk_ne : u k ≠ 0 := fun h0 ↦ by
    have h1 := hwu k k
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h0, dotProduct_zero] at h1; norm_num at h1
  have hwk_ne : w k ≠ 0 := fun h0 ↦ by
    have h1 := hwu k k
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h0, zero_dotProduct] at h1; norm_num at h1
  have hmax_of_pl : ∀ {v : Fin n → Fin n → ℝ},
      (∀ (j : Fin n) (I : PluckerIdx n (j.val + 1)),
        0 < pluckerVec (of fun i (r : Fin (j.val + 1)) ↦ v ⟨r.val, by omega⟩ i) I) →
      v k ≠ 0 → signVarMax (v k) ≤ k.val := fun {v} hpl hne ↦ by
    let B : Matrix (Fin n) (Fin (k.val + 1)) ℝ :=
      of fun i (r : Fin (k.val + 1)) ↦ v ⟨r.val, by omega⟩ i
    have hBe : B *ᵥ Pi.single (Fin.last k.val) (1 : ℝ) = v k := by
      ext i
      simp only [B, mulVec, dotProduct, of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_last]
    rw [← hBe] at hne ⊢
    exact signVarMax_le_of_pluckerVec_pos k.isLt (hpl k) hne
  have hu_max := hmax_of_pl hu_plucker huk_ne
  have hu_min := right_eigenvector_signVarMin_ge hn hA hanti hcp huk_ne (hAu k)
  have hu_le := signVarMin_le_signVarMax (u k)
  have hu_min_eq : signVarMin (u k) = k.val := by omega
  have hu_max_eq : signVarMax (u k) = k.val := by omega
  have hAt : Aᵀ.IsOscillatory := (isOscillatory_transpose_iff A).mpr hA
  have hcp_t : Aᵀ.charpoly = ∏ j : Fin n, (X - C (lam j)) := by rw [charpoly_transpose, hcp]
  have hw_max := hmax_of_pl hw_plucker hwk_ne
  have hw_min :=
    right_eigenvector_signVarMin_ge hn hAt hanti hcp_t hwk_ne (by rw [mulVec_transpose, hwA k])
  have hw_le := signVarMin_le_signVarMax (w k)
  have hw_min_eq : signVarMin (w k) = k.val := by omega
  have hw_max_eq : signVarMax (w k) = k.val := by omega
  have hu_last := last_entry_pos_of_plucker_pos hn hu_plucker k huk_ne hu_min_eq hu_max_eq
  have hw_last := last_entry_pos_of_plucker_pos hn hw_plucker k hwk_ne hw_min_eq hw_max_eq
  have hu_end := endpoint_sign_of_signVarMin_eq_signVarMax hn huk_ne hu_min_eq hu_max_eq
  have hw_end := endpoint_sign_of_signVarMin_eq_signVarMax hn hwk_ne hw_min_eq hw_max_eq
  exact ⟨hu_min_eq, hu_max_eq, hw_min_eq, hw_max_eq, hu_last, hw_last,
    pos_of_mul_pos_left (by linarith [hu_end]) hu_last.le,
    pos_of_mul_pos_left (by linarith [hw_end]) hw_last.le⟩

/-- **Coordinate-free right eigenvector oscillation theorem**: for any `n × n` real oscillatory
matrix (`n > 0`) with strictly decreasing eigenvalues `lam` and any nonzero right eigenvector `v`
for `lam k`, `v` has exact sign variations `k`, nonzero first and last entries, and
`0 < (-1)^k * (v 0 * v (n - 1))`. -/
theorem IsOscillatory.eigenvector_boundary_sign {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsOscillatory)
    {lam : Fin n → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin n, (X - C (lam j)))
    {k : Fin n} {v : Fin n → ℝ} (hv : v ≠ 0) (hAv : A *ᵥ v = lam k • v) :
    signVarMin v = k.val ∧ signVarMax v = k.val ∧
    v ⟨0, hn⟩ ≠ 0 ∧ v ⟨n - 1, by omega⟩ ≠ 0 ∧
    0 < (-1 : ℝ) ^ k.val * (v ⟨0, hn⟩ * v ⟨n - 1, by omega⟩) := by
  obtain ⟨lam', u, w, hanti', _, hcp', hAu, hwA, hwu, _, _, hu_pl, hw_pl, hUW, _, _⟩ :=
    hA.exists_oriented_spectral_decomposition hn
  have hlam : lam = lam' := eq_of_strictAnti_prod_X_sub_C hanti hanti' (hcp.symm.trans hcp')
  subst hlam
  have hosc := hA.eigenvector_signVar_and_endpoints hn hanti hcp hAu hwA hwu hu_pl hw_pl k
  have hv_smul : v = (w k ⬝ᵥ v) • u k := exists_smul_of_eigenvector hanti hwA hUW hAv
  have hc_ne : w k ⬝ᵥ v ≠ 0 := fun h0 ↦ hv (by rw [hv_smul, h0, zero_smul])
  have hmin : signVarMin v = k.val := by
      rw [hv_smul, signVarMin_smul_of_ne_zero hc_ne]; exact hosc.1
  have hmax : signVarMax v = k.val := by
    rw [hv_smul, signVarMax_smul_of_ne_zero hc_ne]; exact hosc.2.1
  have ⟨h0, hlast⟩ :=
    ne_zero_boundary_of_signVarMin_eq_signVarMax hn hv (hmin.trans hmax.symm)
  exact ⟨hmin, hmax, h0, hlast, endpoint_sign_of_signVarMin_eq_signVarMax hn hv hmin hmax⟩

/-- **Coordinate-free left eigenvector oscillation theorem**: dual of
`IsOscillatory.eigenvector_boundary_sign` for left eigenvectors `z ᵥ* A = lam k • z`. -/
theorem IsOscillatory.left_eigenvector_boundary_sign {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsOscillatory)
    {lam : Fin n → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin n, (X - C (lam j)))
    {k : Fin n} {z : Fin n → ℝ} (hz : z ≠ 0) (hzA : z ᵥ* A = lam k • z) :
    signVarMin z = k.val ∧ signVarMax z = k.val ∧
    z ⟨0, hn⟩ ≠ 0 ∧ z ⟨n - 1, by omega⟩ ≠ 0 ∧
    0 < (-1 : ℝ) ^ k.val * (z ⟨0, hn⟩ * z ⟨n - 1, by omega⟩) :=
  ((isOscillatory_transpose_iff A).mpr hA).eigenvector_boundary_sign hn hanti
    (by rw [charpoly_transpose, hcp]) hz (by rw [mulVec_transpose, hzA])

end EigenvectorOscillation

/-! ### 3. Adjugate spectral formula and strict eigenvalue interlacing -/

section StrictInterlacing

open Polynomial

private lemma eval_charpoly_eq_det_aux {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (M : Matrix ι ι K) (r : K) : M.charpoly.eval r = (r • (1 : Matrix ι ι K) - M).det := by
  have heval : M.charpoly.eval r = (M.charmatrix.map (evalRingHom r)).det := by
    rw [charpoly]; exact RingHom.map_det (evalRingHom r) M.charmatrix
  rw [heval]; congr 1; ext i j; by_cases hij : i = j <;> simp [charmatrix, hij]

private lemma adjugate_diag_eq_det_submatrix_succAbove {N : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (i : Fin (N + 1)) :
    M.adjugate i i = (M.submatrix i.succAbove i.succAbove).det := by
  rw [adjugate_apply, det_succ_row (M.updateRow i (Pi.single i 1)) i, Finset.sum_eq_single i]
  · have heven : (-1 : R) ^ ((i : ℕ) + (i : ℕ)) = 1 := by
      rw [← two_mul]; exact (even_two_mul (i : ℕ)).neg_one_pow
    rw [heven, one_mul, updateRow_self, Pi.single_eq_same, one_mul]
    congr 1; ext a b; simp [submatrix_apply]
  · intro j _ hji; rw [updateRow_self, Pi.single_eq_of_ne hji, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma adjugate_diagonal_entry {N : ℕ} {R : Type*} [CommRing R]
    (d : Fin (N + 1) → R) (a b : Fin (N + 1)) :
    (diagonal d).adjugate a b = if a = b then ∏ j ∈ Finset.univ.erase a, d j else 0 := by
  split_ifs with hab
  · subst hab; rw [adjugate_diag_eq_det_submatrix_succAbove]
    have hsub : (diagonal d).submatrix a.succAbove a.succAbove = diagonal (d ∘ a.succAbove) := by
      ext r c; simp only [submatrix_apply, diagonal_apply, Function.comp_apply]
      by_cases hrc : r = c <;> simp [hrc, Fin.succAbove_right_injective.eq_iff]
    rw [hsub, det_diagonal]
    have himg : Finset.univ.image a.succAbove = Finset.univ.erase a := by ext x; simp
    rw [← himg, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)]; rfl
  · rw [adjugate_apply]; refine det_eq_zero_of_column_eq_zero b fun r ↦ ?_
    by_cases hrb : r = b
    · subst hrb; rw [updateRow_self, Pi.single_eq_of_ne (Ne.symm hab)]
    · rw [updateRow_ne hrb, diagonal_apply_ne _ hrb]

private lemma derivative_prod_X_sub_C_eval {n : ℕ} (lam : Fin n → ℝ) (k : Fin n) :
    (∏ j : Fin n, (X - C (lam j))).derivative.eval (lam k) =
      ∏ j ∈ Finset.univ.erase k, (lam k - lam j) := by
  rw [Polynomial.derivative_prod_finset]; change (evalRingHom (lam k)) _ = _
  rw [map_sum, Finset.sum_eq_single k]
  · simp [derivative_sub, derivative_X, derivative_C]
  · intro a _ hak
    change eval (lam k)
      ((∏ b ∈ Finset.univ.erase a, (X - C (lam b))) * derivative (X - C (lam a))) = 0
    rw [eval_mul, eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hak.symm, Finset.mem_univ k⟩) (by simp), zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma eval_submatrix_charpoly_of_spectral {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {lam : Fin (N + 1) → ℝ} {u w : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hcp : A.charpoly = ∏ j : Fin (N + 1), (X - C (lam j)))
    (hUW : (of fun i j ↦ u j i) * (of fun j i ↦ w j i) = 1)
    (hWU : (of fun j i ↦ w j i) * (of fun i j ↦ u j i) = 1)
    (hA_eq : A = (of fun i j ↦ u j i) * diagonal lam * (of fun j i ↦ w j i))
    (k i : Fin (N + 1)) :
    (A.submatrix i.succAbove i.succAbove).charpoly.eval (lam k) =
      A.charpoly.derivative.eval (lam k) * u k i * w k i := by
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := of fun r c ↦ u c r
  let W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := of fun r c ↦ w r c
  let D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := diagonal (fun j ↦ lam k - lam j)
  have hsub_eq : (A.submatrix i.succAbove i.succAbove).charpoly.eval (lam k) =
      (lam k • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) - A).adjugate i i := by
    rw [eval_charpoly_eq_det_aux, adjugate_diag_eq_det_submatrix_succAbove]
    congr 1; ext r c; by_cases hrc : r = c <;> simp [hrc, Fin.succAbove_right_injective.eq_iff]
  have hUDW : lam k • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) - A = U * D * W := by
    calc _ = U * (lam k • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) - diagonal lam) * W := by
          rw [Matrix.mul_sub, Matrix.sub_mul, ← hA_eq, Matrix.mul_smul, Matrix.mul_one,
            Matrix.smul_mul, hUW]
      _ = U * D * W := by congr 2; ext r c; by_cases h : r = c <;> simp [D, h]
  have hU_adj : U.adjugate = U.det • W := by
    calc U.adjugate = W * (U * U.adjugate) := by rw [← Matrix.mul_assoc, hWU, Matrix.one_mul]
      _ = U.det • W := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hW_adj : W.adjugate = W.det • U := by
    calc W.adjugate = (W.adjugate * W) * U := by rw [Matrix.mul_assoc, hWU, Matrix.mul_one]
      _ = W.det • U := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hdet_prod : U.det * W.det = 1 := by rw [← det_mul, hUW, det_one]
  have hadj_sim : (U * D * W).adjugate = U * D.adjugate * W := by
    rw [adjugate_mul_distrib, adjugate_mul_distrib, hU_adj, hW_adj]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hdet_prod, one_smul, Matrix.mul_assoc]
  rw [hsub_eq, hUDW, hadj_sim, hcp, derivative_prod_X_sub_C_eval]; simp only [Matrix.mul_apply]
  have hD_adj : ∀ a b : Fin (N + 1), D.adjugate a b =
      if a = k ∧ b = k then ∏ j ∈ Finset.univ.erase k, (lam k - lam j) else 0 := fun a b ↦ by
    rw [adjugate_diagonal_entry]
    by_cases hab : a = b
    · subst hab; by_cases hak : a = k
      · subst hak; simp
      · simp only [↓reduceIte, hak, and_self]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hak, Finset.mem_univ k⟩)
          (sub_self _)
    · simp [hab, show ¬ (a = k ∧ b = k) from fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp only [hD_adj, and_self, ↓reduceIte, U, W, of_apply]; ring
    · intro a _ hak; simp [hD_adj, hak]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro b _ hbk; rw [Finset.sum_eq_zero fun a _ ↦ by simp [hD_adj, hbk], zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **Adjugate spectral formula for oscillatory matrices**: for an `(N + 1) × (N + 1)` real
oscillatory matrix `A` with simple decreasing eigenvalues `lam` and any biorthogonal eigenvector
pair `(u, w)` for `lam k` (`w ⬝ᵥ u = 1`), the principal submatrix deleting row and column `i`
satisfies `(A.submatrix i.succAbove i.succAbove).charpoly.eval (lam k) =
A.charpoly.derivative.eval (lam k) * u i * w i`. -/
theorem IsOscillatory.eval_submatrix_charpoly_eq {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsOscillatory)
    {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin (N + 1), (X - C (lam j)))
    {k : Fin (N + 1)} {u w : Fin (N + 1) → ℝ}
    (hu : A *ᵥ u = lam k • u) (hw : w ᵥ* A = lam k • w) (hwu : w ⬝ᵥ u = 1) (i : Fin (N + 1)) :
    (A.submatrix i.succAbove i.succAbove).charpoly.eval (lam k) =
      A.charpoly.derivative.eval (lam k) * u i * w i := by
  obtain ⟨lam', u', w', hanti', _, hcp', hAu', hwA', hwu', _, _, _, _, hUW', hWU', hpow'⟩ :=
    hA.exists_oriented_spectral_decomposition (Nat.succ_pos N)
  have hlam : lam = lam' := eq_of_strictAnti_prod_X_sub_C hanti hanti' (hcp.symm.trans hcp')
  subst hlam
  have hA_eq : A = (of fun r c ↦ u' c r) * diagonal lam * (of fun r c ↦ w' r c) := by
    simpa [pow_one] using hpow' 1
  have hu_smul : u = (w' k ⬝ᵥ u) • u' k := exists_smul_of_eigenvector hanti hwA' hUW' hu
  have hUW_t : (of fun r c ↦ w' c r) * (of fun r c ↦ u' r c) = 1 := by
    ext a b; have h := congrFun (congrFun hUW' b) a
    simp only [Matrix.mul_apply, of_apply, Matrix.one_apply] at h ⊢
    simpa [mul_comm, eq_comm (a := a) (b := b)] using h
  have hw_smul : w = (u' k ⬝ᵥ w) • w' k := exists_smul_of_eigenvector hanti
    (fun j ↦ by rw [← mulVec_transpose, transpose_transpose, hAu' j])
    hUW_t (by rw [mulVec_transpose, hw])
  have hprod_one : (u' k ⬝ᵥ w) * (w' k ⬝ᵥ u) = 1 := by
    have h := hwu
    rwa [hw_smul, hu_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hwu' k k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one] at h
  have huw_entry : u i * w i = u' k i * w' k i := by
    rw [hu_smul, hw_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc _ = ((u' k ⬝ᵥ w) * (w' k ⬝ᵥ u)) * (u' k i * w' k i) := by ring
      _ = _ := by rw [hprod_one, one_mul]
  rw [eval_submatrix_charpoly_of_spectral hcp hUW' hWU' hA_eq k i, mul_assoc, ← huw_entry,
    ← mul_assoc]

/-- Leading principal submatrix specialization (`Fin.castSucc`) of
`IsOscillatory.eval_submatrix_charpoly_eq`. -/
theorem IsOscillatory.eval_submatrix_castSucc_charpoly_eq {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsOscillatory)
    {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin (N + 1), (X - C (lam j)))
    {k : Fin (N + 1)} {u w : Fin (N + 1) → ℝ}
    (hu : A *ᵥ u = lam k • u) (hw : w ᵥ* A = lam k • w) (hwu : w ⬝ᵥ u = 1) :
    (A.submatrix Fin.castSucc Fin.castSucc).charpoly.eval (lam k) =
      A.charpoly.derivative.eval (lam k) * u (Fin.last N) * w (Fin.last N) := by
  simpa [Fin.succAbove_last] using hA.eval_submatrix_charpoly_eq hanti hcp hu hw hwu (Fin.last N)

/-- Trailing principal submatrix specialization (`Fin.succ`) of
`IsOscillatory.eval_submatrix_charpoly_eq`. -/
theorem IsOscillatory.eval_submatrix_succ_charpoly_eq {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsOscillatory)
    {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin (N + 1), (X - C (lam j)))
    {k : Fin (N + 1)} {u w : Fin (N + 1) → ℝ}
    (hu : A *ᵥ u = lam k • u) (hw : w ᵥ* A = lam k • w) (hwu : w ⬝ᵥ u = 1) :
    (A.submatrix Fin.succ Fin.succ).charpoly.eval (lam k) =
      A.charpoly.derivative.eval (lam k) * u 0 * w 0 := by
  simpa [Fin.succAbove_zero] using hA.eval_submatrix_charpoly_eq hanti hcp hu hw hwu 0

private lemma deriv_sign_strictAnti {N : ℕ} {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (k : Fin (N + 1)) :
    0 < (-1 : ℝ) ^ k.val * (∏ j : Fin (N + 1), (X - C (lam j))).derivative.eval (lam k) := by
  rw [derivative_prod_X_sub_C_eval]
  let S_lt : Finset (Fin (N + 1)) := Finset.univ.filter (· < k)
  let S_gt : Finset (Fin (N + 1)) := Finset.univ.filter (k < ·)
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun x h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : S_lt ∪ S_gt = Finset.univ.erase k := by
    ext x; simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]; exact ne_iff_lt_or_gt.symm
  have hcard_lt : S_lt.card = k.val := by
    let g : Fin k.val → Fin (N + 1) := fun j ↦ ⟨j.val, by omega⟩
    have hbij : S_lt = Finset.univ.image g := by
      ext x; simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_image_of_injective Finset.univ
      (fun _ _ h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  rw [← hunion, Finset.prod_union hdisj, ← hcard_lt, ← mul_assoc]
  have hlt_pos : 0 < (-1 : ℝ) ^ S_lt.card * ∏ j ∈ S_lt, (lam k - lam j) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun j hj ↦ by
      have : lam k < lam j := hanti (Finset.mem_filter.mp hj).2; linarith
  exact mul_pos hlt_pos (Finset.prod_pos fun j hj ↦ sub_pos.mpr (hanti (Finset.mem_filter.mp hj).2))

private lemma submatrix_charpoly_sign_of_entry_prod_pos {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin (N + 1), (X - C (lam j)))
    {P : ℝ[X]} {k : Fin (N + 1)} {c : ℝ} (hc : 0 < c)
    (heval : P.eval (lam k) = A.charpoly.derivative.eval (lam k) * c) :
    0 < P.eval (lam k) * A.charpoly.derivative.eval (lam k) ∧
    0 < (-1 : ℝ) ^ k.val * P.eval (lam k) ∧ P.eval (lam k) ≠ 0 := by
  have hderiv_sign : 0 < (-1 : ℝ) ^ k.val * A.charpoly.derivative.eval (lam k) := by
    rw [hcp]; exact deriv_sign_strictAnti hanti k
  have hderiv_ne : A.charpoly.derivative.eval (lam k) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hderiv_sign; exact lt_irrefl 0 hderiv_sign
  have h2 : 0 < (-1 : ℝ) ^ k.val * P.eval (lam k) := by
    rw [heval]; have := mul_pos hderiv_sign hc; linarith
  exact ⟨by rw [heval]; have := mul_pos (mul_self_pos.mpr hderiv_ne) hc; linarith,
    h2, fun h0 ↦ by rw [h0, mul_zero] at h2; exact lt_irrefl 0 h2⟩

private lemma exists_boundary_eigenvector_pair {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsOscillatory)
    {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin (N + 1), (X - C (lam j))) (k : Fin (N + 1)) :
    ∃ u w : Fin (N + 1) → ℝ, A *ᵥ u = lam k • u ∧ w ᵥ* A = lam k • w ∧ w ⬝ᵥ u = 1 ∧
      0 < u (Fin.last N) * w (Fin.last N) ∧ 0 < u 0 * w 0 := by
  obtain ⟨lam', u, w, hanti', _, hcp', hAu, hwA, hwu, _, _, hu_pl, hw_pl, _, _, _⟩ :=
    hA.exists_oriented_spectral_decomposition (Nat.succ_pos N)
  have hlam : lam = lam' := eq_of_strictAnti_prod_X_sub_C hanti hanti' (hcp.symm.trans hcp')
  subst hlam
  have hosc := hA.eigenvector_signVar_and_endpoints (Nat.succ_pos N) hanti hcp hAu hwA hwu
    hu_pl hw_pl k
  have hlast_eq : (⟨Nat.succ N - 1, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext rfl
  have h0_eq : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := Fin.ext rfl
  refine ⟨u k, w k, hAu k, hwA k, by simpa using hwu k k,
    mul_pos (hlast_eq ▸ hosc.2.2.2.2.1) (hlast_eq ▸ hosc.2.2.2.2.2.1), ?_⟩
  have hmul : 0 < ((-1 : ℝ) ^ k.val * u k 0) * ((-1 : ℝ) ^ k.val * w k 0) :=
    mul_pos (h0_eq ▸ hosc.2.2.2.2.2.2.1) (h0_eq ▸ hosc.2.2.2.2.2.2.2)
  have hsq : (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val = 1 := by rw [← mul_pow]; norm_num
  have hrw : ((-1 : ℝ) ^ k.val * u k 0) * ((-1 : ℝ) ^ k.val * w k 0) = u k 0 * w k 0 := by
    calc _ = ((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val) * (u k 0 * w k 0) := by ring
      _ = _ := by rw [hsq, one_mul]
  rwa [hrw] at hmul

/-- Positivity and strict sign alternation of the leading principal submatrix characteristic
polynomial evaluated at the eigenvalues of an oscillatory matrix. -/
theorem IsOscillatory.submatrix_charpoly_mul_derivative_pos {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsOscillatory)
    {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin (N + 1), (X - C (lam j))) (k : Fin (N + 1)) :
    0 < (A.submatrix Fin.castSucc Fin.castSucc).charpoly.eval (lam k) *
        A.charpoly.derivative.eval (lam k) ∧
    0 < (-1 : ℝ) ^ k.val * (A.submatrix Fin.castSucc Fin.castSucc).charpoly.eval (lam k) ∧
    (A.submatrix Fin.castSucc Fin.castSucc).charpoly.eval (lam k) ≠ 0 := by
  obtain ⟨u, w, hu, hw, hwu, hlast, _⟩ := exists_boundary_eigenvector_pair hA hanti hcp k
  exact submatrix_charpoly_sign_of_entry_prod_pos hanti hcp hlast
    (by rw [hA.eval_submatrix_castSucc_charpoly_eq hanti hcp hu hw hwu, mul_assoc])

/-- Positivity and strict sign alternation of the trailing principal submatrix characteristic
polynomial evaluated at the eigenvalues of an oscillatory matrix. -/
theorem IsOscillatory.submatrix_succ_charpoly_mul_derivative_pos {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsOscillatory)
    {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin (N + 1), (X - C (lam j))) (k : Fin (N + 1)) :
    0 < (A.submatrix Fin.succ Fin.succ).charpoly.eval (lam k) *
        A.charpoly.derivative.eval (lam k) ∧
    0 < (-1 : ℝ) ^ k.val * (A.submatrix Fin.succ Fin.succ).charpoly.eval (lam k) ∧
    (A.submatrix Fin.succ Fin.succ).charpoly.eval (lam k) ≠ 0 := by
  obtain ⟨u, w, hu, hw, hwu, _, h0⟩ := exists_boundary_eigenvector_pair hA hanti hcp k
  exact submatrix_charpoly_sign_of_entry_prod_pos hanti hcp h0
    (by rw [hA.eval_submatrix_succ_charpoly_eq hanti hcp hu hw hwu, mul_assoc])

private lemma exists_strict_interlacing_of_sign_alt {N : ℕ}
    {P : ℝ[X]} (hmonic : P.Monic) (hdeg : P.natDegree = N)
    {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (halt : ∀ k : Fin (N + 1), 0 < (-1 : ℝ) ^ k.val * P.eval (lam k)) :
    ∃ mu : Fin N → ℝ, StrictAnti mu ∧ P = ∏ j : Fin N, (X - C (mu j)) ∧
      ∀ j : Fin N, lam j.succ < mu j ∧ mu j < lam j.castSucc := by
  have hex : ∀ j : Fin N, ∃ x : ℝ, lam j.succ < x ∧ x < lam j.castSucc ∧ P.eval x = 0 := fun j ↦ by
    have hlt : lam j.succ < lam j.castSucc := hanti Fin.castSucc_lt_succ
    have h1 := halt j.castSucc; have h2 := halt j.succ
    have hcont : ContinuousOn (fun x ↦ P.eval x) (Set.Icc (lam j.succ) (lam j.castSucc)) :=
      P.continuous.continuousOn
    rcases Nat.even_or_odd j.val with heven | hodd
    · rw [Fin.val_castSucc, heven.neg_one_pow, one_mul] at h1
      rw [Fin.val_succ, pow_succ, heven.neg_one_pow] at h2
      obtain ⟨x, ⟨hx1, hx2⟩, hPx⟩ := intermediate_value_Ioo hlt.le hcont ⟨by linarith, h1⟩
      exact ⟨x, hx1, hx2, hPx⟩
    · have heven' : Even j.succ.val := by rw [Fin.val_succ]; exact hodd.add_one
      rw [Fin.val_castSucc, hodd.neg_one_pow, neg_one_mul] at h1
      rw [heven'.neg_one_pow, one_mul] at h2
      obtain ⟨x, ⟨hx1, hx2⟩, hPx⟩ := intermediate_value_Ioo' hlt.le hcont ⟨by linarith, h2⟩
      exact ⟨x, hx1, hx2, hPx⟩
  choose mu hmu_gt hmu_lt hmu_root using hex
  have hmu_anti : StrictAnti mu := fun a b hab ↦
    calc mu b < lam b.castSucc := hmu_lt b
      _ ≤ lam a.succ := hanti.antitone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hab))
      _ < mu a := hmu_gt a
  let Q : ℝ[X] := ∏ j : Fin N, (X - C (mu j))
  have hQ_dvd : Q ∣ P := by
    have hfin : ∀ s : Finset (Fin N), (∏ j ∈ s, (X - C (mu j))) ∣ P := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        refine (IsCoprime.prod_right fun b hb ↦
          Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
              (hmu_anti.injective.ne (show a ≠ b from fun h ↦ ha (h ▸ hb)))))).mul_dvd
          (Polynomial.dvd_iff_isRoot.mpr (hmu_root a)) ih
    exact hfin Finset.univ
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hQ_deg : Q.natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  obtain ⟨R, hPR⟩ := hQ_dvd
  have hR_ne : R ≠ 0 := fun h0 ↦ hmonic.ne_zero (by rw [hPR, h0, mul_zero])
  have hR_deg : R.natDegree = 0 := by
    have := Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne; rw [← hPR, hdeg, hQ_deg] at this; omega
  have hR_lc : R.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hPR
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hR_eq := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
  rw [hR_eq, Polynomial.leadingCoeff_C] at hR_lc; rw [hR_eq, hR_lc, map_one, mul_one] at hPR
  exact ⟨mu, hmu_anti, hPR, fun j ↦ ⟨hmu_gt j, hmu_lt j⟩⟩

/-- **Strict eigenvalue interlacing (existence form, leading principal submatrix)**:
the leading `N × N` principal submatrix of an `(N + 1) × (N + 1)` oscillatory matrix has real
simple eigenvalues `mu 0 > ⋯ > mu (N - 1)` strictly interlacing `lam`. -/
theorem IsOscillatory.exists_strict_interlacing_castSucc {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsOscillatory)
    {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin (N + 1), (X - C (lam j))) :
    ∃ mu : Fin N → ℝ, StrictAnti mu ∧
      (A.submatrix Fin.castSucc Fin.castSucc).charpoly = ∏ j : Fin N, (X - C (mu j)) ∧
      ∀ j : Fin N, lam j.succ < mu j ∧ mu j < lam j.castSucc :=
  exists_strict_interlacing_of_sign_alt
    (charpoly_monic _) (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]) hanti fun k ↦
    (hA.submatrix_charpoly_mul_derivative_pos hanti hcp k).2.1

/-- **Strict eigenvalue interlacing (existence form, trailing principal submatrix)**:
the trailing `N × N` principal submatrix of an `(N + 1) × (N + 1)` oscillatory matrix has real
simple eigenvalues `mu 0 > ⋯ > mu (N - 1)` strictly interlacing `lam`. -/
theorem IsOscillatory.exists_strict_interlacing_succ {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsOscillatory)
    {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin (N + 1), (X - C (lam j))) :
    ∃ mu : Fin N → ℝ, StrictAnti mu ∧
      (A.submatrix Fin.succ Fin.succ).charpoly = ∏ j : Fin N, (X - C (mu j)) ∧
      ∀ j : Fin N, lam j.succ < mu j ∧ mu j < lam j.castSucc :=
  exists_strict_interlacing_of_sign_alt
    (charpoly_monic _) (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]) hanti fun k ↦
    (hA.submatrix_succ_charpoly_mul_derivative_pos hanti hcp k).2.1

/-- **Strict eigenvalue interlacing (leading principal submatrix)**:
if `A` is oscillatory with decreasing eigenvalues `lam` and `A.submatrix Fin.castSucc Fin.castSucc`
has decreasing eigenvalues `mu`, then `lam j.succ < mu j < lam j.castSucc` for all `j : Fin N`. -/
theorem IsOscillatory.strict_interlacing_castSucc {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsOscillatory)
    {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin (N + 1), (X - C (lam j)))
    {mu : Fin N → ℝ} (hmu_anti : StrictAnti mu)
    (hmu_cp : (A.submatrix Fin.castSucc Fin.castSucc).charpoly = ∏ j : Fin N, (X - C (mu j))) :
    ∀ j : Fin N, lam j.succ < mu j ∧ mu j < lam j.castSucc := by
  obtain ⟨mu', hmu'_anti, hmu'_cp, hinter⟩ := hA.exists_strict_interlacing_castSucc hanti hcp
  rwa [eq_of_strictAnti_prod_X_sub_C hmu_anti hmu'_anti (hmu_cp.symm.trans hmu'_cp)]

/-- **Strict eigenvalue interlacing (trailing principal submatrix)**:
if `A` is oscillatory with decreasing eigenvalues `lam` and `A.submatrix Fin.succ Fin.succ`
has decreasing eigenvalues `mu`, then `lam j.succ < mu j < lam j.castSucc` for all `j : Fin N`. -/
theorem IsOscillatory.strict_interlacing_succ {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsOscillatory)
    {lam : Fin (N + 1) → ℝ} (hanti : StrictAnti lam)
    (hcp : A.charpoly = ∏ j : Fin (N + 1), (X - C (lam j)))
    {mu : Fin N → ℝ} (hmu_anti : StrictAnti mu)
    (hmu_cp : (A.submatrix Fin.succ Fin.succ).charpoly = ∏ j : Fin N, (X - C (mu j))) :
    ∀ j : Fin N, lam j.succ < mu j ∧ mu j < lam j.castSucc := by
  obtain ⟨mu', hmu'_anti, hmu'_cp, hinter⟩ := hA.exists_strict_interlacing_succ hanti hcp
  rwa [eq_of_strictAnti_prod_X_sub_C hmu_anti hmu'_anti (hmu_cp.symm.trans hmu'_cp)]

/-- Concrete `2 × 2` oscillatory matrix witness demonstrating strict eigenvalue interlacing. -/
theorem exists_oscillatory_strict_interlacing_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ) (mu : Fin 1 → ℝ),
      A.IsOscillatory ∧ StrictAnti lam ∧ A.charpoly = ∏ j : Fin 2, (X - C (lam j)) ∧
      (A.submatrix Fin.castSucc Fin.castSucc).charpoly = ∏ j : Fin 1, (X - C (mu j)) ∧
      lam 1 < mu 0 ∧ mu 0 < lam 0 := by
  have hosc : (finPosBidiagProd (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
      (fun _ _ ↦ 1)).IsOscillatory :=
    isOscillatory_finPosBidiagProd Nat.one_pos Nat.one_pos
      (fun _ _ _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ _ _ ↦ zero_lt_one)
  obtain ⟨lam, hanti, _, hcp⟩ := hosc.exists_strictAnti_pos_charpoly (by norm_num)
  obtain ⟨mu, _, hmu_cp, hinter⟩ := hosc.exists_strict_interlacing_castSucc hanti hcp
  exact ⟨_, lam, mu, hosc, hanti, hcp, hmu_cp, (hinter 0).1, (hinter 0).2⟩

end StrictInterlacing

end Matrix
