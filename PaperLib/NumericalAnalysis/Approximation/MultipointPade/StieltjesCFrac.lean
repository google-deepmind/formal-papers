module

public import PaperLib.NumericalAnalysis.Approximation.MultipointPade.ThieleReduction
public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz

import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Stieltjes C-Fractions at Infinity and Multi-Point Thiele–Stieltjes Reconstruction

Algebraic and formal-series theory of even-length Stieltjes C-fractions at `∞` and multi-point
Thiele–Stieltjes continued-fraction Padé reconstruction over an arbitrary field `F`:

* `RatFunc.eulerWallisNum`, `RatFunc.eulerWallisDenom`, `RatFunc.stieltjesCFracRatFunc`,
  `RatFunc.stieltjesCFracRatFunc_zero`, `RatFunc.stieltjesCFracRatFunc_one`: Euler–Wallis
  continuant polynomials, even-length Stieltjes C-fraction approximants in `RatFunc F`, monicity
  and degree `L` of `eulerWallisDenom d (2 * L)`, coprimality via the continuant determinant
  identity, and exact degrees `[(L - 1) / L]` (`γ₀ = 0`, `1 ≤ L`) and `[L / L]` (`γ₀ ≠ 0`).
* `RatFunc.cfracSeriesStep`, `RatFunc.cfracIterSeq`, `RatFunc.cfracPartialNum`,
  `RatFunc.coeff_inftySeries_stieltjesCFracRatFunc`,
  `RatFunc.isBakerPadeApprox_revPoly_stieltjesCFrac`: reciprocal power-series iteration at `∞`,
  exact matching of `2 * L + 1` asymptotic coefficients, and the canonical `[L / L]` Baker Padé
  property `PowerSeries.IsBakerPadeApprox` for reciprocal Euler–Wallis continuants.
* `RatFunc.initAsympSeq`, `RatFunc.thieleInterpVal`, `RatFunc.thieleDiagVal`,
  `RatFunc.thieleAsympSeq`, `RatFunc.thieleChain`, `RatFunc.thieleChainTail`,
  `RatFunc.thieleBottomCFrac`, `RatFunc.thieleStepRatFunc`, `RatFunc.thieleMultipointPade`,
  `RatFunc.not_hasPoleAt_thieleStepRatFunc_iff`,
  `RatFunc.hasExactDegree_and_isMultipointPade_thieleMultipointPade`,
  `RatFunc.thieleMultipointPade_singleton`,
  `RatFunc.hasExactDegree_and_isMultipointPade_singleton`: full multi-point Thiele–Stieltjes
  continued-fraction reconstruction of exact degree `[(M - 1) / M]` at `p + n_inf = 2 * M`,
  earlier-node pole-avoidance characterization, and closed-form `[0 / 1]` verification.

All results are proved over arbitrary fields under standard Lean axioms.

## References

* Alexey Kuznetsov, Armin Mohammadioroojeh, *Approximating functions on ${\mathbb R}^+$ by
  exponential sums*, arXiv:2508.19095 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial PowerSeries

namespace RatFunc

/-! ### 1. Even-length Stieltjes C-fractions at infinity and Baker `[L/L]` Padé property -/

section StieltjesCFrac

variable {F : Type*} [Field F]

private lemma degree_C_mul_le (c : F) (P : F[X]) :
    (Polynomial.C c * P).degree ≤ P.degree :=
  (Polynomial.degree_mul_le _ _).trans <|
    (add_le_add Polynomial.degree_C_le le_rfl).trans_eq (zero_add _)

private lemma degree_le_of_degree_lt_succ {P : F[X]} {m : ℕ}
    (h : P.degree < ((m + 1 : ℕ) : WithBot ℕ)) : P.degree ≤ (m : WithBot ℕ) := by
  by_cases h0 : P = 0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0] at h ⊢; norm_cast at h ⊢; omega

private lemma degree_le_of_mul_eq {p q r s : F[X]} (hq : q ≠ 0) (hs : s ≠ 0)
    (heq : p * q = r * s) (hle : r.degree ≤ q.degree) : p.degree ≤ s.degree := by
  by_cases hp : p = 0
  · simp [hp]
  · have hr : r ≠ 0 := fun h0 ↦ mul_ne_zero hp hq (by rw [heq, h0, zero_mul])
    have hnat := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_mul hp hq, Polynomial.natDegree_mul hr hs] at hnat
    rw [Polynomial.degree_eq_natDegree hr, Polynomial.degree_eq_natDegree hq] at hle
    norm_cast at hle
    rw [Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree hs]
    exact Nat.cast_le.mpr (by omega)

private lemma add_ne_zero_and_natDegree_of_lt {A B : F[X]} {m : ℕ}
    (hA : A ≠ 0) (hdeg : A.natDegree = m) (hB : B.degree < (m : WithBot ℕ)) :
    A + B ≠ 0 ∧ (A + B).natDegree = m := by
  have hlt : B.degree < A.degree :=
    hB.trans_eq ((Polynomial.degree_eq_natDegree hA).trans (by rw [hdeg])).symm
  refine ⟨fun h0 ↦ ?_, (Polynomial.natDegree_add_eq_left_of_degree_lt hlt).trans hdeg⟩
  have hev := congrArg (fun P : F[X] ↦ P.coeff m) h0
  rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_degree_lt hB, add_zero, ← hdeg,
    ← Polynomial.leadingCoeff, Polynomial.coeff_zero] at hev
  exact Polynomial.leadingCoeff_ne_zero.mpr hA hev

private lemma monic_and_natDegree_add_of_lt {A B : F[X]} {m : ℕ}
    (hA : A.Monic) (hdeg : A.natDegree = m) (hB : B.degree < (m : WithBot ℕ)) :
    (A + B).Monic ∧ (A + B).natDegree = m := by
  obtain ⟨_, hnat⟩ := add_ne_zero_and_natDegree_of_lt hA.ne_zero hdeg hB
  refine ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one m hnat.le ?_, hnat⟩
  rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_degree_lt hB, add_zero, ← hdeg,
    ← Polynomial.leadingCoeff, hA.leadingCoeff]

/-- Euler–Wallis continuant numerator polynomial `P_k(X)` for the Stieltjes C-fraction
`γ₀ + d₀ X⁻¹ / (1 + d₁ X⁻¹ / (1 + ...))`. -/
noncomputable def eulerWallisNum (γ₀ : F) (d : ℕ → F) : ℕ → F[X]
  | 0 => Polynomial.C γ₀
  | 1 => Polynomial.C γ₀ * Polynomial.X + Polynomial.C (d 0)
  | k + 2 =>
      if Even (k + 1) then
        Polynomial.X * eulerWallisNum γ₀ d (k + 1) +
          Polynomial.C (d (k + 1)) * eulerWallisNum γ₀ d k
      else
        eulerWallisNum γ₀ d (k + 1) + Polynomial.C (d (k + 1)) * eulerWallisNum γ₀ d k

/-- Euler–Wallis continuant denominator polynomial `Q_k(X)` for the Stieltjes C-fraction
`γ₀ + d₀ X⁻¹ / (1 + d₁ X⁻¹ / (1 + ...))`. -/
noncomputable def eulerWallisDenom (d : ℕ → F) : ℕ → F[X]
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 =>
      if Even (k + 1) then
        Polynomial.X * eulerWallisDenom d (k + 1) +
          Polynomial.C (d (k + 1)) * eulerWallisDenom d k
      else
        eulerWallisDenom d (k + 1) + Polynomial.C (d (k + 1)) * eulerWallisDenom d k

@[simp, grind =]
theorem eulerWallisNum_zero (γ₀ : F) (d : ℕ → F) :
    eulerWallisNum γ₀ d 0 = Polynomial.C γ₀ := by rfl

@[simp, grind =]
theorem eulerWallisNum_one (γ₀ : F) (d : ℕ → F) :
    eulerWallisNum γ₀ d 1 = Polynomial.C γ₀ * Polynomial.X + Polynomial.C (d 0) := by rfl

theorem eulerWallisNum_even (γ₀ : F) (d : ℕ → F) (m : ℕ) :
    eulerWallisNum γ₀ d (2 * m + 2) =
      eulerWallisNum γ₀ d (2 * m + 1) +
        Polynomial.C (d (2 * m + 1)) * eulerWallisNum γ₀ d (2 * m) := by
  rw [eulerWallisNum, ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ by omega]

theorem eulerWallisNum_odd (γ₀ : F) (d : ℕ → F) (m : ℕ) :
    eulerWallisNum γ₀ d (2 * m + 3) =
      Polynomial.X * eulerWallisNum γ₀ d (2 * m + 2) +
        Polynomial.C (d (2 * m + 2)) * eulerWallisNum γ₀ d (2 * m + 1) := by
  rw [eulerWallisNum, ite_eq_left_iff.mpr fun h ↦ absurd ⟨m + 1, by ring⟩ h]

@[simp, grind =]
theorem eulerWallisDenom_zero (d : ℕ → F) : eulerWallisDenom d 0 = 1 := by rfl

@[simp, grind =]
theorem eulerWallisDenom_one (d : ℕ → F) : eulerWallisDenom d 1 = Polynomial.X := by rfl

theorem eulerWallisDenom_even (d : ℕ → F) (m : ℕ) :
    eulerWallisDenom d (2 * m + 2) =
      eulerWallisDenom d (2 * m + 1) +
        Polynomial.C (d (2 * m + 1)) * eulerWallisDenom d (2 * m) := by
  rw [eulerWallisDenom, ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ by omega]

theorem eulerWallisDenom_odd (d : ℕ → F) (m : ℕ) :
    eulerWallisDenom d (2 * m + 3) =
      Polynomial.X * eulerWallisDenom d (2 * m + 2) +
        Polynomial.C (d (2 * m + 2)) * eulerWallisDenom d (2 * m + 1) := by
  rw [eulerWallisDenom, ite_eq_left_iff.mpr fun h ↦ absurd ⟨m + 1, by ring⟩ h]

/-- Even-length Stieltjes C-fraction approximant
`eulerWallisNum γ₀ d (2 * L) / eulerWallisDenom d (2 * L)` in `RatFunc F`. -/
noncomputable def stieltjesCFracRatFunc (L : ℕ) (γ₀ : F) (d : ℕ → F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (eulerWallisNum γ₀ d (2 * L)) /
    algebraMap F[X] (RatFunc F) (eulerWallisDenom d (2 * L))

theorem stieltjesCFracRatFunc_def (L : ℕ) (γ₀ : F) (d : ℕ → F) :
    stieltjesCFracRatFunc L γ₀ d =
      algebraMap F[X] (RatFunc F) (eulerWallisNum γ₀ d (2 * L)) /
        algebraMap F[X] (RatFunc F) (eulerWallisDenom d (2 * L)) := by rfl

/-- Base case `L = 0`: `stieltjesCFracRatFunc 0 γ₀ d = C γ₀`. -/
@[simp, grind =]
theorem stieltjesCFracRatFunc_zero (γ₀ : F) (d : ℕ → F) :
    stieltjesCFracRatFunc 0 γ₀ d = C γ₀ := by
  rw [stieltjesCFracRatFunc_def]; simp [algebraMap_C]

/-- Closed-form identity for `L = 1`:
`stieltjesCFracRatFunc 1 γ₀ d = C γ₀ + C (d 0) / (X + C (d 1))`. -/
theorem stieltjesCFracRatFunc_one (γ₀ : F) (d : ℕ → F) :
    stieltjesCFracRatFunc 1 γ₀ d = C γ₀ + C (d 0) / (X + C (d 1)) := by
  have hQ : eulerWallisDenom d 2 = Polynomial.X + Polynomial.C (d 1) := by
    simpa using eulerWallisDenom_even d 0
  have hP : eulerWallisNum γ₀ d 2 =
      Polynomial.C γ₀ * (Polynomial.X + Polynomial.C (d 1)) + Polynomial.C (d 0) := by
    have h2 := eulerWallisNum_even γ₀ d 0
    simp only [Nat.mul_zero, zero_add, eulerWallisNum_one, eulerWallisNum_zero] at h2
    rw [h2]; ring
  have hden_ne : (X + C (d 1) : RatFunc F) ≠ 0 := by
    have halg : algebraMap F[X] (RatFunc F) (Polynomial.X + Polynomial.C (d 1)) = X + C (d 1) := by
      rw [map_add, algebraMap_X, algebraMap_C]
    rw [← halg]; exact algebraMap_ne_zero (Polynomial.monic_X_add_C (d 1)).ne_zero
  rw [stieltjesCFracRatFunc_def, show 2 * 1 = 2 by rfl, hP, hQ, map_add, map_mul, map_add,
    algebraMap_X, algebraMap_C, algebraMap_C, algebraMap_C, add_div,
    mul_div_cancel_right₀ _ hden_ne]

private lemma monic_and_natDegree_eulerWallisDenom (d : ℕ → F) (m : ℕ) :
    (eulerWallisDenom d (2 * m)).Monic ∧ (eulerWallisDenom d (2 * m)).natDegree = m ∧
      (eulerWallisDenom d (2 * m + 1)).Monic ∧
      (eulerWallisDenom d (2 * m + 1)).natDegree = m + 1 := by
  induction m with
  | zero =>
    exact ⟨Polynomial.monic_one, Polynomial.natDegree_one, Polynomial.monic_X,
      Polynomial.natDegree_X⟩
  | succ m ih =>
    rcases ih with ⟨hmon_e, hdeg_e, hmon_o, hdeg_o⟩
    have heven : (eulerWallisDenom d (2 * (m + 1))).Monic ∧
        (eulerWallisDenom d (2 * (m + 1))).natDegree = m + 1 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, eulerWallisDenom_even]
      exact monic_and_natDegree_add_of_lt hmon_o hdeg_o <| (degree_C_mul_le _ _).trans_lt <|
        (Polynomial.degree_eq_natDegree hmon_e.ne_zero).trans_lt (by rw [hdeg_e]; norm_cast; omega)
    rcases heven with ⟨hmon_e', hdeg_e'⟩
    have hX_mon : (Polynomial.X * eulerWallisDenom d (2 * m + 2)).Monic :=
      Polynomial.monic_X.mul hmon_e'
    have hX_deg : (Polynomial.X * eulerWallisDenom d (2 * m + 2)).natDegree = m + 2 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega,
        Polynomial.natDegree_mul Polynomial.X_ne_zero hmon_e'.ne_zero, Polynomial.natDegree_X,
        hdeg_e', add_comm]
    have hodd : (eulerWallisDenom d (2 * (m + 1) + 1)).Monic ∧
        (eulerWallisDenom d (2 * (m + 1) + 1)).natDegree = m + 2 := by
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, eulerWallisDenom_odd]
      exact monic_and_natDegree_add_of_lt hX_mon hX_deg <| (degree_C_mul_le _ _).trans_lt <|
        (Polynomial.degree_eq_natDegree hmon_o.ne_zero).trans_lt (by rw [hdeg_o]; norm_cast; omega)
    exact ⟨hmon_e', hdeg_e', hodd.1, hodd.2⟩

/-- The even-index Euler–Wallis denominator `eulerWallisDenom d (2 * L)` is monic. -/
theorem monic_eulerWallisDenom_even (d : ℕ → F) (L : ℕ) :
    (eulerWallisDenom d (2 * L)).Monic :=
  (monic_and_natDegree_eulerWallisDenom d L).1

/-- The even-index Euler–Wallis denominator `eulerWallisDenom d (2 * L)` has degree `L`. -/
theorem natDegree_eulerWallisDenom_even (d : ℕ → F) (L : ℕ) :
    (eulerWallisDenom d (2 * L)).natDegree = L :=
  (monic_and_natDegree_eulerWallisDenom d L).2.1

private lemma eulerWallis_det (γ₀ : F) (d : ℕ → F) (k : ℕ) :
    eulerWallisNum γ₀ d (k + 1) * eulerWallisDenom d k -
      eulerWallisNum γ₀ d k * eulerWallisDenom d (k + 1) =
    Polynomial.C ((-1 : F) ^ k * ∏ j ∈ Finset.range (k + 1), d j) := by
  induction k with
  | zero =>
    rw [Nat.zero_add, eulerWallisNum_one, eulerWallisDenom_zero, eulerWallisNum_zero,
      eulerWallisDenom_one, pow_zero, one_mul, Finset.range_one, Finset.prod_singleton]
    ring
  | succ k ih =>
    have hstep :
        eulerWallisNum γ₀ d (k + 2) * eulerWallisDenom d (k + 1) -
          eulerWallisNum γ₀ d (k + 1) * eulerWallisDenom d (k + 2) =
        -Polynomial.C (d (k + 1)) *
          (eulerWallisNum γ₀ d (k + 1) * eulerWallisDenom d k -
            eulerWallisNum γ₀ d k * eulerWallisDenom d (k + 1)) := by
      rw [eulerWallisNum, eulerWallisDenom]; split_ifs <;> ring
    rw [hstep, ih, ← Polynomial.C_neg, ← Polynomial.C_mul, pow_succ,
      Finset.prod_range_succ _ (k + 1)]
    congr 1; ring

/-- When `d 0, ..., d (2 * L - 1)` are nonzero, `eulerWallisNum γ₀ d (2 * L)` and
`eulerWallisDenom d (2 * L)` are coprime. -/
theorem isCoprime_eulerWallisNum_eulerWallisDenom (γ₀ : F) (d : ℕ → F) (L : ℕ)
    (hd : ∀ j < 2 * L, d j ≠ 0) :
    IsCoprime (eulerWallisNum γ₀ d (2 * L)) (eulerWallisDenom d (2 * L)) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [isCoprime_one_right]
  · set k := 2 * L - 1
    have hk : k + 1 = 2 * L := by omega
    have hdet := eulerWallis_det γ₀ d k
    rw [hk] at hdet
    set c : F := (-1 : F) ^ k * ∏ j ∈ Finset.range (2 * L), d j
    have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero k (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hd j (Finset.mem_range.mp hj))
    refine ⟨Polynomial.C c⁻¹ * eulerWallisDenom d k,
      -(Polynomial.C c⁻¹ * eulerWallisNum γ₀ d k), ?_⟩
    calc
      Polynomial.C c⁻¹ * eulerWallisDenom d k * eulerWallisNum γ₀ d (2 * L) +
          -(Polynomial.C c⁻¹ * eulerWallisNum γ₀ d k) * eulerWallisDenom d (2 * L)
        = Polynomial.C c⁻¹ *
            (eulerWallisNum γ₀ d (2 * L) * eulerWallisDenom d k -
              eulerWallisNum γ₀ d k * eulerWallisDenom d (2 * L)) := by ring
      _ = 1 := by rw [hdet, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

private lemma eulerWallisNum_eq_C_mul_denom_add (γ₀ : F) (d : ℕ → F) (k : ℕ) :
    eulerWallisNum γ₀ d k = Polynomial.C γ₀ * eulerWallisDenom d k + eulerWallisNum 0 d k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · rw [eulerWallisNum_one, eulerWallisDenom_one, eulerWallisNum_one]; simp
    · conv_lhs => rw [eulerWallisNum]
      conv_rhs => rw [eulerWallisDenom, eulerWallisNum]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      split_ifs <;> ring

private lemma degree_eulerWallisNum_zero (d : ℕ → F) (m : ℕ) :
    (eulerWallisNum (0 : F) d (2 * m)).degree < (m : WithBot ℕ) ∧
      (eulerWallisNum (0 : F) d (2 * m + 1)).degree ≤ (m : WithBot ℕ) := by
  induction m with
  | zero =>
    simp only [mul_zero, eulerWallisNum_zero, map_zero, Polynomial.degree_zero, Nat.cast_zero,
      zero_add, eulerWallisNum_one, zero_mul, Polynomial.degree_C_le, and_true]
    exact WithBot.bot_lt_coe 0
  | succ m ih =>
    rcases ih with ⟨he_lt, ho_le⟩
    have he_lt' :
        (eulerWallisNum (0 : F) d (2 * (m + 1))).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, eulerWallisNum_even]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
        (ho_le.trans_lt (Nat.cast_lt.mpr (by omega)))
        ((degree_C_mul_le _ _).trans_lt (he_lt.trans (Nat.cast_lt.mpr (by omega)))))
    refine ⟨he_lt', ?_⟩
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, eulerWallisNum_odd]
    have he_le : (eulerWallisNum (0 : F) d (2 * m + 2)).degree ≤ (m : WithBot ℕ) :=
      degree_le_of_degree_lt_succ (by simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using he_lt')
    refine (Polynomial.degree_add_le _ _).trans (max_le
      ((Polynomial.degree_mul_le _ _).trans <| by
        have h1 := add_le_add (Polynomial.degree_X_le (R := F)) he_le
        simpa [Nat.cast_add, add_comm] using h1)
      ((degree_C_mul_le _ _).trans (ho_le.trans (Nat.cast_le.mpr (by omega)))))

private lemma natDegree_eulerWallisNum_zero (d : ℕ → F) (m : ℕ) :
    (1 ≤ m → (∀ j < 2 * m, d j ≠ 0) →
      eulerWallisNum (0 : F) d (2 * m) ≠ 0 ∧
        (eulerWallisNum (0 : F) d (2 * m)).natDegree = m - 1) ∧
    ((∀ j < 2 * m + 1, d j ≠ 0) →
      eulerWallisNum (0 : F) d (2 * m + 1) ≠ 0 ∧
        (eulerWallisNum (0 : F) d (2 * m + 1)).natDegree = m) := by
  induction m with
  | zero =>
    refine ⟨fun h1 _ ↦ by omega, fun hd ↦ ?_⟩
    simp only [mul_zero, zero_add, eulerWallisNum_one, map_zero, zero_mul]
    exact ⟨Polynomial.C_ne_zero.mpr (hd 0 (by omega)), Polynomial.natDegree_C _⟩
  | succ m ih =>
    have he' : ∀ (hd : ∀ j < 2 * (m + 1), d j ≠ 0),
        eulerWallisNum (0 : F) d (2 * (m + 1)) ≠ 0 ∧
          (eulerWallisNum (0 : F) d (2 * (m + 1))).natDegree = m := fun hd ↦ by
      obtain ⟨ho_ne, ho_deg⟩ := ih.2 fun j hj ↦ hd j (by omega)
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, eulerWallisNum_even]
      exact add_ne_zero_and_natDegree_of_lt ho_ne ho_deg
        ((degree_C_mul_le _ _).trans_lt (degree_eulerWallisNum_zero d m).1)
    refine ⟨fun _ hd ↦ ⟨(he' hd).1, by simpa using (he' hd).2⟩, fun hd ↦ ?_⟩
    obtain ⟨he_ne, he_deg⟩ := he' fun j hj ↦ hd j (by omega)
    have he_ne' : eulerWallisNum (0 : F) d (2 * m + 2) ≠ 0 := by
      simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using he_ne
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, eulerWallisNum_odd]
    refine add_ne_zero_and_natDegree_of_lt (mul_ne_zero Polynomial.X_ne_zero he_ne') ?_
      ((degree_C_mul_le _ _).trans_lt
        ((degree_eulerWallisNum_zero d m).2.trans_lt (Nat.cast_lt.mpr (by omega))))
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero he_ne', Polynomial.natDegree_X,
      show 2 * m + 2 = 2 * (m + 1) by omega, he_deg, add_comm]

/-- When `γ₀ = 0`, `1 ≤ L`, and `d 0, ..., d (2 * L - 1) ≠ 0`, `stieltjesCFracRatFunc L 0 d`
has exact degree `[(L - 1) / L]`. -/
theorem hasExactDegree_stieltjesCFracRatFunc_of_eq_zero {L : ℕ} (hL : 1 ≤ L) {d : ℕ → F}
    (hd : ∀ j < 2 * L, d j ≠ 0) :
    (stieltjesCFracRatFunc L (0 : F) d).HasExactDegree (L - 1) L := by
  obtain ⟨hP_ne, hP_deg⟩ := (natDegree_eulerWallisNum_zero d L).1 hL hd
  rw [stieltjesCFracRatFunc_def]
  exact hasExactDegree_of_isCoprime hP_ne (monic_eulerWallisDenom_even d L).ne_zero
    (isCoprime_eulerWallisNum_eulerWallisDenom 0 d L hd) hP_deg
    (natDegree_eulerWallisDenom_even d L)

/-- When `γ₀ ≠ 0` and `d 0, ..., d (2 * L - 1) ≠ 0`, `stieltjesCFracRatFunc L γ₀ d` has exact
degree `[L / L]`. -/
theorem hasExactDegree_stieltjesCFracRatFunc_of_ne_zero (L : ℕ) {γ₀ : F} (hγ₀ : γ₀ ≠ 0)
    {d : ℕ → F} (hd : ∀ j < 2 * L, d j ≠ 0) :
    (stieltjesCFracRatFunc L γ₀ d).HasExactDegree L L := by
  have hQ_mon := monic_eulerWallisDenom_even d L
  have hQ_deg := natDegree_eulerWallisDenom_even d L
  obtain ⟨hP_ne, hP_deg⟩ : eulerWallisNum γ₀ d (2 * L) ≠ 0 ∧
      (eulerWallisNum γ₀ d (2 * L)).natDegree = L := by
    rw [eulerWallisNum_eq_C_mul_denom_add γ₀ d (2 * L)]
    exact add_ne_zero_and_natDegree_of_lt (mul_ne_zero (Polynomial.C_ne_zero.mpr hγ₀)
      hQ_mon.ne_zero) ((Polynomial.natDegree_C_mul hγ₀).trans hQ_deg)
      (degree_eulerWallisNum_zero d L).1
  rw [stieltjesCFracRatFunc_def]
  exact hasExactDegree_of_isCoprime hP_ne hQ_mon.ne_zero
    (isCoprime_eulerWallisNum_eulerWallisDenom γ₀ d L hd) hP_deg hQ_deg

private lemma eulerWallis_shift (γ₀ : F) (d : ℕ → F) (k : ℕ) :
    eulerWallisDenom d (k + 2) =
        Polynomial.X * eulerWallisNum 1 (fun j ↦ d (j + 2)) k +
          Polynomial.C (d 1) * eulerWallisDenom (fun j ↦ d (j + 2)) k ∧
      eulerWallisNum γ₀ d (k + 2) =
        Polynomial.C γ₀ * eulerWallisDenom d (k + 2) +
          Polynomial.C (d 0) * eulerWallisNum 1 (fun j ↦ d (j + 2)) k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · refine ⟨?_, ?_⟩
      · rw [eulerWallisDenom_even d 0]
        simp only [Nat.mul_zero, zero_add, eulerWallisDenom_zero, eulerWallisDenom_one,
          eulerWallisNum_zero, map_one]; ring
      · rw [eulerWallisNum_even γ₀ d 0, eulerWallisDenom_even d 0]
        simp only [Nat.mul_zero, zero_add, eulerWallisNum_zero, eulerWallisNum_one,
          eulerWallisDenom_zero, eulerWallisDenom_one, map_one]; ring
    · refine ⟨?_, ?_⟩
      · rw [eulerWallisDenom_odd d 0, eulerWallisDenom_even d 0]
        simp only [Nat.mul_zero, zero_add, eulerWallisDenom_zero, eulerWallisDenom_one,
          eulerWallisNum_one, map_one]; ring
      · rw [eulerWallisNum_odd γ₀ d 0, eulerWallisNum_even γ₀ d 0,
          eulerWallisDenom_odd d 0, eulerWallisDenom_even d 0]
        simp only [Nat.mul_zero, zero_add, eulerWallisNum_zero, eulerWallisNum_one,
          eulerWallisDenom_zero, eulerWallisDenom_one, map_one]; ring
    · obtain ⟨hQ1, hP1⟩ := ih (k + 1) (by omega)
      obtain ⟨hQ0, hP0⟩ := ih k (by omega)
      have hev_iff : Even (k + 3) ↔ Even (k + 1) :=
        ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩
      constructor
      · conv_lhs => rw [eulerWallisDenom]
        conv_rhs => rw [eulerWallisNum, eulerWallisDenom]
        rw [show eulerWallisDenom d (k + 1 + 1 + 1) = eulerWallisDenom d (k + 1 + 2) from rfl,
          hQ1, hQ0]
        by_cases hk : Even (k + 1)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hev_iff.mpr hk) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hk h,
            ite_eq_left_iff.mpr fun h ↦ absurd hk h]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hev_iff.mp h) hk,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk]; ring
      · conv_lhs => rw [eulerWallisNum]
        conv_rhs => rw [eulerWallisDenom, eulerWallisNum]
        rw [show eulerWallisNum γ₀ d (k + 1 + 1 + 1) = eulerWallisNum γ₀ d (k + 1 + 2) from rfl,
          show eulerWallisDenom d (k + 1 + 1 + 1) = eulerWallisDenom d (k + 1 + 2) from rfl,
          hP1, hP0]
        by_cases hk : Even (k + 1)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hev_iff.mpr hk) h,
            ite_eq_left_iff.mpr fun h ↦ absurd (hev_iff.mpr hk) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hk h]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hev_iff.mp h) hk,
            ite_eq_right_iff.mpr fun h ↦ absurd (hev_iff.mp h) hk,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk]; ring

private lemma stieltjesCFracRatFunc_succ (L : ℕ) (γ₀ : F) (d : ℕ → F)
    (hd : ∀ j < 2 * (L + 1), d j ≠ 0) :
    stieltjesCFracRatFunc (L + 1) γ₀ d =
      C γ₀ + C (d 0) / (X + C (d 1) / stieltjesCFracRatFunc L 1 (fun j ↦ d (j + 2))) := by
  set d' : ℕ → F := fun j ↦ d (j + 2)
  set P' := eulerWallisNum 1 d' (2 * L)
  set Q' := eulerWallisDenom d' (2 * L)
  have hR' : stieltjesCFracRatFunc L 1 d' =
      algebraMap F[X] (RatFunc F) P' / algebraMap F[X] (RatFunc F) Q' := rfl
  have hP'_ne : P' ≠ 0 :=
    (hasExactDegree_stieltjesCFracRatFunc_of_ne_zero L one_ne_zero
      (fun j hj ↦ hd (j + 2) (by omega))).1 |> fun hne h0 ↦
        hne (by rw [hR', h0, map_zero, zero_div])
  obtain ⟨hQ_shift, hP_shift⟩ := eulerWallis_shift γ₀ d (2 * L)
  have hQ_eq : eulerWallisDenom d (2 * (L + 1)) =
      Polynomial.X * P' + Polynomial.C (d 1) * Q' := by
    simpa [show 2 * (L + 1) = 2 * L + 2 by omega] using hQ_shift
  have hP_eq : eulerWallisNum γ₀ d (2 * (L + 1)) =
      Polynomial.C γ₀ * eulerWallisDenom d (2 * (L + 1)) + Polynomial.C (d 0) * P' := by
    simpa [show 2 * (L + 1) = 2 * L + 2 by omega] using hP_shift
  have hQ_ne : algebraMap F[X] (RatFunc F) (eulerWallisDenom d (2 * (L + 1))) ≠ 0 :=
    algebraMap_ne_zero (monic_eulerWallisDenom_even d (L + 1)).ne_zero
  have hP'_alg : algebraMap F[X] (RatFunc F) P' ≠ 0 := algebraMap_ne_zero hP'_ne
  have hX_add : X + C (d 1) / stieltjesCFracRatFunc L 1 d' =
      algebraMap F[X] (RatFunc F) (eulerWallisDenom d (2 * (L + 1))) /
        algebraMap F[X] (RatFunc F) P' := by
    rw [hR', ← algebraMap_C, ← algebraMap_X, div_div_eq_mul_div, hQ_eq, map_add, map_mul, map_mul]
    field_simp [hP'_alg]
  rw [stieltjesCFracRatFunc_def, hP_eq, map_add, map_mul, map_mul, algebraMap_C, algebraMap_C,
    add_div, mul_div_cancel_right₀ _ hQ_ne, hX_add, div_div_eq_mul_div]

/-- One reciprocal-series step `c ↦ c^{(1)}` satisfying
`PowerSeries.mk c = C (c 0) + C (c 1) * X * (PowerSeries.mk c^{(1)})⁻¹` when `c 1 ≠ 0`. -/
noncomputable def cfracSeriesStep (c : ℕ → F) : ℕ → F :=
  fun n ↦ (PowerSeries.C (c 1) * (PowerSeries.mk fun m ↦ c (m + 1))⁻¹).coeff n

theorem cfracSeriesStep_def (c : ℕ → F) :
    cfracSeriesStep c =
      fun n ↦ (PowerSeries.C (c 1) * (PowerSeries.mk fun m ↦ c (m + 1))⁻¹).coeff n := by rfl

@[simp, grind =]
theorem cfracSeriesStep_apply (c : ℕ → F) (n : ℕ) :
    cfracSeriesStep c n =
      (PowerSeries.C (c 1) * (PowerSeries.mk fun m ↦ c (m + 1))⁻¹).coeff n := by rfl

/-- Iterated reciprocal-series sequence `γ^{(k)}` in the C-fraction expansion at `∞`. -/
noncomputable def cfracIterSeq (γ : ℕ → F) : ℕ → ℕ → F
  | 0 => γ
  | k + 1 => cfracSeriesStep (cfracIterSeq γ k)

@[simp, grind =]
theorem cfracIterSeq_zero (γ : ℕ → F) : cfracIterSeq γ 0 = γ := by rfl

@[simp, grind =]
theorem cfracIterSeq_succ (γ : ℕ → F) (k : ℕ) :
    cfracIterSeq γ (k + 1) = cfracSeriesStep (cfracIterSeq γ k) := by rfl

/-- `k`-th partial numerator `d_{k+1} = γ^{(k)}_1` of the Stieltjes C-fraction expansion of `γ`. -/
noncomputable def cfracPartialNum (γ : ℕ → F) (k : ℕ) : F := cfracIterSeq γ k 1

theorem cfracPartialNum_def (γ : ℕ → F) :
    cfracPartialNum γ = fun k ↦ cfracIterSeq γ k 1 := by rfl

@[simp, grind =]
theorem cfracPartialNum_apply (γ : ℕ → F) (k : ℕ) :
    cfracPartialNum γ k = cfracIterSeq γ k 1 := by rfl

private lemma cfracSeriesStep_zero {c : ℕ → F} (hc1 : c 1 ≠ 0) :
    cfracSeriesStep c 0 = 1 := by
  let t : F⟦X⟧ := PowerSeries.mk fun m ↦ c (m + 1)
  have hconst : PowerSeries.constantCoeff t = (Units.mk0 (c 1) hc1 : Fˣ) := by simp [t]
  rw [cfracSeriesStep_apply, ← PowerSeries.invOfUnit_eq' t (Units.mk0 (c 1) hc1) hconst,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_invOfUnit]
  exact mul_inv_cancel₀ hc1

private lemma cfracSeriesStep_mul_tail {c : ℕ → F} (hc1 : c 1 ≠ 0) :
    PowerSeries.mk (cfracSeriesStep c) * PowerSeries.mk (fun m ↦ c (m + 1)) =
      PowerSeries.C (c 1) := by
  let t : F⟦X⟧ := PowerSeries.mk fun m ↦ c (m + 1)
  have hconst : PowerSeries.constantCoeff t = (Units.mk0 (c 1) hc1 : Fˣ) := by simp [t]
  have hmk : PowerSeries.mk (cfracSeriesStep c) = PowerSeries.C (c 1) * t⁻¹ := by ext n; simp [t]
  rw [hmk, ← PowerSeries.invOfUnit_eq' t (Units.mk0 (c 1) hc1) hconst, mul_assoc,
    PowerSeries.invOfUnit_mul t (Units.mk0 (c 1) hc1) hconst, mul_one]

private lemma eq_of_mul_left_eq_of_constantCoeff_one {u f g : F⟦X⟧}
    (hu : PowerSeries.constantCoeff u = (1 : Fˣ)) (h : u * f = u * g) : f = g := by
  have hc := congrArg (PowerSeries.invOfUnit u 1 * ·) h
  rwa [← mul_assoc, ← mul_assoc, PowerSeries.invOfUnit_mul u 1 hu, one_mul, one_mul] at hc

private lemma revPoly_zero_C (c : F) : revPoly 0 (Polynomial.C c) = Polynomial.C c := by
  ext k; rcases k with _ | k <;> simp [coeff_revPoly, Polynomial.coeff_C]

private lemma revPoly_one_C (c : F) :
    revPoly 1 (Polynomial.C c) = Polynomial.C c * Polynomial.X := by
  ext k; rcases k with _ | _ | k <;> simp [coeff_revPoly, Polynomial.coeff_C, Polynomial.coeff_X]

private lemma revPoly_one_X : revPoly 1 (Polynomial.X : F[X]) = 1 := by
  ext k; rcases k with _ | _ | k <;> simp [coeff_revPoly, Polynomial.coeff_X, Polynomial.coeff_one]

private lemma inftySeries_C_add_of_proper (c₀ : F) {S : RatFunc F}
    (hS : S.num.degree ≤ S.denom.degree) :
    (C c₀ + S).num.degree ≤ (C c₀ + S).denom.degree ∧
      (C c₀ + S).inftySeries = PowerSeries.C c₀ + S.inftySeries := by
  set d := S.denom.natDegree
  set P := Polynomial.C c₀ * S.denom + S.num
  have hQ_deg : S.denom.degree = (d : WithBot ℕ) := Polynomial.degree_eq_natDegree S.denom_ne_zero
  have hP_deg : P.degree ≤ (d : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans
      (max_le ((degree_C_mul_le _ _).trans hQ_deg.le) (hQ_deg ▸ hS))
  have hR_eq : C c₀ + S =
      algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) S.denom := by
    have hQ_alg : algebraMap F[X] (RatFunc F) S.denom ≠ 0 := algebraMap_ne_zero S.denom_ne_zero
    conv_lhs => rw [← num_div_denom S]
    rw [show P = Polynomial.C c₀ * S.denom + S.num from rfl, map_add, map_mul, algebraMap_C,
      add_div, mul_div_cancel_right₀ _ hQ_alg]
  have hproper : (C c₀ + S).num.degree ≤ (C c₀ + S).denom.degree :=
    degree_le_of_mul_eq S.denom_ne_zero (C c₀ + S).denom_ne_zero
      ((num_mul_eq_mul_denom_iff (x := C c₀ + S) (p := P) S.denom_ne_zero).mpr hR_eq)
      (hP_deg.trans_eq hQ_deg.symm)
  refine ⟨hproper, ?_⟩
  have hmul_lhs := coe_revPoly_mul_inftySeries_of_eq_div S.denom_ne_zero hR_eq hproper hP_deg
    hQ_deg.le
  have hrevP : revPoly d P = Polynomial.C c₀ * revPoly d S.denom + revPoly d S.num := by
    rw [revPoly_add]
    have hCQ : revPoly d (Polynomial.C c₀ * S.denom) = Polynomial.C c₀ * revPoly d S.denom := by
      conv_lhs => rw [show d = 0 + d by omega]
      exact (revPoly_mul (d₁ := 0) Polynomial.degree_C_le hQ_deg.le).trans
        (by rw [revPoly_zero_C])
    rw [hCQ]
  have hconstQ : PowerSeries.constantCoeff ((revPoly d S.denom : F[X]) : F⟦X⟧) = (1 : Fˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_revPoly_of_monic S.monic_denom, Units.val_one]
  have hmul_rhs : ((revPoly d S.denom : F[X]) : F⟦X⟧) * (PowerSeries.C c₀ + S.inftySeries) =
      (revPoly d P : F⟦X⟧) := by
    rw [mul_add, coe_revPoly_denom_mul_inftySeries, hrevP, Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_C, mul_comm ((revPoly d S.denom : F[X]) : F⟦X⟧) (PowerSeries.C c₀)]
  exact eq_of_mul_left_eq_of_constantCoeff_one hconstQ (hmul_lhs.trans hmul_rhs.symm)

private lemma inftySeries_cfrac_step_mul {c₀ d₀ : F} {R₁ : RatFunc F}
    (hdeg₁ : R₁.num.degree ≤ R₁.denom.degree) (hR₁0 : (R₁.inftySeries).coeff 0 = 1) :
    let R := C c₀ + C d₀ / (X * R₁)
    R.num.degree ≤ R.denom.degree ∧
      R₁.inftySeries * (R.inftySeries - PowerSeries.C c₀) = PowerSeries.C d₀ * PowerSeries.X := by
  intro R
  set d₁ := R₁.denom.natDegree
  have hQ₁_deg : R₁.denom.degree = (d₁ : WithBot ℕ) :=
    Polynomial.degree_eq_natDegree R₁.denom_ne_zero
  have hP₁_coeff : R₁.num.coeff d₁ = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) (coe_revPoly_denom_mul_inftySeries R₁)
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      eval_zero_revPoly_of_monic R₁.monic_denom, hR₁0, mul_one, coeff_revPoly,
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le d₁) h, Nat.sub_zero] at h0
    exact h0.symm
  have hP₁_nat_le : R₁.num.natDegree ≤ d₁ := by
    by_cases h0 : R₁.num = 0
    · simp [h0]
    · have hle := hQ₁_deg ▸ hdeg₁
      rw [Polynomial.degree_eq_natDegree h0] at hle; exact_mod_cast hle
  have hP₁_monic : R₁.num.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one d₁ hP₁_nat_le hP₁_coeff
  have hP₁_nat : R₁.num.natDegree = d₁ :=
    le_antisymm hP₁_nat_le (Polynomial.le_natDegree_of_ne_zero (hP₁_coeff ▸ one_ne_zero))
  set p : F[X] := Polynomial.C d₀ * R₁.denom
  set q : F[X] := Polynomial.X * R₁.num
  have hq_monic : q.Monic := Polynomial.monic_X.mul hP₁_monic
  have hq_nat : q.natDegree = d₁ + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hP₁_monic.ne_zero, Polynomial.natDegree_X,
      hP₁_nat, add_comm]
  have hq_deg : q.degree = ((d₁ + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_eq_natDegree hq_monic.ne_zero).trans (by rw [hq_nat])
  have hp_deg : p.degree ≤ ((d₁ + 1 : ℕ) : WithBot ℕ) :=
    (degree_C_mul_le _ _).trans (hQ₁_deg.le.trans (Nat.cast_le.mpr (Nat.le_succ d₁)))
  set S : RatFunc F := C d₀ / (X * R₁)
  have hS_eq : S = algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q := by
    change C d₀ / (X * R₁) = _
    conv_lhs => rw [← num_div_denom R₁, ← mul_div_assoc, div_div_eq_mul_div]
    rw [← algebraMap_C, ← algebraMap_X, map_mul (algebraMap F[X] (RatFunc F)),
      map_mul (algebraMap F[X] (RatFunc F))]
  have hS_proper : S.num.degree ≤ S.denom.degree :=
    degree_le_of_mul_eq hq_monic.ne_zero S.denom_ne_zero
      ((num_mul_eq_mul_denom_iff (x := S) (p := p) hq_monic.ne_zero).mpr hS_eq)
      (hp_deg.trans_eq hq_deg.symm)
  have hmul_S := coe_revPoly_mul_inftySeries_of_eq_div hq_monic.ne_zero hS_eq hS_proper hp_deg
    hq_deg.le
  have hrev_q : revPoly (d₁ + 1) q = revPoly d₁ R₁.num := by
    rw [add_comm d₁ 1]
    exact (revPoly_mul (d₁ := 1) Polynomial.degree_X_le (hQ₁_deg ▸ hdeg₁)).trans
      (by rw [revPoly_one_X, one_mul])
  have hrev_p : revPoly (d₁ + 1) p =
      (Polynomial.C d₀ * Polynomial.X) * revPoly d₁ R₁.denom := by
    rw [add_comm d₁ 1]
    exact (revPoly_mul (d₁ := 1)
      (Polynomial.degree_C_le.trans (Nat.cast_le.mpr (Nat.zero_le 1))) hQ₁_deg.le).trans
      (by rw [revPoly_one_C])
  have hconstQ₁ :
      PowerSeries.constantCoeff ((revPoly d₁ R₁.denom : F[X]) : F⟦X⟧) = (1 : Fˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_revPoly_of_monic R₁.monic_denom, Units.val_one]
  have hRS : R₁.inftySeries * S.inftySeries = PowerSeries.C d₀ * PowerSeries.X := by
    refine eq_of_mul_left_eq_of_constantCoeff_one hconstQ₁ ?_
    rw [← mul_assoc, coe_revPoly_denom_mul_inftySeries, ← hrev_q, hmul_S, hrev_p,
      Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, mul_comm]
  obtain ⟨hR_deg, hR_series⟩ := inftySeries_C_add_of_proper c₀ hS_proper
  exact ⟨hR_deg, by rw [show R = C c₀ + S from rfl, hR_series, add_sub_cancel_left, hRS]⟩

private lemma coeff_mul_eq_zero_of_le {N : ℕ} (a b : F⟦X⟧)
    (hb : ∀ k ≤ N, b.coeff k = 0) {k : ℕ} (hk : k ≤ N) :
    (a * b).coeff k = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [hb x.2 (by omega), mul_zero]

private lemma coeff_inftySeries_cfrac_step {c : ℕ → F} {R₁ : RatFunc F} {N : ℕ}
    (hc1 : c 1 ≠ 0) (hdeg₁ : R₁.num.degree ≤ R₁.denom.degree)
    (hmatch : ∀ k ≤ N, (R₁.inftySeries).coeff k = cfracSeriesStep c k) :
    let R := C (c 0) + C (c 1) / (X * R₁)
    R.num.degree ≤ R.denom.degree ∧
      ∀ k ≤ N + 1, (R.inftySeries).coeff k = c k := by
  intro R
  have hR₁0 : (R₁.inftySeries).coeff 0 = 1 :=
    (hmatch 0 (Nat.zero_le N)).trans (cfracSeriesStep_zero hc1)
  obtain ⟨hR_deg, hmul_R⟩ := inftySeries_cfrac_step_mul (c₀ := c 0) (d₀ := c 1) hdeg₁ hR₁0
  have hR0 : (R.inftySeries).coeff 0 = c 0 := by
    have h0 := congrArg (PowerSeries.coeff 0) hmul_R
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hR₁0,
      one_mul, map_sub, PowerSeries.coeff_zero_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      ite_eq_right_iff.mpr (by intro h; cases h), mul_zero] at h0
    exact sub_eq_zero.mp h0
  set g : F⟦X⟧ := PowerSeries.mk fun m ↦ (R.inftySeries).coeff (m + 1)
  have hsub_eq : R.inftySeries - PowerSeries.C (c 0) = PowerSeries.X * g := by
    ext k; rcases k with _ | m
    · rw [map_sub, hR0, PowerSeries.coeff_zero_C, sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
        zero_mul]
    · simp [g, PowerSeries.coeff_succ_X_mul]
  have hR₁g : R₁.inftySeries * g = PowerSeries.C (c 1) := by
    rw [hsub_eq, mul_left_comm] at hmul_R
    ext k
    have hk := congrArg (PowerSeries.coeff (k + 1)) hmul_R
    rwa [PowerSeries.coeff_succ_X_mul, mul_comm (PowerSeries.C (c 1)) PowerSeries.X,
      PowerSeries.coeff_succ_X_mul] at hk
  set g' : F⟦X⟧ := PowerSeries.mk fun m ↦ c (m + 1)
  set u' : F⟦X⟧ := PowerSeries.mk (cfracSeriesStep c)
  have hu'g' : u' * g' = PowerSeries.C (c 1) := cfracSeriesStep_mul_tail hc1
  have hconst_u : PowerSeries.constantCoeff R₁.inftySeries = (1 : Fˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hR₁0, Units.val_one]
  have hdiff_id : g - g' =
      PowerSeries.invOfUnit R₁.inftySeries 1 * (g' * (u' - R₁.inftySeries)) := by
    refine eq_of_mul_left_eq_of_constantCoeff_one hconst_u ?_
    rw [← mul_assoc, PowerSeries.mul_invOfUnit _ 1 hconst_u, one_mul, mul_sub, mul_sub, hR₁g,
      mul_comm g' u', hu'g', mul_comm g' R₁.inftySeries]
  refine ⟨hR_deg, fun k hk ↦ ?_⟩
  rcases k with _ | m
  · exact hR0
  · have hu_zero : ∀ j ≤ N, (u' - R₁.inftySeries).coeff j = 0 := fun j hj ↦ by
      rw [map_sub, PowerSeries.coeff_mk, hmatch j hj, sub_self]
    have hg_zero : (g - g').coeff m = 0 := by
      rw [hdiff_id]
      exact coeff_mul_eq_zero_of_le _ _
        (fun j hj ↦ coeff_mul_eq_zero_of_le _ _ hu_zero hj) (by omega)
    rwa [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_eq_zero] at hg_zero

private lemma cfracIterSeq_add (γ : ℕ → F) (a b : ℕ) :
    cfracIterSeq (cfracIterSeq γ a) b = cfracIterSeq γ (a + b) := by
  induction b with
  | zero => simp
  | succ b ih => rw [cfracIterSeq_succ, ih, Nat.add_succ, cfracIterSeq_succ]

/-- **Asymptotic matching of even-length Stieltjes C-fractions at `∞`**: when the first `2 * L`
partial numerators `cfracPartialNum γ k` (`k < 2 * L`) are nonzero, the rational approximant
`stieltjesCFracRatFunc L (γ 0) (cfracPartialNum γ)` is proper and matches `γ 0, ..., γ (2 * L)` in
`inftySeries`. -/
theorem coeff_inftySeries_stieltjesCFracRatFunc (L : ℕ) {γ : ℕ → F}
    (hd : ∀ k < 2 * L, cfracPartialNum γ k ≠ 0) :
    (stieltjesCFracRatFunc L (γ 0) (cfracPartialNum γ)).num.degree ≤
        (stieltjesCFracRatFunc L (γ 0) (cfracPartialNum γ)).denom.degree ∧
      ∀ m ≤ 2 * L,
        ((stieltjesCFracRatFunc L (γ 0) (cfracPartialNum γ)).inftySeries).coeff m = γ m := by
  induction L generalizing γ with
  | zero =>
    rw [stieltjesCFracRatFunc_zero]
    obtain ⟨hdeg0, hser0⟩ := inftySeries_C_add_of_proper (γ 0) (S := 0) (by simp)
    rw [add_zero] at hdeg0 hser0
    refine ⟨hdeg0, fun m hm ↦ ?_⟩
    obtain rfl : m = 0 := by omega
    have h00 : ((0 : RatFunc F).inftySeries).coeff 0 = 0 := by simp [inftySeries_def]
    rw [hser0, map_add, PowerSeries.coeff_zero_C, h00, add_zero]
  | succ L ih =>
    have hd0 : γ 1 ≠ 0 := hd 0 (by omega)
    have hd1 : cfracIterSeq γ 1 1 ≠ 0 := hd 1 (by omega)
    set γ₁ := cfracIterSeq γ 1
    set γ₂ := cfracIterSeq γ 2
    have hγ₁0 : γ₁ 0 = 1 := cfracSeriesStep_zero hd0
    have hγ₂0 : γ₂ 0 = 1 := cfracSeriesStep_zero hd1
    have hfun : cfracPartialNum γ₂ = fun j ↦ cfracPartialNum γ (j + 2) := funext fun j ↦ by
      rw [cfracPartialNum_apply, cfracIterSeq_add, Nat.add_comm 2 j, ← cfracPartialNum_apply]
    obtain ⟨hR₂_deg, hR₂_coeff⟩ := ih (γ := γ₂) fun j hj ↦ by
      rw [hfun]; exact hd (j + 2) (by omega)
    set R₂ := stieltjesCFracRatFunc L (γ₂ 0) (cfracPartialNum γ₂)
    obtain ⟨hR₁_deg, hR₁_coeff⟩ := coeff_inftySeries_cfrac_step (c := γ₁) (R₁ := R₂) (N := 2 * L)
      hd1 hR₂_deg hR₂_coeff
    set R₁ := C (γ₁ 0) + C (γ₁ 1) / (X * R₂)
    obtain ⟨hR₀_deg, hR₀_coeff⟩ := coeff_inftySeries_cfrac_step (c := γ) (R₁ := R₁)
      (N := 2 * L + 1) hd0 hR₁_deg hR₁_coeff
    have hR₂_eq : R₂ = stieltjesCFracRatFunc L 1 (fun j ↦ cfracPartialNum γ (j + 2)) := by
      rw [show R₂ = stieltjesCFracRatFunc L (γ₂ 0) (cfracPartialNum γ₂) from rfl, hγ₂0, hfun]
    have hXR₁ : X * R₁ = X + C (cfracPartialNum γ 1) / R₂ := by
      have hX_ne : (X : RatFunc F) ≠ 0 := by
        rw [← algebraMap_X]; exact algebraMap_ne_zero Polynomial.X_ne_zero
      change X * (C (γ₁ 0) + C (γ₁ 1) / (X * R₂)) = _
      rw [hγ₁0, map_one, mul_add, mul_one, ← mul_div_assoc, mul_div_mul_left _ _ hX_ne,
        cfracPartialNum_apply]
    have hsucc_eq : stieltjesCFracRatFunc (L + 1) (γ 0) (cfracPartialNum γ) =
        C (γ 0) + C (γ 1) / (X * R₁) := by
      rw [stieltjesCFracRatFunc_succ L (γ 0) (cfracPartialNum γ) hd, ← hR₂_eq, ← hXR₁]; rfl
    rw [hsucc_eq]
    exact ⟨hR₀_deg, fun m hm ↦ hR₀_coeff m (by omega)⟩

/-- **Canonical `[L / L]` Baker Padé property of reciprocal Euler–Wallis continuants**: when
`cfracPartialNum γ k ≠ 0` for `k < 2 * L`, the degree-`L` reciprocal polynomials of
`eulerWallisNum (γ 0) (cfracPartialNum γ) (2 * L)` and
`eulerWallisDenom (cfracPartialNum γ) (2 * L)` form a `[L / L]` Baker Padé approximant to
`PowerSeries.mk γ`. -/
theorem isBakerPadeApprox_revPoly_stieltjesCFrac (L : ℕ) {γ : ℕ → F}
    (hd : ∀ k < 2 * L, cfracPartialNum γ k ≠ 0) :
    PowerSeries.IsBakerPadeApprox (PowerSeries.mk γ) L L
      (revPoly L (eulerWallisNum (γ 0) (cfracPartialNum γ) (2 * L)))
      (revPoly L (eulerWallisDenom (cfracPartialNum γ) (2 * L))) := by
  set d := cfracPartialNum γ
  set P := eulerWallisNum (γ 0) d (2 * L)
  set Q := eulerWallisDenom d (2 * L)
  have hQ_mon := monic_eulerWallisDenom_even d L
  have hQ_nat := natDegree_eulerWallisDenom_even d L
  have hQ_deg : Q.degree ≤ (L : WithBot ℕ) :=
    (Polynomial.degree_eq_natDegree hQ_mon.ne_zero).le.trans (by rw [hQ_nat])
  have hP_deg : P.degree ≤ (L : WithBot ℕ) := by
    rw [show P = eulerWallisNum (γ 0) d (2 * L) from rfl, eulerWallisNum_eq_C_mul_denom_add]
    exact (Polynomial.degree_add_le _ _).trans
      (max_le ((degree_C_mul_le _ _).trans hQ_deg) (degree_eulerWallisNum_zero d L).1.le)
  obtain ⟨hR_deg, hR_coeff⟩ := coeff_inftySeries_stieltjesCFracRatFunc L hd
  have hmul := coe_revPoly_mul_inftySeries_of_eq_div hQ_mon.ne_zero
    (stieltjesCFracRatFunc_def L (γ 0) d) hR_deg hP_deg hQ_deg
  have hQ0_one : (revPoly L Q).eval 0 = 1 := by
    rw [← hQ_nat]; exact eval_zero_revPoly_of_monic hQ_mon
  rw [PowerSeries.isBakerPadeApprox_iff]
  refine ⟨natDegree_revPoly_le L P, natDegree_revPoly_le L Q, hQ0_one ▸ isUnit_one, fun k hk ↦ ?_⟩
  have hid : ((revPoly L Q : F[X]) : F⟦X⟧) * PowerSeries.mk γ - (revPoly L P : F⟦X⟧) =
      ((revPoly L Q : F[X]) : F⟦X⟧) *
        (PowerSeries.mk γ - (stieltjesCFracRatFunc L (γ 0) d).inftySeries) := by
    rw [mul_sub, hmul]
  rw [hid]
  exact coeff_mul_eq_zero_of_le (N := 2 * L) _ _
    (fun m hm ↦ by rw [map_sub, PowerSeries.coeff_mk, hR_coeff m hm, sub_self]) (by omega)

end StieltjesCFrac

/-! ### 2. Multi-point Thiele–Stieltjes continued-fraction reconstruction -/

section MultipointReconstruction

variable {F : Type*} [Field F]

/-- Initial asymptotic sequence `γ` at `∞` associated to post-zero coefficients
`ξ : Fin n_inf → F`, with `γ 0 = 0` and `γ (j + 1) = ξ ⟨j, hj⟩` for `j < n_inf`. -/
def initAsympSeq {n_inf : ℕ} (ξ : Fin n_inf → F) : ℕ → F
  | 0 => 0
  | j + 1 => if h : j < n_inf then ξ ⟨j, h⟩ else 0

@[simp, grind =]
theorem initAsympSeq_zero {n_inf : ℕ} (ξ : Fin n_inf → F) :
    initAsympSeq ξ 0 = 0 := by rfl

@[simp, grind =]
theorem initAsympSeq_succ_of_lt {n_inf : ℕ} (ξ : Fin n_inf → F) {j : ℕ} (hj : j < n_inf) :
    initAsympSeq ξ (j + 1) = ξ ⟨j, hj⟩ := by
  rw [initAsympSeq, dite_eq_left_of_eq_true (eq_true hj)]

theorem initAsympSeq_fin_succ {n_inf : ℕ} (ξ : Fin n_inf → F) (k : Fin n_inf) :
    initAsympSeq ξ (k.val + 1) = ξ k :=
  initAsympSeq_succ_of_lt ξ k.isLt

/-- Finite-point Thiele reciprocal-difference table `a^{(s)}_i` at step `s : ℕ` and node
`i : Fin p`: `a^{(0)}_i = a i`, and for `s < p`,
`a^{(s+1)}_i = (z i - z ⟨s, hs⟩)⁻¹ * (a^{(s)}_{⟨s, hs⟩} / a^{(s)}_i - 1)`. -/
def thieleInterpVal {p : ℕ} (z a : Fin p → F) : ℕ → Fin p → F
  | 0, i => a i
  | s + 1, i =>
      if hs : s < p then
        (z i - z ⟨s, hs⟩)⁻¹ *
          (thieleInterpVal z a s ⟨s, hs⟩ / thieleInterpVal z a s i - 1)
      else 0

@[simp, grind =]
theorem thieleInterpVal_zero {p : ℕ} (z a : Fin p → F) (i : Fin p) :
    thieleInterpVal z a 0 i = a i := by rfl

@[simp, grind =]
theorem thieleInterpVal_succ_of_lt {p : ℕ} (z a : Fin p → F) {s : ℕ} (hs : s < p) (i : Fin p) :
    thieleInterpVal z a (s + 1) i =
      (z i - z ⟨s, hs⟩)⁻¹ *
        (thieleInterpVal z a s ⟨s, hs⟩ / thieleInterpVal z a s i - 1) := by
  rw [thieleInterpVal, dite_eq_left_of_eq_true (eq_true hs)]

/-- Diagonal finite-point Thiele coefficient `α_k = a^{(k)}_k` (`k : Fin p`) used in the `k`-th
linear fractional step `thieleStep (z k) (α k)`. -/
def thieleDiagVal {p : ℕ} (z a : Fin p → F) (k : Fin p) : F :=
  thieleInterpVal z a k.val k

theorem thieleDiagVal_def {p : ℕ} (z a : Fin p → F) :
    thieleDiagVal z a = fun k ↦ thieleInterpVal z a k.val k := by rfl

@[simp, grind =]
theorem thieleDiagVal_apply {p : ℕ} (z a : Fin p → F) (k : Fin p) :
    thieleDiagVal z a k = thieleInterpVal z a k.val k := by rfl

theorem thieleDiagVal_zero {p : ℕ} (z a : Fin (p + 1) → F) :
    thieleDiagVal z a 0 = a 0 := by rfl

private lemma thieleInterpVal_succ_succ {p : ℕ} (z a : Fin (p + 1) → F) (s : ℕ) (j : Fin p) :
    thieleInterpVal z a (s + 1) j.succ =
      thieleInterpVal (Fin.tail z)
        (fun i ↦ (z i.succ - z 0)⁻¹ * (a 0 / a i.succ - 1)) s j := by
  induction s generalizing j with
  | zero =>
    rw [thieleInterpVal_succ_of_lt z a (Nat.zero_lt_succ p) j.succ, thieleInterpVal_zero,
      thieleInterpVal_zero, thieleInterpVal_zero]; rfl
  | succ m ih =>
    by_cases hm : m < p
    · have hm1 : m + 1 < p + 1 := Nat.succ_lt_succ hm
      rw [thieleInterpVal_succ_of_lt z a hm1 j.succ,
        thieleInterpVal_succ_of_lt (Fin.tail z) _ hm j]
      have hidx : (⟨m + 1, hm1⟩ : Fin (p + 1)) = (⟨m, hm⟩ : Fin p).succ := rfl
      rw [hidx, ih ⟨m, hm⟩, ih j]; rfl
    · have hm1 : ¬ m + 1 < p + 1 := by omega
      rw [thieleInterpVal, dite_eq_right_of_eq_false (eq_false hm1),
        thieleInterpVal, dite_eq_right_of_eq_false (eq_false hm)]

private lemma tail_thieleDiagVal {p : ℕ} (z a : Fin (p + 1) → F) :
    Fin.tail (thieleDiagVal z a) =
      thieleDiagVal (Fin.tail z) (fun i ↦ (z i.succ - z 0)⁻¹ * (a 0 / a i.succ - 1)) := by
  funext j; simp only [Fin.tail, thieleDiagVal_apply, Fin.val_succ, thieleInterpVal_succ_succ]

private def thieleAsympSeqAux :
    Bool → {p : ℕ} → (Fin p → F) → (Fin p → F) → (ℕ → F) → ℕ → ℕ → F
  | _, 0, _, _, γ, _ => γ
  | _, _ + 1, _, _, γ, 0 => γ
  | true, _ + 1, z, α, γ, s + 1 =>
      thieleAsympSeqAux false (Fin.tail z) (Fin.tail α) (thieleCase1Coeff (z 0) (α 0) γ) s
  | false, _ + 1, z, α, γ, s + 1 =>
      thieleAsympSeqAux true (Fin.tail z) (Fin.tail α) (thieleCase2Coeff (z 0) (α 0) γ) s

private lemma thieleAsympSeqAux_zero (b : Bool) {p : ℕ} (z α : Fin p → F) (γ : ℕ → F) :
    thieleAsympSeqAux b z α γ 0 = γ := by
  rcases p with _ | p <;> rcases b <;> rfl

/-- Iterated Thiele asymptotic coefficient sequence `γ^{(s)}` across `s` finite-point steps
starting from `(z, α : Fin p → F)` and initial asymptotic sequence `γ : ℕ → F`, alternating
Case 1 (`thieleCase1Coeff`) on even steps and Case 2 (`thieleCase2Coeff`) on odd steps. -/
def thieleAsympSeq {p : ℕ} (z α : Fin p → F) (γ : ℕ → F) (s : ℕ) : ℕ → F :=
  thieleAsympSeqAux true z α γ s

@[simp, grind =]
theorem thieleAsympSeq_zero {p : ℕ} (z α : Fin p → F) (γ : ℕ → F) :
    thieleAsympSeq z α γ 0 = γ :=
  thieleAsympSeqAux_zero true z α γ

private lemma thieleAsympSeqAux_succ (b : Bool) {p : ℕ} (z α : Fin p → F) (γ : ℕ → F)
    {s : ℕ} (hs : s < p) :
    thieleAsympSeqAux b z α γ (s + 1) =
      if (b == decide (Even s)) then
        thieleCase1Coeff (z ⟨s, hs⟩) (α ⟨s, hs⟩) (thieleAsympSeqAux b z α γ s)
      else
        thieleCase2Coeff (z ⟨s, hs⟩) (α ⟨s, hs⟩) (thieleAsympSeqAux b z α γ s) := by
  induction s generalizing b p γ with
  | zero =>
    rcases p with _ | p
    · omega
    · rcases b <;> simp [thieleAsympSeqAux, thieleAsympSeqAux_zero]
  | succ m ih =>
    rcases p with _ | p
    · omega
    · have hm : m < p := Nat.lt_of_succ_lt_succ hs
      have hpar : ((!b) == decide (Even m)) = (b == decide (Even (m + 1))) := by
        have hev : Even (m + 1) ↔ ¬ Even m :=
          ⟨fun ⟨a, ha⟩ ⟨c, hc⟩ ↦ by omega,
            fun hne ↦ (Nat.even_or_odd m).resolve_left hne |> fun ⟨c, hc⟩ ↦ ⟨c + 1, by omega⟩⟩
        by_cases hm_ev : Even m
        · have hm1 : ¬ Even (m + 1) := mt hev.mp (not_not.mpr hm_ev)
          rcases b <;> simp [hm_ev, hm1]
        · have hm1 : Even (m + 1) := hev.mpr hm_ev
          rcases b <;> simp [hm_ev, hm1]
      rcases b
      · dsimp only [thieleAsympSeqAux]
        rw [ih true (Fin.tail z) (Fin.tail α) _ hm, ← hpar]; rfl
      · dsimp only [thieleAsympSeqAux]
        rw [ih false (Fin.tail z) (Fin.tail α) _ hm, ← hpar]; rfl

/-- At an even step `s < p`, `thieleAsympSeq` applies `thieleCase1Coeff`. -/
theorem thieleAsympSeq_succ_of_even {p : ℕ} (z α : Fin p → F) (γ : ℕ → F)
    {s : ℕ} (hs : s < p) (hev : Even s) :
    thieleAsympSeq z α γ (s + 1) =
      thieleCase1Coeff (z ⟨s, hs⟩) (α ⟨s, hs⟩) (thieleAsympSeq z α γ s) := by
  simp [thieleAsympSeq, thieleAsympSeqAux_succ true z α γ hs, hev]

/-- At an odd step `s < p`, `thieleAsympSeq` applies `thieleCase2Coeff`. -/
theorem thieleAsympSeq_succ_of_odd {p : ℕ} (z α : Fin p → F) (γ : ℕ → F)
    {s : ℕ} (hs : s < p) (hodd : Odd s) :
    thieleAsympSeq z α γ (s + 1) =
      thieleCase2Coeff (z ⟨s, hs⟩) (α ⟨s, hs⟩) (thieleAsympSeq z α γ s) := by
  have hnev : ¬ Even s := Nat.not_even_iff_odd.mpr hodd
  simp [thieleAsympSeq, thieleAsympSeqAux_succ true z α γ hs, hnev]

/-- Back-substitution chain of `p` finite-point Thiele linear fractional transformations
`thieleStep (z 0) (α 0) (thieleStep (z 1) (α 1) ... (thieleStep (z (p - 1)) (α (p - 1)) Rp))`. -/
noncomputable def thieleChain : (p : ℕ) → (Fin p → F) → (Fin p → F) → RatFunc F → RatFunc F
  | 0, _, _, Rp => Rp
  | p + 1, z, α, Rp => thieleStep (z 0) (α 0) (thieleChain p (Fin.tail z) (Fin.tail α) Rp)

@[simp, grind =]
theorem thieleChain_zero (z α : Fin 0 → F) (Rp : RatFunc F) :
    thieleChain 0 z α Rp = Rp := by rfl

@[simp, grind =]
theorem thieleChain_succ (p : ℕ) (z α : Fin (p + 1) → F) (Rp : RatFunc F) :
    thieleChain (p + 1) z α Rp =
      thieleStep (z 0) (α 0) (thieleChain p (Fin.tail z) (Fin.tail α) Rp) := by rfl

/-- The `s`-th tail rational function `R_s` (`0 ≤ s ≤ p`) in the back-substitution of
`thieleChain p z α Rp`, equal to `Rp` for `p ≤ s` and
`thieleStep (z ⟨s, hs⟩) (α ⟨s, hs⟩) R_{s+1}` for `s < p`. -/
noncomputable def thieleChainTail :
    {p : ℕ} → (Fin p → F) → (Fin p → F) → RatFunc F → ℕ → RatFunc F
  | 0, _, _, Rp, _ => Rp
  | p + 1, z, α, Rp, 0 => thieleChain (p + 1) z α Rp
  | _ + 1, z, α, Rp, s + 1 => thieleChainTail (Fin.tail z) (Fin.tail α) Rp s

@[simp, grind =]
theorem thieleChainTail_zero {p : ℕ} (z α : Fin p → F) (Rp : RatFunc F) :
    thieleChainTail z α Rp 0 = thieleChain p z α Rp := by
  rcases p with _ | p <;> rfl

private lemma thieleChainTail_succ_shift {p : ℕ} (z α : Fin (p + 1) → F) (Rp : RatFunc F)
    (s : ℕ) :
    thieleChainTail z α Rp (s + 1) = thieleChainTail (Fin.tail z) (Fin.tail α) Rp s := rfl

theorem thieleChainTail_self {p : ℕ} (z α : Fin p → F) (Rp : RatFunc F) :
    thieleChainTail z α Rp p = Rp := by
  induction p with
  | zero => rfl
  | succ _ ih => exact ih (Fin.tail z) (Fin.tail α)

theorem thieleChainTail_eq_thieleStep {p : ℕ} (z α : Fin p → F) (Rp : RatFunc F)
    {s : ℕ} (hs : s < p) :
    thieleChainTail z α Rp s =
      thieleStep (z ⟨s, hs⟩) (α ⟨s, hs⟩) (thieleChainTail z α Rp (s + 1)) := by
  induction s generalizing p with
  | zero =>
    rcases p with _ | p
    · omega
    · rw [thieleChainTail_zero, thieleChain_succ, thieleChainTail_succ_shift,
        thieleChainTail_zero]; rfl
  | succ m ih =>
    rcases p with _ | p
    · omega
    · exact ih (Fin.tail z) (Fin.tail α) (Nat.lt_of_succ_lt_succ hs)

/-- Bottom even-length Stieltjes C-fraction `R_p` at `∞` after `p` finite-point Thiele steps. -/
noncomputable def thieleBottomCFrac {p n_inf : ℕ} (z a : Fin p → F) (ξ : Fin n_inf → F) :
    RatFunc F :=
  let γp := thieleAsympSeq z (thieleDiagVal z a) (initAsympSeq ξ) p
  stieltjesCFracRatFunc (n_inf / 2) (γp 0) (cfracPartialNum γp)

theorem thieleBottomCFrac_def {p n_inf : ℕ} (z a : Fin p → F) (ξ : Fin n_inf → F) :
    thieleBottomCFrac z a ξ =
      stieltjesCFracRatFunc (n_inf / 2)
        (thieleAsympSeq z (thieleDiagVal z a) (initAsympSeq ξ) p 0)
        (cfracPartialNum (thieleAsympSeq z (thieleDiagVal z a) (initAsympSeq ξ) p)) := by rfl

/-- The `s`-th intermediate rational function `R_s` (`0 ≤ s ≤ p`) in the multi-point
Thiele–Stieltjes reconstruction, with `R_0 = thieleMultipointPade z a ξ` and
`R_p = thieleBottomCFrac z a ξ`. -/
noncomputable def thieleStepRatFunc {p n_inf : ℕ} (z a : Fin p → F) (ξ : Fin n_inf → F)
    (s : ℕ) : RatFunc F :=
  thieleChainTail z (thieleDiagVal z a) (thieleBottomCFrac z a ξ) s

theorem thieleStepRatFunc_def {p n_inf : ℕ} (z a : Fin p → F) (ξ : Fin n_inf → F) :
    thieleStepRatFunc z a ξ =
      fun s ↦ thieleChainTail z (thieleDiagVal z a) (thieleBottomCFrac z a ξ) s := by rfl

@[simp, grind =]
theorem thieleStepRatFunc_apply {p n_inf : ℕ} (z a : Fin p → F) (ξ : Fin n_inf → F) (s : ℕ) :
    thieleStepRatFunc z a ξ s =
      thieleChainTail z (thieleDiagVal z a) (thieleBottomCFrac z a ξ) s := by rfl

/-- Multi-point Thiele–Stieltjes continued-fraction rational approximant reconstructing `p`
finite-point interpolations `(z, a)` and `n_inf` post-zero asymptotic coefficients `ξ` at `∞`. -/
noncomputable def thieleMultipointPade {p n_inf : ℕ} (z a : Fin p → F) (ξ : Fin n_inf → F) :
    RatFunc F :=
  thieleChain p z (thieleDiagVal z a) (thieleBottomCFrac z a ξ)

theorem thieleMultipointPade_def {p n_inf : ℕ} (z a : Fin p → F) (ξ : Fin n_inf → F) :
    thieleMultipointPade z a ξ =
      thieleChain p z (thieleDiagVal z a) (thieleBottomCFrac z a ξ) := by rfl

private lemma forall_not_hasPoleAt_thieleChainTail_iff {p : ℕ} {z α : Fin p → F} {Rp : RatFunc F}
    (hz : Function.Injective z) (hα : ∀ k : Fin p, α k ≠ 0) :
    (∀ k : Fin p, ¬ (thieleChainTail z α Rp (k.val + 1)).HasPoleAt (z k)) ↔
      (∀ hp : 0 < p, ¬ Rp.HasPoleAt (z ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩)) ∧
      ∀ (k : ℕ) (hk : k + 1 < p),
        ¬ (¬ (thieleChainTail z α Rp (k + 2)).HasPoleAt (z ⟨k, by omega⟩) ∧
            evalAt (z ⟨k, by omega⟩) (thieleChainTail z α Rp (k + 2)) =
              (z ⟨k + 1, hk⟩ - z ⟨k, by omega⟩)⁻¹) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rcases p with _ | q
    · constructor
      · intro h; refine ⟨fun _ ↦ ?_, fun _ hk ↦ by omega⟩
        exact thieleChainTail_self z α Rp ▸ (h 0 : ¬ (thieleChainTail z α Rp 1).HasPoleAt (z 0))
      · rintro ⟨hlast, _⟩ k; fin_cases k
        change ¬ (thieleChainTail z α Rp 1).HasPoleAt (z 0)
        rw [thieleChainTail_self]; exact hlast (Nat.zero_lt_succ 0)
    · have hz' : Function.Injective (Fin.tail z) :=
        fun _ _ hij ↦ Fin.succ_injective (q + 1) (hz hij)
      have hih := ih hz' (fun j ↦ hα j.succ)
      let i₁ : Fin (q + 2) := (0 : Fin (q + 1)).succ
      have hne01 : z 0 ≠ z i₁ := fun heq ↦ Fin.zero_ne_one (hz heq)
      have hstep1 : thieleChainTail z α Rp 1 =
          thieleStep (z i₁) (α i₁) (thieleChainTail z α Rp 2) :=
        thieleChainTail_eq_thieleStep z α Rp (s := 1) (by omega)
      constructor
      · intro h
        obtain ⟨hlast', hmid'⟩ := hih.mp fun j ↦ h j.succ
        have hp1 : ¬ (thieleChainTail z α Rp 2).HasPoleAt (z i₁) := h i₁
        have h0 : ¬ (thieleChainTail z α Rp 1).HasPoleAt (z 0) := h 0
        rw [hstep1, not_hasPoleAt_thieleStep_iff_of_ne (hα i₁) hp1 hne01] at h0
        refine ⟨fun _ ↦ hlast' (Nat.zero_lt_succ q), fun k hk ↦ ?_⟩
        rcases k with _ | m
        · exact h0
        · exact hmid' m (by omega)
      · rintro ⟨hlast, hmid⟩
        have htail := hih.mpr ⟨fun _ ↦ hlast (Nat.zero_lt_succ (q + 1)),
          fun m hm ↦ hmid (m + 1) (by omega)⟩
        intro k
        refine Fin.cases ?_ (fun j ↦ htail j) k
        have hp1 : ¬ (thieleChainTail z α Rp 2).HasPoleAt (z i₁) := htail 0
        change ¬ (thieleChainTail z α Rp 1).HasPoleAt (z 0)
        rw [hstep1, not_hasPoleAt_thieleStep_iff_of_ne (hα i₁) hp1 hne01]
        exact hmid 0 (by omega)

/-- **Characterization of finite-step pole avoidance**: when `z` is injective and all diagonal
values `thieleDiagVal z a k` are nonzero, `thieleStepRatFunc z a ξ (k + 1)` has no pole at `z k`
for all `k : Fin p` iff `R_p` has no pole at the last node `z_{p-1}` (when `0 < p`) and no
`R_{k+2}` is pole-free at `z_k` with value `(z_{k+1} - z_k)⁻¹` (`k + 1 < p`). -/
theorem not_hasPoleAt_thieleStepRatFunc_iff {p n_inf : ℕ} {z a : Fin p → F}
    {ξ : Fin n_inf → F} (hz : Function.Injective z)
    (hα : ∀ k : Fin p, thieleDiagVal z a k ≠ 0) :
    (∀ k : Fin p, ¬ (thieleStepRatFunc z a ξ (k.val + 1)).HasPoleAt (z k)) ↔
      (∀ hp : 0 < p, ¬ (thieleBottomCFrac z a ξ).HasPoleAt
        (z ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩)) ∧
      ∀ (k : ℕ) (hk : k + 1 < p),
        ¬ (¬ (thieleStepRatFunc z a ξ (k + 2)).HasPoleAt (z ⟨k, by omega⟩) ∧
            evalAt (z ⟨k, by omega⟩) (thieleStepRatFunc z a ξ (k + 2)) =
              (z ⟨k + 1, hk⟩ - z ⟨k, by omega⟩)⁻¹) :=
  forall_not_hasPoleAt_thieleChainTail_iff hz hα

private lemma degree_lt_of_hasExactDegree_pred {R : RatFunc F} {M : ℕ} (hM : 1 ≤ M)
    (hdeg : R.HasExactDegree (M - 1) M) : R.num.degree < R.denom.degree := by
  rcases hdeg with ⟨hR_ne, hP, hQ⟩
  have hP_ne : R.num ≠ 0 := fun h0 ↦ hR_ne (by rw [← num_div_denom R, h0, map_zero, zero_div])
  rw [Polynomial.degree_eq_natDegree hP_ne, Polynomial.degree_eq_natDegree R.denom_ne_zero, hP, hQ]
  exact_mod_cast (by omega : M - 1 < M)

private lemma degree_le_of_hasExactDegree_self {R : RatFunc F} {d : ℕ}
    (hdeg : R.HasExactDegree d d) : R.num.degree ≤ R.denom.degree := by
  rcases hdeg with ⟨hR_ne, hP, hQ⟩
  have hP_ne : R.num ≠ 0 := fun h0 ↦ hR_ne (by rw [← num_div_denom R, h0, map_zero, zero_div])
  rw [Polynomial.degree_eq_natDegree hP_ne, Polynomial.degree_eq_natDegree R.denom_ne_zero, hP, hQ]

private noncomputable def thieleBotAux (b : Bool) (L : ℕ) {p : ℕ} (z a : Fin p → F)
    (γ : ℕ → F) : RatFunc F :=
  let γp := thieleAsympSeqAux b z (thieleDiagVal z a) γ p
  stieltjesCFracRatFunc L (γp 0) (cfracPartialNum γp)

private noncomputable def thieleRecAux (b : Bool) (L : ℕ) {p : ℕ} (z a : Fin p → F)
    (γ : ℕ → F) : RatFunc F :=
  thieleChain p z (thieleDiagVal z a) (thieleBotAux b L z a γ)

private lemma thieleAsympSeqAux_step_shift (b : Bool) {p : ℕ} (z a : Fin (p + 1) → F)
    (γ : ℕ → F) (s : ℕ) :
    thieleAsympSeqAux b z (thieleDiagVal z a) γ (s + 1) =
      thieleAsympSeqAux (!b) (Fin.tail z)
        (thieleDiagVal (Fin.tail z) (fun i ↦ (z i.succ - z 0)⁻¹ * (a 0 / a i.succ - 1)))
        (if b then thieleCase1Coeff (z 0) (a 0) γ else thieleCase2Coeff (z 0) (a 0) γ) s := by
  rcases b
  · change thieleAsympSeqAux true (Fin.tail z) (Fin.tail (thieleDiagVal z a))
      (thieleCase2Coeff (z 0) (thieleDiagVal z a 0) γ) s = _
    rw [tail_thieleDiagVal, thieleDiagVal_zero]; rfl
  · change thieleAsympSeqAux false (Fin.tail z) (Fin.tail (thieleDiagVal z a))
      (thieleCase1Coeff (z 0) (thieleDiagVal z a 0) γ) s = _
    rw [tail_thieleDiagVal, thieleDiagVal_zero]; rfl

private lemma thieleBotAux_succ (b : Bool) (L : ℕ) {p : ℕ} (z a : Fin (p + 1) → F) (γ : ℕ → F) :
    thieleBotAux b L z a γ =
      thieleBotAux (!b) L (Fin.tail z)
        (fun i ↦ (z i.succ - z 0)⁻¹ * (a 0 / a i.succ - 1))
        (if b then thieleCase1Coeff (z 0) (a 0) γ else thieleCase2Coeff (z 0) (a 0) γ) := by
  dsimp only [thieleBotAux]; rw [thieleAsympSeqAux_step_shift]

private lemma thieleRecAux_succ (b : Bool) (L : ℕ) {p : ℕ} (z a : Fin (p + 1) → F) (γ : ℕ → F) :
    thieleRecAux b L z a γ =
      thieleStep (z 0) (a 0) (thieleRecAux (!b) L (Fin.tail z)
        (fun i ↦ (z i.succ - z 0)⁻¹ * (a 0 / a i.succ - 1))
        (if b then thieleCase1Coeff (z 0) (a 0) γ else thieleCase2Coeff (z 0) (a 0) γ)) := by
  rw [thieleRecAux, thieleBotAux_succ, thieleChain_succ, thieleDiagVal_zero, tail_thieleDiagVal]
  rfl

private lemma thieleChain_master (L p : ℕ) :
    (∀ (M K : ℕ) (z a : Fin p → F) (γ : ℕ → F),
      1 ≤ M → 1 ≤ K → p + K = 2 * M → K / 2 = L → γ 0 = 0 → Function.Injective z →
      (∀ (k i : Fin p), k ≤ i → thieleInterpVal z a k.val i ≠ 0) →
      (∀ s < p, Even s → thieleAsympSeqAux true z (thieleDiagVal z a) γ s 1 ≠ 0) →
      (∀ j < 2 * L,
        cfracPartialNum (thieleAsympSeqAux true z (thieleDiagVal z a) γ p) j ≠ 0) →
      (∀ k : Fin p,
        ¬ (thieleChainTail z (thieleDiagVal z a) (thieleBotAux true L z a γ)
          (k.val + 1)).HasPoleAt (z k)) →
      (thieleRecAux true L z a γ).HasExactDegree (M - 1) M ∧
        (∀ j : Fin p,
          ¬ (thieleRecAux true L z a γ).HasPoleAt (z j) ∧
            evalAt (z j) (thieleRecAux true L z a γ) = a j) ∧
        (∀ k ≤ K, ((thieleRecAux true L z a γ).inftySeries).coeff k = γ k)) ∧
    (∀ (d K : ℕ) (z a : Fin p → F) (γ : ℕ → F),
      p + K = 2 * d → (K + 1) / 2 = L → γ 0 ≠ 0 → Function.Injective z →
      (∀ (k i : Fin p), k ≤ i → thieleInterpVal z a k.val i ≠ 0) →
      (∀ s < p, Odd s → thieleAsympSeqAux false z (thieleDiagVal z a) γ s 1 ≠ 0) →
      (∀ j < 2 * L,
        cfracPartialNum (thieleAsympSeqAux false z (thieleDiagVal z a) γ p) j ≠ 0) →
      (∀ k : Fin p,
        ¬ (thieleChainTail z (thieleDiagVal z a) (thieleBotAux false L z a γ)
          (k.val + 1)).HasPoleAt (z k)) →
      (thieleRecAux false L z a γ).HasExactDegree d d ∧
        (∀ j : Fin p,
          ¬ (thieleRecAux false L z a γ).HasPoleAt (z j) ∧
            evalAt (z j) (thieleRecAux false L z a γ) = a j) ∧
        (∀ k ≤ K, ((thieleRecAux false L z a γ).inftySeries).coeff k = γ k)) := by
  induction p with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro M K z a γ hM _ hdim hL hγ0 _ _ _ hd _
      obtain rfl : M = L := by omega
      dsimp only [thieleRecAux, thieleBotAux]
      simp only [thieleAsympSeqAux_zero, thieleChain_zero] at hd ⊢
      refine ⟨?_, fun j ↦ Fin.elim0 j, fun k hk ↦
        (coeff_inftySeries_stieltjesCFracRatFunc M hd).2 k (by omega)⟩
      rw [hγ0]
      exact hasExactDegree_stieltjesCFracRatFunc_of_eq_zero hM hd
    · intro d K z a γ hdim hL hγ0 _ _ _ hd _
      obtain rfl : d = L := by omega
      dsimp only [thieleRecAux, thieleBotAux]
      simp only [thieleAsympSeqAux_zero, thieleChain_zero] at hd ⊢
      exact ⟨hasExactDegree_stieltjesCFracRatFunc_of_ne_zero d hγ0 hd,
        fun j ↦ Fin.elim0 j,
        fun k hk ↦ (coeff_inftySeries_stieltjesCFracRatFunc d hd).2 k (by omega)⟩
  | succ p ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨?_, ?_⟩
    · intro M K z a γ hM _ hdim hL hγ0 hz ha hγ hd hpole
      set z' : Fin p → F := Fin.tail z
      set a' : Fin p → F := fun i ↦ (z i.succ - z 0)⁻¹ * (a 0 / a i.succ - 1)
      set γ' : ℕ → F := thieleCase1Coeff (z 0) (a 0) γ
      have ha0 : a 0 ≠ 0 := ha 0 0 le_rfl
      have hγ1 : γ 1 ≠ 0 := by
        simpa [thieleAsympSeqAux_zero] using hγ 0 (Nat.zero_lt_succ p) Even.zero
      have hγ'0 : γ' 0 ≠ 0 := by
        rw [show γ' 0 = a 0 / γ 1 from thieleCase1Coeff_zero (z 0) (a 0) γ]
        exact div_ne_zero ha0 hγ1
      have hz' : Function.Injective z' := fun _ _ hij ↦ Fin.succ_injective p (hz hij)
      have ha' : ∀ (k i : Fin p), k ≤ i → thieleInterpVal z' a' k.val i ≠ 0 := fun k i hki ↦ by
        rw [← thieleInterpVal_succ_succ]; exact ha k.succ i.succ (Fin.succ_le_succ_iff.mpr hki)
      have hγ' : ∀ s < p, Odd s →
          thieleAsympSeqAux false z' (thieleDiagVal z' a') γ' s 1 ≠ 0 := fun s hs ⟨c, hc⟩ ↦ by
        have h1 := hγ (s + 1) (Nat.succ_lt_succ hs) ⟨c + 1, by omega⟩
        rwa [thieleAsympSeqAux_step_shift] at h1
      have hd' : ∀ j < 2 * L,
          cfracPartialNum (thieleAsympSeqAux false z' (thieleDiagVal z' a') γ' p) j ≠ 0 := by
        rwa [thieleAsympSeqAux_step_shift] at hd
      have hpole' : ∀ k : Fin p,
          ¬ (thieleChainTail z' (thieleDiagVal z' a') (thieleBotAux false L z' a' γ')
            (k.val + 1)).HasPoleAt (z' k) := fun k ↦ by
        have hk := hpole k.succ
        rwa [thieleBotAux_succ, thieleChainTail_succ_shift, tail_thieleDiagVal] at hk
      obtain ⟨hR₁_deg, hR₁_int, hR₁_inf⟩ := ih1 (M - 1) (K - 1) z' a' γ'
        (by omega) (by omega) hγ'0 hz' ha' hγ' hd' hpole'
      have hpole0 : ¬ (thieleRecAux false L z' a' γ').HasPoleAt (z 0) := by
        have h0 : ¬ (thieleChainTail z (thieleDiagVal z a) (thieleBotAux true L z a γ) 1).HasPoleAt
            (z 0) := hpole 0
        rwa [thieleBotAux_succ, thieleChainTail_succ_shift, tail_thieleDiagVal,
          thieleChainTail_zero] at h0
      have hrec_eq : thieleRecAux true L z a γ =
          thieleStep (z 0) (a 0) (thieleRecAux false L z' a' γ') := thieleRecAux_succ true L z a γ
      rw [hrec_eq]
      have hdeg0 :
          (thieleStep (z 0) (a 0) (thieleRecAux false L z' a' γ')).HasExactDegree (M - 1) M := by
        have h1 := hasExactDegree_thieleStep_of_case1 ha0 hpole0 hR₁_deg
        rwa [show M - 1 + 1 = M by omega] at h1
      have hiff := (coeff_inftySeries_thieleStep_case1_iff ha0
        (one_add_X_sub_C_mul_ne_zero_of_not_hasPoleAt hpole0)
        (degree_lt_of_hasExactDegree_pred hM hdeg0).le
        (degree_le_of_hasExactDegree_self hR₁_deg) hγ0 hγ1 (K - 1)).mpr hR₁_inf
      exact ⟨hdeg0,
        (thieleStep_interp_iff hz (fun j ↦ ha 0 j (Fin.zero_le j))).mpr ⟨hpole0, hR₁_int⟩,
        fun k hk ↦ hiff k (by omega)⟩
    · intro d K z a γ hdim hL hγ0 hz ha hγ hd hpole
      have hd1 : 1 ≤ d := by omega
      set z' : Fin p → F := Fin.tail z
      set a' : Fin p → F := fun i ↦ (z i.succ - z 0)⁻¹ * (a 0 / a i.succ - 1)
      set γ' : ℕ → F := thieleCase2Coeff (z 0) (a 0) γ
      have ha0 : a 0 ≠ 0 := ha 0 0 le_rfl
      have hγ'0 : γ' 0 = 0 := thieleCase2Coeff_zero (z 0) (a 0) γ
      have hz' : Function.Injective z' := fun _ _ hij ↦ Fin.succ_injective p (hz hij)
      have ha' : ∀ (k i : Fin p), k ≤ i → thieleInterpVal z' a' k.val i ≠ 0 := fun k i hki ↦ by
        rw [← thieleInterpVal_succ_succ]; exact ha k.succ i.succ (Fin.succ_le_succ_iff.mpr hki)
      have hγ' : ∀ s < p, Even s →
          thieleAsympSeqAux true z' (thieleDiagVal z' a') γ' s 1 ≠ 0 := fun s hs ⟨c, hc⟩ ↦ by
        have h1 := hγ (s + 1) (Nat.succ_lt_succ hs) ⟨c, by omega⟩
        rwa [thieleAsympSeqAux_step_shift] at h1
      have hd' : ∀ j < 2 * L,
          cfracPartialNum (thieleAsympSeqAux true z' (thieleDiagVal z' a') γ' p) j ≠ 0 := by
        rwa [thieleAsympSeqAux_step_shift] at hd
      have hpole' : ∀ k : Fin p,
          ¬ (thieleChainTail z' (thieleDiagVal z' a') (thieleBotAux true L z' a' γ')
            (k.val + 1)).HasPoleAt (z' k) := fun k ↦ by
        have hk := hpole k.succ
        rwa [thieleBotAux_succ, thieleChainTail_succ_shift, tail_thieleDiagVal] at hk
      obtain ⟨hR₁_deg, hR₁_int, hR₁_inf⟩ := ih0 d (K + 1) z' a' γ'
        hd1 (by omega) (by omega) hL hγ'0 hz' ha' hγ' hd' hpole'
      have hpole0 : ¬ (thieleRecAux true L z' a' γ').HasPoleAt (z 0) := by
        have h0 :
            ¬ (thieleChainTail z (thieleDiagVal z a) (thieleBotAux false L z a γ) 1).HasPoleAt
              (z 0) := hpole 0
        rwa [thieleBotAux_succ, thieleChainTail_succ_shift, tail_thieleDiagVal,
          thieleChainTail_zero] at h0
      have hc1_ne : ((thieleRecAux true L z' a' γ').inftySeries).coeff 1 ≠ -1 := by
        rw [hR₁_inf 1 (by omega), show γ' 1 = a 0 / γ 0 - 1 from thieleCase2Coeff_one (z 0) (a 0) γ]
        exact fun h_eq ↦ div_ne_zero ha0 hγ0 (by linear_combination h_eq)
      have hrec_eq : thieleRecAux false L z a γ =
          thieleStep (z 0) (a 0) (thieleRecAux true L z' a' γ') := thieleRecAux_succ false L z a γ
      rw [hrec_eq]
      have hdeg0 : (thieleStep (z 0) (a 0) (thieleRecAux true L z' a' γ')).HasExactDegree d d :=
        hasExactDegree_thieleStep_of_case2 ha0 hpole0 hd1 hR₁_deg hc1_ne
      exact ⟨hdeg0,
        (thieleStep_interp_iff hz (fun j ↦ ha 0 j (Fin.zero_le j))).mpr ⟨hpole0, hR₁_int⟩,
        (coeff_inftySeries_thieleStep_case2_iff ha0
          (one_add_X_sub_C_mul_ne_zero_of_not_hasPoleAt hpole0)
          (degree_le_of_hasExactDegree_self hdeg0)
          (degree_lt_of_hasExactDegree_pred hd1 hR₁_deg).le hγ0 K).mpr hR₁_inf⟩

/-- **Multi-Point Thiele–Stieltjes Continued-Fraction Reconstruction**: over any field `F`,
suppose `1 ≤ M`, `p + n_inf = 2 * M`, `z : Fin p → F` is injective, all active Thiele
reciprocal-difference entries `thieleInterpVal z a k i` (`k ≤ i`), even-step leading asymptotic
coefficients `γ^{(2m)}_1`, and Stieltjes C-fraction partial numerators `d_j` (`j < 2 * (n_inf / 2)`)
are nonzero, and each tail `thieleStepRatFunc z a ξ (k + 1)` avoids a pole at `z k`. Then
`thieleMultipointPade z a ξ` has exact degree `[(M - 1) / M]` and is the unique multi-point Padé
approximant `IsMultipointPade M z a ξ (thieleMultipointPade z a ξ)`. -/
theorem hasExactDegree_and_isMultipointPade_thieleMultipointPade
    (M : ℕ) {p n_inf : ℕ} {z a : Fin p → F} {ξ : Fin n_inf → F}
    (hM : 1 ≤ M)
    (hdim : p + n_inf = 2 * M)
    (hz : Function.Injective z)
    (ha : ∀ (k i : Fin p), k ≤ i → thieleInterpVal z a k.val i ≠ 0)
    (hγ : ∀ s < p, Even s →
      thieleAsympSeq z (thieleDiagVal z a) (initAsympSeq ξ) s 1 ≠ 0)
    (hd : ∀ j < 2 * (n_inf / 2),
      cfracPartialNum (thieleAsympSeq z (thieleDiagVal z a) (initAsympSeq ξ) p) j ≠ 0)
    (hpole : ∀ k : Fin p, ¬ (thieleStepRatFunc z a ξ (k.val + 1)).HasPoleAt (z k)) :
    (thieleMultipointPade z a ξ).HasExactDegree (M - 1) M ∧
      IsMultipointPade M z a ξ (thieleMultipointPade z a ξ) := by
  have hn_pos : 1 ≤ n_inf := by
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · omega
    · by_contra hn0
      have h01 := hγ 0 hp_pos Even.zero
      rw [thieleAsympSeq_zero, initAsympSeq] at h01
      split_ifs at h01 with hlt
      · omega
      · exact h01 rfl
  obtain ⟨hdeg, hint, hinf⟩ := (thieleChain_master (n_inf / 2) p).1 M n_inf z a (initAsympSeq ξ)
    hM hn_pos hdim rfl (initAsympSeq_zero ξ) hz ha hγ hd hpole
  refine ⟨hdeg, ?_⟩
  rw [isMultipointPade_iff]
  refine ⟨hdeg.2.2.le, degree_lt_of_hasExactDegree_pred hM hdeg, hint, fun k ↦ ?_⟩
  exact (hinf (k.val + 1) (Nat.succ_le_of_lt k.isLt)).trans (initAsympSeq_fin_succ ξ k)

/-- Closed-form identity for `p = 1, n_inf = 1` (`M = 1`): when `a₀ ≠ 0` and `ξ₀ ≠ 0`,
`thieleMultipointPade ![z₀] ![a₀] ![ξ₀] = C ξ₀ / (X + C (ξ₀ / a₀ - z₀))`. -/
theorem thieleMultipointPade_singleton (z₀ a₀ ξ₀ : F) (ha₀ : a₀ ≠ 0) (hξ₀ : ξ₀ ≠ 0) :
    thieleMultipointPade ![z₀] ![a₀] ![ξ₀] = C ξ₀ / (X + C (ξ₀ / a₀ - z₀)) := by
  have hbot : thieleBottomCFrac ![z₀] ![a₀] ![ξ₀] = C (a₀ / ξ₀) := by
    rw [thieleBottomCFrac_def, show (1 : ℕ) / 2 = 0 by rfl, stieltjesCFracRatFunc_zero,
      thieleAsympSeq_succ_of_even _ _ _ Nat.zero_lt_one Even.zero, thieleAsympSeq_zero,
      thieleCase1Coeff_zero, initAsympSeq_succ_of_lt ![ξ₀] Nat.zero_lt_one]
    change C (thieleDiagVal ![z₀] ![a₀] 0 / _) = _
    rw [thieleDiagVal_zero]; rfl
  rw [thieleMultipointPade_def, hbot, thieleChain_succ, thieleChain_zero, thieleDiagVal_zero,
    thieleStep_def]
  have hC_a₀ : (C a₀ : RatFunc F) ≠ 0 := by
    rw [← algebraMap_C]; exact algebraMap_ne_zero (Polynomial.C_ne_zero.mpr ha₀)
  have hC_ξ₀ : (C ξ₀ : RatFunc F) ≠ 0 := by
    rw [← algebraMap_C]; exact algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hξ₀)
  have hlin_ne : (X + C (ξ₀ / a₀ - z₀) : RatFunc F) ≠ 0 := by
    have halg : algebraMap F[X] (RatFunc F) (Polynomial.X + Polynomial.C (ξ₀ / a₀ - z₀)) =
        X + C (ξ₀ / a₀ - z₀) := by rw [map_add, algebraMap_X, algebraMap_C]
    rw [← halg]; exact algebraMap_ne_zero (Polynomial.monic_X_add_C _).ne_zero
  have hden_eq : (1 + (X - C z₀) * C (a₀ / ξ₀) : RatFunc F) =
      (C a₀ / C ξ₀) * (X + C (ξ₀ / a₀ - z₀)) := by
    rw [map_div₀ C a₀ ξ₀, map_sub, map_div₀]
    field_simp [hC_a₀, hC_ξ₀]; ring
  change C a₀ / (1 + (X - C z₀) * C (a₀ / ξ₀)) = _
  rw [hden_eq]; field_simp [hC_a₀, hC_ξ₀, hlin_ne]

/-- Non-vacuous joint-satisfiability verification for `M = 1, p = 1, n_inf = 1` over any field `F`
whenever `a₀ ≠ 0` and `ξ₀ ≠ 0`. -/
theorem hasExactDegree_and_isMultipointPade_singleton (z₀ : F) {a₀ ξ₀ : F}
    (ha₀ : a₀ ≠ 0) (hξ₀ : ξ₀ ≠ 0) :
    (thieleMultipointPade ![z₀] ![a₀] ![ξ₀]).HasExactDegree 0 1 ∧
      IsMultipointPade 1 ![z₀] ![a₀] ![ξ₀] (thieleMultipointPade ![z₀] ![a₀] ![ξ₀]) := by
  refine hasExactDegree_and_isMultipointPade_thieleMultipointPade 1 le_rfl rfl
    (fun i j _ ↦ Subsingleton.elim i j) ?_ ?_ ?_ ?_
  · intro k i _; fin_cases k; fin_cases i; simpa using ha₀
  · intro s hs _; obtain rfl : s = 0 := by omega
    simpa using hξ₀
  · intro _ hj; omega
  · intro k; fin_cases k
    rw [thieleStepRatFunc_apply]
    change ¬ (thieleChainTail ![z₀] (thieleDiagVal ![z₀] ![a₀])
      (thieleBottomCFrac ![z₀] ![a₀] ![ξ₀]) 1).HasPoleAt z₀
    rw [thieleChainTail_self, thieleBottomCFrac_def, show (1 : ℕ) / 2 = 0 by rfl,
      stieltjesCFracRatFunc_zero]
    exact not_hasPoleAt_C _ _

end MultipointReconstruction

end RatFunc
