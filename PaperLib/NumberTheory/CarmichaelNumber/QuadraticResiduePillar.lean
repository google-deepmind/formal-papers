module

public import PaperLib.NumberTheory.CarmichaelNumber.Progression

import PaperLib.NumberTheory.Pseudoprime.CarmichaelNumber.QuadraticResidueAssembly
import PaperLib.NumberTheory.Sieve.ExceptionalModuliPrimes
import PaperLib.NumberTheory.SmoothNumbers.ShiftedPrimeProgression

/-!
# Matomäki's Quadratic-Residue Carmichael Number Theorem and Sharpness Bounds

This module formalizes completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Coprime quadratic-residue characterization, witnesses, and hypothesis sharpness**:
   - `Nat.exists_coprime_mul_self_modEq_of_coprime_isSquare`: for $M \ge 1$, an integer $a$
     satisfies $\gcd(a, M) = 1$ and `IsSquare (a: ZMod M)` if and only if there exists $b < M$
     with $\gcd(b, M) = 1$ and $b^2 \equiv a \pmod M$.
   - `Nat.two_le_carmichaelCountMod_one_eight_1105`: concrete quadratic-residue progression
     witness exhibiting $561, 1105 \in \mathcal{C}_{1, 8}(1105)$ ($2 \le C_{1, 8}(1105)$).
   - `Nat.le_561_of_forall_rpow_le_carmichaelCountMod`: every threshold $X_0$ above which
     $C_{a, M}(X) \ge X^{1 / 5}$ holds for all coprime quadratic residues $a \bmod M$ ($M \ge 1$)
     necessarily satisfies $561 \le X_0$.
   - `Nat.carmichaelCountMod_one_zero_eq_zero`,
     `Nat.not_exists_rpow_le_carmichaelCountMod_one_zero`: modulus-positivity sharpness at $M = 0$.
   - `Nat.carmichaelCountMod_zero_four_eq_zero`,
     `Nat.not_exists_rpow_le_carmichaelCountMod_zero_four`: coprimality sharpness at $a = 0$,
     $M = 4$ (where $0$ is a square in $\mathbb{Z}/4\mathbb{Z}$).
2. **Matomäki's Quadratic-Residue Carmichael Number Theorem**:
   - `Nat.matomaki_carmichaelCountMod_quadraticResidue`: for every $M \ge 1$, there exists $X_0$
     such that every coprime quadratic residue $a \bmod M$ satisfies
     $X^{1 / 5} \le C_{a, M}(X)$ for all $X \ge X_0$ (Matomäki 2013), proved unconditionally by
     combining the shifted-smooth prime lower bound (`ShiftedPrimeProgression`), the
     exceptional-modulus prime lower bound at level $x^{373/1000}$ (`ExceptionalModuliPrimes`),
     and the AGP--Matomäki quadratic-residue subgroup assembly (`QuadraticResidueAssembly`).
3. **Unconditional consequences**:
   - `Nat.exists_matomaki_carmichaelCountMod_ge_rpow_one_fifth`: threshold $X_0 \ge 561$ depending
     only on $M$, together with `Nat.infinite_isCarmichael_and_modEq_of_isSquare` (infinitude of
     Carmichael numbers in every coprime quadratic-residue progression).

## Main declarations

- `Nat.exists_coprime_mul_self_modEq_of_coprime_isSquare`,
  `Nat.two_le_carmichaelCountMod_one_eight_1105`,
  `Nat.le_561_of_forall_rpow_le_carmichaelCountMod`,
  `Nat.carmichaelCountMod_one_zero_eq_zero`,
  `Nat.not_exists_rpow_le_carmichaelCountMod_one_zero`,
  `Nat.carmichaelCountMod_zero_four_eq_zero`,
  `Nat.not_exists_rpow_le_carmichaelCountMod_zero_four`.
- `Nat.matomaki_carmichaelCountMod_quadraticResidue`.
- `Nat.exists_matomaki_carmichaelCountMod_ge_rpow_one_fifth`,
  `Nat.infinite_isCarmichael_and_modEq_of_isSquare`.

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Finset PaperLib PaperLib.Nat

namespace Nat

/-! ### 1. Coprime quadratic-residue characterization and sharpness bounds (standard axioms) -/

private lemma coprime_of_mul_self_modEq {b a M : ℕ} (hmod : b * b ≡ a [MOD M])
    (ha : a.Coprime M) : b.Coprime M := by
  have hbb : (b * b).Coprime M := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec M (b * b), show (b * b) % M = a % M from hmod,
      ← Nat.gcd_rec M a, Nat.gcd_comm]
    exact ha
  exact (Nat.coprime_mul_iff_left.mp hbb).1

/-- For $M \ge 1$, an integer $a \in \mathbb{N}$ satisfies $\gcd(a, M) = 1$ and is a square in
$\mathbb{Z}/M\mathbb{Z}$ if and only if there exists $b < M$ with $\gcd(b, M) = 1$ and
$b^2 \equiv a \pmod M$. -/
theorem exists_coprime_mul_self_modEq_of_coprime_isSquare {M a : ℕ} (hM : 1 ≤ M) :
    (a.Coprime M ∧ IsSquare (a : ZMod M)) ↔
      ∃ b < M, b.Coprime M ∧ b * b ≡ a [MOD M] := by
  let _ : NeZero M := ⟨by omega⟩
  refine ⟨fun ⟨ha, ⟨y, hy⟩⟩ ↦ ?_, fun ⟨b, _, hbM, hmod⟩ ↦ ?_⟩
  · have hcast : ((y.val * y.val : ℕ) : ZMod M) = (a : ZMod M) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hy]
    have hmod : y.val * y.val ≡ a [MOD M] := (ZMod.natCast_eq_natCast_iff _ _ M).mp hcast
    exact ⟨y.val, y.val_lt, coprime_of_mul_self_modEq hmod ha, hmod⟩
  · have hbb : (b * b).Coprime M := hbM.mul_left hbM
    have ha : a.Coprime M := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec M a, show a % M = (b * b) % M from hmod.symm,
        ← Nat.gcd_rec M (b * b), Nat.gcd_comm]
      exact hbb
    refine ⟨ha, ⟨(b : ZMod M), ?_⟩⟩
    have hcast : ((b * b : ℕ) : ZMod M) = (a : ZMod M) :=
      (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod
    simpa [Nat.cast_mul] using hcast.symm

/-- Concrete quadratic-residue Carmichael progression witness: $1$ is a coprime square modulo $8$,
and both $561$ and $1105$ are Carmichael numbers congruent to $1$ modulo $8$, giving
$2 \le C_{1, 8}(1105)$. -/
theorem two_le_carmichaelCountMod_one_eight_1105 :
    (1 : ℕ).Coprime 8 ∧ IsSquare ((1 : ℕ) : ZMod 8) ∧
      2 ≤ carmichaelCountMod 1 8 1105 := by
  refine ⟨by decide, ⟨1, by simp⟩, ?_⟩
  rw [carmichaelCountMod_def]
  have hsub : ({561, 1105} : Finset ℕ) ⊆ carmichaelInAPFinset 1 8 1105 := fun n hn ↦ by
    rcases mem_insert.mp hn with rfl | hn1
    · exact mem_carmichaelInAPFinset_iff.mpr ⟨isCarmichael_561, by norm_num, by decide⟩
    · rw [mem_singleton] at hn1; subst hn1
      exact mem_carmichaelInAPFinset_iff.mpr ⟨isCarmichael_1105, by norm_num, by decide⟩
  exact (by decide : 2 ≤ ({561, 1105} : Finset ℕ).card).trans (Finset.card_le_card hsub)

/-- Any threshold $X_0 \in \mathbb{R}$ above which $X^{1 / 5} \le C_{a, M}(X)$ holds for all
coprime quadratic residues $a \bmod M$ ($M \ge 1$) necessarily satisfies $561 \le X_0$. -/
theorem le_561_of_forall_rpow_le_carmichaelCountMod {M : ℕ} {X₀ : ℝ}
    (h : ∀ a : ℕ, a.Coprime M → IsSquare (a : ZMod M) →
      ∀ X : ℝ, X₀ ≤ X → X ^ (1 / 5 : ℝ) ≤ (carmichaelCountMod a M X : ℝ)) :
    561 ≤ X₀ := by
  by_contra hlt
  push Not at hlt
  let X : ℝ := max X₀ 1
  have hX₀ : X₀ ≤ X := le_max_left _ _
  have hX1 : (1 : ℝ) ≤ X := le_max_right _ _
  have hX_lt : X < 561 := max_lt hlt (by norm_num)
  have hle := h 1 (Nat.coprime_one_left M) ⟨1, by simp⟩ X hX₀
  rw [carmichaelCountMod_eq_zero_of_lt_561 hX_lt, Nat.cast_zero] at hle
  have hpos : 0 < X ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hX1) _
  linarith

/-- At modulus $M = 0$ and $a = 1$, $\gcd(1, 0) = 1$ and $1$ is a square in
$\mathbb{Z}/0\mathbb{Z}$, yet $C_{1, 0}(X) = 0$ for every $X \in \mathbb{R}$ since
$n \equiv 1 \pmod 0$ forces $n = 1$. -/
theorem carmichaelCountMod_one_zero_eq_zero (X : ℝ) : carmichaelCountMod 1 0 X = 0 := by
  rw [carmichaelCountMod_def, Finset.card_eq_zero, eq_empty_iff_forall_notMem]
  intro n hn
  rcases mem_carmichaelInAPFinset_iff.mp hn with ⟨hc, _, hmod⟩
  have hn1 : n = 1 := by simpa [Nat.ModEq] using hmod
  exact absurd (hn1 ▸ hc) not_isCarmichael_one

/-- Sharpness of the hypothesis $1 \le M$: at $M = 0$ and $a = 1$, no threshold $X_0 \in \mathbb{R}$
satisfies $X^{1 / 5} \le C_{1, 0}(X)$ for all $X \ge X_0$. -/
theorem not_exists_rpow_le_carmichaelCountMod_one_zero :
    (1 : ℕ).Coprime 0 ∧ IsSquare ((1 : ℕ) : ZMod 0) ∧
      ¬ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → X ^ (1 / 5 : ℝ) ≤ (carmichaelCountMod 1 0 X : ℝ) := by
  refine ⟨by decide, ⟨1, by simp⟩, ?_⟩
  rintro ⟨X₀, hX₀⟩
  let X : ℝ := max X₀ 1
  have hle := hX₀ X (le_max_left _ _)
  rw [carmichaelCountMod_one_zero_eq_zero, Nat.cast_zero] at hle
  have hpos : 0 < X ^ (1 / 5 : ℝ) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  linarith

/-- At $(a, M) = (0, 4)$, $0$ is a square in $\mathbb{Z}/4\mathbb{Z}$ and $1 \le 4$, yet
$C_{0, 4}(X) = 0$ for every $X \in \mathbb{R}$ because every Carmichael number is odd. -/
theorem carmichaelCountMod_zero_four_eq_zero (X : ℝ) : carmichaelCountMod 0 4 X = 0 := by
  rw [carmichaelCountMod_def, Finset.card_eq_zero, eq_empty_iff_forall_notMem]
  intro n hn
  rcases mem_carmichaelInAPFinset_iff.mp hn with ⟨hc, _, hmod⟩
  have h4 : 4 ∣ n := Nat.modEq_zero_iff_dvd.mp hmod
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans ⟨2, by norm_num⟩ h4)
  exact (Nat.not_even_iff_odd.mpr hc.odd) heven

/-- Sharpness of the coprimality hypothesis $\gcd(a, M) = 1$: at $M = 4$ and $a = 0$, $1 \le 4$
and $0$ is a square modulo $4$, yet no threshold $X_0 \in \mathbb{R}$ satisfies
$X^{1 / 5} \le C_{0, 4}(X)$ for all $X \ge X_0$. -/
theorem not_exists_rpow_le_carmichaelCountMod_zero_four :
    1 ≤ (4 : ℕ) ∧ IsSquare ((0 : ℕ) : ZMod 4) ∧
      ¬ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → X ^ (1 / 5 : ℝ) ≤ (carmichaelCountMod 0 4 X : ℝ) := by
  refine ⟨by omega, ⟨0, by simp⟩, ?_⟩
  rintro ⟨X₀, hX₀⟩
  let X : ℝ := max X₀ 1
  have hle := hX₀ X (le_max_left _ _)
  rw [carmichaelCountMod_zero_four_eq_zero, Nat.cast_zero] at hle
  have hpos : 0 < X ^ (1 / 5 : ℝ) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  linarith

/-! ### 2. Matomäki's Quadratic-Residue Carmichael Number Theorem -/

/-- **Matomäki's Quadratic-Residue Carmichael Number Theorem**
(K. Matomäki, *Carmichael numbers in arithmetic progressions*, J. Aust. Math. Soc. **94** (2013),
no. 2, 268--275, Theorem 1): for every modulus $M \ge 1$, there exists a threshold
$X_0 \in \mathbb{R}$ depending only on $M$ such that for every integer $a$ coprime to $M$ that is
a quadratic residue modulo $M$ and every $X \ge X_0$, at least $X^{1 / 5}$ Carmichael numbers at
most $X$ lie in the residue class $a \pmod M$. -/
theorem matomaki_carmichaelCountMod_quadraticResidue {M : ℕ} (hM : 1 ≤ M) :
    ∃ X₀ : ℝ, ∀ a : ℕ, a.Coprime M → IsSquare (a : ZMod M) →
      ∀ X : ℝ, X₀ ≤ X → X ^ (1 / 5 : ℝ) ≤ (carmichaelCountMod a M X : ℝ) :=
  PaperLib.Nat.matomaki_carmichaelCountMod_of_smooth_and_exceptional hM
    (fun _ _ hW hc ↦ PaperLib.Nat.exists_card_smoothShiftedPrimesMod_ge hW hc)
    PaperLib.Nat.exists_exceptionalModuli_primeCountingMod_ge

/-! ### 3. Unconditional Consequences -/

/-- Unconditional form of Matomäki's quadratic-residue Carmichael lower bound recording the
automatic threshold bound $561 \le X_0$. -/
theorem exists_matomaki_carmichaelCountMod_ge_rpow_one_fifth {M : ℕ} (hM : 1 ≤ M) :
    ∃ X₀ : ℝ, 561 ≤ X₀ ∧ ∀ a : ℕ, a.Coprime M → IsSquare (a : ZMod M) →
      ∀ X : ℝ, X₀ ≤ X → X ^ (1 / 5 : ℝ) ≤ (carmichaelCountMod a M X : ℝ) := by
  obtain ⟨X₀, hX₀⟩ := matomaki_carmichaelCountMod_quadraticResidue hM
  exact ⟨X₀, le_561_of_forall_rpow_le_carmichaelCountMod hX₀, hX₀⟩

/-- Every coprime quadratic-residue progression $a \pmod M$ ($M \ge 1$) contains infinitely many
Carmichael numbers. -/
theorem infinite_isCarmichael_and_modEq_of_isSquare {M a : ℕ} (hM : 1 ≤ M)
    (ha : a.Coprime M) (hsq : IsSquare (a : ZMod M)) :
    {n : ℕ | n.IsCarmichael ∧ n ≡ a [MOD M]}.Infinite := by
  obtain ⟨X₀, h561, hmat⟩ := exists_matomaki_carmichaelCountMod_ge_rpow_one_fifth hM
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
  let N : ℕ := B + 2
  let X : ℝ := max X₀ ((N : ℝ) ^ (5 : ℕ))
  have hX₀ : X₀ ≤ X := le_max_left _ _
  have hN5 : ((N : ℝ) ^ (5 : ℕ)) ≤ X := le_max_right _ _
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_le : (N : ℝ) ≤ X ^ (1 / 5 : ℝ) := by
    calc (N : ℝ) = ((N : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_mul hN_pos.le]; norm_num
      _ = ((N : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by rw [Real.rpow_ofNat]
      _ ≤ X ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hN5 (by positivity)
  have hcard_ge : (N : ℝ) ≤ (carmichaelCountMod a M X : ℝ) := hN_le.trans (hmat a ha hsq X hX₀)
  have hsub : carmichaelInAPFinset a M X ⊆ Icc 1 B := fun n hn ↦ by
    rcases mem_carmichaelInAPFinset_iff.mp hn with ⟨hc, _, hmod⟩
    exact mem_Icc.mpr ⟨by have := hc.two_lt; omega, hB ⟨hc, hmod⟩⟩
  have hcard_le : carmichaelCountMod a M X ≤ B := by
    rw [carmichaelCountMod_def]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hcard_leR : (carmichaelCountMod a M X : ℝ) ≤ B := by exact_mod_cast hcard_le
  have hNB : (N : ℝ) ≤ B := hcard_ge.trans hcard_leR
  have hNB_nat : B + 2 ≤ B := by exact_mod_cast hNB
  omega

end Nat
