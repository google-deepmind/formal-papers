module

public import PaperLib.NumberTheory.DiophantineApproximation.MahlerClassification

import Mathlib.Algebra.AlgebraicCard
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem

/-!
# Koksma's Dual Classification, `U`- and `U*`-Degrees, and Generic Transcendentals

This module extends `PaperLib.NumberTheory.DiophantineApproximation.MahlerClassification`
(`TauCeti.mahlerOrder`, `TauCeti.koksmaOrder`, `TauCeti.IsMahlerANumber`, `TauCeti.IsMahlerSNumber`,
`TauCeti.IsMahlerTNumber`, `TauCeti.IsMahlerUNumber`, and `TauCeti.IsMahlerUType`) with Koksma's
1939 dual partition of $\mathbb{R}$ into $A^*$-, $S^*$-, $T^*$-, and $U^*$-numbers, the totalized
minimal infinite-exponent degree functions `TauCeti.mahlerUDegree` and `TauCeti.koksmaUDegree`,
multi-way `List.TFAE` characterizations of Mahler $A$-numbers and Liouville
$U_1$- and $U_1^*$-numbers,
Roth's degree-one identities for irrational real algebraic numbers, and the full Lebesgue measure of
generic transcendental numbers satisfying `1 ≤ w(ξ)` and `w_1(ξ) = w*_1(ξ) = 1`.

## Main declarations

* `TauCeti.mahlerOrder_eq_limsup_succ`, `TauCeti.koksmaOrder_eq_limsup_succ`,
  `TauCeti.isMahlerTNumber_iff_forall_one_le`: shifted positive-degree `limsup` characterizations
  and positive-degree equivalence for `TauCeti.IsMahlerTNumber`.
* `TauCeti.mahlerUDegree`, `TauCeti.mahlerUDegree_eq_sInf`,
  `TauCeti.mahlerUDegree_eq_iff_isMahlerUType`: totalized Mahler $U$-degree bridged directly to
  `TauCeti.IsMahlerUType` and `sInf`.
* `TauCeti.IsKoksmaANumber`, `TauCeti.IsKoksmaSNumber`, `TauCeti.IsKoksmaTNumber`,
  `TauCeti.IsKoksmaUNumber`, `TauCeti.koksmaUDegree`: Koksma's four dual classes and the Koksma
  $U^*$-degree, together with pairwise disjointness and the exhaustive partition
  `TauCeti.isKoksmaANumber_or_s_or_t_or_u`.
* `TauCeti.IsMahlerANumber.isKoksmaANumber`, `TauCeti.IsKoksmaUNumber.isMahlerUNumber`,
  `TauCeti.IsKoksmaUNumber.mahlerUDegree_le_koksmaUDegree`,
  `TauCeti.mahlerUDegree_mul_add_div_mul_add`: Koksma–Mahler class and degree bridges and rational
  Möbius invariance of `TauCeti.mahlerUDegree`.
* `TauCeti.tfae_isMahlerANumber`, `IsAlgebraic.koksmaOrder_eq_zero`,
  `IsAlgebraic.isKoksmaANumber`, `TauCeti.not_isKoksmaSNumber_of_isAlgebraic`,
  `TauCeti.not_isKoksmaTNumber_of_isAlgebraic`: four-way `TFAE` characterization of Mahler
  $A$-numbers and Koksma class corollaries for real algebraic numbers.
* `TauCeti.tfae_liouville_mahlerUDegree_one`, `TauCeti.mahlerUDegree_liouvilleNumber`,
  `TauCeti.isKoksmaUNumber_liouvilleNumber`, `TauCeti.not_isKoksmaANumber_liouvilleNumber`,
  `TauCeti.koksmaUDegree_liouvilleNumber`: six-way `TFAE` characterization of Liouville numbers as
  $U_1$- and $U_1^*$-numbers with concrete witnesses.
* `IsAlgebraic.mahlerExponent_one_eq_one`, `IsAlgebraic.algebraicApproximationExponent_one_eq_one`,
  `TauCeti.ae_transcendental_and_mahlerExponent_one_eq_one`:
  Roth's theorem for irrational real algebraic $A$-numbers (with `√2` witness) and
  full-Lebesgue-measure generic transcendentals.
-/

@[expose] public section

open Filter Polynomial
open scoped ENNReal

namespace TauCeti

/-! ### Shifted growth-order formulas, `U`-degree, Koksma classes, and `U*`-degree -/

/-- Shifting the degree index by `1` in `TauCeti.mahlerOrder` restricts the upper limit to positive
degrees `n + 1 ≥ 1` without changing its value. -/
theorem mahlerOrder_eq_limsup_succ (ξ : ℝ) :
    mahlerOrder ξ =
      Filter.limsup (fun n : ℕ ↦ mahlerExponent (n + 1) ξ / ((n + 1 : ℕ) : ℝ≥0∞)) Filter.atTop := by
  rw [mahlerOrder_def]
  exact (Filter.limsup_nat_add (fun n : ℕ ↦ mahlerExponent n ξ / (n : ℝ≥0∞)) 1).symm

/-- Shifting the degree index by `1` in `TauCeti.koksmaOrder` restricts the upper limit to positive
degrees `n + 1 ≥ 1` without changing its value. -/
theorem koksmaOrder_eq_limsup_succ (ξ : ℝ) :
    koksmaOrder ξ = Filter.limsup
      (fun n : ℕ ↦ algebraicApproximationExponent (n + 1) ξ / ((n + 1 : ℕ) : ℝ≥0∞))
      Filter.atTop := by
  rw [koksmaOrder_def]
  exact (Filter.limsup_nat_add
    (fun n : ℕ ↦ algebraicApproximationExponent n ξ / (n : ℝ≥0∞)) 1).symm

/-- Positive-degree characterization of `TauCeti.IsMahlerTNumber` (`w(ξ) = ⊤` and `w_n(ξ) < ⊤` for
all `n ≥ 1`). -/
theorem isMahlerTNumber_iff_forall_one_le (ξ : ℝ) :
    IsMahlerTNumber ξ ↔ mahlerOrder ξ = ⊤ ∧ ∀ n : ℕ, 1 ≤ n → mahlerExponent n ξ < ⊤ := by
  rw [isMahlerTNumber_iff]
  refine and_congr_right fun _ ↦ ⟨fun h n _ ↦ lt_top_iff_ne_top.mpr (h n), fun h n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact (h n (Nat.pos_of_ne_zero hn0)).ne

/-- The Mahler $U$-degree of `ξ`: the least positive integer `m ≥ 1` with `w_m(ξ) = ⊤` when `ξ` is
a Mahler $U$-number, and `0` otherwise. -/
noncomputable def mahlerUDegree (ξ : ℝ) : ℕ := by
  classical exact if h : IsMahlerUNumber ξ then Nat.find h else 0

/-- Unfolding identity for `TauCeti.mahlerUDegree`. -/
theorem mahlerUDegree_def (ξ : ℝ) :
    mahlerUDegree ξ = by
      classical exact if h : IsMahlerUNumber ξ then Nat.find h else 0 :=
  rfl

/-- When `ξ` is not a Mahler $U$-number, its Mahler $U$-degree is `0`. -/
theorem mahlerUDegree_of_not_isMahlerUNumber {ξ : ℝ} (h : ¬ IsMahlerUNumber ξ) :
    mahlerUDegree ξ = 0 := by
  classical
  simp only [mahlerUDegree_def, h, ↓reduceDIte]

/-- For every Mahler $U$-number `ξ`, Mahler's exponent at `mahlerUDegree ξ` equals `⊤`. -/
theorem IsMahlerUNumber.mahlerExponent_mahlerUDegree {ξ : ℝ} (h : IsMahlerUNumber ξ) :
    mahlerExponent (mahlerUDegree ξ) ξ = ⊤ := by
  classical
  simp only [mahlerUDegree_def, h, ↓reduceDIte]
  exact Nat.find_spec h

/-- Every Mahler $U$-number has Mahler $U$-degree at least `1`. -/
theorem IsMahlerUNumber.one_le_mahlerUDegree {ξ : ℝ} (h : IsMahlerUNumber ξ) :
    1 ≤ mahlerUDegree ξ := by
  have htop := h.mahlerExponent_mahlerUDegree
  rcases eq_or_ne (mahlerUDegree ξ) 0 with h0 | hne
  · rw [h0] at htop
    simp at htop
  · exact Nat.pos_of_ne_zero hne

/-- Below `mahlerUDegree ξ`, every Mahler exponent `w_k(ξ)` of a Mahler $U$-number `ξ` is finite. -/
theorem IsMahlerUNumber.mahlerExponent_lt_top_of_lt_mahlerUDegree {ξ : ℝ} (h : IsMahlerUNumber ξ)
    {k : ℕ} (hk : k < mahlerUDegree ξ) : mahlerExponent k ξ < ⊤ := by
  classical
  simp only [mahlerUDegree_def, h, ↓reduceDIte] at hk
  exact lt_top_iff_ne_top.mpr (Nat.find_min h hk)

/-- The Mahler $U$-degree of `ξ` vanishes if and only if `ξ` is not a Mahler $U$-number. -/
theorem mahlerUDegree_eq_zero_iff (ξ : ℝ) :
    mahlerUDegree ξ = 0 ↔ ¬ IsMahlerUNumber ξ := by
  constructor
  · intro h0 hU
    have h1 := hU.one_le_mahlerUDegree
    omega
  · exact mahlerUDegree_of_not_isMahlerUNumber

/-- The Mahler $U$-degree of `ξ` is positive if and only if `ξ` is a Mahler $U$-number. -/
theorem mahlerUDegree_pos_iff (ξ : ℝ) :
    0 < mahlerUDegree ξ ↔ IsMahlerUNumber ξ := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm, mahlerUDegree_eq_zero_iff]

/-- Any degree `n` with `w_n(ξ) = ⊤` is an upper bound for `mahlerUDegree ξ`. -/
theorem mahlerUDegree_le_of_mahlerExponent_eq_top {ξ : ℝ} {n : ℕ} (hn : mahlerExponent n ξ = ⊤) :
    mahlerUDegree ξ ≤ n := by
  classical
  have hU : IsMahlerUNumber ξ := isMahlerUNumber_iff.mpr ⟨n, hn⟩
  simp only [mahlerUDegree_def, hU, ↓reduceDIte]
  exact Nat.find_min' hU hn

/-- Characterization of `mahlerUDegree ξ = m` for a positive integer `m ≥ 1` as minimality of the
first infinite Mahler exponent. -/
theorem mahlerUDegree_eq_iff {ξ : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    mahlerUDegree ξ = m ↔
      mahlerExponent m ξ = ⊤ ∧ ∀ k : ℕ, 1 ≤ k → k < m → mahlerExponent k ξ < ⊤ := by
  constructor
  · intro heq
    have hU : IsMahlerUNumber ξ := (mahlerUDegree_pos_iff ξ).mp (by omega)
    refine ⟨heq ▸ hU.mahlerExponent_mahlerUDegree, fun k _ hk ↦ ?_⟩
    exact hU.mahlerExponent_lt_top_of_lt_mahlerUDegree (heq.symm ▸ hk)
  · rintro ⟨htop, hmin⟩
    have hU : IsMahlerUNumber ξ := isMahlerUNumber_iff.mpr ⟨m, htop⟩
    refine le_antisymm (mahlerUDegree_le_of_mahlerExponent_eq_top htop) ?_
    by_contra! hlt
    exact (hmin (mahlerUDegree ξ) hU.one_le_mahlerUDegree hlt).ne hU.mahlerExponent_mahlerUDegree

/-- Bridge between `TauCeti.mahlerUDegree` and `TauCeti.IsMahlerUType`: for `1 ≤ m`,
`mahlerUDegree ξ = m` if and only if `IsMahlerUType m ξ`. -/
theorem mahlerUDegree_eq_iff_isMahlerUType {ξ : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    mahlerUDegree ξ = m ↔ IsMahlerUType m ξ := by
  rw [mahlerUDegree_eq_iff hm, isMahlerUType_iff]
  refine ⟨fun ⟨htop, hmin⟩ ↦ ⟨hm, htop, fun k hk ↦ ?_⟩,
    fun ⟨_, htop, hmin⟩ ↦ ⟨htop, fun k _ hk ↦ lt_top_iff_ne_top.mpr (hmin k hk)⟩⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact (hmin k (Nat.pos_of_ne_zero hk0) hk).ne

/-- Identification of `TauCeti.mahlerUDegree` with the `ℕ`-infimum `sInf` of positive degrees having
infinite Mahler exponent (taking value `0` on the empty set). -/
theorem mahlerUDegree_eq_sInf (ξ : ℝ) :
    mahlerUDegree ξ = sInf {n : ℕ | 1 ≤ n ∧ mahlerExponent n ξ = ⊤} := by
  by_cases hU : IsMahlerUNumber ξ
  · refine le_antisymm ?_ ?_
    · exact le_csInf (isMahlerUNumber_iff_exists_one_le.mp hU)
        fun n hn ↦ mahlerUDegree_le_of_mahlerExponent_eq_top hn.2
    · exact csInf_le (OrderBot.bddBelow _)
        ⟨hU.one_le_mahlerUDegree, hU.mahlerExponent_mahlerUDegree⟩
  · rw [mahlerUDegree_of_not_isMahlerUNumber hU]
    have hempty : {n : ℕ | 1 ≤ n ∧ mahlerExponent n ξ = ⊤} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hn ↦ hU (isMahlerUNumber_iff_exists_one_le.mpr ⟨n, hn⟩)
    simp [hempty]

/-- A real number `ξ` is a Koksma $A^*$-number if its Koksma growth order vanishes (`w*(ξ) = 0`). -/
def IsKoksmaANumber (ξ : ℝ) : Prop :=
  koksmaOrder ξ = 0

/-- Definitional equality for `TauCeti.IsKoksmaANumber`. -/
theorem isKoksmaANumber_def (ξ : ℝ) : IsKoksmaANumber ξ = (koksmaOrder ξ = 0) :=
  rfl

/-- Logical characterization of `TauCeti.IsKoksmaANumber`. -/
@[simp, grind =]
theorem isKoksmaANumber_iff (ξ : ℝ) : IsKoksmaANumber ξ ↔ koksmaOrder ξ = 0 :=
  Iff.rfl

/-- A real number `ξ` is a Koksma $S^*$-number if `0 < w*(ξ) < ⊤`. -/
def IsKoksmaSNumber (ξ : ℝ) : Prop :=
  0 < koksmaOrder ξ ∧ koksmaOrder ξ < ⊤

/-- Definitional equality for `TauCeti.IsKoksmaSNumber`. -/
theorem isKoksmaSNumber_def (ξ : ℝ) :
    IsKoksmaSNumber ξ = (0 < koksmaOrder ξ ∧ koksmaOrder ξ < ⊤) :=
  rfl

/-- Logical characterization of `TauCeti.IsKoksmaSNumber`. -/
@[simp, grind =]
theorem isKoksmaSNumber_iff (ξ : ℝ) :
    IsKoksmaSNumber ξ ↔ 0 < koksmaOrder ξ ∧ koksmaOrder ξ < ⊤ :=
  Iff.rfl

/-- A real number `ξ` is a Koksma $T^*$-number if `w*(ξ) = ⊤` while `w*_n(ξ) < ⊤` for every integer
`n ≥ 1`. -/
def IsKoksmaTNumber (ξ : ℝ) : Prop :=
  koksmaOrder ξ = ⊤ ∧ ∀ n : ℕ, 1 ≤ n → algebraicApproximationExponent n ξ < ⊤

/-- Definitional equality for `TauCeti.IsKoksmaTNumber`. -/
theorem isKoksmaTNumber_def (ξ : ℝ) :
    IsKoksmaTNumber ξ =
      (koksmaOrder ξ = ⊤ ∧ ∀ n : ℕ, 1 ≤ n → algebraicApproximationExponent n ξ < ⊤) :=
  rfl

/-- Logical characterization of `TauCeti.IsKoksmaTNumber`. -/
@[simp, grind =]
theorem isKoksmaTNumber_iff (ξ : ℝ) :
    IsKoksmaTNumber ξ ↔
      koksmaOrder ξ = ⊤ ∧ ∀ n : ℕ, 1 ≤ n → algebraicApproximationExponent n ξ < ⊤ :=
  Iff.rfl

/-- A real number `ξ` is a Koksma $U^*$-number if `w*_n(ξ) = ⊤` for some integer `n ≥ 1`. -/
def IsKoksmaUNumber (ξ : ℝ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ algebraicApproximationExponent n ξ = ⊤

/-- Definitional equality for `TauCeti.IsKoksmaUNumber`. -/
theorem isKoksmaUNumber_def (ξ : ℝ) :
    IsKoksmaUNumber ξ = (∃ n : ℕ, 1 ≤ n ∧ algebraicApproximationExponent n ξ = ⊤) :=
  rfl

/-- Logical characterization of `TauCeti.IsKoksmaUNumber`. -/
@[simp, grind =]
theorem isKoksmaUNumber_iff (ξ : ℝ) :
    IsKoksmaUNumber ξ ↔ ∃ n : ℕ, 1 ≤ n ∧ algebraicApproximationExponent n ξ = ⊤ :=
  Iff.rfl

/-- The Koksma $U^*$-degree of `ξ`: the least positive integer `m ≥ 1` with `w*_m(ξ) = ⊤` when `ξ`
is a Koksma $U^*$-number, and `0` otherwise. -/
noncomputable def koksmaUDegree (ξ : ℝ) : ℕ := by
  classical exact if h : IsKoksmaUNumber ξ then Nat.find h else 0

/-- Unfolding identity for `TauCeti.koksmaUDegree`. -/
theorem koksmaUDegree_def (ξ : ℝ) :
    koksmaUDegree ξ = by
      classical exact if h : IsKoksmaUNumber ξ then Nat.find h else 0 :=
  rfl

/-- When `ξ` is not a Koksma $U^*$-number, its Koksma $U^*$-degree is `0`. -/
theorem koksmaUDegree_of_not_isKoksmaUNumber {ξ : ℝ} (h : ¬ IsKoksmaUNumber ξ) :
    koksmaUDegree ξ = 0 := by
  classical
  simp only [koksmaUDegree_def, h, ↓reduceDIte]

/-- Every Koksma $U^*$-number has Koksma $U^*$-degree at least `1`. -/
theorem IsKoksmaUNumber.one_le_koksmaUDegree {ξ : ℝ} (h : IsKoksmaUNumber ξ) :
    1 ≤ koksmaUDegree ξ := by
  classical
  simp only [koksmaUDegree_def, h, ↓reduceDIte]
  exact (Nat.find_spec h).1

/-- For every Koksma $U^*$-number `ξ`, Koksma's exponent at `koksmaUDegree ξ` equals `⊤`. -/
theorem IsKoksmaUNumber.algebraicApproximationExponent_koksmaUDegree {ξ : ℝ}
    (h : IsKoksmaUNumber ξ) :
    algebraicApproximationExponent (koksmaUDegree ξ) ξ = ⊤ := by
  classical
  simp only [koksmaUDegree_def, h, ↓reduceDIte]
  exact (Nat.find_spec h).2

/-- Below `koksmaUDegree ξ`, every Koksma exponent `w*_k(ξ)` of a Koksma $U^*$-number `ξ` is
finite. -/
theorem IsKoksmaUNumber.algebraicApproximationExponent_lt_top_of_lt_koksmaUDegree {ξ : ℝ}
    (h : IsKoksmaUNumber ξ) {k : ℕ} (hk : k < koksmaUDegree ξ) :
    algebraicApproximationExponent k ξ < ⊤ := by
  classical
  simp only [koksmaUDegree_def, h, ↓reduceDIte] at hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hmin := Nat.find_min h hk
    exact lt_top_iff_ne_top.mpr fun htop ↦ hmin ⟨Nat.one_le_iff_ne_zero.mpr hk0, htop⟩

/-- The Koksma $U^*$-degree of `ξ` vanishes if and only if `ξ` is not a Koksma $U^*$-number. -/
theorem koksmaUDegree_eq_zero_iff (ξ : ℝ) :
    koksmaUDegree ξ = 0 ↔ ¬ IsKoksmaUNumber ξ := by
  constructor
  · intro h0 hU
    have h1 := hU.one_le_koksmaUDegree
    omega
  · exact koksmaUDegree_of_not_isKoksmaUNumber

/-- The Koksma $U^*$-degree of `ξ` is positive if and only if `ξ` is a Koksma $U^*$-number. -/
theorem koksmaUDegree_pos_iff (ξ : ℝ) :
    0 < koksmaUDegree ξ ↔ IsKoksmaUNumber ξ := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm, koksmaUDegree_eq_zero_iff]

/-- Any degree `n` with `w*_n(ξ) = ⊤` is an upper bound for `koksmaUDegree ξ`. -/
theorem koksmaUDegree_le_of_algebraicApproximationExponent_eq_top {ξ : ℝ} {n : ℕ}
    (hn : algebraicApproximationExponent n ξ = ⊤) : koksmaUDegree ξ ≤ n := by
  classical
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hU : IsKoksmaUNumber ξ := ⟨n, Nat.one_le_iff_ne_zero.mpr hn0, hn⟩
  simp only [koksmaUDegree_def, hU, ↓reduceDIte]
  exact Nat.find_min' hU ⟨Nat.one_le_iff_ne_zero.mpr hn0, hn⟩

/-- Characterization of `koksmaUDegree ξ = m` for a positive integer `m ≥ 1` as minimality of the
first infinite Koksma exponent. -/
theorem koksmaUDegree_eq_iff {ξ : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    koksmaUDegree ξ = m ↔
      algebraicApproximationExponent m ξ = ⊤ ∧
        ∀ k : ℕ, 1 ≤ k → k < m → algebraicApproximationExponent k ξ < ⊤ := by
  constructor
  · intro heq
    have hU : IsKoksmaUNumber ξ := (koksmaUDegree_pos_iff ξ).mp (by omega)
    refine ⟨heq ▸ hU.algebraicApproximationExponent_koksmaUDegree, fun k _ hk ↦ ?_⟩
    exact hU.algebraicApproximationExponent_lt_top_of_lt_koksmaUDegree (heq.symm ▸ hk)
  · rintro ⟨htop, hmin⟩
    have hU : IsKoksmaUNumber ξ := ⟨m, hm, htop⟩
    refine le_antisymm (koksmaUDegree_le_of_algebraicApproximationExponent_eq_top htop) ?_
    by_contra! hlt
    exact (hmin (koksmaUDegree ξ) hU.one_le_koksmaUDegree hlt).ne
      hU.algebraicApproximationExponent_koksmaUDegree

/-- Identification of `TauCeti.koksmaUDegree` with the `ℕ`-infimum `sInf` of positive degrees having
infinite Koksma exponent (taking value `0` on the empty set). -/
theorem koksmaUDegree_eq_sInf (ξ : ℝ) :
    koksmaUDegree ξ = sInf {n : ℕ | 1 ≤ n ∧ algebraicApproximationExponent n ξ = ⊤} := by
  by_cases hU : IsKoksmaUNumber ξ
  · refine le_antisymm ?_ ?_
    · exact le_csInf hU fun n hn ↦
        koksmaUDegree_le_of_algebraicApproximationExponent_eq_top hn.2
    · exact csInf_le (OrderBot.bddBelow _)
        ⟨hU.one_le_koksmaUDegree, hU.algebraicApproximationExponent_koksmaUDegree⟩
  · rw [koksmaUDegree_of_not_isKoksmaUNumber hU]
    have hempty : {n : ℕ | 1 ≤ n ∧ algebraicApproximationExponent n ξ = ⊤} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hn ↦ hU ⟨n, hn⟩
    simp [hempty]

/-! ### Koksma partition, Koksma–Mahler bridges, and `U`-degree Möbius invariance -/

/-- Monotonicity of `TauCeti.mahlerExponent` propagates `w_{n₀}(ξ) = ⊤` to all larger degrees
`n ≥ n₀`. -/
theorem mahlerExponent_eq_top_of_le {ξ : ℝ} {n₀ n : ℕ} (htop : mahlerExponent n₀ ξ = ⊤)
    (hle : n₀ ≤ n) : mahlerExponent n ξ = ⊤ :=
  top_unique (htop ▸ mahlerExponent_mono ξ hle)

/-- If `w_{n₀}(ξ) = ⊤`, then `w_n(ξ) / n = ⊤` in `ℝ≥0∞` for every `n ≥ n₀`. -/
theorem mahlerExponent_div_natCast_eq_top_of_le {ξ : ℝ} {n₀ n : ℕ}
    (htop : mahlerExponent n₀ ξ = ⊤) (hle : n₀ ≤ n) :
    mahlerExponent n ξ / (n : ℝ≥0∞) = ⊤ := by
  rw [mahlerExponent_eq_top_of_le htop hle, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]

/-- Monotonicity of `TauCeti.algebraicApproximationExponent` propagates `w*_{n₀}(ξ) = ⊤` to all
larger degrees `n ≥ n₀`. -/
theorem algebraicApproximationExponent_eq_top_of_le {ξ : ℝ} {n₀ n : ℕ}
    (htop : algebraicApproximationExponent n₀ ξ = ⊤) (hle : n₀ ≤ n) :
    algebraicApproximationExponent n ξ = ⊤ :=
  top_unique (htop ▸ algebraicApproximationExponent_mono ξ hle)

/-- If `w*_{n₀}(ξ) = ⊤`, then `w*_n(ξ) / n = ⊤` in `ℝ≥0∞` for every `n ≥ n₀`. -/
theorem algebraicApproximationExponent_div_natCast_eq_top_of_le {ξ : ℝ} {n₀ n : ℕ}
    (htop : algebraicApproximationExponent n₀ ξ = ⊤) (hle : n₀ ≤ n) :
    algebraicApproximationExponent n ξ / (n : ℝ≥0∞) = ⊤ := by
  rw [algebraicApproximationExponent_eq_top_of_le htop hle,
    ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]

/-- Every Koksma $U^*$-number automatically has infinite Koksma order `w*(ξ) = ⊤`. -/
theorem IsKoksmaUNumber.koksmaOrder_eq_top {ξ : ℝ} (h : IsKoksmaUNumber ξ) :
    koksmaOrder ξ = ⊤ := by
  obtain ⟨n₀, _, htop⟩ := h
  rw [koksmaOrder_def]
  have hev : (fun n : ℕ ↦ algebraicApproximationExponent n ξ / (n : ℝ≥0∞)) =ᶠ[atTop]
      fun _ ↦ (⊤ : ℝ≥0∞) :=
    eventually_atTop.mpr
      ⟨n₀, fun n hn ↦ algebraicApproximationExponent_div_natCast_eq_top_of_le htop hn⟩
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- Koksma $A^*$-numbers and $S^*$-numbers are disjoint. -/
theorem IsKoksmaANumber.not_isKoksmaSNumber {ξ : ℝ} (h : IsKoksmaANumber ξ) :
    ¬ IsKoksmaSNumber ξ := by
  rw [isKoksmaANumber_iff] at h
  simp [h]

/-- Koksma $A^*$-numbers and $T^*$-numbers are disjoint. -/
theorem IsKoksmaANumber.not_isKoksmaTNumber {ξ : ℝ} (h : IsKoksmaANumber ξ) :
    ¬ IsKoksmaTNumber ξ := by
  rw [isKoksmaANumber_iff] at h
  simp [h]

/-- Koksma $A^*$-numbers and $U^*$-numbers are disjoint. -/
theorem IsKoksmaANumber.not_isKoksmaUNumber {ξ : ℝ} (h : IsKoksmaANumber ξ) :
    ¬ IsKoksmaUNumber ξ := fun hU ↦ by
  have h0 : koksmaOrder ξ = 0 := h
  have htop := hU.koksmaOrder_eq_top
  simp [h0] at htop

/-- Koksma $S^*$-numbers and $T^*$-numbers are disjoint. -/
theorem IsKoksmaSNumber.not_isKoksmaTNumber {ξ : ℝ} (h : IsKoksmaSNumber ξ) :
    ¬ IsKoksmaTNumber ξ := fun hT ↦ h.2.ne hT.1

/-- Koksma $S^*$-numbers and $U^*$-numbers are disjoint. -/
theorem IsKoksmaSNumber.not_isKoksmaUNumber {ξ : ℝ} (h : IsKoksmaSNumber ξ) :
    ¬ IsKoksmaUNumber ξ := fun hU ↦ h.2.ne hU.koksmaOrder_eq_top

/-- Koksma $T^*$-numbers and $U^*$-numbers are disjoint. -/
theorem IsKoksmaTNumber.not_isKoksmaUNumber {ξ : ℝ} (h : IsKoksmaTNumber ξ) :
    ¬ IsKoksmaUNumber ξ := fun ⟨n, hn1, htop⟩ ↦ (h.2 n hn1).ne htop

/-- Every real number is a Koksma $A^*$-, $S^*$-, $T^*$-, or $U^*$-number. -/
theorem isKoksmaANumber_or_s_or_t_or_u (ξ : ℝ) :
    IsKoksmaANumber ξ ∨ IsKoksmaSNumber ξ ∨ IsKoksmaTNumber ξ ∨ IsKoksmaUNumber ξ := by
  rcases eq_or_ne (koksmaOrder ξ) 0 with h0 | h0
  · exact Or.inl h0
  · rcases eq_or_ne (koksmaOrder ξ) ⊤ with htop | htop
    · by_cases hU : IsKoksmaUNumber ξ
      · exact Or.inr (Or.inr (Or.inr hU))
      · refine Or.inr (Or.inr (Or.inl ⟨htop, fun n hn1 ↦ lt_top_iff_ne_top.mpr fun hn ↦ ?_⟩))
        exact hU ⟨n, hn1, hn⟩
    · exact Or.inr (Or.inl ⟨pos_iff_ne_zero.mpr h0, lt_top_iff_ne_top.mpr htop⟩)

/-- Every Mahler $A$-number is a Koksma $A^*$-number. -/
theorem IsMahlerANumber.isKoksmaANumber {ξ : ℝ} (h : IsMahlerANumber ξ) :
    IsKoksmaANumber ξ := by
  rw [isMahlerANumber_iff] at h
  rw [isKoksmaANumber_iff, ← nonpos_iff_eq_zero]
  exact (koksmaOrder_le_mahlerOrder ξ).trans h.le

/-- Every Koksma $U^*$-number is a Mahler $U$-number. -/
theorem IsKoksmaUNumber.isMahlerUNumber {ξ : ℝ} (h : IsKoksmaUNumber ξ) :
    IsMahlerUNumber ξ := by
  obtain ⟨n, _, htop⟩ := h
  exact isMahlerUNumber_iff.mpr
    ⟨n, top_unique (htop ▸ algebraicApproximationExponent_le_mahlerExponent n ξ)⟩

/-- For every Koksma $U^*$-number `ξ`, its Mahler $U$-degree is at most its Koksma $U^*$-degree. -/
theorem IsKoksmaUNumber.mahlerUDegree_le_koksmaUDegree {ξ : ℝ} (h : IsKoksmaUNumber ξ) :
    mahlerUDegree ξ ≤ koksmaUDegree ξ := by
  have htop : mahlerExponent (koksmaUDegree ξ) ξ = ⊤ :=
    top_unique (h.algebraicApproximationExponent_koksmaUDegree ▸
      algebraicApproximationExponent_le_mahlerExponent (koksmaUDegree ξ) ξ)
  exact mahlerUDegree_le_of_mahlerExponent_eq_top htop

/-- The Mahler $U$-degree is invariant under rational Möbius transformations of nonzero
determinant. -/
theorem mahlerUDegree_mul_add_div_mul_add (ξ : ℝ) {a b c d : ℚ} (h : a * d - b * c ≠ 0) :
    mahlerUDegree ((a * ξ + b) / (c * ξ + d)) = mahlerUDegree ξ := by
  simp only [mahlerUDegree_eq_sInf, mahlerExponent_mul_add_div_mul_add _ ξ h]

/-- Adding a rational number leaves `TauCeti.mahlerUDegree` unchanged. -/
@[simp]
theorem mahlerUDegree_add_ratCast (ξ : ℝ) (q : ℚ) :
    mahlerUDegree (ξ + q) = mahlerUDegree ξ := by
  simp only [mahlerUDegree_eq_sInf, mahlerExponent_add_ratCast]

/-- Multiplying by a nonzero rational number leaves `TauCeti.mahlerUDegree` unchanged. -/
@[simp]
theorem mahlerUDegree_ratCast_mul (q : ℚ) (ξ : ℝ) (hq : q ≠ 0) :
    mahlerUDegree (q * ξ) = mahlerUDegree ξ := by
  simp only [mahlerUDegree_eq_sInf, mahlerExponent_ratCast_mul _ q ξ hq]

/-- Negation leaves `TauCeti.mahlerUDegree` unchanged. -/
@[simp]
theorem mahlerUDegree_neg (ξ : ℝ) : mahlerUDegree (-ξ) = mahlerUDegree ξ := by
  simp only [mahlerUDegree_eq_sInf, mahlerExponent_neg]

/-- Inversion leaves `TauCeti.mahlerUDegree` unchanged. -/
@[simp]
theorem mahlerUDegree_inv (ξ : ℝ) : mahlerUDegree ξ⁻¹ = mahlerUDegree ξ := by
  simp only [mahlerUDegree_eq_sInf, mahlerExponent_inv]

/-! ### Multi-way characterizations of `A`-numbers, Liouville `U₁`-numbers, and generic reals -/

/-- If `sup_{n ≥ 0} w_{n+1}(ξ) < ⊤`, then `w(ξ) = 0`. -/
private theorem mahlerOrder_eq_zero_of_iSup_lt_top {ξ : ℝ}
    (hM : (⨆ n : ℕ, mahlerExponent (n + 1) ξ) < ⊤) : mahlerOrder ξ = 0 := by
  set M := ⨆ n : ℕ, mahlerExponent (n + 1) ξ
  rw [← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add, mahlerOrder_eq_limsup_succ]
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr hε).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hM.ne hε0).ne
  have hMN : M ≤ (N : ℝ≥0∞) * ε :=
    (ENNReal.div_le_iff_le_mul (Or.inl hε0) (Or.inl ENNReal.coe_ne_top)).mp hN.le
  refine Filter.limsup_le_of_le (h := eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hn1_ne_zero : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hn1_ne_top : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (n + 1)
  have hle_M : mahlerExponent (n + 1) ξ ≤ M := le_iSup (fun k : ℕ ↦ mahlerExponent (k + 1) ξ) n
  have hNn1 : (N : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (hn.trans (Nat.le_succ n))
  refine (ENNReal.div_le_iff_le_mul (Or.inl hn1_ne_zero) (Or.inl hn1_ne_top)).mpr ?_
  calc mahlerExponent (n + 1) ξ ≤ M := hle_M
    _ ≤ (N : ℝ≥0∞) * ε := hMN
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ε := by gcongr
    _ = (ε : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) := mul_comm _ _

/-- Every real number algebraic over `ℚ` has Koksma growth order `0`. -/
theorem _root_.IsAlgebraic.koksmaOrder_eq_zero {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ) :
    koksmaOrder ξ = 0 :=
  isKoksmaANumber_iff _ |>.mp hξ.isMahlerANumber.isKoksmaANumber

/-- Every real number algebraic over `ℚ` is a Koksma $A^*$-number. -/
theorem _root_.IsAlgebraic.isKoksmaANumber {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ) :
    IsKoksmaANumber ξ :=
  hξ.isMahlerANumber.isKoksmaANumber

/-- Four-way equivalence characterizing the Mahler $A$-numbers as the real numbers algebraic over
`ℚ`:
1. `IsAlgebraic ℚ ξ`;
2. `IsMahlerANumber ξ` (`w(ξ) = 0`);
3. `mahlerOrder ξ < 1` (`w(ξ) < 1`);
4. `(⨆ n : ℕ, mahlerExponent (n + 1) ξ) < ⊤` (`sup_{n ≥ 1} w_n(ξ) < ∞`). -/
theorem tfae_isMahlerANumber (ξ : ℝ) :
    List.TFAE [IsAlgebraic ℚ ξ, IsMahlerANumber ξ, mahlerOrder ξ < 1,
      (⨆ n : ℕ, mahlerExponent (n + 1) ξ) < ⊤] := by
  have h14 : IsAlgebraic ℚ ξ → (⨆ n : ℕ, mahlerExponent (n + 1) ξ) < ⊤ := fun hξ ↦
    lt_of_le_of_lt (iSup_le fun n ↦ hξ.mahlerExponent_le (n + 1)) (ENNReal.natCast_lt_top _)
  have h42 : (⨆ n : ℕ, mahlerExponent (n + 1) ξ) < ⊤ → IsMahlerANumber ξ := fun h ↦
    isMahlerANumber_iff.mpr (mahlerOrder_eq_zero_of_iSup_lt_top h)
  have h23 : IsMahlerANumber ξ → mahlerOrder ξ < 1 := fun h ↦ by
    rw [isMahlerANumber_iff] at h
    simp [h]
  have h31 : mahlerOrder ξ < 1 → IsAlgebraic ℚ ξ := fun hlt ↦ by
    by_contra htr
    exact (Transcendental.one_le_mahlerOrder htr).not_gt hlt
  refine List.tfae_of_forall (b := IsAlgebraic ℚ ξ) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ h31 (h23 h), fun h ↦ h42 (h14 h)⟩
  · exact ⟨h31, fun h ↦ h23 (h42 (h14 h))⟩
  · exact ⟨fun h ↦ h31 (h23 (h42 h)), h14⟩

/-- A real number is transcendental over `ℚ` if and only if its Mahler growth order is at least `1`
(`1 ≤ w(ξ)`). -/
theorem transcendental_rat_iff_one_le_mahlerOrder (ξ : ℝ) :
    Transcendental ℚ ξ ↔ 1 ≤ mahlerOrder ξ := by
  refine ⟨Transcendental.one_le_mahlerOrder, fun h1 halg ↦ ?_⟩
  have h0 := halg.mahlerOrder_eq_zero
  simp [h0] at h1

/-- Every rational number is a Koksma $A^*$-number. -/
theorem isKoksmaANumber_ratCast (q : ℚ) : IsKoksmaANumber (q : ℝ) :=
  koksmaOrder_ratCast q

/-- No real algebraic number is a Mahler $U$-number. -/
theorem not_isMahlerUNumber_of_isAlgebraic {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ) :
    ¬ IsMahlerUNumber ξ :=
  hξ.isMahlerANumber.not_isMahlerUNumber

/-- No real algebraic number is a Koksma $S^*$-number. -/
theorem not_isKoksmaSNumber_of_isAlgebraic {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ) :
    ¬ IsKoksmaSNumber ξ :=
  hξ.isKoksmaANumber.not_isKoksmaSNumber

/-- No real algebraic number is a Koksma $T^*$-number. -/
theorem not_isKoksmaTNumber_of_isAlgebraic {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ) :
    ¬ IsKoksmaTNumber ξ :=
  hξ.isKoksmaANumber.not_isKoksmaTNumber

/-- No real algebraic number is a Koksma $U^*$-number. -/
theorem not_isKoksmaUNumber_of_isAlgebraic {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ) :
    ¬ IsKoksmaUNumber ξ :=
  hξ.isKoksmaANumber.not_isKoksmaUNumber

/-- Every rational number has Mahler $U$-degree `0`. -/
@[simp]
theorem mahlerUDegree_ratCast (q : ℚ) : mahlerUDegree (q : ℝ) = 0 :=
  mahlerUDegree_of_not_isMahlerUNumber
    (not_isMahlerUNumber_of_isAlgebraic (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q))

/-- Every rational number has Koksma $U^*$-degree `0`. -/
@[simp]
theorem koksmaUDegree_ratCast (q : ℚ) : koksmaUDegree (q : ℝ) = 0 :=
  koksmaUDegree_of_not_isKoksmaUNumber
    (not_isKoksmaUNumber_of_isAlgebraic (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q))

/-- A real number has Mahler $U$-degree `1` if and only if `w_1(ξ) = ⊤`. -/
theorem mahlerUDegree_eq_one_iff (ξ : ℝ) :
    mahlerUDegree ξ = 1 ↔ mahlerExponent 1 ξ = ⊤ := by
  rw [mahlerUDegree_eq_iff le_rfl]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun k hk1 hklt ↦ by omega⟩⟩

/-- A real number has Koksma $U^*$-degree `1` if and only if `w*_1(ξ) = ⊤`. -/
theorem koksmaUDegree_eq_one_iff (ξ : ℝ) :
    koksmaUDegree ξ = 1 ↔ algebraicApproximationExponent 1 ξ = ⊤ := by
  rw [koksmaUDegree_eq_iff le_rfl]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun k hk1 hklt ↦ by omega⟩⟩

/-- Koksma's exponent in degree `1` is `⊤` if and only if `ξ` is a Liouville number. -/
theorem algebraicApproximationExponent_one_eq_top_iff (ξ : ℝ) :
    algebraicApproximationExponent 1 ξ = ⊤ ↔ Liouville ξ := by
  rw [← irrationalityExponent_eq_top_iff, ← algebraicApproximationExponent_one_add,
    ENNReal.add_eq_top]
  simp

/-- A real number has Mahler $U$-degree `1` if and only if it is a Liouville number. -/
theorem mahlerUDegree_eq_one_iff_liouville (ξ : ℝ) :
    mahlerUDegree ξ = 1 ↔ Liouville ξ :=
  (mahlerUDegree_eq_one_iff ξ).trans (mahlerExponent_one_eq_top_iff ξ)

/-- A real number has Koksma $U^*$-degree `1` if and only if it is a Liouville number. -/
theorem koksmaUDegree_eq_one_iff_liouville (ξ : ℝ) :
    koksmaUDegree ξ = 1 ↔ Liouville ξ :=
  (koksmaUDegree_eq_one_iff ξ).trans (algebraicApproximationExponent_one_eq_top_iff ξ)

/-- Every Liouville number is a Mahler $U$-number. -/
theorem _root_.Liouville.isMahlerUNumber {ξ : ℝ} (h : Liouville ξ) : IsMahlerUNumber ξ :=
  isMahlerUNumber_iff.mpr ⟨1, (mahlerExponent_one_eq_top_iff ξ).mpr h⟩

/-- Every Liouville number is a Koksma $U^*$-number. -/
theorem _root_.Liouville.isKoksmaUNumber {ξ : ℝ} (h : Liouville ξ) : IsKoksmaUNumber ξ :=
  ⟨1, le_rfl, (algebraicApproximationExponent_one_eq_top_iff ξ).mpr h⟩

/-- Equivalence characterizing Liouville numbers as the Mahler $U_1$-numbers and Koksma
$U_1^*$-numbers:
1. `Liouville ξ`;
2. `mahlerUDegree ξ = 1`;
3. `koksmaUDegree ξ = 1`;
4. `irrationalityExponent ξ = ⊤`;
5. `mahlerExponent 1 ξ = ⊤`;
6. `algebraicApproximationExponent 1 ξ = ⊤`. -/
theorem tfae_liouville_mahlerUDegree_one (ξ : ℝ) :
    List.TFAE [Liouville ξ, mahlerUDegree ξ = 1, koksmaUDegree ξ = 1,
      irrationalityExponent ξ = ⊤, mahlerExponent 1 ξ = ⊤,
      algebraicApproximationExponent 1 ξ = ⊤] := by
  refine List.tfae_of_forall (b := Liouville ξ) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact mahlerUDegree_eq_one_iff_liouville ξ
  · exact koksmaUDegree_eq_one_iff_liouville ξ
  · exact irrationalityExponent_eq_top_iff ξ
  · exact mahlerExponent_one_eq_top_iff ξ
  · exact algebraicApproximationExponent_one_eq_top_iff ξ

/-- For every integer `m ≥ 2`, the Liouville constant `liouvilleNumber m` has Mahler $U$-degree
`1`. -/
theorem mahlerUDegree_liouvilleNumber {m : ℕ} (hm : 2 ≤ m) :
    mahlerUDegree (liouvilleNumber m) = 1 :=
  (mahlerUDegree_eq_one_iff_liouville _).mpr (liouville_liouvilleNumber hm)

/-- For every integer `m ≥ 2`, the Liouville constant `liouvilleNumber m` has infinite Mahler
growth order `⊤`. -/
theorem mahlerOrder_liouvilleNumber {m : ℕ} (hm : 2 ≤ m) :
    mahlerOrder (liouvilleNumber m) = ⊤ :=
  (isMahlerUNumber_liouvilleNumber hm).mahlerOrder_eq_top

/-- For every integer `m ≥ 2`, the Liouville constant `liouvilleNumber m = ∑'_{k=0}^∞ m^{-k!}` is a
Koksma $U^*$-number. -/
theorem isKoksmaUNumber_liouvilleNumber {m : ℕ} (hm : 2 ≤ m) :
    IsKoksmaUNumber (liouvilleNumber m) :=
  (liouville_liouvilleNumber hm).isKoksmaUNumber

/-- For every integer `m ≥ 2`, the Liouville constant `liouvilleNumber m` is not a Koksma
$A^*$-number. -/
theorem not_isKoksmaANumber_liouvilleNumber {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsKoksmaANumber (liouvilleNumber m) :=
  fun hA ↦ hA.not_isKoksmaUNumber (isKoksmaUNumber_liouvilleNumber hm)

/-- For every integer `m ≥ 2`, the Liouville constant `liouvilleNumber m` has Koksma $U^*$-degree
`1`. -/
theorem koksmaUDegree_liouvilleNumber {m : ℕ} (hm : 2 ≤ m) :
    koksmaUDegree (liouvilleNumber m) = 1 :=
  (koksmaUDegree_eq_one_iff_liouville _).mpr (liouville_liouvilleNumber hm)

/-- For every integer `m ≥ 2`, the Liouville constant `liouvilleNumber m` has infinite Koksma
growth order `⊤`. -/
theorem koksmaOrder_liouvilleNumber {m : ℕ} (hm : 2 ≤ m) :
    koksmaOrder (liouvilleNumber m) = ⊤ :=
  (isKoksmaUNumber_liouvilleNumber hm).koksmaOrder_eq_top

/-- If `μ(ξ) = 2`, then `w_1(ξ) = 1`. -/
private theorem mahlerExponent_one_eq_one_of_irrationalityExponent_eq_two {ξ : ℝ}
    (h : irrationalityExponent ξ = 2) : mahlerExponent 1 ξ = 1 := by
  have h1 : mahlerExponent 1 ξ + 1 = 1 + 1 := by
    rw [mahlerExponent_one_add_one, h]
    norm_num
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp h1

/-- If `μ(ξ) = 2`, then `w*_1(ξ) = 1`. -/
private theorem algebraicApproximationExponent_one_eq_one_of_irrationalityExponent_eq_two {ξ : ℝ}
    (h : irrationalityExponent ξ = 2) : algebraicApproximationExponent 1 ξ = 1 := by
  have h1 : algebraicApproximationExponent 1 ξ + 1 = 1 + 1 := by
    rw [algebraicApproximationExponent_one_add, h]
    norm_num
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp h1

/-- **Roth's theorem for degree-one Mahler exponents**: every irrational real number `ξ` algebraic
over `ℚ` satisfies `w_1(ξ) = 1`. -/
theorem _root_.IsAlgebraic.mahlerExponent_one_eq_one {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ)
    (hirr : Irrational ξ) : mahlerExponent 1 ξ = 1 :=
  mahlerExponent_one_eq_one_of_irrationalityExponent_eq_two
    (hξ.irrationalityExponent_eq_two hirr)

/-- **Roth's theorem for degree-one Koksma exponents**: every irrational real number `ξ` algebraic
over `ℚ` satisfies `w*_1(ξ) = 1`. -/
theorem _root_.IsAlgebraic.algebraicApproximationExponent_one_eq_one {ξ : ℝ}
    (hξ : IsAlgebraic ℚ ξ) (hirr : Irrational ξ) :
    algebraicApproximationExponent 1 ξ = 1 :=
  algebraicApproximationExponent_one_eq_one_of_irrationalityExponent_eq_two
    (hξ.irrationalityExponent_eq_two hirr)

/-- `Real.sqrt 2` is algebraic over `ℚ`. -/
private theorem isAlgebraic_rat_sqrt_two : IsAlgebraic ℚ (Real.sqrt 2) :=
  IsAlgebraic.of_pow two_pos (by rw [Real.sq_sqrt zero_le_two]; exact isAlgebraic_natCast 2)

/-- Concrete quadratic irrational witness: `w_1(√2) = 1`. -/
theorem mahlerExponent_one_sqrt_two : mahlerExponent 1 (Real.sqrt 2) = 1 :=
  isAlgebraic_rat_sqrt_two.mahlerExponent_one_eq_one irrational_sqrt_two

/-- Concrete quadratic irrational witness: `w*_1(√2) = 1`. -/
theorem algebraicApproximationExponent_one_sqrt_two :
    algebraicApproximationExponent 1 (Real.sqrt 2) = 1 :=
  isAlgebraic_rat_sqrt_two.algebraicApproximationExponent_one_eq_one irrational_sqrt_two

/-- Concrete quadratic irrational witness: `w(√2) = 0`. -/
theorem mahlerOrder_sqrt_two : mahlerOrder (Real.sqrt 2) = 0 :=
  isAlgebraic_rat_sqrt_two.mahlerOrder_eq_zero

/-- Concrete quadratic irrational witness: `w*(√2) = 0`. -/
theorem koksmaOrder_sqrt_two : koksmaOrder (Real.sqrt 2) = 0 :=
  isAlgebraic_rat_sqrt_two.koksmaOrder_eq_zero

/-- Concrete quadratic irrational witness: `√2` is a Koksma $A^*$-number. -/
theorem isKoksmaANumber_sqrt_two : IsKoksmaANumber (Real.sqrt 2) :=
  isAlgebraic_rat_sqrt_two.isKoksmaANumber

/-- Lebesgue-almost-every real number is transcendental over `ℚ`. -/
private theorem ae_transcendental_rat : ∀ᵐ ξ : ℝ ∂MeasureTheory.volume, Transcendental ℚ ξ :=
  MeasureTheory.measure_eq_zero_iff_ae_notMem.mp
    ((Algebraic.countable ℚ ℝ).measure_zero MeasureTheory.volume)

/-- Lebesgue-almost-every real number `ξ` is transcendental over `ℚ`, satisfies `1 ≤ w(ξ)` and
`w_1(ξ) = w*_1(ξ) = 1`, and is therefore neither a Mahler $A$-number nor a Mahler $U_1$-number. -/
theorem ae_transcendental_and_mahlerExponent_one_eq_one :
    ∀ᵐ ξ : ℝ ∂MeasureTheory.volume,
      Transcendental ℚ ξ ∧ 1 ≤ mahlerOrder ξ ∧ mahlerExponent 1 ξ = 1 ∧
        algebraicApproximationExponent 1 ξ = 1 ∧ ¬ IsMahlerANumber ξ ∧ mahlerUDegree ξ ≠ 1 := by
  filter_upwards [ae_transcendental_rat, ae_irrationalityExponent_eq_two] with ξ htr hμ
  have hw1 : mahlerExponent 1 ξ = 1 :=
    mahlerExponent_one_eq_one_of_irrationalityExponent_eq_two hμ
  have hkw1 : algebraicApproximationExponent 1 ξ = 1 :=
    algebraicApproximationExponent_one_eq_one_of_irrationalityExponent_eq_two hμ
  refine ⟨htr, htr.one_le_mahlerOrder, hw1, hkw1, ?_, ?_⟩
  · rw [isMahlerANumber_iff_isAlgebraic]
    exact htr
  · rw [Ne, mahlerUDegree_eq_one_iff, hw1]
    exact ENNReal.one_ne_top

end TauCeti
