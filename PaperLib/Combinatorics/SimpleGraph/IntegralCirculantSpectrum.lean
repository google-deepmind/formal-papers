/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley

import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
import PaperLib.NumberTheory.DirichletCharacter.RamanujanPrimePower

/-!
# Adjacency Spectra, Integrality, and Energy of Integral Circulant Graphs

This module develops under standard Lean axioms the So (2006), Klotz–Sander (2007), and Ilić
(2009) spectral and energy theory for integral circulant gcd-graphs `SimpleGraph.icgGraph n D` on
`ZMod n`:

1. **Eigenvalue and integer energy definitions**:
   `SimpleGraph.icgGraphEigenvalue n D j = ∑ d ∈ n.properDivisors.filter (· ∈ D), c_{n/d}(j)`
   and `SimpleGraph.icgIntEnergy n D = ∑ e ∈ n.divisors, φ(n/e) * |icgGraphEigenvalue n D e|`,
   together with gcd invariance `icgGraphEigenvalue n D j = icgGraphEigenvalue n D (j.gcd n)`,
   periodicity modulo `n`, divisor-set congruence, degree evaluation at `j = 0`, and
   specializations at `∅` and `{1}`.
2. **So / Klotz–Sander spectral theorem**:
   identifies `(icgGraph n D).adjMatrix` over `ℂ` with a symmetric circulant matrix, factors its
   complex and real adjacency characteristic polynomials into linear factors
   `X - icgGraphEigenvalue n D j` (`j : Fin n`), determines `(icgGraph n D).spectrumMultiset`
   and `eigenvalueMultiplicity`, and proves that every eigenvalue of `icgGraph n D` is an integer.
3. **Klotz–Sander graph energy and maximizer predicate**:
   expresses `(icgGraph n D).energy` as `∑ j : Fin n, |icgGraphEigenvalue n D j|`, groups
   eigenvalues by `e = gcd(j, n)` to obtain the exact divisor-sum formula
   `∑ e ∈ n.divisors, φ(n/e) * |icgGraphEigenvalue n D e| = (icgIntEnergy n D : ℝ)` (and the
   unitary Cayley energy formula for `SimpleGraph.unitaryCayleyGraph n`), and defines
   `SimpleGraph.IsUniqueIcgEnergyMaximizer n D` with an integer-energy reduction.
4. **Concrete witnesses**:
   exact spectra and energies for `icgGraph 6 {1}` (`C₆`, energy `8`), `icgGraph 4 {1, 2}`
   (`K₄`, energy `6`), unique energy maximization of `{1, 2}` at `n = 4`, and non-uniqueness /
   non-maximality of `{1}` at `n = 6`.

## Main definitions

* `SimpleGraph.icgGraphEigenvalue`: the `j`-th So–Klotz–Sander integer eigenvalue of `icgGraph n D`.
* `SimpleGraph.icgIntEnergy`: the divisor-grouped integer graph energy of `icgGraph n D`.
* `SimpleGraph.IsUniqueIcgEnergyMaximizer`: predicate for unique integral circulant energy
  maximizers at order `n`.

## Main results

* `SimpleGraph.icgGraphEigenvalue_gcd_eq`, `SimpleGraph.icgGraphEigenvalue_periodic`,
  `SimpleGraph.icgGraphEigenvalue_zero`, `SimpleGraph.icgGraphEigenvalue_singleton_one`,
  `SimpleGraph.icgIntEnergy_eq_sum_range`.
* `SimpleGraph.charpoly_adjMatrix_icgGraph_complex`,
  `SimpleGraph.charpoly_adjMatrix_icgGraph_real`, `SimpleGraph.spectrumMultiset_icgGraph`,
  `SimpleGraph.eigenvalueMultiplicity_icgGraph`,
  `SimpleGraph.isIntegral_mem_spectrumMultiset_icgGraph`.
* `SimpleGraph.energy_icgGraph`, `SimpleGraph.energy_icgGraph_eq_sum_divisors`,
  `SimpleGraph.energy_icgGraph_eq_icgIntEnergy`,
  `SimpleGraph.energy_unitaryCayleyGraph_eq_sum_divisors`,
  `SimpleGraph.isUniqueIcgEnergyMaximizer_iff`,
  `SimpleGraph.isUniqueIcgEnergyMaximizer_iff_icgIntEnergy`.
* `SimpleGraph.energy_icgGraph_six_one`, `SimpleGraph.energy_icgGraph_four_one_two`,
  `SimpleGraph.isUniqueIcgEnergyMaximizer_four_one_two`,
  `SimpleGraph.not_isUniqueIcgEnergyMaximizer_six_one`.

## References

* W. So, *Integral circulant graphs*, *Discrete Mathematics* (2006),
  doi:10.1016/j.disc.2005.11.006.
* W. Klotz and T. Sander, *Some Properties of Unitary Cayley Graphs*,
  *The Electronic Journal of Combinatorics* (2007), doi:10.37236/963.
* A. Ilić, *The energy of unitary Cayley graphs*,
  *Linear Algebra and its Applications* (2009), doi:10.1016/j.laa.2009.06.025.
* X. Li, Y. Shi, and I. Gutman, *Graph Energy*, Springer (2012),
  doi:10.1007/978-1-4614-4220-2.
* D. Cvetković, P. Rowlinson, and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2009), doi:10.1017/cbo9780511801518.
* Diego Roldan, *Graph Energy Maximisation for Integral Circulant Graphs of Order $n = p^2q^3$*,
  arXiv:2604.09491 (2026) (source licensed under CC BY 4.0).

## Tags

simple graph, integral circulant graph, unitary Cayley graph, adjacency spectrum, graph energy,
Ramanujan sum
-/

public section

open scoped BigOperators Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Integral Circulant Eigenvalues and Integer Energy -/

section IcgSpectrumDefs

/-- The `j`-th So–Klotz–Sander integer eigenvalue of the integral circulant gcd-graph
`icgGraph n D`: `∑ d ∈ n.properDivisors.filter (· ∈ D), c_{n/d}(j)`. -/
@[expose] def icgGraphEigenvalue (n : ℕ) (D : Set ℕ) [DecidablePred (· ∈ D)] (j : ℕ) : ℤ :=
  ∑ d ∈ n.properDivisors.filter (· ∈ D), ZMod.intRamanujanSum (n / d) (j : ℤ)

/-- Definitional expansion of `SimpleGraph.icgGraphEigenvalue`. -/
theorem icgGraphEigenvalue_def (n : ℕ) (D : Set ℕ) [DecidablePred (· ∈ D)] (j : ℕ) :
    icgGraphEigenvalue n D j =
      ∑ d ∈ n.properDivisors.filter (· ∈ D), ZMod.intRamanujanSum (n / d) (j : ℤ) :=
  rfl

/-- `icgGraphEigenvalue n D j` does not depend on the choice of `DecidablePred (· ∈ D)`
instance. -/
theorem icgGraphEigenvalue_congr_decidable (n : ℕ) (D : Set ℕ)
    (d₁ d₂ : DecidablePred (· ∈ D)) (j : ℕ) :
    @icgGraphEigenvalue n D d₁ j = @icgGraphEigenvalue n D d₂ j := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h; rfl

/-- If `D₁` and `D₂` agree on `n.properDivisors`, then their `icgGraphEigenvalue` sequences agree
everywhere. -/
theorem icgGraphEigenvalue_congr_set {n : ℕ} {D₁ D₂ : Set ℕ}
    [DecidablePred (· ∈ D₁)] [DecidablePred (· ∈ D₂)]
    (hD : ∀ d ∈ n.properDivisors, d ∈ D₁ ↔ d ∈ D₂) (j : ℕ) :
    icgGraphEigenvalue n D₁ j = icgGraphEigenvalue n D₂ j := by
  rw [icgGraphEigenvalue_def, icgGraphEigenvalue_def]
  have hf : n.properDivisors.filter (· ∈ D₁) = n.properDivisors.filter (· ∈ D₂) := by
    ext d; simp only [Finset.mem_filter]; exact and_congr_right (hD d)
  rw [hf]

/-- At `D = ∅`, every `icgGraphEigenvalue n ∅ j` is `0`. -/
@[simp]
theorem icgGraphEigenvalue_empty (n j : ℕ) [DecidablePred (· ∈ (∅ : Set ℕ))] :
    icgGraphEigenvalue n (∅ : Set ℕ) j = 0 := by
  simp [icgGraphEigenvalue_def]

/-- At `n = 0`, `icgGraphEigenvalue 0 D j = 0`. -/
@[simp]
theorem icgGraphEigenvalue_zero_left (D : Set ℕ) [DecidablePred (· ∈ D)] (j : ℕ) :
    icgGraphEigenvalue 0 D j = 0 := by
  simp [icgGraphEigenvalue_def]

/-- At `n = 1`, `icgGraphEigenvalue 1 D j = 0` since `1` has no proper divisors. -/
@[simp]
theorem icgGraphEigenvalue_one_left (D : Set ℕ) [DecidablePred (· ∈ D)] (j : ℕ) :
    icgGraphEigenvalue 1 D j = 0 := by
  simp [icgGraphEigenvalue_def]

/-- For `1 < n` and `D = {1}`, `icgGraphEigenvalue n {1} j` equals `ZMod.intRamanujanSum n j`. -/
theorem icgGraphEigenvalue_singleton_one {n : ℕ} (hn : 1 < n)
    [DecidablePred (· ∈ ({1} : Set ℕ))] (j : ℕ) :
    icgGraphEigenvalue n ({1} : Set ℕ) j = ZMod.intRamanujanSum n (j : ℤ) := by
  rw [icgGraphEigenvalue_def]
  have hfilt : n.properDivisors.filter (· ∈ ({1} : Set ℕ)) = {1} := by
    ext d
    simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨And.right, fun h ↦ ⟨h ▸ Nat.mem_properDivisors.mpr ⟨one_dvd n, hn⟩, h⟩⟩
  rw [hfilt, Finset.sum_singleton, Nat.div_one]

/-- At `j = 0`, `icgGraphEigenvalue n D 0` equals the totient sum
`∑ d ∈ n.properDivisors.filter (· ∈ D), (n / d).totient`. -/
theorem icgGraphEigenvalue_zero (n : ℕ) (D : Set ℕ) [DecidablePred (· ∈ D)] :
    icgGraphEigenvalue n D 0 =
      ∑ d ∈ n.properDivisors.filter (· ∈ D), ((n / d).totient : ℤ) := by
  simp [icgGraphEigenvalue_def]

private lemma intRamanujanSum_eq_gcd_right (m n j : ℕ) (hm : m ∣ n) :
    ZMod.intRamanujanSum m (j : ℤ) = ZMod.intRamanujanSum m (j.gcd n : ℤ) := by
  simp only [ZMod.intRamanujanSum_def, Int.gcd_natCast_natCast]
  have hgcd : j.gcd m = (j.gcd n).gcd m := by
    rw [Nat.gcd_assoc, Nat.gcd_eq_right hm]
  rw [hgcd]

/-- **GCD invariance of integral circulant eigenvalues**: `icgGraphEigenvalue n D j` depends on
`j` only through `Nat.gcd j n`. -/
theorem icgGraphEigenvalue_gcd_eq (n : ℕ) (D : Set ℕ) [DecidablePred (· ∈ D)] (j : ℕ) :
    icgGraphEigenvalue n D j = icgGraphEigenvalue n D (j.gcd n) := by
  rw [icgGraphEigenvalue_def, icgGraphEigenvalue_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd : n / d ∣ n :=
    Nat.div_dvd_of_dvd (Nat.mem_properDivisors.mp (Finset.mem_filter.mp hd).1).1
  exact intRamanujanSum_eq_gcd_right (n / d) n j hdvd

/-- Periodicity of `icgGraphEigenvalue n D` with period `n`. -/
theorem icgGraphEigenvalue_periodic (n : ℕ) (D : Set ℕ) [DecidablePred (· ∈ D)] (j k : ℕ) :
    icgGraphEigenvalue n D (j + k * n) = icgGraphEigenvalue n D j := by
  rw [icgGraphEigenvalue_gcd_eq, icgGraphEigenvalue_gcd_eq n D j]
  congr 1
  rw [Nat.gcd_comm, Nat.mul_comm k n, add_comm, Nat.gcd_mul_left_add_right, Nat.gcd_comm]

/-- The divisor-grouped integer graph energy
`∑ e ∈ n.divisors, (n / e).totient * (icgGraphEigenvalue n D e).natAbs` of `icgGraph n D`. -/
@[expose] def icgIntEnergy (n : ℕ) (D : Set ℕ) [DecidablePred (· ∈ D)] : ℕ :=
  ∑ e ∈ n.divisors, (n / e).totient * (icgGraphEigenvalue n D e).natAbs

/-- Definitional expansion of `SimpleGraph.icgIntEnergy`. -/
theorem icgIntEnergy_def (n : ℕ) (D : Set ℕ) [DecidablePred (· ∈ D)] :
    icgIntEnergy n D = ∑ e ∈ n.divisors, (n / e).totient * (icgGraphEigenvalue n D e).natAbs :=
  rfl

/-- `icgIntEnergy n D` does not depend on the choice of `DecidablePred (· ∈ D)` instance. -/
theorem icgIntEnergy_congr_decidable (n : ℕ) (D : Set ℕ)
    (d₁ d₂ : DecidablePred (· ∈ D)) :
    @icgIntEnergy n D d₁ = @icgIntEnergy n D d₂ := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h; rfl

/-- If `D₁` and `D₂` agree on `n.properDivisors`, then `icgIntEnergy n D₁ = icgIntEnergy n D₂`. -/
theorem icgIntEnergy_congr_set {n : ℕ} {D₁ D₂ : Set ℕ}
    [DecidablePred (· ∈ D₁)] [DecidablePred (· ∈ D₂)]
    (hD : ∀ d ∈ n.properDivisors, d ∈ D₁ ↔ d ∈ D₂) :
    icgIntEnergy n D₁ = icgIntEnergy n D₂ := by
  rw [icgIntEnergy_def, icgIntEnergy_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [icgGraphEigenvalue_congr_set hD e]

private lemma card_filter_range_gcd_eq (n e : ℕ) (he : e ∈ n.divisors) :
    ((Finset.range n).filter fun j ↦ j.gcd n = e).card = (n / e).totient := by
  have hed : e ∣ n := Nat.dvd_of_mem_divisors he
  have he_pos : 0 < e := Nat.pos_of_mem_divisors he
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun j _ ↦ j / e) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    rcases hj with ⟨hj_lt, hj_gcd⟩
    refine ⟨(Nat.div_lt_iff_lt_mul he_pos).mpr ?_, ?_⟩
    · rwa [Nat.div_mul_cancel hed]
    · have hed_j : e ∣ j := hj_gcd ▸ Nat.gcd_dvd_left j n
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_div hed_j hed, hj_gcd, Nat.div_self he_pos]
  · intro j₁ hj₁ j₂ hj₂ hdiv
    simp only [Finset.mem_filter] at hj₁ hj₂
    have hd1 : e ∣ j₁ := hj₁.2 ▸ Nat.gcd_dvd_left j₁ n
    have hd2 : e ∣ j₂ := hj₂.2 ▸ Nat.gcd_dvd_left j₂ n
    calc j₁ = e * (j₁ / e) := (Nat.mul_div_cancel' hd1).symm
      _ = e * (j₂ / e) := by rw [hdiv]
      _ = j₂ := Nat.mul_div_cancel' hd2
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨e * k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩,
      Nat.mul_div_cancel_left k he_pos⟩
    · calc e * k < e * (n / e) := Nat.mul_lt_mul_of_pos_left hk.1 he_pos
        _ = n := Nat.mul_div_cancel' hed
    · calc (e * k).gcd n = (e * k).gcd (e * (n / e)) := by rw [Nat.mul_div_cancel' hed]
        _ = e * k.gcd (n / e) := Nat.gcd_mul_left e k (n / e)
        _ = e := by rw [hk.2.symm.gcd_eq_one, mul_one]

/-- Grouping the `n`-term absolute-eigenvalue sum over `Finset.range n` by `e = j.gcd n` yields
`icgIntEnergy n D` for every `n ≠ 0`. -/
theorem icgIntEnergy_eq_sum_range (n : ℕ) [NeZero n] (D : Set ℕ) [DecidablePred (· ∈ D)] :
    icgIntEnergy n D = ∑ j ∈ Finset.range n, (icgGraphEigenvalue n D j).natAbs := by
  have hn : 0 < n := NeZero.pos n
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.range n) (t := n.divisors) (g := fun j ↦ j.gcd n)
    (fun j _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right j n, hn.ne'⟩)
    (fun j ↦ (icgGraphEigenvalue n D j).natAbs)
  rw [icgIntEnergy_def, ← hfib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hconst : ∀ j ∈ (Finset.range n).filter (fun j ↦ j.gcd n = e),
      (icgGraphEigenvalue n D j).natAbs = (icgGraphEigenvalue n D e).natAbs := by
    intro j hj
    rw [icgGraphEigenvalue_gcd_eq, (Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    card_filter_range_gcd_eq n e he]

end IcgSpectrumDefs

/-! ### 2. Characteristic Polynomial, Spectrum Multiset, and Graph Energy of `icgGraph` -/

section IcgSpectrumTheorems

private lemma icg_generator_symm (m : ℕ) (D : Set ℕ) [DecidablePred (· ∈ D)]
    (c : Fin (m + 1) → ℂ)
    (hc : c = fun r ↦ if r ≠ 0 ∧ Nat.gcd r.val (m + 1) ∈ D then 1 else 0)
    (r : Fin (m + 1)) :
    c (-r) = c r := by
  subst hc
  have hneg : (-r ≠ 0) ↔ (r ≠ 0) := neg_ne_zero
  have hgcd : Nat.gcd (-r).val (m + 1) = Nat.gcd r.val (m + 1) := by
    rw [Fin.val_neg]
    split_ifs with hr
    · simp [hr]
    · have hle : r.val ≤ m + 1 := r.isLt.le
      have hsub := Nat.gcd_sub_self_right (m := m + 1 - r.val) (n := m + 1)
        (Nat.sub_le (m + 1) r.val)
      rw [Nat.sub_sub_self hle] at hsub
      rw [← hsub, Nat.gcd_sub_self_left hle, Nat.gcd_comm]
  simp only [hneg, hgcd]

private lemma intRamanujanSum_natCast_eq_nat (m r : ℕ) :
    ZMod.intRamanujanSum m (r : ℤ) = PaperLib.Nat.ramanujanSum m r := by
  rw [ZMod.intRamanujanSum_def, PaperLib.Nat.ramanujanSum_def, Int.gcd_natCast_natCast,
    Nat.gcd_comm]

private lemma sum_icg_generator_mul_exp (m : ℕ) (D : Set ℕ) [DecidablePred (· ∈ D)]
    (c : Fin (m + 1) → ℂ)
    (hc : c = fun r ↦ if r ≠ 0 ∧ Nat.gcd r.val (m + 1) ∈ D then 1 else 0)
    (ω : ℂ) (j : Fin (m + 1)) :
    ∑ r : Fin (m + 1), c r * ω ^ ((r : ℕ) * (j : ℕ)) =
      ∑ r ∈ (Finset.Icc 1 m).filter (fun r ↦ Nat.gcd r (m + 1) ∈ D),
        ω ^ (r * (j : ℕ)) := by
  subst hc
  have hc_val : ∀ r : Fin (m + 1),
      (if r ≠ 0 ∧ Nat.gcd r.val (m + 1) ∈ D then (1 : ℂ) else 0) * ω ^ ((r : ℕ) * (j : ℕ)) =
        (if r.val ≠ 0 ∧ r.val.gcd (m + 1) ∈ D then (1 : ℂ) else 0) * ω ^ (r.val * j.val) := by
    intro r
    have hne : (r ≠ 0) ↔ (r.val ≠ 0) := Fin.val_ne_iff.symm
    rw [if_congr (and_congr_left' hne) rfl rfl]
  simp_rw [hc_val]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    (if k ≠ 0 ∧ k.gcd (m + 1) ∈ D then (1 : ℂ) else 0) * ω ^ (k * j.val)),
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_mul, zero_add]
  have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
  rw [hIco, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
  by_cases hmem : Nat.gcd r (m + 1) ∈ D <;> simp [hr0, hmem]

private lemma filter_Icc_gcd_eq_filter_div_gcd (m d : ℕ) (D : Set ℕ) [DecidablePred (· ∈ D)]
    (hd_dvd : d ∣ m + 1) (hd_lt : d < m + 1) (hd_mem : d ∈ D) :
    ((Finset.Icc 1 m).filter (fun r ↦ Nat.gcd r (m + 1) ∈ D)).filter
        (fun r ↦ Nat.gcd r (m + 1) = d) =
      (Finset.Icc 1 (m + 1)).filter (fun r ↦ (m + 1) / r.gcd (m + 1) = (m + 1) / d) := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hr1, hrm⟩, _⟩, hgcd⟩
    exact ⟨⟨hr1, Nat.le_succ_of_le hrm⟩, by rw [hgcd]⟩
  · rintro ⟨⟨hr1, hrm⟩, hdiv⟩
    have hgcd_dvd : r.gcd (m + 1) ∣ m + 1 := Nat.gcd_dvd_right r (m + 1)
    have hgcd_eq : r.gcd (m + 1) = d := by
      have h1 : (m + 1) / ((m + 1) / r.gcd (m + 1)) = r.gcd (m + 1) :=
        Nat.div_div_self hgcd_dvd (Nat.succ_ne_zero m)
      have h2 : (m + 1) / ((m + 1) / d) = d :=
        Nat.div_div_self hd_dvd (Nat.succ_ne_zero m)
      rw [← h1, hdiv, h2]
    have hne_top : r ≠ m + 1 := by
      intro hr_eq
      rw [hr_eq, Nat.gcd_self] at hgcd_eq
      omega
    exact ⟨⟨⟨hr1, by omega⟩, hgcd_eq ▸ hd_mem⟩, hgcd_eq⟩

private lemma circulantEigenvalue_icg_eq (m : ℕ) (D : Set ℕ) [DecidablePred (· ∈ D)]
    (j : Fin (m + 1)) :
    let c : Fin (m + 1) → ℂ := fun r ↦ if r ≠ 0 ∧ Nat.gcd r.val (m + 1) ∈ D then 1 else 0
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ))
    PaperLib.Matrix.circulantEigenvalue c ω j = (icgGraphEigenvalue (m + 1) D j.val : ℂ) := by
  intro c ω
  -- Step 1: Rewrite via symmetry `c (-r) = c r` and restrict to `{r ∈ [1, m] | gcd r (m+1) ∈ D}`.
  rw [PaperLib.Matrix.circulantEigenvalue_def]
  simp_rw [icg_generator_symm m D c rfl]
  rw [sum_icg_generator_mul_exp m D c rfl ω j]
  -- Step 2: Group the sum by `d = gcd r (m + 1)` over proper divisors of `m + 1`.
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.Icc 1 m).filter (fun r ↦ Nat.gcd r (m + 1) ∈ D))
    (t := (m + 1).properDivisors.filter (· ∈ D))
    (g := fun r ↦ Nat.gcd r (m + 1))
    (fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_properDivisors] at hr ⊢
      refine ⟨⟨Nat.gcd_dvd_right r (m + 1), ?_⟩, hr.2⟩
      exact lt_of_le_of_lt (Nat.gcd_le_left (m + 1) hr.1.1) (Nat.lt_succ_of_le hr.1.2))
    (fun r ↦ ω ^ (r * (j : ℕ)))
  rw [← hfib, icgGraphEigenvalue_def, Int.cast_sum]
  -- Step 3: Evaluate each divisor fiber by Kluyver's identity for Ramanujan exponential sums.
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_prop := (Finset.mem_filter.mp hd).1
  have hd_mem := (Finset.mem_filter.mp hd).2
  have hd_dvd : d ∣ m + 1 := (Nat.mem_properDivisors.mp hd_prop).1
  have hd_lt : d < m + 1 := (Nat.mem_properDivisors.mp hd_prop).2
  have hq_dvd : (m + 1) / d ∣ m + 1 := Nat.div_dvd_of_dvd hd_dvd
  rw [filter_Icc_gcd_eq_filter_div_gcd m d D hd_dvd hd_lt hd_mem,
    PaperLib.Complex.sum_fiber_div_gcd_eq_ramanujanExpSum (Nat.succ_pos m) hq_dvd j.val,
    PaperLib.Complex.ramanujanExpSum_eq_ramanujanSum, ← intRamanujanSum_natCast_eq_nat]

private lemma adjMatrix_icgGraph_eq_circulant_complex (m : ℕ) (D : Set ℕ)
    [DecidablePred (· ∈ D)] :
    ((icgGraph (m + 1) D).adjMatrix ℂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
      Matrix.circulant
        (fun r : Fin (m + 1) ↦ if r ≠ 0 ∧ Nat.gcd r.val (m + 1) ∈ D then (1 : ℂ) else 0) := by
  ext i j
  change (if (icgGraph (m + 1) D).Adj i j then (1 : ℂ) else 0) =
    if i - j ≠ 0 ∧ Nat.gcd (i - j).val (m + 1) ∈ D then (1 : ℂ) else 0
  have hiff : (icgGraph (m + 1) D).Adj i j ↔
      (i - j : Fin (m + 1)) ≠ 0 ∧ Nat.gcd (i - j).val (m + 1) ∈ D := by
    rw [icgGraph_adj, sub_ne_zero]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

private lemma adjMatrix_icgGraph_charpoly_eq_fin (m : ℕ) (D : Set ℕ) [DecidablePred (· ∈ D)] :
    ((icgGraph (m + 1) D).adjMatrix ℂ).charpoly =
      (Matrix.circulant
        (fun r : Fin (m + 1) ↦
          if r ≠ 0 ∧ Nat.gcd r.val (m + 1) ∈ D then (1 : ℂ) else 0)).charpoly := by
  rw [← adjMatrix_icgGraph_eq_circulant_complex m D]
  exact Matrix.charpoly_reindex (Equiv.refl (Fin (m + 1))) _

/-- **So (2006) / Klotz–Sander (2007) complex characteristic polynomial of `icgGraph n D`**:
over `ℂ`, `((icgGraph n D).adjMatrix ℂ).charpoly` splits into linear factors with roots
`icgGraphEigenvalue n D j` for `j : Fin n`. -/
theorem charpoly_adjMatrix_icgGraph_complex (n : ℕ) [NeZero n] (D : Set ℕ)
    [DecidablePred (· ∈ D)] :
    ((icgGraph n D).adjMatrix ℂ).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C ((icgGraphEigenvalue n D j.val : ℤ) : ℂ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let c : Fin (m + 1) → ℂ := fun r ↦ if r ≠ 0 ∧ Nat.gcd r.val (m + 1) ∈ D then 1 else 0
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ))
  have hω : IsPrimitiveRoot ω (m + 1) := Complex.isPrimitiveRoot_exp (m + 1) (Nat.succ_ne_zero m)
  rw [adjMatrix_icgGraph_charpoly_eq_fin m D, PaperLib.Matrix.charpoly_circulant c hω]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [circulantEigenvalue_icg_eq]

/-- **So (2006) / Klotz–Sander (2007) real characteristic polynomial of `icgGraph n D`**:
over `ℝ`, `((icgGraph n D).adjMatrix ℝ).charpoly` splits into integer linear factors
`X - C (icgGraphEigenvalue n D j.val : ℝ)` for `j : Fin n`. -/
theorem charpoly_adjMatrix_icgGraph_real (n : ℕ) [NeZero n] (D : Set ℕ)
    [DecidablePred (· ∈ D)] :
    ((icgGraph n D).adjMatrix ℝ).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C ((icgGraphEigenvalue n D j.val : ℤ) : ℝ)) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  have hmap_lhs :
      ((icgGraph n D).adjMatrix ℝ).charpoly.map (algebraMap ℝ ℂ) =
        ((icgGraph n D).adjMatrix ℂ).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
    ext i j
    simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  rw [hmap_lhs, charpoly_adjMatrix_icgGraph_complex, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- **Adjacency spectrum multiset of `icgGraph n D`**: `(icgGraph n D).spectrumMultiset` is the
multiset image of `Finset.univ` under `j ↦ (icgGraphEigenvalue n D j.val : ℝ)`. -/
theorem spectrumMultiset_icgGraph (n : ℕ) [NeZero n] (D : Set ℕ) [DecidablePred (· ∈ D)] :
    (icgGraph n D).spectrumMultiset =
      Finset.univ.val.map (fun j : Fin n ↦ ((icgGraphEigenvalue n D j.val : ℤ) : ℝ)) := by
  rw [spectrumMultiset_def, charpoly_adjMatrix_icgGraph_real]
  change (Multiset.map
      ((fun x : ℝ ↦ Polynomial.X - Polynomial.C x) ∘
        fun j : Fin n ↦ ((icgGraphEigenvalue n D j.val : ℤ) : ℝ))
      Finset.univ.val).prod.roots = _
  rw [← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]

/-- Multiplicity of `θ : ℝ` as an eigenvalue of `icgGraph n D`, counted over `j : Fin n`. -/
theorem eigenvalueMultiplicity_icgGraph (n : ℕ) [NeZero n] (D : Set ℕ)
    [DecidablePred (· ∈ D)] (θ : ℝ) :
    (icgGraph n D).eigenvalueMultiplicity θ =
      (Finset.univ.filter fun j : Fin n ↦
        ((icgGraphEigenvalue n D j.val : ℤ) : ℝ) = θ).card := by
  classical
  rw [eigenvalueMultiplicity_def, spectrumMultiset_icgGraph, Multiset.count_map]
  simpa [Finset.card_def, Finset.filter_val] using
    congrArg Multiset.card (Multiset.filter_congr
      (p := fun j : Fin n ↦ θ = ((icgGraphEigenvalue n D j.val : ℤ) : ℝ))
      (q := fun j : Fin n ↦ ((icgGraphEigenvalue n D j.val : ℤ) : ℝ) = θ)
      fun _ _ ↦ eq_comm)

/-- **Spectral integrality of integral circulant graphs (So 2006)**: every real adjacency
eigenvalue of `icgGraph n D` is an integer. -/
theorem isIntegral_mem_spectrumMultiset_icgGraph (n : ℕ) [NeZero n] (D : Set ℕ)
    [DecidablePred (· ∈ D)] {θ : ℝ} (hθ : θ ∈ (icgGraph n D).spectrumMultiset) :
    ∃ k : ℤ, (k : ℝ) = θ := by
  rw [spectrumMultiset_icgGraph, Multiset.mem_map] at hθ
  obtain ⟨j, _, hj⟩ := hθ
  exact ⟨icgGraphEigenvalue n D j.val, hj⟩

/-- **So / Klotz–Sander eigenvalue sum for graph energy of `icgGraph n D`**:
`(icgGraph n D).energy = ∑ j : Fin n, |(icgGraphEigenvalue n D j.val : ℝ)|`. -/
theorem energy_icgGraph (n : ℕ) [NeZero n] (D : Set ℕ) [DecidablePred (· ∈ D)] :
    (icgGraph n D).energy = ∑ j : Fin n, |(icgGraphEigenvalue n D j.val : ℝ)| := by
  have hsum :
      ((icgGraph n D).spectrumMultiset.map abs).sum =
        ((Finset.univ.val.map fun j : Fin n ↦
          ((icgGraphEigenvalue n D j.val : ℤ) : ℝ)).map abs).sum := by
    rw [spectrumMultiset_icgGraph]
  have hlhs : ((icgGraph n D).spectrumMultiset.map abs).sum = (icgGraph n D).energy := by
    rw [spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map, energy_def]
    rfl
  have hrhs :
      ((Finset.univ.val.map fun j : Fin n ↦
        ((icgGraphEigenvalue n D j.val : ℤ) : ℝ)).map abs).sum =
        ∑ j : Fin n, |(icgGraphEigenvalue n D j.val : ℝ)| := by
    rw [Multiset.map_map]
    rfl
  rw [← hlhs, hsum, hrhs]

/-- **Klotz–Sander divisor-grouped energy formula**:
`(icgGraph n D).energy = ∑ e ∈ n.divisors, (n / e).totient * |icgGraphEigenvalue n D e|`. -/
theorem energy_icgGraph_eq_sum_divisors (n : ℕ) [NeZero n] (D : Set ℕ) [DecidablePred (· ∈ D)] :
    (icgGraph n D).energy =
      ∑ e ∈ n.divisors, ((n / e).totient : ℝ) * |(icgGraphEigenvalue n D e : ℝ)| := by
  rw [energy_icgGraph, Fin.sum_univ_eq_sum_range (fun j ↦ |(icgGraphEigenvalue n D j : ℝ)|)]
  have hcast :
      ∑ j ∈ Finset.range n, |(icgGraphEigenvalue n D j : ℝ)| =
        ((∑ j ∈ Finset.range n, (icgGraphEigenvalue n D j).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast, ← icgIntEnergy_eq_sum_range n D, icgIntEnergy_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Nat.cast_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- **Integer graph energy identity**: `(icgGraph n D).energy = (icgIntEnergy n D : ℝ)`. -/
theorem energy_icgGraph_eq_icgIntEnergy (n : ℕ) [NeZero n] (D : Set ℕ) [DecidablePred (· ∈ D)] :
    (icgGraph n D).energy = (icgIntEnergy n D : ℝ) := by
  rw [energy_icgGraph_eq_sum_divisors, icgIntEnergy_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Nat.cast_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- **Ilić (2009) / Klotz–Sander energy formula for unitary Cayley graphs**: for `1 < n`,
`(unitaryCayleyGraph n).energy = ∑ e ∈ n.divisors, φ(n/e) * |c_n(e)|`. -/
theorem energy_unitaryCayleyGraph_eq_sum_divisors {n : ℕ} [NeZero n] (hn : 1 < n)
    [DecidableRel (unitaryCayleyGraph n).Adj] :
    (unitaryCayleyGraph n).energy =
      ∑ e ∈ n.divisors, ((n / e).totient : ℝ) * |(ZMod.intRamanujanSum n (e : ℤ) : ℝ)| := by
  let _ : DecidablePred (· ∈ ({1} : Set ℕ)) := fun x ↦ inferInstanceAs (Decidable (x = 1))
  have heq : (unitaryCayleyGraph n).energy = (icgGraph n {1}).energy := by
    simp_rw [← icgGraph_singleton_one n]
  rw [heq, energy_icgGraph_eq_sum_divisors]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [icgGraphEigenvalue_singleton_one hn e]

end IcgSpectrumTheorems

/-! ### 3. Unique Energy Maximizers Among Integral Circulant Graphs -/

section UniqueMaximizer

/-- A nonempty subset `D` of proper divisors of `n ≥ 1` is the **unique integral circulant energy
maximizer** at order `n` if every nonempty `D' ⊆ n.properDivisors` with `D' ≠ D` satisfies
`(icgGraph n D').energy < (icgGraph n D).energy`. -/
@[expose] def IsUniqueIcgEnergyMaximizer (n : ℕ) [NeZero n] (D : Set ℕ) : Prop :=
  D ⊆ (n.properDivisors : Set ℕ) ∧ D.Nonempty ∧
    ∀ D' : Set ℕ, D' ⊆ (n.properDivisors : Set ℕ) → D'.Nonempty → D' ≠ D →
      let _ := Classical.propDecidable
      (icgGraph n D').energy < (icgGraph n D).energy

/-- Definitional expansion of `SimpleGraph.IsUniqueIcgEnergyMaximizer`. -/
theorem isUniqueIcgEnergyMaximizer_def (n : ℕ) [NeZero n] (D : Set ℕ) :
    IsUniqueIcgEnergyMaximizer n D =
      (D ⊆ (n.properDivisors : Set ℕ) ∧ D.Nonempty ∧
        ∀ D' : Set ℕ, D' ⊆ (n.properDivisors : Set ℕ) → D'.Nonempty → D' ≠ D →
          let _ := Classical.propDecidable
          (icgGraph n D').energy < (icgGraph n D).energy) :=
  rfl

/-- Instance-independent logical characterization of `SimpleGraph.IsUniqueIcgEnergyMaximizer`. -/
theorem isUniqueIcgEnergyMaximizer_iff (n : ℕ) [NeZero n] (D : Set ℕ) [DecidablePred (· ∈ D)] :
    IsUniqueIcgEnergyMaximizer n D ↔
      D ⊆ (n.properDivisors : Set ℕ) ∧ D.Nonempty ∧
        ∀ (D' : Set ℕ) [DecidablePred (· ∈ D')],
          D' ⊆ (n.properDivisors : Set ℕ) → D'.Nonempty → D' ≠ D →
            (icgGraph n D').energy < (icgGraph n D).energy := by
  constructor
  · rintro ⟨hsub, hne, hmax⟩
    refine ⟨hsub, hne, fun D' _ hsub' hne' hne_D ↦ ?_⟩
    have hlt := hmax D' hsub' hne' hne_D
    dsimp only at hlt
    convert hlt using 2
  · rintro ⟨hsub, hne, hmax⟩
    refine ⟨hsub, hne, fun D' hsub' hne' hne_D ↦ ?_⟩
    dsimp only
    let _ := Classical.propDecidable
    convert hmax D' hsub' hne' hne_D using 2

/-- Reduction of `IsUniqueIcgEnergyMaximizer n (D : Set ℕ)` to finite subsets
`D' ⊆ n.properDivisors` and strict inequality in the integer-valued `icgIntEnergy`. -/
theorem isUniqueIcgEnergyMaximizer_iff_icgIntEnergy (n : ℕ) [NeZero n] (D : Finset ℕ) :
    IsUniqueIcgEnergyMaximizer n (D : Set ℕ) ↔
      D ⊆ n.properDivisors ∧ D.Nonempty ∧
        ∀ D' : Finset ℕ, D' ⊆ n.properDivisors → D'.Nonempty → D' ≠ D →
          icgIntEnergy n (D' : Set ℕ) < icgIntEnergy n (D : Set ℕ) := by
  classical
  rw [isUniqueIcgEnergyMaximizer_iff]
  have hsub_iff : ((D : Set ℕ) ⊆ (n.properDivisors : Set ℕ)) ↔ D ⊆ n.properDivisors := by
    simp [Set.subset_def, Finset.subset_iff]
  have hne_iff : (D : Set ℕ).Nonempty ↔ D.Nonempty := Finset.coe_nonempty
  rw [hsub_iff, hne_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h D' hD'sub hD'ne hD'neD ↦ ?_,
      fun h D' _ hD'sub hD'ne hD'neD ↦ ?_⟩
  · have hlt := h (D' : Set ℕ) (by simpa [Finset.coe_subset] using hD'sub)
      (Finset.coe_nonempty.mpr hD'ne) (mt Finset.coe_inj.mp hD'neD)
    rw [energy_icgGraph_eq_icgIntEnergy, energy_icgGraph_eq_icgIntEnergy, Nat.cast_lt] at hlt
    exact hlt
  · have : Fintype D' := Set.Finite.fintype (n.properDivisors.finite_toSet.subset hD'sub)
    let D'fin : Finset ℕ := D'.toFinset
    have hD'coe : (D'fin : Set ℕ) = D' := Set.coe_toFinset D'
    have hD'sub_fin : D'fin ⊆ n.properDivisors := by
      intro x hx; exact hD'sub (hD'coe ▸ Finset.mem_coe.mpr hx)
    have hD'ne_fin : D'fin.Nonempty := by
      rw [← Finset.coe_nonempty, hD'coe]; exact hD'ne
    have hD'neD_fin : D'fin ≠ D := by
      intro heq; apply hD'neD; rw [← hD'coe, heq]
    have hlt := h D'fin hD'sub_fin hD'ne_fin hD'neD_fin
    rw [energy_icgGraph_eq_icgIntEnergy, energy_icgGraph_eq_icgIntEnergy, Nat.cast_lt]
    have h1 : icgIntEnergy n D' = icgIntEnergy n (D'fin : Set ℕ) :=
      icgIntEnergy_congr_set (fun d _ ↦ by simp [D'fin])
    have h2 : icgIntEnergy n (D : Set ℕ) = icgIntEnergy n (D : Set ℕ) :=
      icgIntEnergy_congr_decidable n (D : Set ℕ) _ _
    rw [h1, h2]
    exact hlt

end UniqueMaximizer

/-! ### 4. Concrete Spectral and Energy Witnesses (`n = 4` and `n = 6`) -/

section Witnesses

private lemma intRamanujanSum_two_eval (a : ℕ) :
    ZMod.intRamanujanSum 2 (a : ℤ) = if 2 ∣ a then 1 else -1 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have h := ZMod.intRamanujanSum_prime_pow_ite_dvd hp2 (k := 1) le_rfl (a : ℤ)
  have htot2 : (2 : ℕ).totient = 1 := by decide
  norm_num [htot2] at h
  simpa [← Int.natCast_dvd_natCast] using h

private lemma intRamanujanSum_three_eval (a : ℕ) :
    ZMod.intRamanujanSum 3 (a : ℤ) = if 3 ∣ a then 2 else -1 := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have h := ZMod.intRamanujanSum_prime_pow_ite_dvd hp3 (k := 1) le_rfl (a : ℤ)
  have htot3 : (3 : ℕ).totient = 2 := by decide
  norm_num [htot3] at h
  simpa [← Int.natCast_dvd_natCast] using h

private lemma intRamanujanSum_four_eval (a : ℕ) :
    ZMod.intRamanujanSum 4 (a : ℤ) = if 4 ∣ a then 2 else if 2 ∣ a then -2 else 0 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have h := ZMod.intRamanujanSum_prime_pow_ite_dvd hp2 (k := 2) (by decide) (a : ℤ)
  have htot4 : (4 : ℕ).totient = 2 := by decide
  norm_num [htot4] at h
  simpa [← Int.natCast_dvd_natCast] using h

private lemma intRamanujanSum_six_eval (a : ℕ) :
    ZMod.intRamanujanSum 6 (a : ℤ) =
      ZMod.intRamanujanSum 2 (a : ℤ) * ZMod.intRamanujanSum 3 (a : ℤ) := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, ZMod.intRamanujanSum_mul_of_coprime (by decide)]

private lemma icgIntEnergy_six_one_val :
    icgIntEnergy 6 (({1} : Finset ℕ) : Set ℕ) = 8 := by
  rw [icgIntEnergy_def, show (6 : ℕ).divisors = {1, 2, 3, 6} from by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton]
  have hev (e : ℕ) :
      icgGraphEigenvalue 6 (({1} : Finset ℕ) : Set ℕ) e = ZMod.intRamanujanSum 6 (e : ℤ) := by
    rw [icgGraphEigenvalue_def, show (6 : ℕ).properDivisors.filter
      (· ∈ (({1} : Finset ℕ) : Set ℕ)) = {1} from by decide, Finset.sum_singleton, Nat.div_one]
  simp_rw [hev, intRamanujanSum_six_eval, intRamanujanSum_two_eval, intRamanujanSum_three_eval]
  decide

private lemma icgIntEnergy_six_one_two_three_val :
    icgIntEnergy 6 (({1, 2, 3} : Finset ℕ) : Set ℕ) = 10 := by
  rw [icgIntEnergy_def, show (6 : ℕ).divisors = {1, 2, 3, 6} from by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton]
  have hev (e : ℕ) :
      icgGraphEigenvalue 6 (({1, 2, 3} : Finset ℕ) : Set ℕ) e =
        ZMod.intRamanujanSum 6 (e : ℤ) +
          (ZMod.intRamanujanSum 3 (e : ℤ) + ZMod.intRamanujanSum 2 (e : ℤ)) := by
    rw [icgGraphEigenvalue_def, show (6 : ℕ).properDivisors.filter
      (· ∈ (({1, 2, 3} : Finset ℕ) : Set ℕ)) = {1, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp_rw [hev, intRamanujanSum_six_eval, intRamanujanSum_two_eval, intRamanujanSum_three_eval]
  decide

private lemma icgIntEnergy_four_eval (D : Finset ℕ) (hD : D ⊆ (4 : ℕ).properDivisors) :
    icgIntEnergy 4 (D : Set ℕ) =
      2 * (∑ d ∈ D, if d = 1 then (0 : ℤ) else -1).natAbs +
      1 * (∑ d ∈ D, if d = 1 then (-2 : ℤ) else 1).natAbs +
      1 * (∑ d ∈ D, if d = 1 then (2 : ℤ) else 1).natAbs := by
  rw [icgIntEnergy_def, show (4 : ℕ).divisors = {1, 2, 4} from by decide]
  have hfilt : (4 : ℕ).properDivisors.filter (· ∈ (D : Set ℕ)) = D := by
    ext d; simp only [Finset.mem_filter, Finset.mem_coe]
    exact ⟨And.right, fun hd ↦ ⟨hD hd, hd⟩⟩
  have hev (e : ℕ) :
      icgGraphEigenvalue 4 (D : Set ℕ) e =
        ∑ d ∈ D, if d = 1 then ZMod.intRamanujanSum 4 (e : ℤ)
          else ZMod.intRamanujanSum 2 (e : ℤ) := by
    rw [icgGraphEigenvalue_def, hfilt]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdp := hD hd
    rw [show (4 : ℕ).properDivisors = {1, 2} from by decide, Finset.mem_insert,
      Finset.mem_singleton] at hdp
    rcases hdp with rfl | rfl <;> simp
  have htot4 : (4 : ℕ).totient = 2 := by decide
  have htot2 : (2 : ℕ).totient = 1 := by decide
  have htot1 : (1 : ℕ).totient = 1 := by decide
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton, hev,
    show 4 / 1 = 4 from rfl, show 4 / 2 = 2 from rfl, show 4 / 4 = 1 from rfl,
    htot4, htot2, htot1, intRamanujanSum_four_eval, intRamanujanSum_two_eval]
  norm_num [Nat.dvd_iff_mod_eq_zero]
  ring

/-- On the 6-cycle `C₆ = icgGraph 6 {1}`, the graph energy equals `8`. -/
theorem energy_icgGraph_six_one [DecidablePred (· ∈ ({1} : Set ℕ))] :
    (icgGraph 6 ({1} : Set ℕ)).energy = 8 := by
  rw [energy_icgGraph_eq_icgIntEnergy]
  have hc := icgIntEnergy_congr_set (n := 6) (D₁ := ({1} : Set ℕ))
    (D₂ := (({1} : Finset ℕ) : Set ℕ)) (fun d _ ↦ by simp)
  rw [hc, icgIntEnergy_six_one_val]
  norm_num

/-- On `K₄ = icgGraph 4 {1, 2}`, the graph energy equals `6`. -/
theorem energy_icgGraph_four_one_two [DecidablePred (· ∈ ({1, 2} : Set ℕ))] :
    (icgGraph 4 ({1, 2} : Set ℕ)).energy = 6 := by
  rw [energy_icgGraph_eq_icgIntEnergy]
  have hc := icgIntEnergy_congr_set (n := 4) (D₁ := ({1, 2} : Set ℕ))
    (D₂ := (({1, 2} : Finset ℕ) : Set ℕ)) (fun d _ ↦ by simp)
  rw [hc, icgIntEnergy_four_eval {1, 2} (by decide)]
  norm_num

/-- At order `n = 4`, `{1, 2}` is the unique integral circulant energy maximizer (`E = 6 > 4`
for `{1}` and `{2}`). -/
theorem isUniqueIcgEnergyMaximizer_four_one_two :
    IsUniqueIcgEnergyMaximizer 4 ({1, 2} : Set ℕ) := by
  rw [show ({1, 2} : Set ℕ) = (({1, 2} : Finset ℕ) : Set ℕ) by norm_num,
    isUniqueIcgEnergyMaximizer_iff_icgIntEnergy]
  refine ⟨by decide, by decide, fun D' hsub hne hne_D ↦ ?_⟩
  have hcases : ∀ S ∈ ({1, 2} : Finset ℕ).powerset, S.Nonempty → S ≠ {1, 2} →
      S = {1} ∨ S = {2} := by decide
  have h1 : D' = {1} ∨ D' = {2} :=
    hcases D' (Finset.mem_powerset.mpr (hsub.trans (by decide))) hne hne_D
  rcases h1 with rfl | rfl <;>
    rw [icgIntEnergy_four_eval _ hsub, icgIntEnergy_four_eval _ (by decide)] <;>
    decide

/-- At order `n = 6`, `{1}` is not a unique energy maximizer (`K₆ = icgGraph 6 {1, 2, 3}` has
energy `10 > 8`). -/
theorem not_isUniqueIcgEnergyMaximizer_six_one :
    ¬ IsUniqueIcgEnergyMaximizer 6 ({1} : Set ℕ) := by
  rw [show ({1} : Set ℕ) = (({1} : Finset ℕ) : Set ℕ) by norm_num,
    isUniqueIcgEnergyMaximizer_iff_icgIntEnergy]
  rintro ⟨_, _, hmax⟩
  have hlt := hmax {1, 2, 3} (by decide) (by decide) (by decide)
  rw [icgIntEnergy_six_one_two_three_val, icgIntEnergy_six_one_val] at hlt
  omega

end Witnesses

end SimpleGraph
