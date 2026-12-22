module

public import PaperLib.Combinatorics.Enumerative.StirlingPermutation
public import PaperLib.Analysis.Interlacing.EulerianStep

import Mathlib.Data.Finset.Max

/-!
# Real-Rootedness, Ultra-Log-Concavity, and Unimodality of Multiset Stirling Polynomials

This module establishes Brenti's real-rootedness theorem for multiset Stirling descent
polynomials `Multiset.stirlingPoly` over linearly ordered alphabets, together with its
consequences for coefficient ultra-log-concavity, log-concavity, unimodality, and leading
coefficients.

For any finite multiset $M$ over a linearly ordered type $\alpha$, `Multiset.stirlingPoly ℝ M`
factors as $X \cdot q(X)$ where $q \in \mathbb{R}[X]$ has simple strictly negative real roots
(`Polynomial.HasSimpleNegRoots`) and exact degree $|\mathrm{supp}(M)| - 1$ when $M \ne 0$
(with $q = 1$ when $M = 0$). This is proved by strong induction on $|M|$: splitting off all
$k \ge 1$ copies of the maximum element $a \in \mathrm{supp}(M)$ reduces via
`Multiset.stirlingPoly_add_replicate_of_lt` and `Polynomial.eulerianDerivStep_X_mul` to applying
the Hirzebruch differential step operator `Polynomial.hirzebruchDerivStep` with parameter
$|M'| > \deg q'$, which preserves `Polynomial.HasSimpleNegRoots` and establishes Brändén
interlacing `q.BrandenInterlaces (M.stirlingPoly ℝ)`.

As consequences, `M.stirlingPoly ℝ` is positive-leading nonpositive real-rooted
(`Polynomial.IsNonposRealRooted`), splits over $\mathbb{R}$ with simple nonpositive roots
including $0$, has exact degree $1$ if $M = 0$ and $|\mathrm{supp}(M)|$ otherwise over every
characteristic-zero semiring, and has ultra-log-concave, log-concave, and unimodal coefficients
over both $\mathbb{R}$ and $\mathbb{N}$. We also compute the top-degree coefficient $c^{n - 1}$ on
$\{1^c, 2, \dots, n\}$ and provide concrete witnesses on $\{1, 1, 2, 2\}$ and $0$.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Multiset.exists_hasSimpleNegRoots_stirlingPoly`,
  `Multiset.stirlingPoly_brandenInterlaces_of_lt`: factorization $Q_M(X) = X q(X)$ with simple
  strictly negative real roots and Brändén interlacing under adjoining a strict maximum.
* `Multiset.isNonposRealRooted_stirlingPoly`, `Multiset.splits_stirlingPoly`,
  `Multiset.nodup_roots_stirlingPoly`, `Multiset.zero_mem_roots_stirlingPoly`,
  `Multiset.root_le_zero_stirlingPoly`: Brenti's real-rootedness theorem and root properties.
* `Multiset.natDegree_stirlingPoly`, `Multiset.stirlingPoly_ne_zero`,
  `Multiset.coeff_zero_stirlingPoly`: exact degree, nonvanishing over characteristic-zero
  semirings, and vanishing constant coefficient.
* `Multiset.hasUltraLogConcaveCoeffsAt_stirlingPoly`,
  `Multiset.hasLogConcaveCoeffsAt_stirlingPoly`, `Multiset.isUnimodalFin_stirlingPoly`,
  `Multiset.hasUltraLogConcaveCoeffsAt_stirlingPoly_nat`,
  `Multiset.hasLogConcaveCoeffsAt_stirlingPoly_nat`, `Multiset.isUnimodalFin_stirlingPoly_nat`:
  ultra-log-concavity, log-concavity, and unimodality over $\mathbb{R}$ and $\mathbb{N}$.
* `Multiset.coeff_top_stirlingPoly_replicate_add_Icc`: leading coefficient $c^{n - 1}$ for
  $\{1^c, 2, \dots, n\}$.
* `Multiset.isNonposRealRooted_stirlingPoly_pair_one_two`,
  `Multiset.roots_stirlingPoly_pair_one_two`, `Multiset.isUnimodalFin_stirlingPoly_pair_one_two`,
  `Multiset.natDegree_stirlingPoly_zero_ne_card`: concrete witnesses on $\{1, 1, 2, 2\}$ and
  sharpness on $0$.

## References

* Sherry H. F. Yan, Xue Zhu, *Quasi-Stirling Polynomials on Multisets*, arXiv:2106.04347 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Multiset

/-! ### Factorization, simple negative quotient roots, and exact degree -/

section RealRoots

/-- Every multiset Stirling polynomial over `ℝ` factors as `X * q` where `q` has simple strictly
negative real roots (`Polynomial.HasSimpleNegRoots`), with `q.natDegree = M.toFinset.card - 1`
when `M ≠ 0` and `q = 1` when `M = 0`. -/
theorem exists_hasSimpleNegRoots_stirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α) :
    ∃ q : ℝ[X],
      M.stirlingPoly ℝ = Polynomial.X * q ∧
      q.HasSimpleNegRoots ∧
      (M ≠ 0 → q.natDegree = M.toFinset.card - 1) ∧
      (M = 0 → q = 1) := by
  suffices h : ∀ (n : ℕ) (N : Multiset α), N.card = n →
      ∃ q : ℝ[X],
        N.stirlingPoly ℝ = Polynomial.X * q ∧
        q.HasSimpleNegRoots ∧
        (N ≠ 0 → q.natDegree = N.toFinset.card - 1) ∧
        (N = 0 → q = 1) from
    h M.card M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N hcard
    by_cases hN : N = 0
    · subst hN
      refine ⟨1, ?_, ⟨Polynomial.isPosLeadRealRooted_one, by simp, by simp⟩,
        fun h0 ↦ (h0 rfl).elim, fun _ ↦ rfl⟩
      rw [stirlingPoly_zero, mul_one]
    · have hne_fs : N.toFinset.Nonempty := toFinset_nonempty.mpr hN
      set a : α := N.toFinset.max' hne_fs
      have ha_mem : a ∈ N := mem_toFinset.mp (Finset.max'_mem N.toFinset hne_fs)
      set N' : Multiset α := N.filter (· ≠ a)
      set k : ℕ := N.count a
      have hk : 1 ≤ k := count_pos.mpr ha_mem
      have hdecomp : N = N' + Multiset.replicate k a := by
        ext x
        rw [count_add, count_filter, count_replicate]
        by_cases hx : x = a
        · subst hx; simp [k]
        · simp [hx, Ne.symm hx]
      have hlt : ∀ x ∈ N', x < a := by
        intro x hx
        rw [mem_filter] at hx
        exact lt_of_le_of_ne (Finset.le_max' N.toFinset x (mem_toFinset.mpr hx.1)) hx.2
      have hcard_eq : N.card = N'.card + k := by
        rw [hdecomp, card_add, card_replicate]
      have hN'_lt : N'.card < n := by omega
      by_cases hN' : N' = 0
      · have hN_rep : N = Multiset.replicate k a := by rw [hdecomp, hN', zero_add]
        have hfs : N.toFinset = {a} := by
          ext x
          rw [hN_rep, mem_toFinset, mem_replicate, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
        refine ⟨1, ?_, ⟨Polynomial.isPosLeadRealRooted_one, by simp, by simp⟩, ?_,
          fun h0 ↦ (hN h0).elim⟩
        · rw [hN_rep, stirlingPoly_replicate, mul_one]
        · intro _
          rw [hfs, Finset.card_singleton, Nat.sub_self, Polynomial.natDegree_one]
      · obtain ⟨q', hq'_eq, hq'_simple, hq'_deg, _⟩ := ih N'.card hN'_lt N' rfl
        have hq'_deg_eq : q'.natDegree = N'.toFinset.card - 1 := hq'_deg hN'
        have hN'_fs_pos : 1 ≤ N'.toFinset.card :=
          Finset.one_le_card.mpr (toFinset_nonempty.mpr hN')
        have hN'_fs_le : N'.toFinset.card ≤ N'.card := toFinset_card_le N'
        have hdeg_lt_card : (q'.natDegree : ℝ) < (N'.card : ℝ) := by
          exact_mod_cast (by omega : q'.natDegree < N'.card)
        have ha_not_mem : a ∉ N'.toFinset := by
          rw [mem_toFinset]
          exact fun h ↦ lt_irrefl a (hlt a h)
        have hfs_eq : N.toFinset = insert a N'.toFinset := by
          ext x
          rw [hdecomp, mem_toFinset, mem_add, mem_replicate, Finset.mem_insert, mem_toFinset]
          constructor
          · rintro (hx | ⟨_, rfl⟩)
            · exact Or.inr hx
            · exact Or.inl rfl
          · rintro (rfl | hx)
            · exact Or.inr ⟨by omega, rfl⟩
            · exact Or.inl hx
        have hfs_card : N.toFinset.card = N'.toFinset.card + 1 := by
          rw [hfs_eq, Finset.card_insert_of_notMem ha_not_mem]
        set q : ℝ[X] := Polynomial.hirzebruchDerivStep (N'.card : ℝ) q'
        refine ⟨q, ?_, hq'_simple.hirzebruchDerivStep hdeg_lt_card, ?_,
          fun h0 ↦ (hN h0).elim⟩
        · rw [hdecomp, stirlingPoly_add_replicate_of_lt hN' hlt hk,
            ← Polynomial.eulerianDerivStep_def, hq'_eq, Polynomial.eulerianDerivStep_X_mul]
        · intro _
          rw [Polynomial.natDegree_hirzebruchDerivStep hq'_simple.ne_zero hdeg_lt_card,
            hq'_deg_eq, hfs_card]
          omega

/-- Adjoining `k ≥ 1` copies of a strict maximum `a` to a nonempty multiset `M` produces a
Stirling polynomial `X * q` where `q` has simple negative real roots and Brändén-interlaces
`M.stirlingPoly ℝ`. -/
theorem stirlingPoly_brandenInterlaces_of_lt {α : Type*} [LinearOrder α] {M : Multiset α}
    (hM : M ≠ 0) {a : α} (ha : ∀ x ∈ M, x < a) {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℝ[X],
      (M + Multiset.replicate k a).stirlingPoly ℝ = Polynomial.X * q ∧
      q.HasSimpleNegRoots ∧
      q.BrandenInterlaces (M.stirlingPoly ℝ) := by
  obtain ⟨q', hq'_eq, hq'_simple, hq'_deg, _⟩ := exists_hasSimpleNegRoots_stirlingPoly M
  have hM_fs_pos : 1 ≤ M.toFinset.card := Finset.one_le_card.mpr (toFinset_nonempty.mpr hM)
  have hM_fs_le : M.toFinset.card ≤ M.card := toFinset_card_le M
  have hdeg_lt : (q'.natDegree : ℝ) < (M.card : ℝ) := by
    have hq'_deg_eq := hq'_deg hM
    exact_mod_cast (by omega : q'.natDegree < M.card)
  refine ⟨Polynomial.hirzebruchDerivStep (M.card : ℝ) q', ?_,
    hq'_simple.hirzebruchDerivStep hdeg_lt, ?_⟩
  · rw [stirlingPoly_add_replicate_of_lt hM ha hk, ← Polynomial.eulerianDerivStep_def,
      hq'_eq, Polynomial.eulerianDerivStep_X_mul]
  · rw [hq'_eq]
    exact hq'_simple.brandenInterlaces_hirzebruchDerivStep hdeg_lt

/-- **Brenti's real-rootedness theorem**: for every finite multiset `M` over a linearly ordered
type, the Stirling polynomial `M.stirlingPoly ℝ` is positive-leading nonpositive real-rooted. -/
theorem isNonposRealRooted_stirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α) :
    (M.stirlingPoly ℝ).IsNonposRealRooted := by
  obtain ⟨q, hq_eq, hq_simple, _⟩ := exists_hasSimpleNegRoots_stirlingPoly M
  rw [hq_eq]
  exact Polynomial.isNonposRealRooted_X_mul hq_simple.isNonposRealRooted

/-- For every finite multiset `M` over a linearly ordered type, `M.stirlingPoly ℝ` splits
over `ℝ`. -/
theorem splits_stirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α) :
    (M.stirlingPoly ℝ).Splits :=
  (isNonposRealRooted_stirlingPoly M).splits

/-- Every multiset Stirling polynomial `M.stirlingPoly ℝ` has simple roots (no repeated real
roots). -/
theorem nodup_roots_stirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α) :
    (M.stirlingPoly ℝ).roots.Nodup := by
  obtain ⟨q, hq_eq, hq_simple, _⟩ := exists_hasSimpleNegRoots_stirlingPoly M
  rw [hq_eq, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hq_simple.ne_zero),
    Polynomial.roots_X, singleton_add, nodup_cons]
  exact ⟨fun h0 ↦ lt_irrefl 0 (hq_simple.root_lt_zero h0), hq_simple.nodup_roots⟩

/-- Zero is always a root of `M.stirlingPoly ℝ`. -/
theorem zero_mem_roots_stirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α) :
    (0 : ℝ) ∈ (M.stirlingPoly ℝ).roots := by
  obtain ⟨q, hq_eq, hq_simple, _⟩ := exists_hasSimpleNegRoots_stirlingPoly M
  rw [hq_eq, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hq_simple.ne_zero),
    Polynomial.roots_X, singleton_add]
  exact mem_cons_self 0 q.roots

/-- Every root of `M.stirlingPoly ℝ` is nonpositive. -/
theorem root_le_zero_stirlingPoly {α : Type*} [LinearOrder α] {M : Multiset α} {r : ℝ}
    (hr : r ∈ (M.stirlingPoly ℝ).roots) : r ≤ 0 :=
  (isNonposRealRooted_stirlingPoly M).root_le_zero hr

/-- Over any characteristic-zero semiring `R`, the degree of `M.stirlingPoly R` is `1` if `M = 0`
and `M.toFinset.card` otherwise. -/
theorem natDegree_stirlingPoly {R : Type*} [Semiring R] [CharZero R]
    {α : Type*} [LinearOrder α] (M : Multiset α) :
    (M.stirlingPoly R).natDegree = if M = 0 then 1 else M.toFinset.card := by
  have hreal : (M.stirlingPoly ℝ).natDegree = if M = 0 then 1 else M.toFinset.card := by
    obtain ⟨q, hq_eq, hq_simple, hq_deg, hq_zero⟩ := exists_hasSimpleNegRoots_stirlingPoly M
    rw [hq_eq, Polynomial.natDegree_mul Polynomial.X_ne_zero hq_simple.ne_zero,
      Polynomial.natDegree_X]
    split_ifs with hM
    · rw [hq_zero hM, Polynomial.natDegree_one]
    · have hpos : 1 ≤ M.toFinset.card :=
        Finset.one_le_card.mpr (toFinset_nonempty.mpr hM)
      rw [hq_deg hM]
      omega
  have hnat : (M.stirlingPoly ℕ).natDegree = (M.stirlingPoly ℝ).natDegree := by
    rw [← map_stirlingPoly (Nat.castRingHom ℝ) M,
      Polynomial.natDegree_map_eq_of_injective Nat.cast_injective]
  rw [← map_stirlingPoly (Nat.castRingHom R) M,
    Polynomial.natDegree_map_eq_of_injective Nat.cast_injective, hnat, hreal]

/-- Over any characteristic-zero semiring `R`, the Stirling polynomial `M.stirlingPoly R` is
nonzero. -/
theorem stirlingPoly_ne_zero {R : Type*} [Semiring R] [CharZero R]
    {α : Type*} [LinearOrder α] (M : Multiset α) :
    M.stirlingPoly R ≠ 0 := by
  intro h0
  have hdeg := natDegree_stirlingPoly (R := R) M
  rw [h0, Polynomial.natDegree_zero] at hdeg
  by_cases hM : M = 0
  · simp [hM] at hdeg
  · have hpos : 1 ≤ M.toFinset.card := Finset.one_le_card.mpr (toFinset_nonempty.mpr hM)
    simp [hM] at hdeg
    omega

/-- Over any semiring `R`, the constant coefficient of `M.stirlingPoly R` vanishes. -/
theorem coeff_zero_stirlingPoly (R : Type*) [Semiring R] {α : Type*} [LinearOrder α]
    (M : Multiset α) :
    (M.stirlingPoly R).coeff 0 = 0 := by
  rw [stirlingPoly_def]
  change (Polynomial.lcoeff R 0) (∑ π ∈ M.stirlingPerms, Polynomial.X ^ π.stirlingDes) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  change (Polynomial.X ^ π.stirlingDes : R[X]).coeff 0 = 0
  rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (List.stirlingDes_pos π).ne]

end RealRoots

/-! ### Ultra-log-concavity, log-concavity, unimodality, and top-degree formula -/

section LogConcaveAndUnimodal

/-- The coefficients of `M.stirlingPoly ℝ` are ultra-log-concave of any order `d` at least
`(M.stirlingPoly ℝ).natDegree`. -/
theorem hasUltraLogConcaveCoeffsAt_stirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α)
    {d : ℕ} (hd : (M.stirlingPoly ℝ).natDegree ≤ d) :
    (M.stirlingPoly ℝ).HasUltraLogConcaveCoeffsAt d :=
  (isNonposRealRooted_stirlingPoly M).hasUltraLogConcaveCoeffsAt hd

/-- The coefficients of `M.stirlingPoly ℝ` are log-concave of any order `d` at least
`(M.stirlingPoly ℝ).natDegree`. -/
theorem hasLogConcaveCoeffsAt_stirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α)
    {d : ℕ} (hd : (M.stirlingPoly ℝ).natDegree ≤ d) :
    (M.stirlingPoly ℝ).HasLogConcaveCoeffsAt d :=
  (hasUltraLogConcaveCoeffsAt_stirlingPoly M hd).hasLogConcaveCoeffsAt

/-- The coefficient sequence `(coeff 0, …, coeff d)` of `M.stirlingPoly ℝ` is unimodal for every
`d ≥ (M.stirlingPoly ℝ).natDegree`. -/
theorem isUnimodalFin_stirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α)
    {d : ℕ} (hd : (M.stirlingPoly ℝ).natDegree ≤ d) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ (M.stirlingPoly ℝ).coeff i) :=
  (isNonposRealRooted_stirlingPoly M).isUnimodalFin hd

private lemma natDegree_stirlingPoly_nat_eq_real {α : Type*} [LinearOrder α] (M : Multiset α) :
    (M.stirlingPoly ℕ).natDegree = (M.stirlingPoly ℝ).natDegree := by
  rw [← map_stirlingPoly (Nat.castRingHom ℝ) M,
    Polynomial.natDegree_map_eq_of_injective Nat.cast_injective]

private lemma coeff_stirlingPoly_real_eq_natCast {α : Type*} [LinearOrder α] (M : Multiset α)
    (i : ℕ) :
    (M.stirlingPoly ℝ).coeff i = (((M.stirlingPoly ℕ).coeff i : ℕ) : ℝ) := by
  rw [← map_stirlingPoly (Nat.castRingHom ℝ) M, Polynomial.coeff_map]
  rfl

/-- Natural-number ultra-log-concavity of the Stirling polynomial `M.stirlingPoly ℕ` at any order
`d ≥ (M.stirlingPoly ℕ).natDegree`. -/
theorem hasUltraLogConcaveCoeffsAt_stirlingPoly_nat {α : Type*} [LinearOrder α] (M : Multiset α)
    {d : ℕ} (hd : (M.stirlingPoly ℕ).natDegree ≤ d) :
    (M.stirlingPoly ℕ).HasUltraLogConcaveCoeffsAt d := by
  have hdR : (M.stirlingPoly ℝ).natDegree ≤ d := by
    rwa [← natDegree_stirlingPoly_nat_eq_real]
  have hR := Polynomial.hasUltraLogConcaveCoeffsAt_iff.mp
    (hasUltraLogConcaveCoeffsAt_stirlingPoly M hdR)
  refine Polynomial.hasUltraLogConcaveCoeffsAt_iff.mpr
    ⟨Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hd),
      fun _ ↦ Nat.zero_le _, ?_, ?_⟩
  · refine hasNoInternalZerosFin_iff.mpr fun i j k hij hjk hi hk ↦ ?_
    have hiR : 0 < (M.stirlingPoly ℝ).coeff i.val := by
      rw [coeff_stirlingPoly_real_eq_natCast]; exact Nat.cast_pos.mpr hi
    have hkR : 0 < (M.stirlingPoly ℝ).coeff k.val := by
      rw [coeff_stirlingPoly_real_eq_natCast]; exact Nat.cast_pos.mpr hk
    have hjR := (hasNoInternalZerosFin_iff.mp hR.2.2.1) hij hjk hiR hkR
    rw [coeff_stirlingPoly_real_eq_natCast] at hjR
    exact Nat.cast_pos.mp hjR
  · refine isUltraLogConcaveFin_iff.mpr fun k hk ↦ ?_
    have hkR := (isUltraLogConcaveFin_iff.mp hR.2.2.2) k hk
    simp only [coeff_stirlingPoly_real_eq_natCast] at hkR
    exact_mod_cast hkR

/-- Natural-number log-concavity of the Stirling polynomial `M.stirlingPoly ℕ` at any order
`d ≥ (M.stirlingPoly ℕ).natDegree`. -/
theorem hasLogConcaveCoeffsAt_stirlingPoly_nat {α : Type*} [LinearOrder α] (M : Multiset α)
    {d : ℕ} (hd : (M.stirlingPoly ℕ).natDegree ≤ d) :
    (M.stirlingPoly ℕ).HasLogConcaveCoeffsAt d := by
  have hdR : (M.stirlingPoly ℝ).natDegree ≤ d := by
    rwa [← natDegree_stirlingPoly_nat_eq_real]
  have hR := Polynomial.hasLogConcaveCoeffsAt_iff.mp
    (hasLogConcaveCoeffsAt_stirlingPoly M hdR)
  refine Polynomial.hasLogConcaveCoeffsAt_iff.mpr
    ⟨Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hd),
      fun _ ↦ Nat.zero_le _, (hasUltraLogConcaveCoeffsAt_stirlingPoly_nat M hd).2.2.1, ?_⟩
  refine isLogConcaveFin_iff.mpr fun k hk ↦ ?_
  have hkR := (isLogConcaveFin_iff.mp hR.2.2.2) k hk
  simp only [coeff_stirlingPoly_real_eq_natCast] at hkR
  exact_mod_cast hkR

/-- Unimodality of the natural-number coefficient sequence `(coeff 0, …, coeff d)` of
`M.stirlingPoly ℕ` for every `d ≥ (M.stirlingPoly ℕ).natDegree`. -/
theorem isUnimodalFin_stirlingPoly_nat {α : Type*} [LinearOrder α] (M : Multiset α)
    {d : ℕ} (hd : (M.stirlingPoly ℕ).natDegree ≤ d) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ (M.stirlingPoly ℕ).coeff i) := by
  have hdR : (M.stirlingPoly ℝ).natDegree ≤ d := by
    rwa [← natDegree_stirlingPoly_nat_eq_real]
  obtain ⟨k, hk⟩ := isUnimodalFin_iff.mp (isUnimodalFin_stirlingPoly M hdR)
  refine isUnimodalFin_iff.mpr ⟨k, isModeOfFin_iff.mpr ⟨fun i j hij hjk ↦ ?_,
    fun i j hki hij ↦ ?_⟩⟩
  · have h := (isModeOfFin_iff.mp hk).1 i j hij hjk
    simp only [coeff_stirlingPoly_real_eq_natCast] at h
    exact Nat.cast_le.mp h
  · have h := (isModeOfFin_iff.mp hk).2 i j hki hij
    simp only [coeff_stirlingPoly_real_eq_natCast] at h
    exact Nat.cast_le.mp h

/-- For `1 ≤ c` and `1 ≤ n`, the coefficient of `X ^ n` in the Stirling polynomial of
`{1^c, 2, …, n}` equals `c ^ (n - 1)`. -/
theorem coeff_top_stirlingPoly_replicate_add_Icc {c n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) :
    ((Multiset.replicate c 1 + (Finset.Icc 2 n).val).stirlingPoly ℕ).coeff n = c ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 2 1 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.empty_val, add_zero, stirlingPoly_replicate, Polynomial.coeff_X_one,
      Nat.sub_self, pow_zero]
  | succ m hm ih =>
    set M : Multiset ℕ := Multiset.replicate c 1 + (Finset.Icc 2 m).val
    have hsplit : Multiset.replicate c 1 + (Finset.Icc 2 (m + 1)).val =
        M + Multiset.replicate 1 (m + 1) := by
      have hins : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp
      rw [hins, Finset.insert_val_of_notMem hnotmem, replicate_one, ← singleton_add,
        add_comm {(m + 1)}, ← add_assoc]
    have hM_ne : M ≠ 0 := by
      intro h0
      have hmem : 1 ∈ M := mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega, rfl⟩))
      rw [h0] at hmem
      exact notMem_zero 1 hmem
    have hM_lt : ∀ x ∈ M, x < m + 1 := by
      intro x hx
      rcases mem_add.mp hx with hx1 | hx2
      · rw [(mem_replicate.mp hx1).2]
        omega
      · have hxIcc := Finset.mem_Icc.mp (Finset.mem_val.mp hx2)
        omega
    have hM_card : M.card = c + (m - 1) := by
      rw [card_add, card_replicate]
      change c + (Finset.Icc 2 m).card = c + (m - 1)
      rw [Nat.card_Icc]
      omega
    have hM_fs : M.toFinset = Finset.Icc 1 m := by
      ext x
      simp only [M, mem_toFinset, mem_add, mem_replicate, Finset.mem_val, Finset.mem_Icc]
      constructor
      · rintro (⟨_, rfl⟩ | ⟨h2, hm'⟩) <;> omega
      · intro hx
        by_cases hx1 : x = 1
        · exact Or.inl ⟨by omega, hx1⟩
        · exact Or.inr ⟨by omega, hx.2⟩
    have hM_fs_card : M.toFinset.card = m := by
      rw [hM_fs, Nat.card_Icc]
      omega
    have hM_deg : (M.stirlingPoly ℤ).natDegree = m := by
      rw [natDegree_stirlingPoly, ite_eq_right_iff.mpr fun h ↦ absurd h hM_ne, hM_fs_card]
    apply Nat.cast_injective (R := ℤ)
    have hcoeff_lhs :
        (((M + Multiset.replicate 1 (m + 1)).stirlingPoly ℕ).coeff (m + 1) : ℤ) =
          ((M + Multiset.replicate 1 (m + 1)).stirlingPoly ℤ).coeff (m + 1) := by
      rw [← map_stirlingPoly (Nat.castRingHom ℤ), Polynomial.coeff_map]
      rfl
    have hcoeff_ih : (M.stirlingPoly ℤ).coeff m = ((c ^ (m - 1) : ℕ) : ℤ) := by
      rw [← map_stirlingPoly (Nat.castRingHom ℤ), Polynomial.coeff_map]
      change ((M.stirlingPoly ℕ).coeff m : ℤ) = _
      rw [ih]
    have hdiff : (M.card : ℤ) + 1 - (m : ℤ) = (c : ℤ) := by
      rw [hM_card, Nat.cast_add, Nat.cast_sub hm]
      ring
    have hpow : c ^ (m + 1 - 1) = c ^ (m - 1) * c := by
      rw [Nat.add_sub_cancel, ← pow_succ, Nat.sub_add_cancel hm]
    rw [hsplit, hcoeff_lhs, stirlingPoly_add_replicate_of_lt hM_ne hM_lt le_rfl,
      ← Polynomial.eulerianDerivStep_def, Polynomial.coeff_succ_eulerianDerivStep,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (M.stirlingPoly ℤ).natDegree < m + 1),
      mul_zero, zero_add, hdiff, hcoeff_ih, hpow]
    push_cast
    ring

end LogConcaveAndUnimodal

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete witness of Brenti's real-rootedness theorem on `{1, 1, 2, 2}`. -/
theorem isNonposRealRooted_stirlingPoly_pair_one_two :
    (({1, 1, 2, 2} : Multiset ℕ).stirlingPoly ℝ).IsNonposRealRooted :=
  isNonposRealRooted_stirlingPoly _

/-- Explicit root multiset of `({1, 1, 2, 2} : Multiset ℕ).stirlingPoly ℝ`:
`Q_{\{1,1,2,2\}}(X) = X + 2 X^2` has simple roots `0` and `-1/2`. -/
theorem roots_stirlingPoly_pair_one_two :
    (({1, 1, 2, 2} : Multiset ℕ).stirlingPoly ℝ).roots = {0, -(1 / 2 : ℝ)} := by
  have hpoly : ({1, 1, 2, 2} : Multiset ℕ).stirlingPoly ℝ =
      Polynomial.C (2 : ℝ) * Polynomial.X * (Polynomial.X - Polynomial.C (-(1 / 2 : ℝ))) := by
    rw [← map_stirlingPoly (Nat.castRingHom ℝ), stirlingPoly_pair_one_two]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat]
    have hhalf : Polynomial.C (2 : ℝ) * Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← Polynomial.C_mul]
      norm_num
    have hterm :
        Polynomial.C (2 : ℝ) * Polynomial.X * Polynomial.C (1 / 2 : ℝ) = Polynomial.X := by
      rw [mul_right_comm, hhalf, one_mul]
    rw [Polynomial.C_neg, mul_sub, mul_neg, sub_neg_eq_add,
      mul_assoc (Polynomial.C (2 : ℝ)) Polynomial.X, hterm, Polynomial.C_ofNat]
    ring
  have h2ne : (Polynomial.C (2 : ℝ) : ℝ[X]) ≠ 0 := Polynomial.C_ne_zero.mpr (by norm_num)
  have hXne : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hlinne : (Polynomial.X - Polynomial.C (-(1 / 2 : ℝ)) : ℝ[X]) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  rw [hpoly, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h2ne hXne) hlinne),
    Polynomial.roots_mul (mul_ne_zero h2ne hXne), Polynomial.roots_C, zero_add,
    Polynomial.roots_X, Polynomial.roots_X_sub_C, singleton_add]
  rfl

/-- Concrete witness of coefficient unimodality on `{1, 1, 2, 2}` over `ℕ`. -/
theorem isUnimodalFin_stirlingPoly_pair_one_two :
    IsUnimodalFin (fun i : Fin 3 ↦ (({1, 1, 2, 2} : Multiset ℕ).stirlingPoly ℕ).coeff i) := by
  refine isUnimodalFin_stirlingPoly_nat ({1, 1, 2, 2} : Multiset ℕ) ?_
  rw [stirlingPoly_pair_one_two]
  have hdeg : (Polynomial.X + 2 * Polynomial.X ^ 2 : ℕ[X]).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
  exact hdeg

/-- Boundary sharpness witness for `Multiset.natDegree_stirlingPoly`: on the empty multiset
`0 : Multiset ℕ`, `(0 : Multiset ℕ).stirlingPoly ℝ = X` has `natDegree = 1 ≠ 0`. -/
theorem natDegree_stirlingPoly_zero_ne_card :
    ((0 : Multiset ℕ).stirlingPoly ℝ).natDegree ≠ (0 : Multiset ℕ).toFinset.card := by
  rw [natDegree_stirlingPoly]
  simp

end Witnesses

end Multiset
