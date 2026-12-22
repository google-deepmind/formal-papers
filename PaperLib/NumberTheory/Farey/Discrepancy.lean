module

public import PaperLib.NumberTheory.Farey.MoebiusDilation
public import PaperLib.NumberTheory.Farey.Neighbors
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumberTheory.Farey.TotientAsymptotics

/-!
# Consecutive-Denominator Identities, Franel–Möbius Discrepancy, and Uniform Equidistribution

This module combines the consecutive-pair projection bijections and unimodular gap formulas of
`PaperLib.NumberTheory.Farey.Mediant` and `PaperLib.NumberTheory.Farey.Neighbors` with the
coprime floor-triangle Möbius inversion and fractional-part bounds of
`PaperLib.NumberTheory.Farey.MoebiusDilation` to establish three main pillars of the analytic
theory of Farey sequences $\mathcal{F}_N$:

- **Hall–Mikolás consecutive-denominator sum identities**: exact evaluation of
  $\sum_{(p, q) \in \mathcal{P}_N} f(p_{\mathrm{den}})$,
  $\sum_{(p, q) \in \mathcal{P}_N} f(q_{\mathrm{den}})$, and
  $\sum_{(p, q) \in \mathcal{P}_N} (f(p_{\mathrm{den}}) + f(q_{\mathrm{den}})) =
  2 \sum_{q=1}^N \varphi(q) f(q)$ in any additive commutative monoid, together with the rational
  identities $\sum_{(p, q) \in \mathcal{P}_N} \frac{1}{p_{\mathrm{den}} q_{\mathrm{den}}} = 1$
  (for $1 \le N$), $\sum_{(p, q) \in \mathcal{P}_N} (\frac{1}{p_{\mathrm{den}}} +
  \frac{1}{q_{\mathrm{den}}}) = 2 \sum_{q=1}^N \frac{\varphi(q)}{q}$, and
  $\sum_{(p, q) \in \mathcal{P}_N} (p_{\mathrm{den}} + q_{\mathrm{den}}) =
  2 \sum_{q=1}^N q \varphi(q)$.
- **Empirical Farey counting function and discrepancy**: `Rat.fareyCount`
  ($A_N(x) = \#\{r \in \mathcal{F}_N : 0 < r \le x\}$) and `Rat.fareyDiscrepancy`
  ($D_N(x) = A_N(x) - x A_N(1)$), with boundary values, monotonicity, totient summatory formulas,
  and concrete evaluations at order $N = 3$.
- **Franel–Möbius fractional-part formula and uniform Weyl equidistribution**: identification
  $A_N(x) = |\mathcal{T}_N^*(x)|$ for $x \le 1$, quotient and Möbius floor-sum identities, the
  Franel–Möbius representation $D_N(x) = -\sum_{d=1}^N \mu(d) \sum_{m=1}^{\lfloor N / d \rfloor}
  \{m x\}$ on $[0, 1]$, uniform harmonic ($N H_N$) and logarithmic ($N (\log N + 1)$) discrepancy
  bounds, uniform convergence $A_N(x) / A_N(1) \to x$ on $[0, 1]$, and Weyl equidistribution
  $\#\{r \in \mathcal{F}_N : a \le r \le b\} / |\mathcal{F}_N| \to b - a$ for every subinterval
  $[a, b] \subseteq [0, 1]$.

## Main declarations

- `Rat.sum_fareyConsecutivePairs_fst_den`, `Rat.sum_fareyConsecutivePairs_snd_den`,
  `Rat.sum_fareyConsecutivePairs_add_den`, `Rat.sum_fareyConsecutivePairs_add_den_mul`: general
  additive-monoid and semiring consecutive-denominator sum identities over
  `Rat.fareyConsecutivePairs N`.
- `Rat.sum_fareyConsecutivePairs_inv_mul_den`,
  `Rat.sum_fareyConsecutivePairs_inv_den_add_inv_den`,
  `Rat.sum_fareyConsecutivePairs_den_add_den`,
  `Rat.sum_fareyConsecutivePairs_cast_den_add_den`: rational and natural specializations of the
  Hall–Mikolás consecutive-denominator identities.
- `Rat.fareyCount`, `Rat.fareyCount_one`, `Rat.fareyCount_one_add_one`, `Rat.fareyDiscrepancy`:
  empirical Farey counting function $A_N(x)$ and discrepancy $D_N(x)$ with complete boundary,
  monotonicity, totient, and concrete witness APIs.
- `Rat.fareyCount_eq_card_coprimeFloorPairs`, `Rat.sum_Icc_fareyCount_div`,
  `Rat.intCast_fareyCount_eq_sum_moebius`, `Rat.fareyDiscrepancy_eq_neg_sum_moebius_fract`:
  coprime floor-triangle bridge and Franel–Möbius fractional-part discrepancy formula.
- `Rat.abs_fareyDiscrepancy_le_harmonic`, `Rat.abs_fareyDiscrepancy_le_log`: uniform harmonic and
  logarithmic discrepancy bounds on $[0, 1]$.
- `Rat.tendstoUniformlyOn_fareyCount_div`, `Rat.tendsto_fareyCount_div`,
  `Rat.card_fareyFinset_filter_Icc_add_fareyCount`, `Rat.tendsto_card_fareyFinset_filter_Icc_div`:
  uniform empirical distribution convergence on $[0, 1]$ and Weyl subinterval equidistribution.
-/

public section

open scoped Finset

namespace Rat

/-! ### Hall–Mikolás Consecutive-Denominator Identities -/

private lemma sum_fareyConsecutivePairs_fst {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℚ → M) :
    ∑ pq ∈ fareyConsecutivePairs N, g pq.1 = ∑ r ∈ fareyFinset N \ {1}, g r := by
  have huniv : ∑ pq : fareyConsecutivePairs N, g pq.val.1 =
      ∑ r : ↑(fareyFinset N \ {1}), g (r : ℚ) := by
    have hcomp := Equiv.sum_comp (fareyConsecutiveFstEquiv N)
      (fun r : ↑(fareyFinset N \ {1}) ↦ g (r : ℚ))
    simpa only [coe_fareyConsecutiveFstEquiv_apply] using hcomp
  rw [Finset.univ_eq_attach, Finset.univ_eq_attach] at huniv
  simpa only [Finset.sum_attach (fareyConsecutivePairs N) (fun pq : ℚ × ℚ ↦ g pq.1),
    Finset.sum_attach (fareyFinset N \ {1}) g] using huniv

private lemma sum_fareyConsecutivePairs_snd {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℚ → M) :
    ∑ pq ∈ fareyConsecutivePairs N, g pq.2 = ∑ r ∈ fareyFinset N \ {0}, g r := by
  have huniv : ∑ pq : fareyConsecutivePairs N, g pq.val.2 =
      ∑ r : ↑(fareyFinset N \ {0}), g (r : ℚ) := by
    have hcomp := Equiv.sum_comp (fareyConsecutiveSndEquiv N)
      (fun r : ↑(fareyFinset N \ {0}) ↦ g (r : ℚ))
    simpa only [coe_fareyConsecutiveSndEquiv_apply] using hcomp
  rw [Finset.univ_eq_attach, Finset.univ_eq_attach] at huniv
  simpa only [Finset.sum_attach (fareyConsecutivePairs N) (fun pq : ℚ × ℚ ↦ g pq.2),
    Finset.sum_attach (fareyFinset N \ {0}) g] using huniv

/-- First-component consecutive-denominator sum identity: for every additive commutative monoid `M`,
every `N : ℕ`, and every `f : ℕ → M`,
`∑ pq ∈ fareyConsecutivePairs N, f pq.1.den = ∑ q ∈ Finset.Icc 1 N, q.totient • f q`. -/
theorem sum_fareyConsecutivePairs_fst_den {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ pq ∈ fareyConsecutivePairs N, f pq.1.den =
      ∑ q ∈ Finset.Icc 1 N, q.totient • f q := by
  rw [sum_fareyConsecutivePairs_fst N (fun r : ℚ ↦ f r.den),
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 N) (g := fun r : ℚ ↦ r.den)
      (fun r hr ↦
        Finset.mem_Icc.mpr ⟨r.den_pos, (mem_fareyFinset.mp (Finset.mem_sdiff.mp hr).1).2⟩)]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  calc
    ∑ r ∈ (fareyFinset N \ {1}).filter (fun r ↦ r.den = q), f r.den
      = ∑ _r ∈ (fareyFinset N \ {1}).filter (fun r ↦ r.den = q), f q :=
        Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    _ = #((fareyFinset N \ {1}).filter fun r ↦ r.den = q) • f q := Finset.sum_const (f q)
    _ = q.totient • f q := by
        rw [card_fareyFinset_sdiff_one_filter_den_eq (Finset.mem_Icc.mp hq).2]

/-- Second-component consecutive-denominator sum identity: for every additive commutative monoid
`M`, every `N : ℕ`, and every `f : ℕ → M`,
`∑ pq ∈ fareyConsecutivePairs N, f pq.2.den = ∑ q ∈ Finset.Icc 1 N, q.totient • f q`. -/
theorem sum_fareyConsecutivePairs_snd_den {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ pq ∈ fareyConsecutivePairs N, f pq.2.den =
      ∑ q ∈ Finset.Icc 1 N, q.totient • f q := by
  rw [sum_fareyConsecutivePairs_snd N (fun r : ℚ ↦ f r.den),
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 N) (g := fun r : ℚ ↦ r.den)
      (fun r hr ↦
        Finset.mem_Icc.mpr ⟨r.den_pos, (mem_fareyFinset.mp (Finset.mem_sdiff.mp hr).1).2⟩)]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  calc
    ∑ r ∈ (fareyFinset N \ {0}).filter (fun r ↦ r.den = q), f r.den
      = ∑ _r ∈ (fareyFinset N \ {0}).filter (fun r ↦ r.den = q), f q :=
        Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    _ = #((fareyFinset N \ {0}).filter fun r ↦ r.den = q) • f q := Finset.sum_const (f q)
    _ = q.totient • f q := by
        rw [card_fareyFinset_sdiff_zero_filter_den_eq (Finset.mem_Icc.mp hq).2]

/-- Symmetric Hall–Mikolás consecutive-denominator sum identity: for every additive commutative
monoid `M`, every `N : ℕ`, and every `f : ℕ → M`,
`∑ pq ∈ fareyConsecutivePairs N, (f pq.1.den + f pq.2.den) = 2 • ∑ q ∈ Icc 1 N, q.totient • f q`.
-/
theorem sum_fareyConsecutivePairs_add_den {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ pq ∈ fareyConsecutivePairs N, (f pq.1.den + f pq.2.den) =
      2 • ∑ q ∈ Finset.Icc 1 N, q.totient • f q := by
  rw [Finset.sum_add_distrib, sum_fareyConsecutivePairs_fst_den,
    sum_fareyConsecutivePairs_snd_den, two_nsmul]

/-- Semiring specialization of `Rat.sum_fareyConsecutivePairs_add_den`: for every non-associative
semiring `R`, every `N : ℕ`, and every `f : ℕ → R`,
`∑ pq ∈ fareyConsecutivePairs N, (f pq.1.den + f pq.2.den) = 2 * ∑ q ∈ Icc 1 N, q.totient * f q`.
-/
theorem sum_fareyConsecutivePairs_add_den_mul {R : Type*} [NonAssocSemiring R] (N : ℕ)
    (f : ℕ → R) :
    ∑ pq ∈ fareyConsecutivePairs N, (f pq.1.den + f pq.2.den) =
      2 * ∑ q ∈ Finset.Icc 1 N, (q.totient : R) * f q := by
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using sum_fareyConsecutivePairs_add_den N f

/-- Telescoping Farey gap identity: for `1 ≤ N`, the reciprocals `1 / (p.den * q.den)` over all
consecutive pairs `(p, q) ∈ fareyConsecutivePairs N` sum to `1`. -/
theorem sum_fareyConsecutivePairs_inv_mul_den {N : ℕ} (hN : 1 ≤ N) :
    ∑ pq ∈ fareyConsecutivePairs N, (1 : ℚ) / ((pq.1.den : ℚ) * (pq.2.den : ℚ)) = 1 := by
  have hsub : ∑ pq ∈ fareyConsecutivePairs N, (1 : ℚ) / ((pq.1.den : ℚ) * (pq.2.den : ℚ)) =
      ∑ pq ∈ fareyConsecutivePairs N, (pq.2 - pq.1) :=
    Finset.sum_congr rfl fun pq hpq ↦
      (mem_fareyConsecutivePairs.mp hpq).areFareyNeighbors.sub_eq.symm
  rw [hsub, Finset.sum_sub_distrib,
    sum_fareyConsecutivePairs_snd N (fun r : ℚ ↦ r),
    sum_fareyConsecutivePairs_fst N (fun r : ℚ ↦ r)]
  have hs0 : fareyFinset N \ {0} = (fareyFinset N).erase 0 := (Finset.erase_eq _ _).symm
  have hs1 : fareyFinset N \ {1} = (fareyFinset N).erase 1 := (Finset.erase_eq _ _).symm
  rw [hs0, hs1]
  have h0 := Finset.sum_erase_add (fareyFinset N) (fun r : ℚ ↦ r) (zero_mem_fareyFinset hN)
  have h1 := Finset.sum_erase_add (fareyFinset N) (fun r : ℚ ↦ r) (one_mem_fareyFinset hN)
  linarith

/-- Symmetric reciprocal consecutive-denominator sum over `ℚ`: for every `N : ℕ`,
`∑ pq ∈ fareyConsecutivePairs N, (1 / pq.1.den + 1 / pq.2.den) = 2 * ∑ q ∈ Icc 1 N, q.totient / q`.
-/
theorem sum_fareyConsecutivePairs_inv_den_add_inv_den (N : ℕ) :
    ∑ pq ∈ fareyConsecutivePairs N, ((1 : ℚ) / (pq.1.den : ℚ) + (1 : ℚ) / (pq.2.den : ℚ)) =
      2 * ∑ q ∈ Finset.Icc 1 N, (q.totient : ℚ) / (q : ℚ) := by
  simpa only [mul_one_div] using
    sum_fareyConsecutivePairs_add_den_mul N (fun q : ℕ ↦ (1 : ℚ) / (q : ℚ))

/-- Symmetric linear consecutive-denominator sum in `ℕ`: for every `N : ℕ`,
`∑ pq ∈ fareyConsecutivePairs N, (pq.1.den + pq.2.den) = 2 * ∑ q ∈ Finset.Icc 1 N, q * q.totient`.
-/
theorem sum_fareyConsecutivePairs_den_add_den (N : ℕ) :
    ∑ pq ∈ fareyConsecutivePairs N, (pq.1.den + pq.2.den) =
      2 * ∑ q ∈ Finset.Icc 1 N, q * q.totient := by
  have h := sum_fareyConsecutivePairs_add_den_mul N (fun q : ℕ ↦ q)
  simp only [Nat.cast_id] at h
  rw [h]
  exact congrArg (2 * ·) (Finset.sum_congr rfl fun q _ ↦ mul_comm q.totient q)

/-- Symmetric linear consecutive-denominator sum over `ℚ`: for every `N : ℕ`,
`∑ pq ∈ fareyConsecutivePairs N, (pq.1.den + pq.2.den) = 2 * ∑ q ∈ Finset.Icc 1 N, q * q.totient`.
-/
theorem sum_fareyConsecutivePairs_cast_den_add_den (N : ℕ) :
    ∑ pq ∈ fareyConsecutivePairs N, ((pq.1.den : ℚ) + (pq.2.den : ℚ)) =
      2 * ∑ q ∈ Finset.Icc 1 N, (q : ℚ) * (q.totient : ℚ) := by
  exact_mod_cast sum_fareyConsecutivePairs_den_add_den N

/-! ### Empirical Farey Counting Function and Discrepancy -/

/-- The empirical Farey counting function $A_N(x) = \#\{r \in \mathcal{F}_N : 0 < r \le x\}$,
counting the strictly positive elements of `Rat.fareyFinset N` not exceeding `x : ℝ`. -/
noncomputable def fareyCount (N : ℕ) (x : ℝ) : ℕ :=
  #((fareyFinset N).filter fun r : ℚ ↦ 0 < r ∧ (r : ℝ) ≤ x)

/-- Explicit filtered-cardinality definition of `Rat.fareyCount`. -/
lemma fareyCount_def (N : ℕ) (x : ℝ) :
    fareyCount N x = #((fareyFinset N).filter fun r : ℚ ↦ 0 < r ∧ (r : ℝ) ≤ x) := by
  rfl

/-- At denominator bound `N = 0`, `Rat.fareyCount 0 x = 0` for every `x : ℝ`. -/
@[simp, grind =]
theorem fareyCount_zero_left (x : ℝ) : fareyCount 0 x = 0 := by
  simp [fareyCount_def]

/-- Whenever `x ≤ 0`, no strictly positive Farey fraction satisfies `(r : ℝ) ≤ x`, so
`Rat.fareyCount N x = 0`. -/
theorem fareyCount_of_nonpos (N : ℕ) {x : ℝ} (hx : x ≤ 0) : fareyCount N x = 0 := by
  rw [fareyCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ ⟨hr0, hrx⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr0
  linarith

/-- At cutoff `x = 0`, `Rat.fareyCount N 0 = 0` for every `N : ℕ`. -/
@[simp, grind =]
theorem fareyCount_zero_right (N : ℕ) : fareyCount N 0 = 0 :=
  fareyCount_of_nonpos N le_rfl

/-- Monotonicity of `Rat.fareyCount` in the denominator order `N`. -/
theorem fareyCount_mono_left {M N : ℕ} (hMN : M ≤ N) (x : ℝ) :
    fareyCount M x ≤ fareyCount N x :=
  Finset.card_le_card (Finset.filter_subset_filter _ (fareyFinset_mono hMN))

/-- Monotonicity of `Rat.fareyCount` in the real threshold `x`. -/
theorem fareyCount_mono_right (N : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    fareyCount N x ≤ fareyCount N y := by
  refine Finset.card_le_card fun r hr ↦ ?_
  rw [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, hr.2.1, hr.2.2.trans hxy⟩

/-- For every `N : ℕ` and every `x : ℝ` with `1 ≤ x`, `Rat.fareyCount N x` equals
`#(fareyFinset N \ {0})`. -/
theorem fareyCount_eq_card_fareyFinset_sdiff_zero (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    fareyCount N x = #(fareyFinset N \ {0}) := by
  rw [fareyCount_def]
  refine congrArg Finset.card ?_
  ext r
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton, mem_fareyFinset]
  constructor
  · rintro ⟨⟨⟨hr0, hr1⟩, hrN⟩, hr_pos, -⟩
    exact ⟨⟨⟨hr0, hr1⟩, hrN⟩, hr_pos.ne'⟩
  · rintro ⟨⟨⟨hr0, hr1⟩, hrN⟩, hr_ne0⟩
    have hr1R : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
    exact ⟨⟨⟨hr0, hr1⟩, hrN⟩, lt_of_le_of_ne hr0 (Ne.symm hr_ne0), hr1R.trans hx⟩

/-- Total positive Farey count: for every `N : ℕ`,
`Rat.fareyCount N 1 = ∑ q ∈ Finset.Icc 1 N, q.totient`. -/
theorem fareyCount_one (N : ℕ) : fareyCount N 1 = ∑ q ∈ Finset.Icc 1 N, q.totient := by
  rw [fareyCount_eq_card_fareyFinset_sdiff_zero N le_rfl, card_fareyFinset_sdiff_zero]

/-- For `1 ≤ N`, adjoining `0` to the positive Farey fractions gives
`Rat.fareyCount N 1 + 1 = #(fareyFinset N)`. -/
theorem fareyCount_one_add_one {N : ℕ} (hN : 1 ≤ N) :
    fareyCount N 1 + 1 = #(fareyFinset N) := by
  rw [fareyCount_one, card_fareyFinset hN, add_comm]

/-- Linear lower bound `N ≤ Rat.fareyCount N 1` valid for all `N : ℕ`. -/
theorem le_fareyCount_one (N : ℕ) : N ≤ fareyCount N 1 := by
  rw [fareyCount_one]
  calc
    N = ∑ _q ∈ Finset.Icc 1 N, 1 := by simp [Nat.card_Icc]
    _ ≤ ∑ q ∈ Finset.Icc 1 N, q.totient :=
      Finset.sum_le_sum fun q hq ↦ Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1

/-- The empirical Farey discrepancy $D_N(x) = A_N(x) - x A_N(1)$, measuring the deviation of
`Rat.fareyCount N x` from the linear uniform main term `x * fareyCount N 1`. -/
noncomputable def fareyDiscrepancy (N : ℕ) (x : ℝ) : ℝ :=
  (fareyCount N x : ℝ) - x * (fareyCount N 1 : ℝ)

/-- Explicit algebraic definition of `Rat.fareyDiscrepancy`. -/
lemma fareyDiscrepancy_def (N : ℕ) (x : ℝ) :
    fareyDiscrepancy N x = (fareyCount N x : ℝ) - x * (fareyCount N 1 : ℝ) := by
  rfl

/-- At denominator bound `N = 0`, `Rat.fareyDiscrepancy 0 x = 0` for every `x : ℝ`. -/
@[simp, grind =]
theorem fareyDiscrepancy_zero_left (x : ℝ) : fareyDiscrepancy 0 x = 0 := by
  simp [fareyDiscrepancy_def]

/-- At cutoff `x = 0`, `Rat.fareyDiscrepancy N 0 = 0` for every `N : ℕ`. -/
@[simp, grind =]
theorem fareyDiscrepancy_zero_right (N : ℕ) : fareyDiscrepancy N 0 = 0 := by
  simp [fareyDiscrepancy_def]

/-- At the right endpoint `x = 1`, `Rat.fareyDiscrepancy N 1 = 0` for every `N : ℕ`. -/
@[simp, grind =]
theorem fareyDiscrepancy_one (N : ℕ) : fareyDiscrepancy N 1 = 0 := by
  simp [fareyDiscrepancy_def]

/-- Concrete evaluation at `N = 3`, `x = 1`: `Rat.fareyCount 3 1 = 4`. -/
theorem fareyCount_three_one : fareyCount 3 1 = 4 := by
  rw [fareyCount_one]
  decide

/-- Concrete non-vacuity evaluation at `N = 3`, `x = 1 / 2`: `Rat.fareyCount 3 (1 / 2) = 2`
(counting `1 / 3` and `1 / 2`). -/
theorem fareyCount_three_one_half : fareyCount 3 (1 / 2) = 2 := by
  have hfilter :
      ((fareyFinset 3).filter fun r : ℚ ↦ 0 < r ∧ (r : ℝ) ≤ 1 / 2) = {1 / 3, 1 / 2} := by
    ext r
    simp only [Finset.mem_filter, fareyFinset_three, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;> revert h <;> norm_num
    · rintro (rfl | rfl) <;> norm_num
  rw [fareyCount_def, hfilter]
  norm_num

/-- Concrete evaluation at `N = 3`, `x = 1 / 3`: `Rat.fareyCount 3 (1 / 3) = 1`. -/
theorem fareyCount_three_one_third : fareyCount 3 (1 / 3) = 1 := by
  have hfilter : ((fareyFinset 3).filter fun r : ℚ ↦ 0 < r ∧ (r : ℝ) ≤ 1 / 3) = {1 / 3} := by
    ext r
    simp only [Finset.mem_filter, fareyFinset_three, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;> revert h <;> norm_num
    · rintro rfl
      norm_num
  rw [fareyCount_def, hfilter]
  norm_num

/-- Symmetry zero witness: at the midpoint `x = 1 / 2`, `Rat.fareyDiscrepancy 3 (1 / 2) = 0`. -/
theorem fareyDiscrepancy_three_one_half : fareyDiscrepancy 3 (1 / 2) = 0 := by
  rw [fareyDiscrepancy_def, fareyCount_three_one_half, fareyCount_three_one]
  norm_num

/-- Concrete non-zero evaluation: `Rat.fareyDiscrepancy 3 (1 / 3) = -(1 / 3)`. -/
theorem fareyDiscrepancy_three_one_third : fareyDiscrepancy 3 (1 / 3) = -(1 / 3) := by
  rw [fareyDiscrepancy_def, fareyCount_three_one_third, fareyCount_three_one]
  norm_num

/-- Non-triviality witness: `Rat.fareyDiscrepancy` does not vanish identically on `[0, 1]`. -/
theorem fareyDiscrepancy_three_one_third_ne_zero : fareyDiscrepancy 3 (1 / 3) ≠ 0 := by
  rw [fareyDiscrepancy_three_one_third]
  norm_num

/-! ### Franel–Möbius Discrepancy Formula and Uniform Weyl Equidistribution -/

/-- Exact identification between the empirical Farey counting function and the coprime floor
triangle: for every `N : ℕ` and every `x ≤ 1`,
`Rat.fareyCount N x = #(Nat.coprimeFloorPairs N x)`. -/
theorem fareyCount_eq_card_coprimeFloorPairs (N : ℕ) {x : ℝ} (hx1 : x ≤ 1) :
    fareyCount N x = #(Nat.coprimeFloorPairs N x) := by
  rw [fareyCount_def]
  refine Finset.card_bij (fun (r : ℚ) _ ↦ (r.num.natAbs, r.den))
    (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun ⟨a, q⟩ hp ↦ ?_)
  · rw [Finset.mem_filter, mem_fareyFinset] at hr
    rcases hr with ⟨⟨-, hrN⟩, hr_pos, hrx⟩
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
    have ha_pos : 1 ≤ r.num.natAbs := by omega
    have hden_posR : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
    have ha_eq : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
      rw [← Int.cast_natCast]
      exact congrArg Int.cast (Int.natAbs_of_nonneg hnum_pos.le)
    have hr_eq : (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
      conv_lhs => rw [← r.num_div_den]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, ha_eq]
    have ha_le : (r.num.natAbs : ℝ) ≤ (r.den : ℝ) * x := by
      rw [hr_eq, div_le_iff₀ hden_posR] at hrx
      linarith
    exact Nat.mem_coprimeFloorPairs.mpr ⟨⟨r.den_pos, hrN, ha_pos, Nat.le_floor ha_le⟩, r.reduced⟩
  · rw [Finset.mem_filter] at hr₁ hr₂
    rcases Prod.mk.inj heq with ⟨hnum_abs, hden⟩
    have hnum₁ : 0 ≤ r₁.num := Rat.num_nonneg.mpr hr₁.2.1.le
    have hnum₂ : 0 ≤ r₂.num := Rat.num_nonneg.mpr hr₂.2.1.le
    have hnum : r₁.num = r₂.num := by omega
    rw [← r₁.num_div_den, ← r₂.num_div_den, hnum, hden]
  · rw [Nat.mem_coprimeFloorPairs] at hp
    rcases hp with ⟨⟨hq1, hqN, ha1, haq⟩, hcop⟩
    have hqx_pos : 0 < (q : ℝ) * x :=
      Nat.pos_of_floor_pos (lt_of_lt_of_le Nat.zero_lt_one (ha1.trans haq))
    have ha_le_qx : (a : ℝ) ≤ (q : ℝ) * x :=
      (Nat.cast_le.mpr haq).trans (Nat.floor_le hqx_pos.le)
    set r : ℚ := (a : ℚ) / (q : ℚ)
    have hq_posZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq1
    have hcopZ : IsCoprime (a : ℤ) (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hcop
    have hr_num : r.num = (a : ℤ) := by
      simpa only [Int.cast_natCast] using num_div_eq_of_isCoprime hq_posZ hcopZ
    have hr_den : r.den = q := by
      apply Int.ofNat_inj.mp
      simpa only [Int.cast_natCast] using den_div_eq_of_isCoprime hq_posZ hcopZ
    have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr ha1) (Nat.cast_pos.mpr hq1)
    have hrx : (r : ℝ) ≤ x := by
      have hrR : (r : ℝ) = (a : ℝ) / (q : ℝ) := by
        simp [r]
      rw [hrR, div_le_iff₀ (Nat.cast_pos.mpr hq1)]
      linarith
    have hr1 : r ≤ 1 := by
      have hr1R : (r : ℝ) ≤ (1 : ℝ) := hrx.trans hx1
      exact_mod_cast hr1R
    refine ⟨r, Finset.mem_filter.mpr ⟨mem_fareyFinset.mpr ⟨⟨hr_pos.le, hr1⟩, hr_den.trans_le hqN⟩,
      hr_pos, hrx⟩, ?_⟩
    rw [hr_num, Int.natAbs_natCast, hr_den]

/-- Quotient stratification of `Rat.fareyCount`: for every `N : ℕ` and every `x ≤ 1`,
`∑ d ∈ Finset.Icc 1 N, fareyCount (N / d) x = ∑ q ∈ Finset.Icc 1 N, ⌊(q : ℝ) * x⌋₊`. -/
theorem sum_Icc_fareyCount_div (N : ℕ) {x : ℝ} (hx1 : x ≤ 1) :
    ∑ d ∈ Finset.Icc 1 N, fareyCount (N / d) x = ∑ q ∈ Finset.Icc 1 N, ⌊(q : ℝ) * x⌋₊ := by
  simp_rw [fareyCount_eq_card_coprimeFloorPairs _ hx1]
  exact Nat.sum_Icc_card_coprimeFloorPairs N x

/-- Möbius floor-sum formula for `Rat.fareyCount`: for every `N : ℕ` and every `x ≤ 1`,
`(fareyCount N x : ℤ) = ∑ d ∈ Finset.Icc 1 N, μ(d) * ∑ m ∈ Finset.Icc 1 (N / d), ⌊m * x⌋₊`. -/
theorem intCast_fareyCount_eq_sum_moebius (N : ℕ) {x : ℝ} (hx1 : x ≤ 1) :
    (fareyCount N x : ℤ) =
      ∑ d ∈ Finset.Icc 1 N,
        ArithmeticFunction.moebius d * ∑ m ∈ Finset.Icc 1 (N / d), (⌊(m : ℝ) * x⌋₊ : ℤ) := by
  rw [fareyCount_eq_card_coprimeFloorPairs N hx1]
  exact Nat.intCast_card_coprimeFloorPairs N x

/-- Franel–Möbius fractional-part formula for the empirical Farey discrepancy: for every `N : ℕ`
and every `x ∈ [0, 1]`,
`fareyDiscrepancy N x = - ∑ d ∈ Icc 1 N, μ(d) * ∑ m ∈ Icc 1 (N / d), Int.fract (m * x)`. -/
theorem fareyDiscrepancy_eq_neg_sum_moebius_fract (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    fareyDiscrepancy N x =
      - ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) *
          ∑ m ∈ Finset.Icc 1 (N / d), Int.fract ((m : ℝ) * x) := by
  rw [fareyDiscrepancy_def, fareyCount_eq_card_coprimeFloorPairs N hx1,
    fareyCount_eq_card_coprimeFloorPairs N le_rfl]
  exact Nat.card_coprimeFloorPairs_sub_mul_one N hx0

/-- Uniform harmonic bound on the Farey discrepancy: for every `N : ℕ` and every `x ∈ [0, 1]`,
`|fareyDiscrepancy N x| ≤ N * harmonic N`. -/
theorem abs_fareyDiscrepancy_le_harmonic (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |fareyDiscrepancy N x| ≤ (N : ℝ) * (harmonic N : ℝ) := by
  rw [fareyDiscrepancy_def, fareyCount_eq_card_coprimeFloorPairs N hx1,
    fareyCount_eq_card_coprimeFloorPairs N le_rfl]
  exact Nat.abs_card_coprimeFloorPairs_sub_mul_one_le_harmonic N hx0

/-- Uniform logarithmic bound on the Farey discrepancy: for `1 ≤ N` and every `x ∈ [0, 1]`,
`|fareyDiscrepancy N x| ≤ N * (Real.log N + 1)`. -/
theorem abs_fareyDiscrepancy_le_log {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |fareyDiscrepancy N x| ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  rw [fareyDiscrepancy_def, fareyCount_eq_card_coprimeFloorPairs N hx1,
    fareyCount_eq_card_coprimeFloorPairs N le_rfl]
  exact Nat.abs_card_coprimeFloorPairs_sub_mul_one_le_log hN hx0

/-- Asymptotic quadratic growth of `Rat.fareyCount N 1`:
`(fareyCount N 1 : ℝ) / N^2 → 3 / π^2` as `N → ∞`. -/
theorem tendsto_fareyCount_one_div_sq :
    Filter.Tendsto (fun N : ℕ ↦ (fareyCount N 1 : ℝ) / (N : ℝ) ^ 2)
      Filter.atTop (nhds (3 / Real.pi ^ 2)) := by
  have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv_sq : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    simpa [sq, div_mul_div_comm] using hinv.mul hinv
  have hdiff : Filter.Tendsto
      (fun N : ℕ ↦ (#(fareyFinset N) : ℝ) / (N : ℝ) ^ 2 - 1 / (N : ℝ) ^ 2)
      Filter.atTop (nhds (3 / Real.pi ^ 2)) := by
    simpa using tendsto_card_fareyFinset_div_sq.sub hinv_sq
  refine hdiff.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [← fareyCount_one_add_one hN, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_right]

/-- Uniform convergence of the normalized empirical Farey distribution function
`x ↦ fareyCount N x / fareyCount N 1` to the identity on `[0, 1]` as `N → ∞`. -/
theorem tendstoUniformlyOn_fareyCount_div :
    TendstoUniformlyOn (fun (N : ℕ) (x : ℝ) ↦ (fareyCount N x : ℝ) / (fareyCount N 1 : ℝ))
      id Filter.atTop (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hnum : Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ) + 1) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := (hlog.comp tendsto_natCast_atTop_atTop).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [add_div] using h1
  have hlim_ne : (3 : ℝ) / Real.pi ^ 2 ≠ 0 :=
    div_ne_zero three_ne_zero (pow_ne_zero 2 Real.pi_pos.ne')
  have hratio : Filter.Tendsto
      (fun N : ℕ ↦ ((Real.log (N : ℝ) + 1) / (N : ℝ)) / ((fareyCount N 1 : ℝ) / (N : ℝ) ^ 2))
      Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using
      hnum.mul (tendsto_fareyCount_one_div_sq.inv₀ hlim_ne)
  intro ε hε
  filter_upwards [hratio.eventually (gt_mem_nhds hε), Filter.eventually_ge_atTop 1] with
    N hN_lt hN x hx
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hA_pos : (0 : ℝ) < (fareyCount N 1 : ℝ) :=
    Nat.cast_pos.mpr (hN.trans (le_fareyCount_one N))
  rw [Real.dist_eq, id_eq, abs_sub_comm]
  have hdiff : (fareyCount N x : ℝ) / (fareyCount N 1 : ℝ) - x =
      fareyDiscrepancy N x / (fareyCount N 1 : ℝ) := by
    rw [fareyDiscrepancy_def]
    field_simp [hA_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hA_pos]
  have hbound : |fareyDiscrepancy N x| / (fareyCount N 1 : ℝ) ≤
      ((N : ℝ) * (Real.log (N : ℝ) + 1)) / (fareyCount N 1 : ℝ) :=
    div_le_div_of_nonneg_right (abs_fareyDiscrepancy_le_log hN hx.1 hx.2) hA_pos.le
  have hsimp : ((N : ℝ) * (Real.log (N : ℝ) + 1)) / (fareyCount N 1 : ℝ) =
      ((Real.log (N : ℝ) + 1) / (N : ℝ)) / ((fareyCount N 1 : ℝ) / (N : ℝ) ^ 2) := by
    field_simp [hN_pos.ne', hA_pos.ne']
  exact (hbound.trans_eq hsimp).trans_lt hN_lt

/-- Pointwise convergence of the normalized empirical Farey distribution on `[0, 1]`: for every
`x ∈ [0, 1]`, `fareyCount N x / fareyCount N 1 → x` as `N → ∞`. -/
theorem tendsto_fareyCount_div {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Filter.Tendsto (fun N : ℕ ↦ (fareyCount N x : ℝ) / (fareyCount N 1 : ℝ))
      Filter.atTop (nhds x) :=
  tendstoUniformlyOn_fareyCount_div.tendsto_at ⟨hx0, hx1⟩

/-- Exact subinterval counting identity: for every `N : ℕ` and `0 ≤ a ≤ b`,
`#((fareyFinset N).filter (a ≤ · ≤ b)) + fareyCount N a` equals
`fareyCount N b + #((fareyFinset N).filter (· = a))`. -/
theorem card_fareyFinset_filter_Icc_add_fareyCount (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    #((fareyFinset N).filter fun r : ℚ ↦ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b) + fareyCount N a =
      fareyCount N b + #((fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = a) := by
  rw [fareyCount_def, fareyCount_def]
  have hunion :
      ((fareyFinset N).filter fun r : ℚ ↦ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b) ∪
          ((fareyFinset N).filter fun r : ℚ ↦ 0 < r ∧ (r : ℝ) ≤ a) =
        ((fareyFinset N).filter fun r : ℚ ↦ 0 < r ∧ (r : ℝ) ≤ b) ∪
          ((fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = a) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hr, har, hrb⟩ | ⟨hr, hr0, hra⟩)
      · rcases har.eq_or_lt with heq | hlt
        · exact Or.inr ⟨hr, heq.symm⟩
        · have hr_pos : 0 < r := Rat.cast_pos (K := ℝ).mp (ha.trans_lt hlt)
          exact Or.inl ⟨hr, hr_pos, hrb⟩
      · exact Or.inl ⟨hr, hr0, hra.trans hab⟩
    · rintro (⟨hr, hr0, hrb⟩ | ⟨hr, heq⟩)
      · rcases le_or_gt (r : ℝ) a with hra | har
        · exact Or.inr ⟨hr, hr0, hra⟩
        · exact Or.inl ⟨hr, har.le, hrb⟩
      · exact Or.inl ⟨hr, heq.ge, heq.trans_le hab⟩
  have hinter :
      ((fareyFinset N).filter fun r : ℚ ↦ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b) ∩
          ((fareyFinset N).filter fun r : ℚ ↦ 0 < r ∧ (r : ℝ) ≤ a) =
        ((fareyFinset N).filter fun r : ℚ ↦ 0 < r ∧ (r : ℝ) ≤ b) ∩
          ((fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = a) := by
    ext r
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hr, har, -⟩, ⟨-, hr0, hra⟩⟩
      have heq : (r : ℝ) = a := le_antisymm hra har
      exact ⟨⟨hr, hr0, heq.trans_le hab⟩, ⟨hr, heq⟩⟩
    · rintro ⟨⟨hr, hr0, hrb⟩, ⟨-, heq⟩⟩
      exact ⟨⟨hr, heq.ge, hrb⟩, ⟨hr, hr0, heq.le⟩⟩
  rw [← Finset.card_union_add_card_inter, hunion, hinter, Finset.card_union_add_card_inter]

/-- Weyl subinterval equidistribution of Farey fractions: for every closed subinterval
`[a, b] ⊆ [0, 1]` (`0 ≤ a ≤ b ≤ 1`), the proportion of elements of `Rat.fareyFinset N` in `[a, b]`
converges to `b - a` as `N → ∞`. -/
theorem tendsto_card_fareyFinset_filter_Icc_div {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (#((fareyFinset N).filter fun r : ℚ ↦ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b) : ℝ) /
          (#(fareyFinset N) : ℝ))
      Filter.atTop (nhds (b - a)) := by
  have hinvN : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv_card : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (#(fareyFinset N) : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hinvN
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hle : (N : ℝ) ≤ (#(fareyFinset N) : ℝ) := by
      rw [← fareyCount_one_add_one hN, Nat.cast_add]
      linarith [show (N : ℝ) ≤ (fareyCount N 1 : ℝ) from Nat.cast_le.mpr (le_fareyCount_one N)]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hN) hle
  have hpt : Filter.Tendsto
      (fun N : ℕ ↦
        (#((fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = a) : ℝ) / (#(fareyFinset N) : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hinv_card
    filter_upwards with N
    have hcard_le : #((fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = a) ≤ 1 :=
      Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦
        Rat.cast_injective ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
  have hscale : Filter.Tendsto
      (fun N : ℕ ↦ (1 : ℝ) - 1 / (#(fareyFinset N) : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv_card
  have hdiff : Filter.Tendsto
      (fun N : ℕ ↦
        (fareyCount N b : ℝ) / (fareyCount N 1 : ℝ) -
          (fareyCount N a : ℝ) / (fareyCount N 1 : ℝ))
      Filter.atTop (nhds (b - a)) :=
    (tendsto_fareyCount_div (ha.trans hab) hb).sub (tendsto_fareyCount_div ha (hab.trans hb))
  have hcomb : Filter.Tendsto
      (fun N : ℕ ↦
        ((1 : ℝ) - 1 / (#(fareyFinset N) : ℝ)) *
          ((fareyCount N b : ℝ) / (fareyCount N 1 : ℝ) -
            (fareyCount N a : ℝ) / (fareyCount N 1 : ℝ)) +
          (#((fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = a) : ℝ) / (#(fareyFinset N) : ℝ))
      Filter.atTop (nhds (b - a)) := by
    simpa using (hscale.mul hdiff).add hpt
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hA_pos : (0 : ℝ) < (fareyCount N 1 : ℝ) :=
    Nat.cast_pos.mpr (hN.trans (le_fareyCount_one N))
  have hF_eq : (#(fareyFinset N) : ℝ) = (fareyCount N 1 : ℝ) + 1 := by
    exact_mod_cast (fareyCount_one_add_one hN).symm
  have haddR :
      (#((fareyFinset N).filter fun r : ℚ ↦ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b) : ℝ) +
          (fareyCount N a : ℝ) =
        (fareyCount N b : ℝ) + (#((fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = a) : ℝ) := by
    exact_mod_cast card_fareyFinset_filter_Icc_add_fareyCount N ha hab
  have hsubR :
      (#((fareyFinset N).filter fun r : ℚ ↦ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b) : ℝ) =
        (fareyCount N b : ℝ) - (fareyCount N a : ℝ) +
          (#((fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = a) : ℝ) := by
    linarith
  rw [hsubR, hF_eq]
  field_simp [hA_pos.ne', (by linarith : (fareyCount N 1 : ℝ) + 1 ≠ 0)]
  ring

end Rat
