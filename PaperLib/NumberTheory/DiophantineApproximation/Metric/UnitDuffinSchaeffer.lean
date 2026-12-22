module

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.DuffinSchaeffer
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Covering.LiminfLimsup
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.WellApproximable

/-!
# Unit-Interval Coprime Approximation, Gallagher's Zero–One Law, and Classical Duffin–Schaeffer

This module introduces the unit-interval coprime $\psi$-approximable set
$\mathcal{S}^{\mathrm{cop}}(\psi) \subseteq [0, 1]$, proves its exact equivalence with the
restricted $\limsup$ set $\mathcal{W}^{\mathrm{cop}}(q \mapsto q\,\psi(q)) \cap [0, 1]$, proves
Gallagher's zero–one law for `DiophantineApproximation.coprimeUnitApproxSet`, proves the
classical 1941 Duffin–Schaeffer divergence theorem under the partial-sum totient ratio condition
in Lean with standard axioms, and establishes unconditional base cases and hypothesis-sharpness
counterexamples on $[0, 1]$:

- **Unit-interval coprime approximation and convergent half**
  (`DiophantineApproximation.coprimeUnitApproxSet`,
  `DiophantineApproximation.coprimeUnitApproxSet_eq_coprimeApproximableSet_mul_inter_Icc`,
  `DiophantineApproximation.summable_totient_mul_div_iff`,
  `DiophantineApproximation.volume_coprimeUnitApproxSet_eq_zero_of_summable`): exact identification
  of infinitely many coprime rational approximations $(p, q) \in \mathbb{N}^2$ on $[0, 1]$ with
  $\mathcal{W}^{\mathrm{cop}}(q \mapsto q\,\psi(q)) \cap [0, 1]$, totient-series rescaling, and
  the convergent Lebesgue-null half on $[0, 1]$.
- **Gallagher's zero–one law and classical 1941 Duffin–Schaeffer theorem**
  (`DiophantineApproximation.volume_coprimeUnitApproxSet_eq_zero_or_one_of_tendsto_zero`,
  `DiophantineApproximation.volume_coprimeUnitApproxSet_eq_one_of_duffinSchaefferCondition`,
  `DiophantineApproximation.volume_coprimeUnitApproxSet_dichotomy_of_duffinSchaefferCondition`):
  every $\mathcal{S}^{\mathrm{cop}}(\psi)$ with $\psi(q) \to 0$ has Lebesgue measure $0$ or $1$,
  and if $\sum_q \varphi(q)\,\psi(q) = \infty$ together with $\exists c > 0,\ \exists^\infty N,\
  c \sum_{q=1}^N q\,\psi(q) \le \sum_{q=1}^N \varphi(q)\,\psi(q)$, then
  $\mathrm{vol}\bigl(\mathcal{S}^{\mathrm{cop}}(\psi)\bigr) = 1$.
- **Base case and hypothesis-sharpness counterexamples**
  (`DiophantineApproximation.coprimeUnitApproxSet_inv_eq_Icc`,
  `DiophantineApproximation.volume_coprimeUnitApproxSet_inv_eq_one`,
  `DiophantineApproximation.exists_nonneg_not_summable_mul_volume_coprimeUnitApproxSet_eq_zero`,
  `DiophantineApproximation.coprimeUnitApproxSet_neg_inv_eq_empty`,
  `DiophantineApproximation.not_summable_totient_mul_neg_inv`): unconditional full measure at
  $\psi(q) = q^{-1}$, necessity of the Euler totient weight $\varphi(q)$, and necessity of
  nonnegativity $\psi(q) \ge 0$.

## Main declarations

- `DiophantineApproximation.coprimeUnitApproxSet`,
  `DiophantineApproximation.coprimeUnitApproxSet_def`,
  `DiophantineApproximation.mem_coprimeUnitApproxSet`,
  `DiophantineApproximation.coprimeUnitApproxSet_mono`: unit-interval coprime $\psi$-approximable
  set and basic API.
- `DiophantineApproximation.coprimeUnitApproxSet_eq_coprimeApproximableSet_mul_inter_Icc`,
  `DiophantineApproximation.summable_totient_mul_div_iff`,
  `DiophantineApproximation.volume_coprimeUnitApproxSet_eq_zero_of_summable`: bridge to
  `TauCeti.coprimeApproximableSet`, totient-series equivalence, and convergent unit-interval half.
- `DiophantineApproximation.volume_coprimeUnitApproxSet_eq_zero_or_one_of_tendsto_zero`,
  `DiophantineApproximation.volume_coprimeUnitApproxSet_eq_one_of_duffinSchaefferCondition`,
  `DiophantineApproximation.volume_coprimeUnitApproxSet_dichotomy_of_duffinSchaefferCondition`:
  Gallagher's zero–one law, 1941 Duffin–Schaeffer divergence theorem, and dichotomy under the
  classical partial-sum totient ratio condition.
- `DiophantineApproximation.coprimeUnitApproxSet_inv_eq_Icc`,
  `DiophantineApproximation.volume_coprimeUnitApproxSet_inv_eq_one`,
  `DiophantineApproximation.exists_nonneg_not_summable_mul_volume_coprimeUnitApproxSet_eq_zero`,
  `DiophantineApproximation.coprimeUnitApproxSet_neg_inv_eq_empty`,
  `DiophantineApproximation.not_summable_totient_mul_neg_inv`: base case and hypothesis-sharpness
  witnesses.

## Source correspondence

- Duffin, R. J. and Schaeffer, A. C. (1941), *Khintchine's problem in metric Diophantine
  approximation*, Duke Math. J. 8, 243–255; Gallagher, P. X. (1961), *Approximation by reduced
  fractions*, J. Math. Soc. Japan 13, 342–345.

## References

* Valeria Banica, Daniel Eceizabarrena, Andrea R. Nahmod, Luis Vega, *Multifractality and
  intermittency in the limit evolution of polygonal vortex filaments*, arXiv:2309.08114 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace DiophantineApproximation

/-! ### Canonical Unit-Interval Coprime Approximation Set -/

section UnitApproxSet

/-- The unit-interval coprime $\psi$-approximable set
$\mathcal{S}^{\mathrm{cop}}(\psi) \subseteq [0, 1]$, consisting of real numbers $x \in [0, 1]$
admitting infinitely many coprime nonnegative integer pairs $(p, q) \in \mathbb{N}^2$ with
$q > 0$, $\gcd(p, q) = 1$, and $|x - p / q| \le \psi(q)$. -/
def coprimeUnitApproxSet (ψ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Set.Icc 0 1 |
    {pq : ℕ × ℕ | 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
      |x - (pq.1 : ℝ) / pq.2| ≤ ψ pq.2}.Infinite}

/-- Explicit set-builder formula for `DiophantineApproximation.coprimeUnitApproxSet`. -/
theorem coprimeUnitApproxSet_def (ψ : ℕ → ℝ) :
    coprimeUnitApproxSet ψ =
      {x : ℝ | x ∈ Set.Icc 0 1 ∧
        {pq : ℕ × ℕ | 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
          |x - (pq.1 : ℝ) / pq.2| ≤ ψ pq.2}.Infinite} :=
  rfl

/-- Membership characterization for `DiophantineApproximation.coprimeUnitApproxSet ψ`. -/
@[simp, grind =]
theorem mem_coprimeUnitApproxSet {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ coprimeUnitApproxSet ψ ↔
      x ∈ Set.Icc 0 1 ∧
        {pq : ℕ × ℕ | 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
          |x - (pq.1 : ℝ) / pq.2| ≤ ψ pq.2}.Infinite :=
  Iff.rfl

/-- Pointwise monotonicity of `DiophantineApproximation.coprimeUnitApproxSet` on `1 ≤ q`. -/
theorem coprimeUnitApproxSet_mono {ψ₁ ψ₂ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → ψ₁ q ≤ ψ₂ q) :
    coprimeUnitApproxSet ψ₁ ⊆ coprimeUnitApproxSet ψ₂ := by
  intro x hx
  rw [mem_coprimeUnitApproxSet] at hx ⊢
  refine ⟨hx.1, hx.2.mono ?_⟩
  rintro _ ⟨hq, hcop, hdist⟩
  exact ⟨hq, hcop, hdist.trans (hψ _ hq)⟩

private lemma finite_coprime_num_fiber (ψ : ℕ → ℝ) (x : ℝ) (q : ℕ) :
    {p : ℕ | 0 < q ∧ Nat.Coprime p q ∧ |x - (p : ℝ) / (q : ℝ)| ≤ ψ q}.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((q : ℝ) * (|x| + |ψ q|))
  refine (Set.finite_Iic M).subset fun p ⟨hq, _, hdist⟩ ↦ ?_
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hp_div : (p : ℝ) / (q : ℝ) ≤ |x| + |ψ q| := by
    have hsub : (p : ℝ) / (q : ℝ) - x ≤ |x - (p : ℝ) / (q : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith [le_abs_self x, le_abs_self (ψ q)]
  have hpR : (p : ℝ) ≤ (q : ℝ) * (|x| + |ψ q|) := by
    have hmul := mul_le_mul_of_nonneg_left hp_div hqR.le
    rwa [mul_div_cancel₀ _ hqR.ne'] at hmul
  exact (Nat.cast_lt.mp (hpR.trans_lt hM)).le

private lemma exists_nat_coprime_approx_of_int {x r : ℝ} (hx : 0 ≤ x) {q : ℕ}
    {a : ℤ} (ha_cop : IsCoprime a (q : ℤ)) (ha_dist : |x - (a : ℝ) / (q : ℝ)| ≤ r) :
    ∃ p : ℕ, Nat.Coprime p q ∧ |x - (p : ℝ) / (q : ℝ)| ≤ r := by
  rcases le_or_gt 0 a with ha | ha
  · refine ⟨a.toNat, ?_, ?_⟩
    · rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg ha]
      exact ha_cop
    · have hcast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg ha
      rwa [hcast]
  · refine ⟨(-a).toNat, ?_, ?_⟩
    · rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (by omega)]
      exact ha_cop.neg_left
    · have hcast : (((-a).toNat : ℕ) : ℝ) = -(a : ℝ) := by
        have h1 : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      have hdiv_nn : 0 ≤ (((-a).toNat : ℕ) : ℝ) / (q : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hle_sum :
          |x - (((-a).toNat : ℕ) : ℝ) / (q : ℝ)| ≤
            x + (((-a).toNat : ℕ) : ℝ) / (q : ℝ) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hsum_eq :
          x + (((-a).toNat : ℕ) : ℝ) / (q : ℝ) = |x - (a : ℝ) / (q : ℝ)| := by
        have hnn : 0 ≤ x + (((-a).toNat : ℕ) : ℝ) / (q : ℝ) := add_nonneg hx hdiv_nn
        rw [← abs_of_nonneg hnn, hcast]
        congr 1
        ring
      exact hle_sum.trans (hsum_eq.trans_le ha_dist)

/-- Exact unconditional bridge identifying `DiophantineApproximation.coprimeUnitApproxSet ψ`
with the restriction of `TauCeti.coprimeApproximableSet (fun q ↦ q * ψ q)` to $[0, 1]$,
valid for all $\psi : \mathbb{N} \to \mathbb{R}$ without sign or boundedness hypotheses. -/
theorem coprimeUnitApproxSet_eq_coprimeApproximableSet_mul_inter_Icc (ψ : ℕ → ℝ) :
    coprimeUnitApproxSet ψ =
      coprimeApproximableSet (fun q : ℕ ↦ (q : ℝ) * ψ q) ∩ Set.Icc 0 1 := by
  ext x
  rw [mem_coprimeUnitApproxSet, mem_inter_iff, mem_coprimeApproximableSet_mul_iff_frequently,
    Nat.frequently_atTop_iff_infinite]
  let S : Set (ℕ × ℕ) :=
    {pq : ℕ × ℕ | 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧ |x - (pq.1 : ℝ) / pq.2| ≤ ψ pq.2}
  let T : Set ℕ :=
    {q : ℕ | 0 < q ∧ ∃ a : ℤ, IsCoprime a (q : ℤ) ∧ |x - (a : ℝ) / (q : ℝ)| ≤ ψ q}
  change x ∈ Set.Icc 0 1 ∧ S.Infinite ↔ T.Infinite ∧ x ∈ Set.Icc 0 1
  constructor
  · rintro ⟨hx_icc, hS⟩
    refine ⟨?_, hx_icc⟩
    have hsnd_inf : (Prod.snd '' S).Infinite := by
      intro hfin
      have hcov : S ⊆ ⋃ q ∈ Prod.snd '' S,
          (fun p : ℕ ↦ (p, q)) '' {p : ℕ | (p, q) ∈ S} :=
        fun pq hpq ↦ mem_iUnion₂.mpr ⟨pq.2, ⟨pq, hpq, rfl⟩, pq.1, hpq, Prod.mk.eta⟩
      exact hS ((hfin.biUnion fun q _ ↦ (finite_coprime_num_fiber ψ x q).image _).subset hcov)
    refine hsnd_inf.mono ?_
    rintro _ ⟨⟨p, q⟩, ⟨hq, hcop, hdist⟩, rfl⟩
    exact ⟨hq, (p : ℤ), Nat.isCoprime_iff_coprime.mpr hcop, by simpa using hdist⟩
  · rintro ⟨hT, hx_icc⟩
    classical
    refine ⟨hx_icc, ?_⟩
    have hex : ∀ q ∈ T, ∃ p : ℕ, (p, q) ∈ S := by
      rintro q ⟨hq, a, ha_cop, ha_dist⟩
      obtain ⟨p, hp_cop, hp_dist⟩ :=
        exists_nat_coprime_approx_of_int hx_icc.1 ha_cop ha_dist
      exact ⟨p, hq, hp_cop, hp_dist⟩
    let pOf : ℕ → ℕ := fun q ↦ if hq : q ∈ T then Classical.choose (hex q hq) else 0
    have hinj : Function.Injective (fun q : ℕ ↦ (pOf q, q)) :=
      fun _ _ h ↦ congrArg Prod.snd h
    refine (hT.image hinj.injOn).mono ?_
    rintro _ ⟨q, hq, rfl⟩
    dsimp only [pOf]
    rw [dite_eq_left_of_eq_true (eq_true hq)]
    exact Classical.choose_spec (hex q hq)

/-- Rescaling identity for the Duffin–Schaeffer totient series: replacing $\psi(q)$ by
$q\,\psi(q)$ cancels the denominator $q$ for every $q \in \mathbb{N}$ (including $q = 0$, where
$\varphi(0) = 0$). -/
theorem summable_totient_mul_div_iff (ψ : ℕ → ℝ) :
    Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ((q : ℝ) * ψ q) / (q : ℝ)) ↔
      Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q) := by
  have heq :
      (fun q : ℕ ↦ (Nat.totient q : ℝ) * ((q : ℝ) * ψ q) / (q : ℝ)) =
        fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q := by
    funext q
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
      field_simp [hqR]
  rw [heq]

/-- **Convergent unit-interval Duffin–Schaeffer theorem**: if $\psi(q) \ge 0$ for all
$q \ge 1$ and $\sum_{q=1}^\infty \varphi(q)\,\psi(q) < \infty$, then
$\mathrm{vol}\bigl(\mathcal{S}^{\mathrm{cop}}(\psi)\bigr) = 0$. -/
theorem volume_coprimeUnitApproxSet_eq_zero_of_summable {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hsum : Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q)) :
    volume (coprimeUnitApproxSet ψ) = 0 := by
  rw [coprimeUnitApproxSet_eq_coprimeApproximableSet_mul_inter_Icc]
  refine measure_mono_null inter_subset_left ?_
  exact volume_coprimeApproximableSet_eq_zero_of_summable
    (fun q hq ↦ mul_nonneg (Nat.cast_nonneg q) (hψ q hq))
    ((summable_totient_mul_div_iff ψ).mpr hsum)

end UnitApproxSet

/-! ### Gallagher's Zero–One Law via `AddCircle.addWellApproximable_ae_empty_or_univ` -/

section GallagherZeroOne

private lemma preimage_addWellApproximable_subset_coprimeApproximableSet (r : ℕ → ℝ) :
    ((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹'
        addWellApproximable UnitAddCircle r) ⊆
      coprimeApproximableSet (fun q ↦ (q : ℝ) * r q) := by
  intro x hx
  rw [mem_preimage, UnitAddCircle.mem_addWellApproximable_iff] at hx
  rw [mem_coprimeApproximableSet_mul_iff_frequently, Nat.frequently_atTop_iff_infinite]
  refine hx.mono fun q hq_ex ↦ ?_
  rcases hq_ex with ⟨m, hmq, hgcd, hnorm⟩
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le m) hmq
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hnorm
  let k : ℤ := round (x - (m : ℝ) / q)
  have hcop_m : IsCoprime (m : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hgcd
  refine ⟨hq, (m : ℤ) + (q : ℤ) * k,
    by simpa [mul_comm (q : ℤ) k] using hcop_m.add_mul_left_left k, ?_⟩
  have heq : x - (((m : ℤ) + (q : ℤ) * k : ℤ) : ℝ) / q = x - (m : ℝ) / q - (k : ℝ) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [add_div, mul_div_cancel_left₀ (k : ℝ) hqR.ne']
    ring
  rw [heq]
  exact hnorm.le

private lemma coprimeApproximableSet_subset_preimage_addWellApproximable {r : ℕ → ℝ}
    (hr_pos : ∀ q, 1 ≤ q → 0 < r q) :
    coprimeApproximableSet (fun q ↦ (q : ℝ) * r q) ⊆
      ((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹'
        addWellApproximable UnitAddCircle (fun q ↦ 2 * r q)) := by
  intro x hx
  rw [mem_coprimeApproximableSet_mul_iff_frequently, Nat.frequently_atTop_iff_infinite] at hx
  rw [mem_preimage, UnitAddCircle.mem_addWellApproximable_iff]
  refine hx.mono fun q hq_ex ↦ ?_
  rcases hq_ex with ⟨hq, a, ha_cop, hdist⟩
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let m : ℕ := a.natMod q
  let k : ℤ := a / (q : ℤ)
  have hm_nonneg : 0 ≤ a % (q : ℤ) := Int.emod_nonneg a (by exact_mod_cast (by omega : q ≠ 0))
  have hm_lt : m < q := Int.natMod_lt (Nat.pos_iff_ne_zero.mp hq)
  have hm_cast : (m : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg hm_nonneg
  have ha_eq : a = (m : ℤ) + (q : ℤ) * k := by
    have h1 := Int.emod_add_mul_ediv a (q : ℤ)
    rw [← hm_cast] at h1
    exact h1.symm
  have hgcd : Nat.gcd m q = 1 := by
    have hmc : IsCoprime (m : ℤ) (q : ℤ) := by
      rw [show (m : ℤ) = a + (q : ℤ) * (-k) by linarith]
      exact ha_cop.add_mul_left_left (-k)
    exact (Nat.isCoprime_iff_coprime.mp hmc).gcd_eq_one
  refine ⟨m, hm_lt, hgcd, ?_⟩
  rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  have hm_real : (m : ℝ) / q = (a : ℝ) / q - (k : ℝ) := by
    have : (a : ℝ) = (m : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast ha_eq
    rw [this, add_div, mul_div_cancel_left₀ (k : ℝ) hqR.ne']
    ring
  have hsub_eq : x - (m : ℝ) / q - (round (x - (m : ℝ) / q) : ℝ) =
      x - (a : ℝ) / q - (round (x - (a : ℝ) / q) : ℝ) := by
    rw [hm_real, show x - ((a : ℝ) / q - (k : ℝ)) = x - (a : ℝ) / q + (k : ℝ) by ring,
      round_add_intCast, Int.cast_add]
    ring
  have hround_abs : |x - (m : ℝ) / q - (round (x - (m : ℝ) / q) : ℝ)| ≤ |x - (a : ℝ) / q| := by
    rw [hsub_eq]
    set u := x - (a : ℝ) / q
    by_cases hr0 : round u = 0
    · rw [hr0, Int.cast_zero, sub_zero]
    · have hge1 : (1 : ℝ) ≤ |(round u : ℝ)| := by exact_mod_cast Int.one_le_abs hr0
      have h2 := abs_sub_round u
      have h3 := abs_sub_abs_le_abs_sub (round u : ℝ) u
      rw [abs_sub_comm (round u : ℝ) u] at h3
      exact h2.trans (by linarith)
  exact hround_abs.trans_lt (hdist.trans_lt (lt_two_mul_self (hr_pos q hq)))

private lemma addWellApproximable_two_mul_ae_eq {r : ℕ → ℝ} (hr : Tendsto r Filter.atTop (𝓝 0)) :
    (addWellApproximable UnitAddCircle (fun q ↦ 2 * r q) : Set UnitAddCircle) =ᵐ[volume]
      (addWellApproximable UnitAddCircle r : Set UnitAddCircle) := by
  have heq : ∀ s : ℕ → ℝ,
      (addWellApproximable UnitAddCircle s : Set UnitAddCircle) =
        (Filter.blimsup
          (fun q : ℕ ↦ Metric.thickening (s q) {y : UnitAddCircle | addOrderOf y = q})
          Filter.atTop (fun q : ℕ ↦ 0 < q) : Set UnitAddCircle) := fun _ ↦ rfl
  rw [heq (fun q ↦ 2 * r q), heq r]
  exact blimsup_thickening_mul_ae_eq (volume : Measure UnitAddCircle)
    (fun q : ℕ ↦ 0 < q) (fun q : ℕ ↦ {y : UnitAddCircle | addOrderOf y = q})
    two_pos r hr

private lemma volume_coprimeUnitApproxSet_eq_zero_or_one_of_pos {r : ℕ → ℝ}
    (hr_pos : ∀ q, 1 ≤ q → 0 < r q) (hr : Tendsto r Filter.atTop (𝓝 0)) :
    volume (coprimeUnitApproxSet r) = 0 ∨ volume (coprimeUnitApproxSet r) = 1 := by
  have hE1 : (∀ᵐ y : UnitAddCircle, y ∉ addWellApproximable UnitAddCircle r) ∨
      (∀ᵐ y : UnitAddCircle, y ∈ addWellApproximable UnitAddCircle r) :=
    AddCircle.addWellApproximable_ae_empty_or_univ r hr
  have hmeas_r : MeasurableSet (addWellApproximable UnitAddCircle r) :=
    MeasurableSet.measurableSet_blimsup fun _ _ ↦ Metric.isOpen_thickening.measurableSet
  have hmeas_2r : MeasurableSet (addWellApproximable UnitAddCircle (fun q ↦ 2 * r q)) :=
    MeasurableSet.measurableSet_blimsup fun _ _ ↦ Metric.isOpen_thickening.measurableSet
  have hvol_bridge : ∀ (S : Set UnitAddCircle), MeasurableSet S →
      volume (((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹' S) ∩ Set.Icc (0 : ℝ) 1) = volume S := by
    intro S hS
    rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hS, zero_add]
    exact measure_congr (ae_eq_set_inter .rfl Ioc_ae_eq_Icc.symm)
  rcases hE1 with hnull | hfull
  · left
    have h2r_null : volume (addWellApproximable UnitAddCircle (fun q ↦ 2 * r q)) = 0 := by
      have h0 : volume (addWellApproximable UnitAddCircle r) = 0 := by
        simpa using ae_iff.mp hnull
      rwa [measure_congr (addWellApproximable_two_mul_ae_eq hr)]
    rw [coprimeUnitApproxSet_eq_coprimeApproximableSet_mul_inter_Icc]
    refine measure_mono_null
      (inter_subset_inter_left _
        (coprimeApproximableSet_subset_preimage_addWellApproximable hr_pos)) ?_
    rwa [hvol_bridge _ hmeas_2r]
  · right
    have h1 : volume (addWellApproximable UnitAddCircle r) = 1 := by
      have hcompl : volume (addWellApproximable UnitAddCircle r)ᶜ = 0 := ae_iff.mp hfull
      have hcov : Set.univ = addWellApproximable UnitAddCircle r ∪
          (addWellApproximable UnitAddCircle r)ᶜ := by ext y; simp
      have hle1 : (1 : ℝ≥0∞) ≤ volume (addWellApproximable UnitAddCircle r) := by
        have := UnitAddCircle.measure_univ
        calc (1 : ℝ≥0∞) = volume (Set.univ : Set UnitAddCircle) := this.symm
          _ ≤ volume (addWellApproximable UnitAddCircle r) +
                volume (addWellApproximable UnitAddCircle r)ᶜ := by
              conv_lhs => rw [hcov]
              exact measure_union_le _ _
          _ = volume (addWellApproximable UnitAddCircle r) := by rw [hcompl, add_zero]
      exact le_antisymm ((measure_mono (subset_univ _)).trans_eq UnitAddCircle.measure_univ) hle1
    have hsub : ((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹' addWellApproximable UnitAddCircle r) ∩
        Set.Icc (0 : ℝ) 1 ⊆ coprimeUnitApproxSet r := by
      rw [coprimeUnitApproxSet_eq_coprimeApproximableSet_mul_inter_Icc]
      exact inter_subset_inter_left _ (preimage_addWellApproximable_subset_coprimeApproximableSet r)
    have hle1 : volume (coprimeUnitApproxSet r) ≤ 1 := by
      rw [coprimeUnitApproxSet_eq_coprimeApproximableSet_mul_inter_Icc]
      exact (measure_mono inter_subset_right).trans_eq (by rw [Real.volume_Icc]; norm_num)
    have hge1 : 1 ≤ volume (coprimeUnitApproxSet r) := by
      calc (1 : ℝ≥0∞) = volume (addWellApproximable UnitAddCircle r) := h1.symm
        _ = volume (((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹' addWellApproximable UnitAddCircle r) ∩
              Set.Icc (0 : ℝ) 1) := (hvol_bridge _ hmeas_r).symm
        _ ≤ volume (coprimeUnitApproxSet r) := measure_mono hsub
    exact le_antisymm hle1 hge1

/-- **Gallagher's zero–one law for `DiophantineApproximation.coprimeUnitApproxSet`**: for every
$r : \mathbb{N} \to \mathbb{R}$ tending to $0$, the Lebesgue measure of
`DiophantineApproximation.coprimeUnitApproxSet r` is either $0$ or $1$. -/
theorem volume_coprimeUnitApproxSet_eq_zero_or_one_of_tendsto_zero {r : ℕ → ℝ}
    (hr : Tendsto r Filter.atTop (𝓝 0)) :
    volume (coprimeUnitApproxSet r) = 0 ∨ volume (coprimeUnitApproxSet r) = 1 := by
  classical
  let s : ℕ → ℝ := fun q ↦ if 0 < r q then r q else 1 / ((q : ℝ) + 1) ^ 3
  have hs_pos : ∀ q, 1 ≤ q → 0 < s q := fun q _ ↦ by
    dsimp only [s]
    split_ifs with hq
    · exact hq
    · positivity
  have hs_tend : Tendsto s Filter.atTop (𝓝 0) := by
    have hq_inv : Tendsto (fun q : ℕ ↦ 1 / ((q : ℝ) + 1) ^ 3) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hr ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hq_inv ε hε
    refine ⟨max N₁ N₂, fun q hq ↦ ?_⟩
    dsimp only [s]
    split_ifs
    · exact hN₁ q (le_trans (le_max_left _ _) hq)
    · exact hN₂ q (le_trans (le_max_right _ _) hq)
  let Q_rat : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hQ_null : volume Q_rat = 0 := (Set.countable_range _).measure_zero volume
  have hsub_s : coprimeUnitApproxSet r \ Q_rat ⊆ coprimeUnitApproxSet s := by
    rintro x ⟨hx, hnot_rat⟩
    rw [mem_coprimeUnitApproxSet] at hx ⊢
    refine ⟨hx.1, hx.2.mono ?_⟩
    rintro ⟨p, q⟩ ⟨hq, hcop, hdist⟩
    have hne : x ≠ (p : ℝ) / q := fun heq ↦
      hnot_rat ⟨(p : ℚ) / q, by simp [heq]⟩
    have hr_pos : 0 < r q := (abs_pos.mpr (sub_ne_zero.mpr hne)).trans_le hdist
    exact ⟨hq, hcop, by simpa [s, hr_pos] using hdist⟩
  have hs_diff_null : volume (coprimeUnitApproxSet s \ coprimeUnitApproxSet r) = 0 := by
    let ψ_extra : ℕ → ℝ := fun q ↦ if 0 < r q then 0 else 1 / ((q : ℝ) + 1) ^ 3
    have hcov : coprimeUnitApproxSet s \ coprimeUnitApproxSet r ⊆ coprimeUnitApproxSet ψ_extra := by
      rintro x ⟨hxs, hxr⟩
      rw [mem_coprimeUnitApproxSet] at hxs hxr ⊢
      refine ⟨hxs.1, ?_⟩
      by_contra hfin
      rw [Set.not_infinite] at hfin
      have hinf_diff := hxs.2.sdiff hfin
      apply hxr
      refine ⟨hxs.1, hinf_diff.mono ?_⟩
      rintro ⟨p, q⟩ ⟨⟨hq, hcop, hdist⟩, hnot⟩
      have hpos_r : 0 < r q := by
        by_contra hle
        apply hnot
        refine ⟨hq, hcop, ?_⟩
        simpa [s, ψ_extra, hle] using hdist
      exact ⟨hq, hcop, by simpa [s, hpos_r] using hdist⟩
    have hvol_extra : volume (coprimeUnitApproxSet ψ_extra) = 0 := by
      refine volume_coprimeUnitApproxSet_eq_zero_of_summable (fun q _ ↦ ?_) ?_
      · dsimp only [ψ_extra]; split_ifs <;> positivity
      · have hs_p2 : Summable (fun q : ℕ ↦ (1 : ℝ) / ((q : ℝ) + 1) ^ 2) := by
          have h : Summable (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ) ^ 2) := by
            simpa only [one_div] using (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
          simpa using (summable_nat_add_iff 1).mpr h
        refine Summable.of_nonneg_of_le (fun q ↦ ?_) (fun q ↦ ?_) hs_p2
        · dsimp only [ψ_extra]
          exact mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)
        · have htot_le : (Nat.totient q : ℝ) ≤ (q : ℝ) + 1 := by
            have := Nat.totient_le q
            exact_mod_cast Nat.le_succ_of_le this
          have hψ_le : ψ_extra q ≤ 1 / ((q : ℝ) + 1) ^ 3 := by
            dsimp only [ψ_extra]
            split_ifs
            · positivity
            · exact le_rfl
          calc (Nat.totient q : ℝ) * ψ_extra q
              ≤ ((q : ℝ) + 1) * (1 / ((q : ℝ) + 1) ^ 3) :=
                mul_le_mul htot_le hψ_le (by dsimp only [ψ_extra]; split_ifs <;> positivity)
                  (by positivity)
            _ = 1 / ((q : ℝ) + 1) ^ 2 := by
                have hpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
                field_simp [hpos.ne']
    exact measure_mono_null hcov hvol_extra
  have hr_le_s : volume (coprimeUnitApproxSet r) ≤ volume (coprimeUnitApproxSet s) := by
    calc volume (coprimeUnitApproxSet r)
        ≤ volume ((coprimeUnitApproxSet r \ Q_rat) ∪ Q_rat) :=
          measure_mono (fun x hx ↦ by by_cases hxQ : x ∈ Q_rat <;> simp [hx, hxQ])
      _ ≤ volume (coprimeUnitApproxSet r \ Q_rat) + volume Q_rat := measure_union_le _ _
      _ = volume (coprimeUnitApproxSet r \ Q_rat) := by rw [hQ_null, add_zero]
      _ ≤ volume (coprimeUnitApproxSet s) := measure_mono hsub_s
  have hs_le_r : volume (coprimeUnitApproxSet s) ≤ volume (coprimeUnitApproxSet r) := by
    calc volume (coprimeUnitApproxSet s)
        ≤ volume ((coprimeUnitApproxSet s \ coprimeUnitApproxSet r) ∪
            coprimeUnitApproxSet r) :=
          measure_mono (fun x hx ↦ by
            by_cases hxr : x ∈ coprimeUnitApproxSet r <;> simp [hx, hxr])
      _ ≤ volume (coprimeUnitApproxSet s \ coprimeUnitApproxSet r) +
            volume (coprimeUnitApproxSet r) := measure_union_le _ _
      _ = volume (coprimeUnitApproxSet r) := by rw [hs_diff_null, zero_add]
  rw [le_antisymm hr_le_s hs_le_r]
  exact volume_coprimeUnitApproxSet_eq_zero_or_one_of_pos hs_pos hs_tend

end GallagherZeroOne

/-! ### Classical 1941 Duffin–Schaeffer Divergence Theorem -/

section ClassicalDuffinSchaeffer

private def coprimeFinset (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun a ↦ Nat.Coprime a q)

private lemma coprimeFinset_bounds {q a : ℕ} (hq : 2 ≤ q) (ha : a ∈ coprimeFinset q) :
    1 ≤ a ∧ a < q ∧ Nat.Coprime a q := by
  simp only [coprimeFinset, Finset.mem_filter, Finset.mem_range] at ha
  refine ⟨Nat.pos_of_ne_zero fun h ↦ ?_, ha.1, ha.2⟩
  subst h
  have h1 : q = 1 := by simpa using ha.2
  omega

private lemma coprimeFinset_card {q : ℕ} :
    (coprimeFinset q).card = Nat.totient q := by
  simp [coprimeFinset, Nat.totient_eq_card_coprime, Nat.coprime_comm]

private noncomputable def unitLevel (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  ⋃ a ∈ coprimeFinset q, Metric.ball ((a : ℝ) / (q : ℝ)) (ψ q)

private lemma measurableSet_unitLevel (ψ : ℕ → ℝ) (q : ℕ) : MeasurableSet (unitLevel ψ q) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isOpen_ball.measurableSet

private lemma unitLevel_subset_Ioo {ψ : ℕ → ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hψ_le : ψ q ≤ 1 / (4 * (q : ℝ))) : unitLevel ψ q ⊆ Ioo (0 : ℝ) 1 := by
  rintro x hx
  rcases mem_iUnion₂.mp hx with ⟨a, ha_mem, hball⟩
  obtain ⟨ha1, halt, _⟩ := coprimeFinset_bounds hq ha_mem
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 : 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha1) hqR.le
  have h2 : (a : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hqR]
    exact_mod_cast (by omega : a + 1 ≤ q)
  have hr : ψ q < 1 / (q : ℝ) :=
    hψ_le.trans_lt (div_lt_div_of_pos_left one_pos hqR (by linarith))
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
  exact ⟨by linarith, by linarith⟩

private lemma unitLevel_pairwiseDisjoint {ψ : ℕ → ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hψ_le : ψ q ≤ 1 / (4 * (q : ℝ))) :
    (coprimeFinset q : Set ℕ).PairwiseDisjoint fun a ↦ Metric.ball ((a : ℝ) / (q : ℝ)) (ψ q) := by
  intro a₁ _ a₂ _ hne
  rw [Function.onFun, Set.disjoint_iff]
  rintro x ⟨hx₁, hx₂⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hsep : 1 / (q : ℝ) ≤ |(a₁ : ℝ) / (q : ℝ) - (a₂ : ℝ) / (q : ℝ)| := by
    rw [← sub_div, abs_div, abs_of_pos hqR]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne : (a₁ : ℤ) ≠ a₂)))
      hqR.le
  rw [Metric.mem_ball, Real.dist_eq] at hx₁ hx₂
  have h1 := abs_add_le ((a₁ : ℝ) / (q : ℝ) - x) (x - (a₂ : ℝ) / (q : ℝ))
  rw [sub_add_sub_cancel, abs_sub_comm ((a₁ : ℝ) / (q : ℝ)) x] at h1
  have h2r : 2 * ψ q < 1 / (q : ℝ) := by
    have hmul : 2 * ψ q ≤ 2 * (1 / (4 * (q : ℝ))) := mul_le_mul_of_nonneg_left hψ_le zero_le_two
    have hlt : 2 * (1 / (4 * (q : ℝ))) < 1 / (q : ℝ) := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) hqR]
      linarith
    exact hmul.trans_lt hlt
  exfalso
  linarith

private lemma volume_unitLevel_eq {ψ : ℕ → ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hψ_nn : 0 ≤ ψ q) (hψ_le : ψ q ≤ 1 / (4 * (q : ℝ))) :
    (volume (unitLevel ψ q)).toReal = 2 * (Nat.totient q : ℝ) * ψ q := by
  have hvol : volume (unitLevel ψ q) = ENNReal.ofReal ((Nat.totient q : ℝ) * (2 * ψ q)) := by
    rw [unitLevel, measure_biUnion_finset (unitLevel_pairwiseDisjoint hq hψ_le)
        (fun _ _ ↦ Metric.isOpen_ball.measurableSet),
      Finset.sum_congr rfl fun _ _ ↦ Real.volume_ball _ _,
      Finset.sum_const, coprimeFinset_card, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hvol, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two hψ_nn))]
  ring

private lemma volume_unitLevel_inter_le {ψ : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq₁ : 2 ≤ q₁) (hlt : q₁ < q₂)
    (hψ₁_nn : 0 ≤ ψ q₁) (hψ₂_nn : 0 ≤ ψ q₂) :
    (volume (unitLevel ψ q₁ ∩ unitLevel ψ q₂)).toReal ≤
      8 * ((q₁ : ℝ) * ψ q₁) * ((q₂ : ℝ) * ψ q₂) := by
  classical
  have hq₂ : 2 ≤ q₂ := hq₁.trans hlt.le
  have hq₁R : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂R : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  let r₁ := ψ q₁
  let r₂ := ψ q₂
  let d : ℕ := q₁.gcd q₂
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q₂ (by omega)
  let u₁ : ℕ := q₁ / d
  let u₂ : ℕ := q₂ / d
  have hu₁_mul : u₁ * d = q₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left q₁ q₂)
  have hu₂_mul : u₂ * d = q₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right q₁ q₂)
  have hu₁_pos : 0 < u₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hu₁_mul; omega
  have hu₂_pos : 0 < u₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hu₂_mul; omega
  have hu_cop : Nat.Coprime u₁ u₂ := Nat.coprime_div_gcd_div_gcd hd_pos
  let Pairs := (coprimeFinset q₁ ×ˢ coprimeFinset q₂).filter fun ab ↦
    (Metric.ball ((ab.1 : ℝ) / (q₁ : ℝ)) r₁ ∩ Metric.ball ((ab.2 : ℝ) / (q₂ : ℝ)) r₂).Nonempty
  have hvol_le : (volume (unitLevel ψ q₁ ∩ unitLevel ψ q₂)).toReal ≤
      (Pairs.card : ℝ) * (2 * min r₁ r₂) := by
    rcases le_total r₁ r₂ with hr_le | hr_le
    · rw [min_eq_left hr_le]
      have hsub : unitLevel ψ q₁ ∩ unitLevel ψ q₂ ⊆
          ⋃ ab ∈ Pairs, Metric.ball ((ab.1 : ℝ) / (q₁ : ℝ)) r₁ := by
        rintro x ⟨hx₁, hx₂⟩
        rcases mem_iUnion₂.mp hx₁ with ⟨a₁, ha₁, hb₁⟩
        rcases mem_iUnion₂.mp hx₂ with ⟨a₂, ha₂, hb₂⟩
        exact mem_iUnion₂.mpr ⟨(a₁, a₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, ha₂⟩, ⟨x, hb₁, hb₂⟩⟩, hb₁⟩
      have h2 : volume (unitLevel ψ q₁ ∩ unitLevel ψ q₂) ≤
          (Pairs.card : ENNReal) * ENNReal.ofReal (2 * r₁) :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq
          (by simp [Real.volume_ball, Finset.sum_const, nsmul_eq_mul]))
      have h2r := ENNReal.toReal_mono (by finiteness) h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (mul_nonneg zero_le_two hψ₁_nn)] at h2r
    · rw [min_eq_right hr_le]
      have hsub : unitLevel ψ q₁ ∩ unitLevel ψ q₂ ⊆
          ⋃ ab ∈ Pairs, Metric.ball ((ab.2 : ℝ) / (q₂ : ℝ)) r₂ := by
        rintro x ⟨hx₁, hx₂⟩
        rcases mem_iUnion₂.mp hx₁ with ⟨a₁, ha₁, hb₁⟩
        rcases mem_iUnion₂.mp hx₂ with ⟨a₂, ha₂, hb₂⟩
        exact mem_iUnion₂.mpr ⟨(a₁, a₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, ha₂⟩, ⟨x, hb₁, hb₂⟩⟩, hb₂⟩
      have h2 : volume (unitLevel ψ q₁ ∩ unitLevel ψ q₂) ≤
          (Pairs.card : ENNReal) * ENNReal.ofReal (2 * r₂) :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq
          (by simp [Real.volume_ball, Finset.sum_const, nsmul_eq_mul]))
      have h2r := ENNReal.toReal_mono (by finiteness) h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (mul_nonneg zero_le_two hψ₂_nn)] at h2r
  let Bnd : ℝ := ((q₁ : ℝ) * (q₂ : ℝ) / (d : ℝ)) * (r₁ + r₂)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hu₁R : (u₁ : ℝ) = (q₁ : ℝ) / (d : ℝ) := by
    have : (u₁ : ℝ) * (d : ℝ) = (q₁ : ℝ) := by exact_mod_cast hu₁_mul
    exact eq_div_of_mul_eq hdR.ne' this
  have hu₂R : (u₂ : ℝ) = (q₂ : ℝ) / (d : ℝ) := by
    have : (u₂ : ℝ) * (d : ℝ) = (q₂ : ℝ) := by exact_mod_cast hu₂_mul
    exact eq_div_of_mul_eq hdR.ne' this
  have hk_props : ∀ ab ∈ Pairs, (ab.1 : ℤ) * u₂ - (ab.2 : ℤ) * u₁ ≠ 0 ∧
      |((ab.1 : ℤ) * u₂ - (ab.2 : ℤ) * u₁ : ℝ)| < Bnd := by
    intro ab hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    obtain ⟨⟨ha₁_mem, ha₂_mem⟩, ⟨x, hx₁, hx₂⟩⟩ := hab
    have ha₁_cop := (coprimeFinset_bounds hq₁ ha₁_mem).2.2
    have ha₂_cop := (coprimeFinset_bounds hq₂ ha₂_mem).2.2
    refine ⟨fun hk0 ↦ ?_, ?_⟩
    · have hmulZ : (ab.1 : ℤ) * u₂ = (ab.2 : ℤ) * u₁ := sub_eq_zero.mp hk0
      have hmul : ab.1 * u₂ = ab.2 * u₁ := by exact_mod_cast hmulZ
      have hcop_a1_u1 : Nat.Coprime ab.1 u₁ :=
        ha₁_cop.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q₁ q₂))
      have hcop_a2_u2 : Nat.Coprime ab.2 u₂ :=
        ha₂_cop.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right q₁ q₂))
      have hdvd₁ : u₁ ∣ u₂ := hcop_a1_u1.symm.dvd_of_dvd_mul_left ⟨ab.2, by linarith⟩
      have hdvd₂ : u₂ ∣ u₁ := hcop_a2_u2.symm.dvd_of_dvd_mul_left ⟨ab.1, by linarith⟩
      have hu_eq : u₁ = u₂ := Nat.dvd_antisymm hdvd₁ hdvd₂
      have hq_eq : q₁ = q₂ := by rw [← hu₁_mul, ← hu₂_mul, hu_eq]
      omega
    · rw [Metric.mem_ball, Real.dist_eq] at hx₁ hx₂
      have h1 := abs_add_le ((ab.1 : ℝ) / (q₁ : ℝ) - x) (x - (ab.2 : ℝ) / (q₂ : ℝ))
      rw [sub_add_sub_cancel, abs_sub_comm ((ab.1 : ℝ) / (q₁ : ℝ)) x] at h1
      have hprod_pos : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) / (d : ℝ) := by positivity
      have hk_eq : ((ab.1 : ℤ) * u₂ - (ab.2 : ℤ) * u₁ : ℝ) =
          ((q₁ : ℝ) * (q₂ : ℝ) / (d : ℝ)) *
            ((ab.1 : ℝ) / (q₁ : ℝ) - (ab.2 : ℝ) / (q₂ : ℝ)) := by
        push_cast
        rw [hu₁R, hu₂R]
        field_simp [hq₁R.ne', hq₂R.ne', hdR.ne']
      rw [hk_eq, abs_mul, abs_of_pos hprod_pos]
      exact mul_lt_mul_of_pos_left (by linarith) hprod_pos
  rcases eq_or_ne Pairs ∅ with hPairs | hPairs_ne
  · rw [hPairs, Finset.card_empty, Nat.cast_zero, zero_mul] at hvol_le
    exact hvol_le.trans (by positivity)
  · obtain ⟨ab₀, hab₀⟩ := Finset.ne_empty_iff_nonempty.mp hPairs_ne
    have hBnd_pos : 0 < Bnd := lt_of_le_of_lt (abs_nonneg _) (hk_props ab₀ hab₀).2
    let K : ℕ := Nat.floor Bnd
    let Target : Finset (ℤ × ℕ) := (Finset.Icc (-(K : ℤ)) K).erase 0 ×ˢ Finset.range d
    let f : ℕ × ℕ → ℤ × ℕ := fun ab ↦ ((ab.1 : ℤ) * u₂ - (ab.2 : ℤ) * u₁, ab.1 / u₁)
    have hcard_le : Pairs.card ≤ Target.card := by
      refine Finset.card_le_card_of_injOn f (fun ab hab ↦ ?_) (fun ab₁ _ ab₂ _ heq ↦ ?_)
      · have hk_ab := hk_props ab hab
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab
        have ha₁_lt := (coprimeFinset_bounds hq₁ hab.1.1).2.1
        have hlt_int : |((ab.1 : ℤ) * u₂ - (ab.2 : ℤ) * u₁)| < (K : ℤ) + 1 := by
          rw [← Int.cast_lt (R := ℝ)]
          push_cast
          exact hk_ab.2.trans (Nat.lt_floor_add_one Bnd)
        simp only [Target, f, Finset.coe_product, Finset.coe_erase, Finset.coe_Icc,
          Finset.coe_range, Set.mem_prod, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff,
          Set.mem_Iio]
        refine ⟨⟨abs_le.mp (by omega), hk_ab.1⟩, Nat.div_lt_of_lt_mul ?_⟩
        rwa [mul_comm, mul_comm d u₁, hu₁_mul]
      · obtain ⟨hk_eq, hq_eq⟩ := Prod.ext_iff.mp heq
        dsimp only [f] at hk_eq hq_eq
        have hcop : IsCoprime (u₁ : ℤ) (u₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hu_cop
        have hdvd : (u₁ : ℤ) ∣ (ab₁.1 : ℤ) - ab₂.1 :=
          hcop.dvd_of_dvd_mul_right ⟨ab₁.2 - ab₂.2, by linarith⟩
        have hmod : |(ab₁.1 : ℤ) - ab₂.1| < (u₁ : ℤ) := by
          have h1 : (ab₁.1 : ℤ) = (ab₁.1 / u₁ : ℕ) * u₁ + (ab₁.1 % u₁ : ℕ) := by
            exact_mod_cast (Nat.div_add_mod' ab₁.1 u₁).symm
          have h2 : (ab₂.1 : ℤ) = (ab₂.1 / u₁ : ℕ) * u₁ + (ab₂.1 % u₁ : ℕ) := by
            exact_mod_cast (Nat.div_add_mod' ab₂.1 u₁).symm
          have := Nat.mod_lt ab₁.1 hu₁_pos
          have := Nat.mod_lt ab₂.1 hu₁_pos
          rw [h1, h2, hq_eq, abs_lt]
          constructor <;> omega
        have ha1_eq : (ab₁.1 : ℤ) = ab₂.1 := by
          by_contra hne
          have := Int.le_abs_of_dvd (sub_ne_zero.mpr hne) hdvd
          omega
        have ha2_eq : (ab₁.2 : ℤ) = ab₂.2 := by
          have hsub0 : ((ab₁.1 : ℤ) - ab₂.1) * u₂ - ((ab₁.2 : ℤ) - ab₂.2) * u₁ = 0 := by linarith
          rw [ha1_eq, sub_self, zero_mul, zero_sub, neg_eq_zero] at hsub0
          exact sub_eq_zero.mp
            ((mul_eq_zero.mp hsub0).resolve_right (by exact_mod_cast hu₁_pos.ne'))
        exact Prod.ext (by omega) (by omega)
    have hT : Target.card = 2 * K * d := by
      rw [Finset.card_product,
        Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Int.card_Icc, Finset.card_range,
        show (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) by omega,
        Int.toNat_natCast, Nat.add_sub_cancel]
    have hTarget : (Target.card : ℝ) ≤ 2 * Bnd * (d : ℝ) := by
      have := Nat.floor_le hBnd_pos.le
      rw [hT]
      push_cast
      nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
    have hmin_mul : (r₁ + r₂) * min r₁ r₂ ≤ 2 * (r₁ * r₂) := by
      rcases le_total r₁ r₂ with hr_le | hr_le
      · rw [min_eq_left hr_le]
        have : r₁ * r₁ ≤ r₁ * r₂ := mul_le_mul_of_nonneg_left hr_le hψ₁_nn
        linarith
      · rw [min_eq_right hr_le]
        have : r₂ * r₂ ≤ r₁ * r₂ := mul_le_mul_of_nonneg_right hr_le hψ₂_nn
        linarith
    have hbd_eq : 2 * Bnd * (d : ℝ) * (2 * min r₁ r₂) =
        4 * (q₁ : ℝ) * (q₂ : ℝ) * ((r₁ + r₂) * min r₁ r₂) := by
      dsimp only [Bnd]
      field_simp [hdR.ne']
      ring
    calc (volume (unitLevel ψ q₁ ∩ unitLevel ψ q₂)).toReal
        ≤ (Pairs.card : ℝ) * (2 * min r₁ r₂) := hvol_le
      _ ≤ (Target.card : ℝ) * (2 * min r₁ r₂) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le)
            (by positivity [le_min hψ₁_nn hψ₂_nn])
      _ ≤ (2 * Bnd * (d : ℝ)) * (2 * min r₁ r₂) :=
          mul_le_mul_of_nonneg_right hTarget (by positivity [le_min hψ₁_nn hψ₂_nn])
      _ = 4 * (q₁ : ℝ) * (q₂ : ℝ) * ((r₁ + r₂) * min r₁ r₂) := hbd_eq
      _ ≤ 4 * (q₁ : ℝ) * (q₂ : ℝ) * (2 * (r₁ * r₂)) := by gcongr
      _ = 8 * ((q₁ : ℝ) * ψ q₁) * ((q₂ : ℝ) * ψ q₂) := by dsimp [r₁, r₂]; ring

private lemma integrable_ind_Ioo {U : Set ℝ} (hU : MeasurableSet U) (hU_sub : U ⊆ Ioo (0 : ℝ) 1) :
    Integrable (U.indicator (fun _ ↦ (1 : ℝ))) :=
  (integrable_indicator_iff hU).mpr
    (integrableOn_const ((measure_mono hU_sub).trans_lt
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne)

private lemma sq_integral_le_measure_mul_integral_sq {U : Set ℝ} (hU : MeasurableSet U)
    (hU_sub : U ⊆ Ioo (0 : ℝ) 1) {f : ℝ → ℝ} (hf_int : Integrable f)
    (hf_sq : Integrable (fun x ↦ (f x) ^ 2)) (hf_supp : ∀ x ∉ U, f x = 0) :
    (∫ x, f x) ^ 2 ≤ (volume U).toReal * ∫ x, (f x) ^ 2 := by
  let V : ℝ := (volume U).toReal
  let I : ℝ := ∫ x, f x
  let indU : ℝ → ℝ := U.indicator (fun _ ↦ 1)
  have hU_fin : volume U ≠ ⊤ := ((measure_mono hU_sub).trans_lt
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
  have hind_int : Integrable indU := integrable_ind_Ioo hU hU_sub
  have hprod_eq : (fun x ↦ f x * indU x) = f := funext fun x ↦ by
    by_cases hx : x ∈ U <;> simp [indU, hx, hf_supp]
  have hsq_ind : (fun x ↦ I ^ 2 * (indU x) ^ 2) = fun x ↦ I ^ 2 * indU x := funext fun x ↦ by
    by_cases hx : x ∈ U <;> simp [indU, hx]
  have h_sub_int : Integrable (fun x ↦ V ^ 2 * (f x) ^ 2 - 2 * V * I * (f x * indU x)) :=
    (hf_sq.const_mul _).sub ((hprod_eq ▸ hf_int).const_mul _)
  have hsq_nn : 0 ≤ ∫ x, (V * f x - I * indU x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun x ↦ (V * f x - I * indU x) ^ 2) = fun x ↦ (V ^ 2 * (f x) ^ 2 -
      2 * V * I * (f x * indU x)) + I ^ 2 * (indU x) ^ 2 from funext fun _ ↦ by ring,
    integral_add h_sub_int (hsq_ind ▸ hind_int.const_mul (I ^ 2)),
    integral_sub (hf_sq.const_mul _) ((hprod_eq ▸ hf_int).const_mul _),
    integral_const_mul, integral_const_mul, hprod_eq, hsq_ind, integral_const_mul,
    show ∫ x, indU x = V by rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]] at hsq_nn
  by_cases hV : V = 0
  · have hU0 : volume U = 0 := by simpa [V, ENNReal.toReal_eq_zero_iff, hU_fin] using hV
    have hI0 : I = 0 := integral_eq_zero_of_ae (ae_iff.mpr (measure_mono_null
      (fun x hne ↦ by_contra fun hnU ↦ hne (hf_supp x hnU)) hU0))
    rw [show ∫ x, f x = 0 from hI0, zero_pow two_ne_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
  · exact le_of_sub_nonneg ((mul_nonneg_iff_of_pos_left
      (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV))).mp (by linarith))

private lemma exists_good_truncation_clean {ψ : ℕ → ℝ}
    (hψ_nn : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q))
    {c : ℝ} (hc : 0 < c)
    (hDS : ∃ᶠ N : ℕ in Filter.atTop,
      c * ∑ q ∈ Finset.Icc 1 N, (q : ℝ) * ψ q ≤
        ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) * ψ q) :
    ∃ ψ' : ℕ → ℝ,
      (∀ q : ℕ, 0 ≤ ψ' q) ∧
      (∀ q : ℕ, 1 ≤ q → ψ' q ≤ ψ q) ∧
      (∀ q : ℕ, 2 ≤ q → ψ' q ≤ 1 / (4 * (q : ℝ))) ∧
      Tendsto ψ' Filter.atTop (𝓝 0) ∧
      ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ' q) ∧
      ∀ q : ℕ, (c / 2) * ((q : ℝ) * ψ' q) ≤ (Nat.totient q : ℝ) * ψ' q := by
  classical
  let Q : Set ℕ := {q : ℕ | 2 ≤ q ∧ (c / 2) * (q : ℝ) ≤ (Nat.totient q : ℝ)}
  let ψQ : ℕ → ℝ := fun q ↦ if q ∈ Q then ψ q else 0
  have hψQ_not_sum : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψQ q) := by
    intro hsum
    have hsum_nn : ∀ q, 0 ≤ (Nat.totient q : ℝ) * ψQ q := fun q ↦ by
      dsimp only [ψQ]
      split_ifs with hqQ
      · exact mul_nonneg (Nat.cast_nonneg _) (hψ_nn q (le_trans (by decide : 1 ≤ 2) hqQ.1))
      · simp
    let M : ℝ := ∑' q : ℕ, (Nat.totient q : ℝ) * ψQ q
    have hM_nn : 0 ≤ M := tsum_nonneg hsum_nn
    have h_not_bdd : ¬ BddAbove (Set.range fun N : ℕ ↦
        ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) * ψ q) := by
      intro ⟨B, hB⟩
      apply hdiv
      refine summable_of_sum_range_le (c := max B 0) (fun q ↦ ?_) fun N ↦ ?_
      · rcases eq_or_ne q 0 with rfl | hq0
        · simp
        · exact mul_nonneg (Nat.cast_nonneg _) (hψ_nn q (Nat.pos_of_ne_zero hq0))
      · rcases eq_or_ne N 0 with rfl | hN0
        · simp
        · have hset : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
            ext q
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
            omega
          rw [hset, Finset.sum_insert (by simp)]
          simpa using (hB ⟨N - 1, rfl⟩).trans (le_max_left B 0)
    rw [not_bddAbove_iff] at h_not_bdd
    obtain ⟨_, ⟨N₀, rfl⟩, hN₀⟩ := h_not_bdd (2 * (M + (Nat.totient 1 : ℝ) * ψ 1 + 1))
    have hev_large : ∀ᶠ N : ℕ in Filter.atTop,
        2 * (M + (Nat.totient 1 : ℝ) * ψ 1 + 1) ≤
          ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) * ψ q := by
      refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ hN₀.le.trans ?_⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hN)
        fun q hq _ ↦ mul_nonneg (Nat.cast_nonneg _) (hψ_nn q (Finset.mem_Icc.mp hq).1)
    obtain ⟨N, hDS_N, hN_ge2, hlarge⟩ :=
      (hDS.and_eventually ((Filter.eventually_ge_atTop 2).and hev_large)).exists
    have hsplit_tot : ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) * ψ q =
        (Nat.totient 1 : ℝ) * ψ 1 + ∑ q ∈ Finset.Icc 2 N, (Nat.totient q : ℝ) * ψ q := by
      have hset : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext q
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert (by simp)]
    have hsplit_Q : ∑ q ∈ Finset.Icc 2 N, (Nat.totient q : ℝ) * ψ q ≤
        ∑ q ∈ Finset.Icc 2 N, (Nat.totient q : ℝ) * ψQ q +
          (c / 2) * ∑ q ∈ Finset.Icc 2 N, (q : ℝ) * ψ q := by
      calc ∑ q ∈ Finset.Icc 2 N, (Nat.totient q : ℝ) * ψ q
          ≤ ∑ q ∈ Finset.Icc 2 N,
              ((Nat.totient q : ℝ) * ψQ q + (c / 2) * ((q : ℝ) * ψ q)) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
            have hq1 : 1 ≤ q := le_trans (by decide : 1 ≤ 2) hq2
            dsimp only [ψQ]
            split_ifs with hqQ
            · exact le_add_of_nonneg_right
                (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hψ_nn q hq1)))
            · rw [mul_zero, zero_add]
              have hlt : (Nat.totient q : ℝ) < (c / 2) * (q : ℝ) := by
                by_contra! hle
                exact hqQ ⟨hq2, hle⟩
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hlt.le (hψ_nn q hq1)
        _ = ∑ q ∈ Finset.Icc 2 N, (Nat.totient q : ℝ) * ψQ q +
              (c / 2) * ∑ q ∈ Finset.Icc 2 N, (q : ℝ) * ψ q := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hQ_bound : ∑ q ∈ Finset.Icc 2 N, (Nat.totient q : ℝ) * ψQ q ≤ M :=
      hsum.sum_le_tsum (Finset.Icc 2 N) fun q _ ↦ hsum_nn q
    have hq_sub : (c / 2) * ∑ q ∈ Finset.Icc 2 N, (q : ℝ) * ψ q ≤
        (1 / 2) * ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) * ψ q := by
      have hle_Icc : ∑ q ∈ Finset.Icc 2 N, (q : ℝ) * ψ q ≤
          ∑ q ∈ Finset.Icc 1 N, (q : ℝ) * ψ q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by decide))
          fun q hq _ ↦ mul_nonneg (Nat.cast_nonneg _) (hψ_nn q (Finset.mem_Icc.mp hq).1)
      have h1 : c * ∑ q ∈ Finset.Icc 2 N, (q : ℝ) * ψ q ≤
          ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) * ψ q :=
        (mul_le_mul_of_nonneg_left hle_Icc hc.le).trans hDS_N
      linarith
    have hcontra : ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) * ψ q ≤
        M + (Nat.totient 1 : ℝ) * ψ 1 +
          (1 / 2) * ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) * ψ q := by
      linarith [hsplit_tot, hsplit_Q, hQ_bound, hq_sub]
    linarith
  let ψ' : ℕ → ℝ := fun q ↦ min (ψQ q) (1 / (4 * (q : ℝ)))
  have hψ'_nn : ∀ q, 0 ≤ ψ' q := fun q ↦ by
    refine le_min ?_ (by positivity)
    dsimp only [ψQ]
    split_ifs with hqQ
    · exact hψ_nn q (le_trans (by decide : 1 ≤ 2) hqQ.1)
    · exact le_rfl
  have hψ'_le_ψ : ∀ q, 1 ≤ q → ψ' q ≤ ψ q := fun q hq ↦ by
    refine (min_le_left _ _).trans ?_
    dsimp only [ψQ]
    split_ifs
    · exact le_rfl
    · exact hψ_nn q hq
  have hψ'_le_inv : ∀ q, 2 ≤ q → ψ' q ≤ 1 / (4 * (q : ℝ)) := fun q _ ↦ min_le_right _ _
  have hψ'_tend : Tendsto ψ' Filter.atTop (𝓝 0) := by
    have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (𝓝 0) := tendsto_const_nhds
    have hinv : Tendsto (fun q : ℕ ↦ 1 / (4 * (q : ℝ))) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_four)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hinv (Eventually.of_forall hψ'_nn) ?_
    exact Eventually.of_forall (fun q ↦ min_le_right _ _)
  have hψ'_ratio : ∀ q : ℕ, (c / 2) * ((q : ℝ) * ψ' q) ≤ (Nat.totient q : ℝ) * ψ' q := fun q ↦ by
    dsimp only [ψ', ψQ]
    split_ifs with hqQ
    · have hmin_nn : 0 ≤ min (ψ q) (1 / (4 * (q : ℝ))) :=
        le_min (hψ_nn q (le_trans (by decide : 1 ≤ 2) hqQ.1)) (by positivity)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hqQ.2 hmin_nn
    · rw [min_eq_left (by positivity)]
      simp
  have hψ'_not_sum : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ' q) := by
    intro hsum'
    by_cases hfin : {q : ℕ | q ∈ Q ∧ 1 / (4 * (q : ℝ)) ≤ ψ q}.Finite
    · obtain ⟨N₁, hN₁⟩ := hfin.bddAbove
      refine hψQ_not_sum ((summable_nat_add_iff (N₁ + 1)).mp ?_)
      refine ((summable_nat_add_iff (N₁ + 1)).mpr hsum').congr fun k ↦ ?_
      let q := k + (N₁ + 1)
      change (Nat.totient q : ℝ) * ψ' q = (Nat.totient q : ℝ) * ψQ q
      dsimp only [ψ', ψQ]
      split_ifs with hqQ
      · have hlt : ψ q < 1 / (4 * (q : ℝ)) := by
          by_contra! hle
          have := hN₁ ⟨hqQ, hle⟩
          omega
        rw [min_eq_left hlt.le]
      · rw [min_eq_left (by positivity)]
    · rw [Set.not_finite] at hfin
      have h_tend0 : Tendsto (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ' q) Filter.atTop (𝓝 0) :=
        hsum'.tendsto_atTop_zero
      obtain ⟨N₂, hN₂⟩ :=
        Filter.eventually_atTop.mp (h_tend0.eventually (gt_mem_nhds (by positivity : 0 < c / 8)))
      obtain ⟨q, ⟨hqQ, hq_cap⟩, hq_not_le⟩ := (hfin.sdiff (Set.finite_Iic (max N₂ 1))).nonempty
      have hq_ge : N₂ ≤ q := by
        by_contra! hlt
        exact hq_not_le (mem_Iic.mpr (hlt.le.trans (le_max_left _ _)))
      have hq0 : 0 < q := by have := hqQ.1; omega
      have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
      have hψ'_val : ψ' q = 1 / (4 * (q : ℝ)) := by
        dsimp only [ψ', ψQ]
        simp only [hqQ, ↓reduceIte]
        exact min_eq_right hq_cap
      have hge_c8 : c / 8 ≤ (Nat.totient q : ℝ) * ψ' q := by
        rw [hψ'_val]
        calc c / 8 = (c / 2) * ((q : ℝ) * (1 / (4 * (q : ℝ)))) := by
              field_simp [hqR.ne']
              ring
          _ ≤ (Nat.totient q : ℝ) * (1 / (4 * (q : ℝ))) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hqQ.2 (by positivity)
      linarith [hN₂ q hq_ge]
  exact ⟨ψ', hψ'_nn, hψ'_le_ψ, hψ'_le_inv, hψ'_tend, hψ'_not_sum, hψ'_ratio⟩

private lemma volume_coprimeUnitApproxSet_pos_of_good {ψ' : ℕ → ℝ}
    (hψ'_nn : ∀ q : ℕ, 0 ≤ ψ' q) (hψ'_le : ∀ q : ℕ, 2 ≤ q → ψ' q ≤ 1 / (4 * (q : ℝ)))
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ' q))
    {c : ℝ} (hc : 0 < c)
    (hratio : ∀ q : ℕ, (c / 2) * ((q : ℝ) * ψ' q) ≤ (Nat.totient q : ℝ) * ψ' q) :
    0 < volume (coprimeUnitApproxSet ψ') := by
  let C : ℝ := 8 / c ^ 2
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := 1 / (1 + C)
  have hδ_pos : 0 < δ := by positivity
  let E := unitLevel ψ'
  let U_tail (N₀ : ℕ) : Set ℝ := ⋃ q ∈ {q : ℕ | N₀ ≤ q}, E q
  have htail_ge : ∀ N₀, 2 ≤ N₀ → ENNReal.ofReal δ ≤ volume (U_tail N₀) := by
    intro N₀ hN₀
    have h_not_bdd : ¬ BddAbove (Set.range fun N : ℕ ↦
        ∑ q ∈ Finset.Icc N₀ N, (volume (E q)).toReal) := by
      intro ⟨B, hB⟩
      apply hdiv
      let K : ℝ := ∑ q ∈ Finset.range N₀, (Nat.totient q : ℝ) * ψ' q
      refine summable_of_sum_range_le (c := K + max B 0)
        (fun q ↦ mul_nonneg (Nat.cast_nonneg _) (hψ'_nn q)) fun N ↦ ?_
      rcases le_or_gt N N₀ with hN | hN
      · have hle : ∑ q ∈ Finset.range N, (Nat.totient q : ℝ) * ψ' q ≤ K :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
            fun q _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hψ'_nn q)
        exact hle.trans (le_add_of_nonneg_right (le_max_right B 0))
      · have hsplit : Finset.range N = Finset.range N₀ ∪ Finset.Icc N₀ (N - 1) := by
          ext q
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
          omega
        have hdisj : Disjoint (Finset.range N₀) (Finset.Icc N₀ (N - 1)) :=
          Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
            simp only [Finset.mem_range] at hq1
            simp only [Finset.mem_Icc] at hq2
            omega
        rw [hsplit, Finset.sum_union hdisj]
        have htail_le : ∑ q ∈ Finset.Icc N₀ (N - 1), (Nat.totient q : ℝ) * ψ' q ≤
            ∑ q ∈ Finset.Icc N₀ (N - 1), (volume (E q)).toReal := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hq2 : 2 ≤ q := hN₀.trans (Finset.mem_Icc.mp hq).1
          rw [volume_unitLevel_eq hq2 (hψ'_nn q) (hψ'_le q hq2)]
          linarith [mul_nonneg (Nat.cast_nonneg q.totient) (hψ'_nn q)]
        exact add_le_add le_rfl (htail_le.trans ((hB ⟨N - 1, rfl⟩).trans (le_max_left B 0)))
    rw [not_bddAbove_iff] at h_not_bdd
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := h_not_bdd 1
    let P : Finset ℕ := Finset.Icc N₀ N
    have hP : ∀ q ∈ P, N₀ ≤ q ∧ 2 ≤ q := fun q hq ↦
      ⟨(Finset.mem_Icc.mp hq).1, hN₀.trans (Finset.mem_Icc.mp hq).1⟩
    let U := ⋃ q ∈ P, E q
    have hU_sub : U ⊆ Ioo (0 : ℝ) 1 :=
      iUnion₂_subset fun q hq ↦ unitLevel_subset_Ioo (hP q hq).2 (hψ'_le q (hP q hq).2)
    let f : ℝ → ℝ := fun x ↦ ∑ q ∈ P, (E q).indicator (fun _ ↦ 1) x
    have hind : ∀ q ∈ P, Integrable ((E q).indicator (fun _ ↦ (1 : ℝ))) := fun q hq ↦
      integrable_ind_Ioo (measurableSet_unitLevel ψ' q)
        (unitLevel_subset_Ioo (hP q hq).2 (hψ'_le q (hP q hq).2))
    have hf_sq : (fun x ↦ f x ^ 2) = fun x ↦
        ∑ q₁ ∈ P, ∑ q₂ ∈ P, (E q₁ ∩ E q₂).indicator (fun _ ↦ (1 : ℝ)) x := by
      funext x
      simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
      by_cases h1 : x ∈ E q₁ <;> by_cases h2 : x ∈ E q₂ <;> simp [h1, h2]
    have hinter : ∀ q₁ ∈ P, ∀ q₂ ∈ P,
        Integrable ((E q₁ ∩ E q₂).indicator (fun _ ↦ (1 : ℝ))) := fun q₁ hq₁ q₂ _ ↦
      integrable_ind_Ioo ((measurableSet_unitLevel ψ' q₁).inter (measurableSet_unitLevel ψ' q₂))
        (inter_subset_left.trans (unitLevel_subset_Ioo (hP q₁ hq₁).2 (hψ'_le q₁ (hP q₁ hq₁).2)))
    have hCS := sq_integral_le_measure_mul_integral_sq
      (Finset.measurableSet_biUnion P fun q _ ↦ measurableSet_unitLevel ψ' q)
      hU_sub (integrable_finsetSum P hind)
      (hf_sq ▸ integrable_finsetSum P fun q₁ hq₁ ↦ integrable_finsetSum P fun q₂ hq₂ ↦
        hinter q₁ hq₁ q₂ hq₂)
      (fun x hx ↦ Finset.sum_eq_zero fun q hq ↦
        Set.indicator_of_notMem (fun hm ↦ hx (mem_iUnion₂.mpr ⟨q, hq, hm⟩)) _)
    let A : ℝ := ∑ q ∈ P, (volume (E q)).toReal
    have hA_eq : ∫ x, f x = A :=
      (integral_finsetSum P hind).trans (Finset.sum_congr rfl fun q _ ↦ by
        rw [integral_indicator (measurableSet_unitLevel ψ' q), setIntegral_const,
          smul_eq_mul, mul_one, Measure.real_def])
    have hA1 : 1 ≤ A := hN.le
    have h_inter_C : ∀ q₁ ∈ P, ∀ q₂ ∈ P, q₁ < q₂ →
        (volume (E q₁ ∩ E q₂)).toReal ≤ C * ((volume (E q₁)).toReal * (volume (E q₂)).toReal) := by
      intro q₁ hq₁ q₂ hq₂ hlt
      have hq₁_2 := (hP q₁ hq₁).2
      have hq₂_2 := (hP q₂ hq₂).2
      have h1 := volume_unitLevel_inter_le hq₁_2 hlt (hψ'_nn q₁) (hψ'_nn q₂)
      have hv₁ : (volume (E q₁)).toReal = 2 * (Nat.totient q₁ : ℝ) * ψ' q₁ :=
        volume_unitLevel_eq hq₁_2 (hψ'_nn q₁) (hψ'_le q₁ hq₁_2)
      have hv₂ : (volume (E q₂)).toReal = 2 * (Nat.totient q₂ : ℝ) * ψ' q₂ :=
        volume_unitLevel_eq hq₂_2 (hψ'_nn q₂) (hψ'_le q₂ hq₂_2)
      have hr₁ : c * ((q₁ : ℝ) * ψ' q₁) ≤ (volume (E q₁)).toReal := by
        rw [hv₁, mul_assoc]
        linarith [hratio q₁]
      have hr₂ : c * ((q₂ : ℝ) * ψ' q₂) ≤ (volume (E q₂)).toReal := by
        rw [hv₂, mul_assoc]
        linarith [hratio q₂]
      calc (volume (E q₁ ∩ E q₂)).toReal
          ≤ 8 * ((q₁ : ℝ) * ψ' q₁) * ((q₂ : ℝ) * ψ' q₂) := h1
        _ = C * ((c * ((q₁ : ℝ) * ψ' q₁)) * (c * ((q₂ : ℝ) * ψ' q₂))) := by
            dsimp only [C]
            field_simp [hc.ne']
        _ ≤ C * ((volume (E q₁)).toReal * (volume (E q₂)).toReal) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hr₁ hr₂ ?_ ENNReal.toReal_nonneg) hC_pos.le
            exact mul_nonneg hc.le (mul_nonneg (Nat.cast_nonneg _) (hψ'_nn q₂))
    have hsq_le : ∫ x, f x ^ 2 ≤ A + C * A ^ 2 := by
      rw [hf_sq, integral_finsetSum P fun q₁ hq₁ ↦ integrable_finsetSum P fun q₂ hq₂ ↦
        hinter q₁ hq₁ q₂ hq₂]
      calc ∑ q₁ ∈ P, ∫ x, ∑ q₂ ∈ P, (E q₁ ∩ E q₂).indicator (fun _ ↦ (1 : ℝ)) x
          = ∑ q₁ ∈ P, ∑ q₂ ∈ P, (volume (E q₁ ∩ E q₂)).toReal := Finset.sum_congr rfl fun q₁ hq₁ ↦
            (integral_finsetSum P (hinter q₁ hq₁)).trans (Finset.sum_congr rfl fun q₂ _ ↦ by
              rw [integral_indicator ((measurableSet_unitLevel ψ' q₁).inter
                (measurableSet_unitLevel ψ' q₂)), setIntegral_const, smul_eq_mul, mul_one,
                Measure.real_def])
        _ ≤ ∑ q₁ ∈ P, ∑ q₂ ∈ P, ((if q₁ = q₂ then (volume (E q₁)).toReal else 0) +
              C * ((volume (E q₁)).toReal * (volume (E q₂)).toReal)) :=
            Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun q₂ hq₂ ↦ by
              split_ifs with heq
              · subst heq; rw [inter_self]; exact le_add_of_nonneg_right (by positivity)
              · rw [zero_add]
                rcases lt_or_gt_of_ne heq with hlt | hlt
                · exact h_inter_C q₁ hq₁ q₂ hq₂ hlt
                · rw [inter_comm, mul_comm (volume _).toReal]
                  exact h_inter_C q₂ hq₂ q₁ hq₁ hlt
        _ = A + C * A ^ 2 := by
            simp only [Finset.sum_add_distrib]
            congr 1
            · exact Finset.sum_congr rfl fun q₁ hq₁ ↦ by simp [hq₁]
            · simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]; rfl
    have hV_ge : δ ≤ (volume U).toReal := by
      rw [hA_eq] at hCS
      have h1 : A ^ 2 ≤ (volume U).toReal * ((1 + C) * A ^ 2) :=
        (hCS.trans (mul_le_mul_of_nonneg_left hsq_le ENNReal.toReal_nonneg)).trans
          (mul_le_mul_of_nonneg_left (by nlinarith) ENNReal.toReal_nonneg)
      have h4 : 1 ≤ (volume U).toReal * (1 + C) := by
        nlinarith [sq_pos_of_pos (one_pos.trans_le hA1)]
      dsimp only [δ]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hU_fin : volume U ≠ ⊤ :=
      ((measure_mono hU_sub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
    exact (ENNReal.ofReal_le_ofReal hV_ge).trans_eq (ENNReal.ofReal_toReal hU_fin) |>.trans
      (measure_mono (iUnion₂_subset fun q hq ↦ subset_iUnion₂_of_subset q (hP q hq).1 Subset.rfl))
  have htail_Ioo : ∀ N₀, 2 ≤ N₀ → U_tail N₀ ⊆ Ioo (0 : ℝ) 1 := fun N₀ hN₀ ↦
    iUnion₂_subset fun q hq ↦ unitLevel_subset_Ioo (hN₀.trans hq) (hψ'_le q (hN₀.trans hq))
  have hlim_sub : (⋂ N₀ : ℕ, U_tail (N₀ + 2)) ⊆ coprimeUnitApproxSet ψ' := by
    intro x hx
    rw [mem_iInter] at hx
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self (htail_Ioo 2 le_rfl (by simpa using hx 0))
    rw [mem_coprimeUnitApproxSet]
    refine ⟨hx_Icc, ?_⟩
    have hfreq_q :
        {q : ℕ | 0 < q ∧ ∃ a : ℕ, Nat.Coprime a q ∧ |x - (a : ℝ) / q| ≤ ψ' q}.Infinite := by
      rw [← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop]
      intro N
      obtain ⟨q, hq_ge, hxq⟩ := mem_iUnion₂.mp (hx N)
      have hqN : N ≤ q := le_trans (Nat.le_add_right N 2) hq_ge
      have hq2 : 2 ≤ q := le_trans (Nat.le_add_left 2 N) hq_ge
      rcases mem_iUnion₂.mp hxq with ⟨a, ha_mem, ha_ball⟩
      rw [Metric.mem_ball, Real.dist_eq] at ha_ball
      exact ⟨q, hqN, by omega, a, (coprimeFinset_bounds hq2 ha_mem).2.2, ha_ball.le⟩
    let S : Set (ℕ × ℕ) :=
      {pq : ℕ × ℕ | 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧ |x - (pq.1 : ℝ) / pq.2| ≤ ψ' pq.2}
    change S.Infinite
    classical
    have hex : ∀ q ∈ {q : ℕ | 0 < q ∧ ∃ a : ℕ, Nat.Coprime a q ∧ |x - (a : ℝ) / q| ≤ ψ' q},
        ∃ p : ℕ, (p, q) ∈ S := by
      rintro q ⟨hq, a, hcop, hdist⟩
      exact ⟨a, hq, hcop, hdist⟩
    let pOf : ℕ → ℕ := fun q ↦
      if hq : q ∈ {q : ℕ | 0 < q ∧ ∃ a : ℕ, Nat.Coprime a q ∧ |x - (a : ℝ) / q| ≤ ψ' q}
      then Classical.choose (hex q hq) else 0
    have hinj : Function.Injective (fun q : ℕ ↦ (pOf q, q)) := fun _ _ h ↦ congrArg Prod.snd h
    refine (hfreq_q.image hinj.injOn).mono ?_
    rintro _ ⟨q, hq, rfl⟩
    dsimp only [pOf]
    rw [dite_eq_left_of_eq_true (eq_true hq)]
    exact Classical.choose_spec (hex q hq)
  have hanti : Antitone (fun N₀ : ℕ ↦ U_tail (N₀ + 2)) := fun i j hij ↦
    iUnion₂_subset fun q (hq : j + 2 ≤ q) ↦
      subset_iUnion₂_of_subset q (le_trans (Nat.add_le_add_right hij 2) hq) Subset.rfl
  have hpos_iInf : ENNReal.ofReal δ ≤ volume (⋂ N₀ : ℕ, U_tail (N₀ + 2)) := by
    rw [hanti.measure_iInter (fun _ ↦ (MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_unitLevel ψ' _).nullMeasurableSet)
      ⟨0, by rw [Nat.zero_add]; exact ((measure_mono (htail_Ioo 2 le_rfl)).trans_lt
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne⟩]
    exact le_iInf fun N₀ ↦ htail_ge (N₀ + 2) (by omega)
  exact (ENNReal.ofReal_pos.mpr hδ_pos).trans_le (hpos_iInf.trans (measure_mono hlim_sub))

/-- **Classical 1941 Duffin–Schaeffer Divergence Theorem**: if $\psi : \mathbb{N} \to \mathbb{R}$
satisfies $\psi(q) \ge 0$ for all $q \ge 1$, $\sum_{q=1}^\infty \varphi(q)\,\psi(q) = \infty$, and
there exists $c > 0$ such that
$c \sum_{q=1}^N q\,\psi(q) \le \sum_{q=1}^N \varphi(q)\,\psi(q)$ for infinitely many $N$, then
$\mathrm{vol}\bigl(\mathcal{S}^{\mathrm{cop}}(\psi)\bigr) = 1$. -/
theorem volume_coprimeUnitApproxSet_eq_one_of_duffinSchaefferCondition {ψ : ℕ → ℝ}
    (hψ_nn : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q))
    {c : ℝ} (hc : 0 < c)
    (hDS : ∃ᶠ N : ℕ in Filter.atTop,
      c * ∑ q ∈ Finset.Icc 1 N, (q : ℝ) * ψ q ≤
        ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) * ψ q) :
    volume (coprimeUnitApproxSet ψ) = 1 := by
  obtain ⟨ψ', hψ'_nn, hψ'_le_ψ, hψ'_le_inv, hψ'_tend, hψ'_div, hψ'_ratio⟩ :=
    exists_good_truncation_clean hψ_nn hdiv hc hDS
  have hpos : 0 < volume (coprimeUnitApproxSet ψ') :=
    volume_coprimeUnitApproxSet_pos_of_good hψ'_nn hψ'_le_inv hψ'_div hc hψ'_ratio
  have h01 := volume_coprimeUnitApproxSet_eq_zero_or_one_of_tendsto_zero hψ'_tend
  have hvol' : volume (coprimeUnitApproxSet ψ') = 1 := h01.resolve_left hpos.ne'
  have hle1 : volume (coprimeUnitApproxSet ψ) ≤ 1 := by
    rw [coprimeUnitApproxSet_eq_coprimeApproximableSet_mul_inter_Icc]
    exact (measure_mono inter_subset_right).trans_eq (by rw [Real.volume_Icc]; norm_num)
  have hge1 : 1 ≤ volume (coprimeUnitApproxSet ψ) :=
    hvol'.symm.trans_le (measure_mono (coprimeUnitApproxSet_mono hψ'_le_ψ))
  exact le_antisymm hle1 hge1

/-- **Classical 1941 Duffin–Schaeffer $0$–$1$ Dichotomy**: under the assumption
$\exists c > 0,\ \exists^\infty N,\ c \sum_{q=1}^N q\,\psi(q) \le \sum_{q=1}^N
\varphi(q)\,\psi(q)$, either $\sum_{q=1}^\infty \varphi(q)\,\psi(q) < \infty$ and
$\mathrm{vol}\bigl(\mathcal{S}^{\mathrm{cop}}(\psi)\bigr) = 0$, or
$\sum_{q=1}^\infty \varphi(q)\,\psi(q) = \infty$ and
$\mathrm{vol}\bigl(\mathcal{S}^{\mathrm{cop}}(\psi)\bigr) = 1$. -/
theorem volume_coprimeUnitApproxSet_dichotomy_of_duffinSchaefferCondition {ψ : ℕ → ℝ}
    (hψ_nn : ∀ q, 1 ≤ q → 0 ≤ ψ q) {c : ℝ} (hc : 0 < c)
    (hDS : ∃ᶠ N : ℕ in Filter.atTop,
      c * ∑ q ∈ Finset.Icc 1 N, (q : ℝ) * ψ q ≤
        ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) * ψ q) :
    (Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q) ∧
        volume (coprimeUnitApproxSet ψ) = 0) ∨
      (¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q) ∧
        volume (coprimeUnitApproxSet ψ) = 1) := by
  by_cases hsum : Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q)
  · exact Or.inl ⟨hsum, volume_coprimeUnitApproxSet_eq_zero_of_summable hψ_nn hsum⟩
  · exact Or.inr ⟨hsum, volume_coprimeUnitApproxSet_eq_one_of_duffinSchaefferCondition
      hψ_nn hsum hc hDS⟩

end ClassicalDuffinSchaeffer

/-! ### Base Case and Hypothesis-Sharpness Counterexamples -/

section BaseAndSharpness

/-- **Base case ($\psi(q) = q^{-1}$)**: every real number $x \in [0, 1]$ admits infinitely many
coprime nonnegative rational approximations $|x - p / q| \le q^{-1}$, so
$\mathcal{S}^{\mathrm{cop}}(q \mapsto q^{-1}) = [0, 1]$. -/
theorem coprimeUnitApproxSet_inv_eq_Icc :
    coprimeUnitApproxSet (fun q : ℕ ↦ (q : ℝ)⁻¹) = Set.Icc 0 1 := by
  rw [coprimeUnitApproxSet_eq_coprimeApproximableSet_mul_inter_Icc]
  have huniv : coprimeApproximableSet (fun q : ℕ ↦ (q : ℝ) * (q : ℝ)⁻¹) = Set.univ := by
    refine eq_univ_of_univ_subset ?_
    rw [← coprimeApproximableSet_const_one_eq_univ]
    refine coprimeApproximableSet_mono fun q hq ↦ ?_
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
    rw [mul_inv_cancel₀ hqR]
  rw [huniv, univ_inter]

/-- **Base case full measure ($\psi(q) = q^{-1}$)**:
$\mathrm{vol}\bigl(\mathcal{S}^{\mathrm{cop}}(q \mapsto q^{-1})\bigr) = 1$. -/
theorem volume_coprimeUnitApproxSet_inv_eq_one :
    volume (coprimeUnitApproxSet (fun q : ℕ ↦ (q : ℝ)⁻¹)) = 1 := by
  rw [coprimeUnitApproxSet_inv_eq_Icc, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- **Sharpness counterexample (necessity of Euler's totient weight)**: there exists a nonnegative
function $\psi : \mathbb{N} \to \mathbb{R}_{\ge 0}$ whose unweighted series
$\sum_{q=0}^\infty q\,\psi(q) = \infty$ diverges, yet
$\mathrm{vol}\bigl(\mathcal{S}^{\mathrm{cop}}(\psi)\bigr) = 0$. -/
theorem exists_nonneg_not_summable_mul_volume_coprimeUnitApproxSet_eq_zero :
    ∃ ψ : ℕ → ℝ,
      (∀ q, 0 ≤ ψ q) ∧
        ¬ Summable (fun q : ℕ ↦ (q : ℝ) * ψ q) ∧
        volume (coprimeUnitApproxSet ψ) = 0 := by
  obtain ⟨ψ₀, hψ₀_nn, hψ₀_nsum, hψ₀_vol⟩ :=
    exists_nonneg_not_summable_volume_coprimeApproximableSet_eq_zero
  let ψ : ℕ → ℝ := fun q ↦ ψ₀ q / (q : ℝ)
  refine ⟨ψ, fun q ↦ div_nonneg (hψ₀_nn q) (Nat.cast_nonneg q), ?_, ?_⟩
  · intro hsum
    have hshift : Summable (fun k : ℕ ↦ ψ₀ (k + 1)) := by
      have h1 := (summable_nat_add_iff 1).mpr hsum
      refine h1.congr fun k ↦ ?_
      have hkR : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      exact mul_div_cancel₀ (ψ₀ (k + 1)) hkR
    exact hψ₀_nsum ((summable_nat_add_iff 1).mp hshift)
  · rw [coprimeUnitApproxSet_eq_coprimeApproximableSet_mul_inter_Icc]
    refine measure_mono_null (inter_subset_left.trans ?_) hψ₀_vol
    refine coprimeApproximableSet_mono fun q hq ↦ ?_
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
    exact (mul_div_cancel₀ (ψ₀ q) hqR).le

/-- **Sharpness counterexample (necessity of nonnegativity)**: for $\psi(q) = -q^{-1}$, the
unit-interval coprime approximable set is empty. -/
theorem coprimeUnitApproxSet_neg_inv_eq_empty :
    coprimeUnitApproxSet (fun q : ℕ ↦ -((q : ℝ)⁻¹)) = ∅ := by
  rw [coprimeUnitApproxSet_eq_coprimeApproximableSet_mul_inter_Icc, ← subset_empty_iff]
  refine inter_subset_left.trans ?_
  rw [← coprimeApproximableSet_neg_one_eq_empty]
  refine coprimeApproximableSet_mono fun q hq ↦ ?_
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
  rw [mul_neg, mul_inv_cancel₀ hqR]

/-- For $\psi(q) = -q^{-1}$, the totient-weighted series $\sum_q \varphi(q)\,\psi(q)$ diverges,
showing that the nonnegativity hypothesis $\psi(q) \ge 0$ for $q \ge 1$ cannot be omitted. -/
theorem not_summable_totient_mul_neg_inv :
    ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * -((q : ℝ)⁻¹)) := by
  have heq :
      (fun q : ℕ ↦ (Nat.totient q : ℝ) * -((q : ℝ)⁻¹)) =
        fun q : ℕ ↦ (Nat.totient q : ℝ) * (-1 : ℝ) / (q : ℝ) := by
    funext q
    ring
  rw [heq]
  exact not_summable_totient_mul_neg_one_div

end BaseAndSharpness

end DiophantineApproximation
