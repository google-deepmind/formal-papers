module

public import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.MeasureTheory.Geometric.MassTransference
import PaperLib.NumberTheory.DiophantineApproximation.Metric.Hausdorff
import Mathlib.Data.Nat.Prime.Int
import Mathlib.MeasureTheory.Covering.LiminfLimsup
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Primorial
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Duffin–Schaeffer Theorem and Coprime Metric Diophantine Approximation

This module develops the one-dimensional coprime $\psi$-approximable set
$\mathcal{W}^{\mathrm{cop}}(\psi) \subseteq \mathbb{R}$ and proves under standard Lean axioms:

- **Coprime resonant sets and $\limsup$ set** (`TauCeti.coprimeResonantSet`,
  `TauCeti.coprimeApproximableSet`): full membership, periodicity, negation, monotonicity,
  inclusion into `TauCeti.psiApproximableSet (Fin 1) ψ`, and open/closed ball bridges for
  $\psi(q) = q \varepsilon(q)$.
- **Convergent Duffin–Schaeffer, base case, 1D Jarník–Besicovitch, and sharpness counterexamples**:
  `TauCeti.volume_coprimeApproximableSet_eq_zero_of_summable`,
  `TauCeti.coprimeApproximableSet_const_one_eq_univ`,
  `TauCeti.hausdorffMeasure_psiApproximableSet_fin_one_rpow_neg_inter_Icc_eq_top`,
  `TauCeti.dimH_psiApproximableSet_fin_one_rpow_neg`,
  `TauCeti.exists_nonneg_not_summable_volume_coprimeApproximableSet_eq_zero`,
  `TauCeti.coprimeApproximableSet_neg_one_eq_empty`, and
  `TauCeti.not_summable_totient_mul_neg_one_div`.

## Main declarations

- `TauCeti.coprimeResonantSet`, `TauCeti.coprimeApproximableSet`: coprime level-$q$ resonant set
  and $\limsup$ approximable set on $\mathbb{R}$.
- `TauCeti.volume_coprimeApproximableSet_eq_zero_of_summable`: proved under standard Lean axioms,
  convergent
  Duffin–Schaeffer theorem.
- `TauCeti.coprimeApproximableSet_const_one_eq_univ`: base case under standard Lean axioms for
  $\psi \equiv 1$.
- `TauCeti.hausdorffMeasure_psiApproximableSet_fin_one_rpow_neg_inter_Icc_eq_top`,
  `TauCeti.dimH_psiApproximableSet_fin_one_rpow_neg`: proved under standard Lean axioms,
  one-dimensional Jarník–Besicovitch
  Hausdorff measure and dimension equality for $\tau \ge 1$.
- `TauCeti.exists_nonneg_not_summable_volume_coprimeApproximableSet_eq_zero`,
  `TauCeti.coprimeApproximableSet_neg_one_eq_empty`,
  `TauCeti.not_summable_totient_mul_neg_one_div`: sharpness under standard Lean axioms
  counterexamples.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology Nat

namespace TauCeti

/-! ### Coprime Resonant Sets and Coprime $\psi$-Approximable Sets -/

section Definitions

/-- The level-`q` coprime resonant set $\mathcal{A}^{\mathrm{cop}}(\psi, q) \subseteq \mathbb{R}$
consisting of real numbers $x$ admitting an integer $a \in \mathbb{Z}$ coprime to $q$ with
$|q x - a| \le \psi(q)$ (empty at $q = 0$). -/
def coprimeResonantSet (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  {x : ℝ | 0 < q ∧ ∃ a : ℤ, IsCoprime a (q : ℤ) ∧ |(q : ℝ) * x - a| ≤ ψ q}

/-- Explicit set-builder formula for `TauCeti.coprimeResonantSet`. -/
theorem coprimeResonantSet_def (ψ : ℕ → ℝ) (q : ℕ) :
    coprimeResonantSet ψ q =
      {x : ℝ | 0 < q ∧ ∃ a : ℤ, IsCoprime a (q : ℤ) ∧ |(q : ℝ) * x - a| ≤ ψ q} :=
  rfl

/-- Membership characterization for the coprime resonant set `TauCeti.coprimeResonantSet ψ q`. -/
@[simp, grind =]
theorem mem_coprimeResonantSet {ψ : ℕ → ℝ} {q : ℕ} {x : ℝ} :
    x ∈ coprimeResonantSet ψ q ↔
      0 < q ∧ ∃ a : ℤ, IsCoprime a (q : ℤ) ∧ |(q : ℝ) * x - a| ≤ ψ q :=
  Iff.rfl

/-- At denominator `0`, the coprime resonant set `TauCeti.coprimeResonantSet ψ 0` is empty. -/
@[simp]
theorem coprimeResonantSet_zero (ψ : ℕ → ℝ) : coprimeResonantSet ψ 0 = ∅ := by
  ext x; simp

/-- When $\psi(q) < 0$, the coprime resonant set at level $q$ is empty. -/
theorem coprimeResonantSet_eq_empty_of_neg {ψ : ℕ → ℝ} {q : ℕ} (hψ : ψ q < 0) :
    coprimeResonantSet ψ q = ∅ := by
  ext x
  simp only [mem_coprimeResonantSet, mem_empty_iff_false, iff_false, not_and, not_exists]
  exact fun _ a _ ha ↦ (abs_nonneg _).not_gt (ha.trans_lt hψ)

/-- Integer-translation invariance of `coprimeResonantSet`. -/
theorem add_intCast_mem_coprimeResonantSet_iff {ψ : ℕ → ℝ} {q : ℕ} {x : ℝ} (z : ℤ) :
    x + (z : ℝ) ∈ coprimeResonantSet ψ q ↔ x ∈ coprimeResonantSet ψ q := by
  simp only [mem_coprimeResonantSet]
  refine and_congr_right fun _ ↦ ⟨fun ⟨a, ha_cop, ha⟩ ↦ ⟨a - (q : ℤ) * z, ?_, ?_⟩,
    fun ⟨a, ha_cop, ha⟩ ↦ ⟨a + (q : ℤ) * z, ?_, ?_⟩⟩
  · simpa [sub_eq_add_neg, mul_comm (q : ℤ) z] using (ha_cop.add_mul_left_left (-z))
  · convert ha using 2; push_cast; ring
  · simpa [mul_comm (q : ℤ) z] using (ha_cop.add_mul_left_left z)
  · convert ha using 2; push_cast; ring

/-- Negation symmetry of `coprimeResonantSet`. -/
theorem neg_mem_coprimeResonantSet_iff {ψ : ℕ → ℝ} {q : ℕ} {x : ℝ} :
    (-x) ∈ coprimeResonantSet ψ q ↔ x ∈ coprimeResonantSet ψ q := by
  simp only [mem_coprimeResonantSet]
  refine and_congr_right fun _ ↦ ⟨fun ⟨a, ha_cop, ha⟩ ↦ ⟨-a, ha_cop.neg_left, ?_⟩,
    fun ⟨a, ha_cop, ha⟩ ↦ ⟨-a, ha_cop.neg_left, ?_⟩⟩ <;>
  · rw [← abs_neg]; convert ha using 2; push_cast; ring

/-- The one-dimensional coprime $\psi$-approximable set
$\mathcal{W}^{\mathrm{cop}}(\psi) \subseteq \mathbb{R}$, defined as the limit superior
$\limsup_{q \to \infty} \mathcal{A}^{\mathrm{cop}}(\psi, q)$. -/
def coprimeApproximableSet (ψ : ℕ → ℝ) : Set ℝ :=
  Filter.limsup (coprimeResonantSet ψ) Filter.atTop

/-- Explicit `Filter.limsup` formula for `TauCeti.coprimeApproximableSet`. -/
theorem coprimeApproximableSet_def (ψ : ℕ → ℝ) :
    coprimeApproximableSet ψ = Filter.limsup (coprimeResonantSet ψ) Filter.atTop :=
  rfl

/-- Filter-frequent membership characterization of `TauCeti.coprimeApproximableSet ψ` along
`Filter.atTop`. -/
@[grind =]
theorem mem_coprimeApproximableSet_iff_frequently {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ coprimeApproximableSet ψ ↔
      ∃ᶠ q : ℕ in Filter.atTop,
        0 < q ∧ ∃ a : ℤ, IsCoprime a (q : ℤ) ∧ |(q : ℝ) * x - a| ≤ ψ q := by
  simp [coprimeApproximableSet, mem_limsup_iff_frequently_mem]

/-- Membership in `coprimeApproximableSet` holds if and only if infinitely many positive
denominators $q \in \mathbb{N}$ admit coprime integer approximations within $\psi(q)$. -/
theorem mem_coprimeApproximableSet_iff_infinite {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ coprimeApproximableSet ψ ↔
      {q : ℕ | 0 < q ∧ ∃ a : ℤ,
        IsCoprime a (q : ℤ) ∧ |(q : ℝ) * x - a| ≤ ψ q}.Infinite := by
  rw [mem_coprimeApproximableSet_iff_frequently, Nat.frequently_atTop_iff_infinite]

/-- Integer-translation invariance of `coprimeApproximableSet`. -/
theorem add_intCast_mem_coprimeApproximableSet_iff {ψ : ℕ → ℝ} {x : ℝ} (z : ℤ) :
    x + (z : ℝ) ∈ coprimeApproximableSet ψ ↔ x ∈ coprimeApproximableSet ψ := by
  simp only [coprimeApproximableSet_def, mem_limsup_iff_frequently_mem,
    add_intCast_mem_coprimeResonantSet_iff]

/-- Negation symmetry of `coprimeApproximableSet`. -/
theorem neg_mem_coprimeApproximableSet_iff {ψ : ℕ → ℝ} {x : ℝ} :
    (-x) ∈ coprimeApproximableSet ψ ↔ x ∈ coprimeApproximableSet ψ := by
  simp only [coprimeApproximableSet_def, mem_limsup_iff_frequently_mem,
    neg_mem_coprimeResonantSet_iff]

/-- Eventual pointwise monotonicity of `coprimeApproximableSet` in the approximation function
$\psi$. -/
theorem coprimeApproximableSet_mono_eventually {ψ₁ ψ₂ : ℕ → ℝ}
    (hψ : ∀ᶠ q in Filter.atTop, 1 ≤ q → ψ₁ q ≤ ψ₂ q) :
    coprimeApproximableSet ψ₁ ⊆ coprimeApproximableSet ψ₂ := fun _ hx ↦ by
  rw [mem_coprimeApproximableSet_iff_frequently] at hx ⊢
  exact (hx.and_eventually hψ).mono fun _ ⟨⟨hq, a, ha_cop, ha⟩, hle⟩ ↦
    ⟨hq, a, ha_cop, ha.trans (hle hq)⟩

/-- Pointwise monotonicity of `coprimeApproximableSet` on positive denominators $q \ge 1$. -/
theorem coprimeApproximableSet_mono {ψ₁ ψ₂ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → ψ₁ q ≤ ψ₂ q) :
    coprimeApproximableSet ψ₁ ⊆ coprimeApproximableSet ψ₂ :=
  coprimeApproximableSet_mono_eventually (Eventually.of_forall hψ)

/-- Every coprime $\psi$-approximable real number is in particular $\psi$-approximable in dimension
one (`TauCeti.psiApproximableSet (Fin 1) ψ`). -/
theorem coprimeApproximableSet_subset_psiApproximableSet (ψ : ℕ → ℝ) :
    coprimeApproximableSet ψ ⊆
      (fun (x : ℝ) (_ : Fin 1) ↦ x) ⁻¹' psiApproximableSet (Fin 1) ψ := by
  intro x hx
  rw [mem_coprimeApproximableSet_iff_frequently] at hx
  rw [mem_preimage, mem_psiApproximableSet_iff_frequently]
  exact hx.mono fun q ⟨hq, a, _, ha⟩ ↦ ⟨hq, fun _ ↦ a, fun _ ↦ ha⟩

/-! #### Open and Closed Ball Radius Bridges for $\psi(q) = q \varepsilon(q)$ -/

private lemma abs_natCast_mul_sub_intCast {q : ℕ} (hq : 0 < q) (x : ℝ) (a : ℤ) :
    |(q : ℝ) * x - (a : ℝ)| = (q : ℝ) * |x - (a : ℝ) / (q : ℝ)| := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [show (q : ℝ) * x - (a : ℝ) = (q : ℝ) * (x - (a : ℝ) / (q : ℝ)) by
    field_simp [hqR.ne'], abs_mul, abs_of_pos hqR]

/-- Level-`q` equivalence between coprime resonant approximation at radius
$\psi(q) = q \varepsilon(q)$ and rational-center error $|x - a/q| \le \varepsilon(q)$. -/
theorem mem_coprimeResonantSet_mul_iff {ε : ℕ → ℝ} {q : ℕ} (hq : 0 < q) {x : ℝ} :
    x ∈ coprimeResonantSet (fun k ↦ (k : ℝ) * ε k) q ↔
      ∃ a : ℤ, IsCoprime a (q : ℤ) ∧ |x - (a : ℝ) / (q : ℝ)| ≤ ε q := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  simp only [mem_coprimeResonantSet, hq, true_and]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  rw [abs_natCast_mul_sub_intCast hq, mul_le_mul_iff_right₀ hqR]

/-- For $q > 0$, `coprimeResonantSet (fun k ↦ k * ε k) q` is the union of closed balls
centered at reduced rationals $a / q$ of radius $\varepsilon(q)$. -/
theorem coprimeResonantSet_mul_eq_biUnion_closedBall {ε : ℕ → ℝ} {q : ℕ} (hq : 0 < q) :
    coprimeResonantSet (fun k ↦ (k : ℝ) * ε k) q =
      ⋃ (a : ℤ) (_ : IsCoprime a (q : ℤ)),
        Metric.closedBall ((a : ℝ) / (q : ℝ)) (ε q) := by
  ext x
  simp only [mem_coprimeResonantSet_mul_iff hq, mem_iUnion, Metric.mem_closedBall, Real.dist_eq,
    exists_prop]

/-- Open balls centered at coprime rationals $a / q$ with radius $\varepsilon(q)$ lie in the
level-`q` coprime resonant set for $k \mapsto k \varepsilon(k)$. -/
theorem ball_subset_coprimeResonantSet_mul {ε : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    {a : ℤ} (ha : IsCoprime a (q : ℤ)) :
    Metric.ball ((a : ℝ) / (q : ℝ)) (ε q) ⊆
      coprimeResonantSet (fun k ↦ (k : ℝ) * ε k) q :=
  fun _ hx ↦ (mem_coprimeResonantSet_mul_iff hq).mpr
    ⟨a, ha, (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hx).le⟩

/-- Whenever $\varepsilon_1(q) < \varepsilon_2(q)$, the closed level-`q` coprime resonant set for
$\varepsilon_1$ is contained in the union of open balls of radius $\varepsilon_2(q)$. -/
theorem coprimeResonantSet_mul_subset_biUnion_ball {ε₁ ε₂ : ℕ → ℝ} {q : ℕ}
    (hε : ε₁ q < ε₂ q) :
    coprimeResonantSet (fun k ↦ (k : ℝ) * ε₁ k) q ⊆
      ⋃ (a : ℤ) (_ : IsCoprime a (q : ℤ)), Metric.ball ((a : ℝ) / (q : ℝ)) (ε₂ q) := by
  intro x hx
  have hq : 0 < q := (mem_coprimeResonantSet.mp hx).1
  obtain ⟨a, ha_cop, ha⟩ := (mem_coprimeResonantSet_mul_iff hq).mp hx
  exact mem_iUnion₂.mpr
    ⟨a, ha_cop, Metric.mem_ball.mpr ((Real.dist_eq _ _).symm ▸ ha.trans_lt hε)⟩

/-- Frequent membership characterization for `coprimeApproximableSet (fun k ↦ k * ε k)` in terms
of $|x - a/q| \le \varepsilon(q)$. -/
theorem mem_coprimeApproximableSet_mul_iff_frequently {ε : ℕ → ℝ} {x : ℝ} :
    x ∈ coprimeApproximableSet (fun k ↦ (k : ℝ) * ε k) ↔
      ∃ᶠ q : ℕ in Filter.atTop,
        0 < q ∧ ∃ a : ℤ, IsCoprime a (q : ℤ) ∧ |x - (a : ℝ) / (q : ℝ)| ≤ ε q := by
  rw [coprimeApproximableSet_def, mem_limsup_iff_frequently_mem]
  refine frequently_congr ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  simp only [mem_coprimeResonantSet_mul_iff hq, hq, true_and]

/-- Any $\limsup$ of unions of open balls $B(a/q, \varepsilon(q))$ over coprime numerators $a$ is
contained in `coprimeApproximableSet (fun k ↦ k * ε k)`. -/
theorem limsup_ball_subset_coprimeApproximableSet_mul (ε : ℕ → ℝ) :
    Filter.limsup (fun q : ℕ ↦ ⋃ (a : ℤ) (_ : IsCoprime a (q : ℤ)),
        Metric.ball ((a : ℝ) / (q : ℝ)) (ε q)) Filter.atTop ⊆
      coprimeApproximableSet (fun k ↦ (k : ℝ) * ε k) := by
  intro x hx
  rw [mem_limsup_iff_frequently_mem] at hx
  rw [coprimeApproximableSet_def, mem_limsup_iff_frequently_mem]
  refine (hx.and_eventually (eventually_gt_atTop 0)).mono fun q ⟨hqx, hq⟩ ↦ ?_
  obtain ⟨a, ha_cop, ha⟩ := mem_iUnion₂.mp hqx
  exact ball_subset_coprimeResonantSet_mul hq ha_cop ha

/-- If $\varepsilon_1(q) < \varepsilon_2(q)$ eventually, then
`coprimeApproximableSet (fun k ↦ k * ε₁ k)` is contained in the $\limsup$ of open balls
$B(a/q, \varepsilon_2(q))$. -/
theorem coprimeApproximableSet_mul_subset_limsup_ball {ε₁ ε₂ : ℕ → ℝ}
    (hε : ∀ᶠ q in Filter.atTop, ε₁ q < ε₂ q) :
    coprimeApproximableSet (fun k ↦ (k : ℝ) * ε₁ k) ⊆
      Filter.limsup (fun q : ℕ ↦ ⋃ (a : ℤ) (_ : IsCoprime a (q : ℤ)),
        Metric.ball ((a : ℝ) / (q : ℝ)) (ε₂ q)) Filter.atTop := by
  intro x hx
  rw [coprimeApproximableSet_def, mem_limsup_iff_frequently_mem] at hx
  rw [mem_limsup_iff_frequently_mem]
  exact (hx.and_eventually hε).mono fun q ⟨hxq, hqε⟩ ↦
    coprimeResonantSet_mul_subset_biUnion_ball hqε hxq

end Definitions

/-! ### standard Lean axioms Convergent Duffin–Schaeffer, Base Case, Jarník–Besicovitch, and
Sharpness -/

section StandardAxioms

private lemma univ_eq_iUnion_Ico_translates :
    (univ : Set ℝ) = ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' Ico 0 1 := by
  ext x
  simp only [mem_univ, mem_iUnion, mem_preimage, mem_Ico, true_iff]
  refine ⟨-⌊x⌋, ?_, ?_⟩
  · simp only [Int.cast_neg]; linarith [Int.floor_le x]
  · simp only [Int.cast_neg]; linarith [Int.lt_floor_add_one x]

private lemma volume_coprimeResonantSet_inter_Ico_le {ψ : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q) :
    volume (coprimeResonantSet ψ q ∩ Ico 0 1) ≤
      ENNReal.ofReal (2 * ((Nat.totient q : ℝ) * ψ q / (q : ℝ))) := by
  classical
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  let R : Finset ℕ := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
  have hR_card : R.card = Nat.totient q := by
    simp only [R, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  have hsub : coprimeResonantSet ψ q ∩ Ico 0 1 ⊆
      ⋃ r ∈ R, ⋃ k : ℤ,
        (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹'
          (Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) ∩
            Ico (-(k : ℝ)) (1 - (k : ℝ))) := by
    rintro x ⟨hx_res, hx_ico⟩
    obtain ⟨_, a, ha_cop, ha_le⟩ := mem_coprimeResonantSet.mp hx_res
    let k : ℤ := a / (q : ℤ)
    let rZ : ℤ := a % (q : ℤ)
    have hrZ_nn : 0 ≤ rZ := Int.emod_nonneg a hqZ
    have hrZ_lt : rZ < q := Int.emod_lt_of_pos a (by exact_mod_cast hq)
    let r : ℕ := rZ.toNat
    have hr_cast : (r : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nn
    have ha_eq : a = (q : ℤ) * k + (r : ℤ) := by
      rw [hr_cast]; exact (Int.mul_ediv_add_emod a q).symm
    have hr_cop : Nat.Coprime r q := by
      rw [← Nat.isCoprime_iff_coprime]
      have hcop' : IsCoprime ((r : ℤ) + (q : ℤ) * k) (q : ℤ) := by
        rw [add_comm, ← ha_eq]; exact ha_cop
      exact IsCoprime.add_mul_left_left_iff.mp hcop'
    refine mem_iUnion₂.mpr ⟨r,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr_cop⟩,
      mem_iUnion.mpr ⟨k, ?_, by linarith [hx_ico.1], by linarith [hx_ico.2]⟩⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    have hdiff :
        (x - (k : ℝ)) - (r : ℝ) / (q : ℝ) = ((q : ℝ) * x - (a : ℝ)) / (q : ℝ) := by
      have haR : (a : ℝ) = (q : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast ha_eq
      rw [haR]; field_simp [hqR.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hqR]
    exact div_le_div_of_nonneg_right ha_le hqR.le
  let I : ℤ → Set ℝ := fun k ↦ Ico (-(k : ℝ)) (1 - (k : ℝ))
  have hpiece : ∀ r ∈ R, volume (⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹'
      (Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) ∩ I k)) ≤
      ENNReal.ofReal (2 * (ψ q / (q : ℝ))) := fun r _ ↦ by
    let B := Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ))
    have hdisj : Pairwise (fun k₁ k₂ : ℤ ↦ Disjoint (B ∩ I k₁) (B ∩ I k₂)) := by
      intro k₁ k₂ hne; rw [Set.disjoint_iff]; rintro y ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩
      rw [Set.mem_Ico] at hy1 hy2
      rcases lt_or_gt_of_ne hne with h | h
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
        linarith [hy1.2, hy2.1]
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
        linarith [hy1.1, hy2.2]
    have hmeas : ∀ k : ℤ, MeasurableSet (B ∩ I k) := fun _ ↦
      measurableSet_closedBall.inter measurableSet_Ico
    calc volume (⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹' (B ∩ I k))
        ≤ ∑' k : ℤ, volume ((fun x : ℝ ↦ x - (k : ℝ)) ⁻¹' (B ∩ I k)) :=
          measure_iUnion_le _
      _ = ∑' k : ℤ, volume (B ∩ I k) := by
          congr 1; funext k
          simpa [sub_eq_add_neg] using measure_preimage_add_right volume (-(k : ℝ)) (B ∩ I k)
      _ = volume (⋃ k : ℤ, (B ∩ I k)) := (measure_iUnion hdisj hmeas).symm
      _ ≤ volume B := measure_mono (iUnion_subset fun _ ↦ inter_subset_left)
      _ = ENNReal.ofReal (2 * (ψ q / (q : ℝ))) := by rw [Real.volume_closedBall]
  calc volume (coprimeResonantSet ψ q ∩ Ico 0 1)
      ≤ volume (⋃ r ∈ R, ⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹'
          (Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) ∩ I k)) :=
        measure_mono hsub
    _ ≤ ∑ r ∈ R, volume (⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹'
          (Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) ∩ I k)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ R, ENNReal.ofReal (2 * (ψ q / (q : ℝ))) := Finset.sum_le_sum hpiece
    _ = (Nat.totient q : ℝ≥0∞) * ENNReal.ofReal (2 * (ψ q / (q : ℝ))) := by
        rw [Finset.sum_const, hR_card, nsmul_eq_mul]
    _ = ENNReal.ofReal (2 * ((Nat.totient q : ℝ) * ψ q / (q : ℝ))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring

/-- **Convergent Duffin–Schaeffer theorem** (under standard Lean axioms): if $\psi : \mathbb{N}
\to \mathbb{R}$
satisfies $\psi(q) \ge 0$ for all $q \ge 1$ and
$\sum_{q=1}^\infty \frac{\varphi(q)\,\psi(q)}{q} < \infty$, then the coprime $\psi$-approximable
set $\mathcal{W}^{\mathrm{cop}}(\psi)$ has Lebesgue measure zero. -/
theorem volume_coprimeApproximableSet_eq_zero_of_summable {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hsum : Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ))) :
    volume (coprimeApproximableSet ψ) = 0 := by
  have hico : volume (coprimeApproximableSet ψ ∩ Ico 0 1) = 0 := by
    have hinter : coprimeApproximableSet ψ ∩ Ico 0 1 ⊆
        Filter.limsup (fun q : ℕ ↦ coprimeResonantSet ψ q ∩ Ico 0 1) Filter.atTop := by
      rintro x ⟨hx, hxic⟩
      rw [coprimeApproximableSet_def, mem_limsup_iff_frequently_mem] at hx
      exact mem_limsup_iff_frequently_mem.2 (hx.mono fun _ hq ↦ ⟨hq, hxic⟩)
    refine measure_mono_null hinter (measure_limsup_atTop_eq_zero ?_)
    have hsum2 : Summable (fun q : ℕ ↦ if q = 0 then (0 : ℝ) else
        2 * ((Nat.totient q : ℝ) * ψ q / (q : ℝ))) := by
      rw [← summable_nat_add_iff 1]
      simpa using (summable_nat_add_iff 1).mpr (hsum.mul_left 2)
    have hnn2 : ∀ q : ℕ, 0 ≤ if q = 0 then (0 : ℝ) else
        2 * ((Nat.totient q : ℝ) * ψ q / (q : ℝ)) := fun q ↦ by
      split_ifs with hq
      · exact le_rfl
      · exact mul_nonneg zero_le_two (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (hψ q (Nat.pos_of_ne_zero hq))) (Nat.cast_nonneg _))
    have hbound : ∀ q : ℕ, volume (coprimeResonantSet ψ q ∩ Ico 0 1) ≤
        ENNReal.ofReal (if q = 0 then (0 : ℝ) else
          2 * ((Nat.totient q : ℝ) * ψ q / (q : ℝ))) := by
      rintro (_ | q)
      · simp
      · simpa using volume_coprimeResonantSet_inter_Ico_le (ψ := ψ) (Nat.succ_pos q)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn2 hsum2]
    exact ENNReal.ofReal_ne_top
  have hcov : coprimeApproximableSet ψ ⊆
      ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' (coprimeApproximableSet ψ ∩ Ico 0 1) :=
    fun x hx ↦ by
      obtain ⟨z, hz⟩ := mem_iUnion.mp (univ_eq_iUnion_Ico_translates ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨z, (add_intCast_mem_coprimeApproximableSet_iff z).mpr hx, hz⟩
  refine measure_mono_null hcov (measure_iUnion_null_iff.mpr fun z ↦ ?_)
  rwa [measure_preimage_add_right]

/-- **Base case ($\psi \equiv 1$, under standard Lean axioms)**: every real number admits
infinitely many prime
denominators $p$ with a coprime numerator $a$ satisfying $|p x - a| \le 1$, so
$\mathcal{W}^{\mathrm{cop}}(1) = \mathbb{R}$. -/
theorem coprimeApproximableSet_const_one_eq_univ :
    coprimeApproximableSet (fun _ ↦ 1) = Set.univ := by
  ext x
  simp only [mem_coprimeApproximableSet_iff_frequently, mem_univ, iff_true, frequently_atTop]
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2)
  have hp2 : 2 ≤ p := (le_max_right N 2).trans hpN
  let a₀ : ℤ := ⌊(p : ℝ) * x⌋
  have hfl : (a₀ : ℝ) ≤ (p : ℝ) * x := Int.floor_le ((p : ℝ) * x)
  have hlt : (p : ℝ) * x < (a₀ : ℝ) + 1 := Int.lt_floor_add_one ((p : ℝ) * x)
  refine ⟨p, (le_max_left N 2).trans hpN, hp.pos, ?_⟩
  by_cases hdvd : (p : ℤ) ∣ a₀
  · refine ⟨a₀ + 1, ?_, ?_⟩
    · have hndvd : ¬ (p : ℤ) ∣ a₀ + 1 := fun h ↦ by
        have h1 : (p : ℤ) ∣ 1 := by simpa using dvd_sub h hdvd
        have hp_le : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos h1
        omega
      exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd).symm
    · rw [Int.cast_add, Int.cast_one, abs_le]; exact ⟨by linarith, by linarith⟩
  · refine ⟨a₀, ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hdvd).symm, ?_⟩
    rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-! #### standard Lean axioms One-Dimensional Jarník–Besicovitch Hausdorff Dimension Equality
-/

private lemma equiv_fin_one_approx_set (τ : ℝ) :
    ((IsometryEquiv.funUnique (Fin 1) ℝ).symm) ''
        {x : ℝ | ∃ᶠ q : ℕ in Filter.atTop,
          0 < q ∧ ∃ a : ℤ, |(q : ℝ) * x - a| ≤ (q : ℝ) ^ (-τ)} =
      psiApproximableSet (Fin 1) (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) := by
  ext θ
  simp only [mem_image, mem_ofPred_eq, mem_psiApproximableSet_iff_frequently]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.mono fun q ⟨hq, a, ha⟩ ↦ ⟨hq, fun _ ↦ a, fun _ ↦ ha⟩
  · intro hθ
    refine ⟨θ 0, hθ.mono fun q ⟨hq, p, hp⟩ ↦ ⟨hq, p 0, hp 0⟩, ?_⟩
    ext i; fin_cases i; rfl

private lemma tendsto_denom_pair_atTop
    (e : (Σ q : {q : ℕ // 1 ≤ q}, Fin (q.val + 1)) ≃ ℕ) :
    Tendsto (fun i : ℕ ↦ (e.symm i).1.val) Filter.atTop Filter.atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro Q
  let F : Finset (Σ q : {q : ℕ // 1 ≤ q}, Fin (q.val + 1)) :=
    Finset.sigma ((Finset.Icc 1 Q).attach.map
      ⟨fun q ↦ ⟨q.val, (Finset.mem_Icc.mp q.property).1⟩,
        fun _ _ h ↦ Subtype.ext (by simpa using h)⟩)
      (fun _ ↦ Finset.univ)
  let S : Finset ℕ := F.image (fun p ↦ e p)
  refine ⟨S.sup id + 1, fun i hi ↦ ?_⟩
  by_contra! hlt
  have hmemF : e.symm i ∈ F := by
    dsimp only [F]
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_map.mpr ⟨⟨(e.symm i).1.val,
      Finset.mem_Icc.mpr ⟨(e.symm i).1.property, hlt.le⟩⟩,
      Finset.mem_attach _ _, rfl⟩, Finset.mem_univ _⟩
  have himemS : i ∈ S := Finset.mem_image.mpr ⟨e.symm i, hmemF, e.apply_symm_apply i⟩
  have hle := Finset.le_sup (f := id) himemS
  dsimp only [id_eq] at hle
  omega

private lemma dirichlet_irrational_mem_limsup_ball {τ : ℝ} (hτ1 : 0 < τ + 1)
    (e : (Σ q : {q : ℕ // 1 ≤ q}, Fin (q.val + 1)) ≃ ℕ)
    {y : ℝ} (hy_ioo : y ∈ Ioo (0 : ℝ) 1) (hy_irr : Irrational y) :
    y ∈ Filter.limsup (fun i : ℕ ↦
      Metric.ball (((e.symm i).2.val : ℝ) / ((e.symm i).1.val : ℝ))
        ((((e.symm i).1.val : ℝ) ^ (-(τ + 1))) ^ (2 / (τ + 1)))) Filter.atTop := by
  classical
  let P := Σ q : {q : ℕ // 1 ≤ q}, Fin (q.val + 1)
  have hr_rpow : ∀ i : ℕ,
      (((e.symm i).1.val : ℝ) ^ (-(τ + 1))) ^ (2 / (τ + 1)) =
        ((e.symm i).1.val : ℝ) ^ (-2 : ℝ) := fun i ↦ by
    have hqR : (0 : ℝ) < (e.symm i).1.val := Nat.cast_pos.mpr (e.symm i).1.property
    rw [← Real.rpow_mul hqR.le]; congr 1; field_simp [hτ1.ne']
  have hinf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hy_irr
  have hmin_pos : 0 < min y (1 - y) := lt_min hy_ioo.1 (sub_pos.mpr hy_ioo.2)
  have hfin_small : {q : ℚ | |y - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 ∧
      min y (1 - y) ≤ 1 / (q.den : ℝ) ^ 2}.Finite := by
    let B := (Metric.isBounded_closedBall (x := y) (r := 1)).finite_setOf_rat_den_le
      ⌈Real.sqrt (min y (1 - y))⁻¹⌉₊
    refine B.subset fun q ⟨hq_lt, hq_ge⟩ ↦ ⟨?_, ?_⟩
    · have hden_pos : (0 : ℝ) < q.den := by exact_mod_cast q.pos
      have hsq : (q.den : ℝ) ^ 2 ≤ (min y (1 - y))⁻¹ := by
        rw [one_div] at hq_ge
        exact (le_inv_comm₀ hmin_pos (sq_pos_of_pos hden_pos)).mp hq_ge
      exact_mod_cast (Real.le_sqrt_of_sq_le hsq).trans (Nat.le_ceil _)
    · rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
      have hden1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
      have h1 : (1 : ℝ) / (q.den : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      exact (hq_lt.trans_le h1).le
  have hsub_good : {q : ℚ | |y - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2} \
      {q : ℚ | |y - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 ∧
        min y (1 - y) ≤ 1 / (q.den : ℝ) ^ 2} ⊆
      {q : ℚ | |y - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 ∧
        1 / (q.den : ℝ) ^ 2 < min y (1 - y)} :=
    fun q ⟨hq1, hq2⟩ ↦ ⟨hq1, lt_of_not_ge fun hge ↦ hq2 ⟨hq1, hge⟩⟩
  have hinf_good : {q : ℚ | |y - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 ∧
      1 / (q.den : ℝ) ^ 2 < min y (1 - y)}.Infinite :=
    (hinf.sdiff hfin_small).mono hsub_good
  have hq_bounds : ∀ {q : ℚ},
      |y - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 → 1 / (q.den : ℝ) ^ 2 < min y (1 - y) →
      0 ≤ q.num ∧ q.num.toNat ≤ q.den := fun {q} hq1 hq2 ↦ by
    have hlt : |(q : ℝ) - y| < min y (1 - y) := by rw [abs_sub_comm]; exact hq1.trans hq2
    have hyq : 0 < (q : ℝ) ∧ (q : ℝ) < 1 := by
      rcases abs_lt.mp hlt with ⟨_, _⟩
      exact ⟨by linarith [min_le_left y (1 - y)], by linarith [min_le_right y (1 - y)]⟩
    have hden_pos : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    rw [Rat.cast_def] at hyq
    have hnum_pos : 0 < q.num := by exact_mod_cast (div_pos_iff_of_pos_right hden_pos).mp hyq.1
    have hnum_lt : q.num < (q.den : ℤ) := by exact_mod_cast (div_lt_one hden_pos).mp hyq.2
    exact ⟨hnum_pos.le, by omega⟩
  let f : ℚ → ℕ := fun q ↦
    if h : 0 ≤ q.num ∧ q.num.toNat ≤ q.den then
      e ⟨⟨q.den, q.pos⟩, ⟨q.num.toNat, Nat.lt_succ_of_le h.2⟩⟩
    else 0
  have hinf_idx : {i : ℕ | y ∈
      Metric.ball (((e.symm i).2.val : ℝ) / ((e.symm i).1.val : ℝ))
        ((((e.symm i).1.val : ℝ) ^ (-(τ + 1))) ^ (2 / (τ + 1)))}.Infinite := by
    refine (hinf_good.image (f := f) ?_).mono ?_
    · intro q₁ hq₁ q₂ hq₂ heq
      have hb₁ := hq_bounds hq₁.1 hq₁.2
      have hb₂ := hq_bounds hq₂.1 hq₂.2
      have hf₁ : f q₁ =
          e ⟨⟨q₁.den, q₁.pos⟩, ⟨q₁.num.toNat, Nat.lt_succ_of_le hb₁.2⟩⟩ := by
        dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hb₁)]
      have hf₂ : f q₂ =
          e ⟨⟨q₂.den, q₂.pos⟩, ⟨q₂.num.toNat, Nat.lt_succ_of_le hb₂.2⟩⟩ := by
        dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hb₂)]
      rw [hf₁, hf₂] at heq
      have heq' := e.injective heq
      have hden : q₁.den = q₂.den := congrArg (fun p : P ↦ p.1.val) heq'
      have hnum_nat : q₁.num.toNat = q₂.num.toNat := by
        simpa using congrArg (fun p : P ↦ p.2.val) heq'
      have hnum : q₁.num = q₂.num := by omega
      exact Rat.ext hnum hden
    · rintro _ ⟨q, hq, rfl⟩
      have hb := hq_bounds hq.1 hq.2
      have hf : f q = e ⟨⟨q.den, q.pos⟩, ⟨q.num.toNat, Nat.lt_succ_of_le hb.2⟩⟩ := by
        dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hb)]
      rw [hf, mem_ofPred_eq, Metric.mem_ball, Real.dist_eq, hr_rpow, e.symm_apply_apply]
      have hcast : ((q.num.toNat : ℝ) / (q.den : ℝ)) = (q : ℝ) := by
        rw [Rat.cast_def]; congr 1; exact_mod_cast Int.toNat_of_nonneg hb.1
      rw [hcast]
      have hden_pos : (0 : ℝ) < q.den := by exact_mod_cast q.pos
      simpa [Real.rpow_neg hden_pos.le, one_div] using hq.1
  rw [mem_limsup_iff_frequently_mem, Nat.frequently_atTop_iff_infinite]
  exact hinf_idx

/-- **standard Lean axioms 1D Jarník–Besicovitch Hausdorff measure divergence at critical
dimension**: for
every real $\tau > 1$, the $\frac{2}{\tau + 1}$-dimensional Hausdorff measure of
$\{x \in \mathbb{R} : \exists^\infty q \ge 1,\ \exists a \in \mathbb{Z},\ |q x - a| \le q^{-\tau}\}
\cap [0, 1]$ equals $+\infty$, proved unconditionally under standard Lean axioms via Dirichlet's
approximation
theorem and the Beresnevich–Velani mass transference principle. -/
theorem hausdorffMeasure_psiApproximableSet_fin_one_rpow_neg_inter_Icc_eq_top {τ : ℝ}
    (hτ : 1 < τ) :
    μH[2 / (τ + 1)]
        ({x : ℝ | ∃ᶠ q : ℕ in Filter.atTop,
          0 < q ∧ ∃ a : ℤ, |(q : ℝ) * x - a| ≤ (q : ℝ) ^ (-τ)} ∩ Icc 0 1) = ⊤ := by
  classical
  let s : ℝ := 2 / (τ + 1)
  have hτ1 : 0 < τ + 1 := by linarith
  have hs0 : 0 < s := div_pos two_pos hτ1
  have hs1 : s < 1 := (div_lt_one hτ1).mpr (by linarith)
  let P := Σ q : {q : ℕ // 1 ≤ q}, Fin (q.val + 1)
  have hP_inf : Infinite P :=
    Infinite.of_injective (fun q : ℕ ↦ (⟨⟨q + 1, Nat.succ_pos q⟩, 0⟩ : P))
      (fun _ _ h ↦ by simpa using congrArg (fun p : P ↦ p.1.val) h)
  let e : P ≃ ℕ := Classical.arbitrary (P ≃ ℕ)
  let q_of : ℕ → ℕ := fun i ↦ (e.symm i).1.val
  let a_of : ℕ → ℕ := fun i ↦ (e.symm i).2.val
  have hq_pos : ∀ i : ℕ, 1 ≤ q_of i := fun i ↦ (e.symm i).1.property
  have ha_le : ∀ i : ℕ, a_of i ≤ q_of i := fun i ↦ Nat.lt_succ_iff.mp (e.symm i).2.isLt
  let x : ℕ → ℝ := fun i ↦ (a_of i : ℝ) / (q_of i : ℝ)
  let r : ℕ → ℝ := fun i ↦ (q_of i : ℝ) ^ (-(τ + 1))
  have hx_cube : ∀ i : ℕ, x i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    have hqR : (0 : ℝ) < q_of i := Nat.cast_pos.mpr (hq_pos i)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hqR.le,
      (div_le_one hqR).mpr (Nat.cast_le.mpr (ha_le i))⟩
  have hr_pos : ∀ i : ℕ, 0 < r i := fun i ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hq_pos i)) _
  have hq_tend : Tendsto q_of Filter.atTop Filter.atTop := tendsto_denom_pair_atTop e
  have hr_tend : Tendsto r Filter.atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hτ1).comp tendsto_natCast_atTop_atTop).comp hq_tend
  have hfull : ∀ z ∈ Icc (0 : ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      (volume.restrict (Icc 0 1))
        (Metric.ball z ρ ∩ Filter.limsup (fun i ↦ Metric.ball (x i) (r i ^ s)) Filter.atTop) =
        (volume.restrict (Icc 0 1)) (Metric.ball z ρ) := by
    intro z _ ρ _
    let L : Set ℝ := Filter.limsup (fun i ↦ Metric.ball (x i) (r i ^ s)) Filter.atTop
    have hnull_compl : volume (Icc (0 : ℝ) 1 \ L) = 0 := by
      have hsub_null :
          Icc (0 : ℝ) 1 \ L ⊆ ({0, 1} : Set ℝ) ∪ Set.range ((↑) : ℚ → ℝ) := by
        intro y ⟨hy_icc, hy_not⟩
        by_cases hy0 : y = 0; · exact Or.inl (Or.inl hy0)
        by_cases hy1 : y = 1; · exact Or.inl (Or.inr hy1)
        by_cases hy_irr : Irrational y
        · exact absurd (dirichlet_irrational_mem_limsup_ball hτ1 e
            ⟨lt_of_le_of_ne hy_icc.1 (Ne.symm hy0), lt_of_le_of_ne hy_icc.2 hy1⟩ hy_irr) hy_not
        · exact Or.inr (by simpa [Irrational] using hy_irr)
      exact measure_mono_null hsub_null (Set.Countable.measure_zero
        (((Set.toFinite ({0, 1} : Set ℝ)).countable).union (Set.countable_range _)) volume)
    have hnull_restrict : (volume.restrict (Icc 0 1)) Lᶜ = 0 := by
      rw [Measure.restrict_apply' measurableSet_Icc]
      convert hnull_compl using 2
      ext y; simp [and_comm]
    change (volume.restrict (Icc 0 1)) (Metric.ball z ρ ∩ L) =
      (volume.restrict (Icc 0 1)) (Metric.ball z ρ)
    rw [show Metric.ball z ρ ∩ L = Metric.ball z ρ \ Lᶜ by ext y; simp,
      measure_sdiff_null hnull_restrict]
  have htop_gauge := MeasureTheory.gaugeHausdorffMeasure_inter_limsup_Icc_rpow_eq_top hs0 hs1
    hx_cube hr_pos hr_tend hfull (z := 0) ⟨le_rfl, zero_le_one⟩ (ρ := 2) two_pos
  have hsub_target :
      Metric.ball (0 : ℝ) 2 ∩ Icc (0 : ℝ) 1 ∩
          Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop ⊆
        {y : ℝ | ∃ᶠ q : ℕ in Filter.atTop,
          0 < q ∧ ∃ a : ℤ, |(q : ℝ) * y - a| ≤ (q : ℝ) ^ (-τ)} ∩ Icc 0 1 := by
    rintro y ⟨⟨_, hy_icc⟩, hy_lim⟩
    refine ⟨?_, hy_icc⟩
    rw [mem_limsup_iff_frequently_mem] at hy_lim
    rw [mem_ofPred_eq, frequently_atTop]
    intro N
    obtain ⟨i, hi_mem, hi_ge⟩ := (hy_lim.and_eventually (hq_tend.eventually_ge_atTop N)).exists
    refine ⟨q_of i, hi_ge, hq_pos i, (a_of i : ℤ), ?_⟩
    have hqR : (0 : ℝ) < q_of i := Nat.cast_pos.mpr (hq_pos i)
    have hdist : |y - (a_of i : ℝ) / (q_of i : ℝ)| < (q_of i : ℝ) ^ (-(τ + 1)) := by
      simpa [x, r, Real.dist_eq] using Metric.mem_ball.mp hi_mem
    rw [abs_natCast_mul_sub_intCast (hq_pos i)]
    calc (q_of i : ℝ) * |y - ((a_of i : ℤ) : ℝ) / (q_of i : ℝ)|
        ≤ (q_of i : ℝ) * (q_of i : ℝ) ^ (-(τ + 1)) := by
          simpa [Int.cast_natCast] using mul_le_mul_of_nonneg_left hdist.le hqR.le
      _ = (q_of i : ℝ) ^ (-τ) := by
          nth_rw 1 [← Real.rpow_one (q_of i : ℝ)]
          rw [← Real.rpow_add hqR]; congr 1; ring
  have htop_target :
      gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ s)
          ({y : ℝ | ∃ᶠ q : ℕ in Filter.atTop,
            0 < q ∧ ∃ a : ℤ, |(q : ℝ) * y - a| ≤ (q : ℝ) ^ (-τ)} ∩ Icc 0 1) = ⊤ :=
    eq_top_iff.mpr (htop_gauge.ge.trans (measure_mono hsub_target))
  rwa [MeasureTheory.gaugeHausdorffMeasure_rpow hs0] at htop_target

/-- **standard Lean axioms 1D Jarník–Besicovitch Hausdorff dimension equality**: for every real
$\tau \ge 1$,
$\dim_{\mathrm{H}}(\{x \in \mathbb{R} : \exists^\infty q \ge 1,\ \exists a \in \mathbb{Z},\
|q x - a| \le q^{-\tau}\}) = \frac{2}{\tau + 1}$. -/
theorem dimH_psiApproximableSet_fin_one_rpow_neg {τ : ℝ} (hτ : 1 ≤ τ) :
    dimH {x : ℝ | ∃ᶠ q : ℕ in Filter.atTop,
        0 < q ∧ ∃ a : ℤ, |(q : ℝ) * x - a| ≤ (q : ℝ) ^ (-τ)} =
      ENNReal.ofReal (2 / (τ + 1)) := by
  let S : Set ℝ := {x : ℝ | ∃ᶠ q : ℕ in Filter.atTop,
    0 < q ∧ ∃ a : ℤ, |(q : ℝ) * x - a| ≤ (q : ℝ) ^ (-τ)}
  let e : ℝ ≃ᵢ (Fin 1 → ℝ) := (IsometryEquiv.funUnique (Fin 1) ℝ).symm
  rcases hτ.eq_or_lt with rfl | hτ_gt
  · have h_eq_univ : e '' S = univ := by
      rw [equiv_fin_one_approx_set 1]
      exact psiApproximableSet_rpow_neg_eq_univ (ι := Fin 1) (by simp)
    have hS_univ : S = univ := by
      have := congrArg (e.symm '' ·) h_eq_univ
      simpa [Set.image_image, e] using this
    change dimH S = ENNReal.ofReal (2 / (1 + 1))
    rw [hS_univ, Real.dimH_univ, show (2 : ℝ) / (1 + 1) = 1 by norm_num, ENNReal.ofReal_one]
  · have hτ_fin : (Fintype.card (Fin 1) : ℝ)⁻¹ < τ := by simpa using hτ_gt
    have hupper : dimH S ≤ ENNReal.ofReal (2 / (τ + 1)) := by
      rw [← e.dimH_image, equiv_fin_one_approx_set τ]
      calc dimH (psiApproximableSet (Fin 1) (fun q : ℕ ↦ (q : ℝ) ^ (-τ)))
          ≤ ENNReal.ofReal (((Fintype.card (Fin 1) : ℝ) + 1) / (τ + 1)) :=
            dimH_psiApproximableSet_rpow_neg_le (ι := Fin 1) hτ_fin
        _ = ENNReal.ofReal (2 / (τ + 1)) := by norm_num
    have hlower : ENNReal.ofReal (2 / (τ + 1)) ≤ dimH S := by
      have hτ1 : 0 < τ + 1 := by linarith
      let d : ℝ≥0 := ⟨2 / (τ + 1), (div_pos two_pos hτ1).le⟩
      have htop : μH[(d : ℝ≥0)] (S ∩ Icc 0 1) = ⊤ :=
        hausdorffMeasure_psiApproximableSet_fin_one_rpow_neg_inter_Icc_eq_top hτ_gt
      have hd_eq : (d : ℝ≥0∞) = ENNReal.ofReal (2 / (τ + 1)) :=
        ENNReal.ofReal_coe_nnreal.symm
      rw [← hd_eq]
      exact (le_dimH_of_hausdorffMeasure_eq_top htop).trans (dimH_mono inter_subset_left)
    exact le_antisymm hupper hlower

/-! #### Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

private lemma totient_div_primorial_eq_prod (n : ℕ) :
    (Nat.totient (primorial n) : ℝ) / (primorial n : ℝ) =
      ∏ p ∈ Nat.primesLE n, (1 - (p : ℝ)⁻¹) := by
  have hpos : (0 : ℝ) < primorial n := Nat.cast_pos.mpr (primorial_pos n)
  have htot := Nat.totient_eq_mul_prod_factors (primorial n)
  have htotR : (Nat.totient (primorial n) : ℝ) =
      (primorial n : ℝ) * ∏ p ∈ (primorial n).primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := congrArg ((↑) : ℚ → ℝ) htot
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast] using hq
  rw [htotR, mul_div_cancel_left₀ _ hpos.ne', primeFactors_primorial n]

private lemma tendsto_totient_div_primorial_zero :
    Tendsto (fun n : ℕ ↦ (Nat.totient (primorial n) : ℝ) / (primorial n : ℝ))
      Filter.atTop (𝓝 0) := by
  simp_rw [totient_div_primorial_eq_prod]
  have ht := Nat.tendsto_prod_primesLE_filter_notMem_one_sub_inv_inv_atTop ∅
  have ht' : Tendsto (fun n ↦ (∏ p ∈ Nat.primesLE n, (1 - (p : ℝ)⁻¹))⁻¹)
      Filter.atTop Filter.atTop := by
    simpa [Finset.prod_inv_distrib] using ht
  simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp ht'

private lemma exists_primorial_seq :
    ∃ m : ℕ → ℕ, StrictMono (fun k ↦ primorial (m k)) ∧
      ∀ k : ℕ, (Nat.totient (primorial (m k)) : ℝ) / (primorial (m k) : ℝ) ≤
        (1 / 2 : ℝ) ^ k := by
  have hstep : ∀ (k m_prev : ℕ), ∃ m : ℕ, primorial m_prev < primorial m ∧
      (Nat.totient (primorial m) : ℝ) / (primorial m : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro k m_prev
    obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (m_prev + 1)
    obtain ⟨M, hM⟩ := (tendsto_totient_div_primorial_zero.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1)))).exists_forall_of_atTop
    let m := max p M
    refine ⟨m, ?_, (hM m (le_max_right p M)).le⟩
    have hdvd : primorial m_prev ∣ primorial m :=
      primorial_dvd_primorial ((Nat.le_of_lt (Nat.lt_of_succ_le hp_gt)).trans (le_max_left p M))
    have hp_dvd : p ∣ primorial m := hp_prime.dvd_primorial_iff.mpr (le_max_left p M)
    have hp_ndvd : ¬ p ∣ primorial m_prev := fun h ↦ by
      have := hp_prime.dvd_primorial_iff.mp h; omega
    exact lt_of_le_of_ne (Nat.le_of_dvd (primorial_pos m) hdvd) (fun h ↦ hp_ndvd (h ▸ hp_dvd))
  obtain ⟨m₀, hm₀⟩ := (tendsto_totient_div_primorial_zero.eventually
    (gt_mem_nhds one_pos)).exists_forall_of_atTop
  choose next hnext_lt hnext_le using hstep
  let m : ℕ → ℕ := Nat.rec m₀ (fun k prev ↦ next k prev)
  refine ⟨m, strictMono_nat_of_lt_succ fun k ↦ hnext_lt k (m k), fun k ↦ ?_⟩
  cases k with
  | zero => simpa [m] using (hm₀ m₀ le_rfl).le
  | succ k => exact hnext_le k (m k)

/-- **Sharpness counterexample (necessity of the $\varphi(q)/q$ totient weight, in Lean with
standard axioms)**:
there exists a nonnegative, primorial-supported approximation function $\psi : \mathbb{N} \to
\mathbb{R}_{\ge 0}$ with $\sum_{q=0}^\infty \psi(q) = \infty$ (`¬ Summable ψ`) whose coprime
approximable set nonetheless has Lebesgue measure zero (`volume (coprimeApproximableSet ψ) = 0`),
showing that the $\varphi(q)/q$ factor in Duffin–Schaeffer's theorem cannot be omitted. -/
theorem exists_nonneg_not_summable_volume_coprimeApproximableSet_eq_zero :
    ∃ ψ : ℕ → ℝ,
      (∀ q, 0 ≤ ψ q) ∧ ¬ Summable ψ ∧ volume (coprimeApproximableSet ψ) = 0 := by
  classical
  obtain ⟨m, hQ_strict, hQ_le⟩ := exists_primorial_seq
  let Q : ℕ → ℕ := fun k ↦ primorial (m k)
  let ψ : ℕ → ℝ := Set.indicator (Set.range Q) (fun _ ↦ (1 : ℝ))
  have hψ_nn : ∀ q : ℕ, 0 ≤ ψ q := fun q ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) q
  have hψ_nsum : ¬ Summable ψ := fun hsum ↦ by
    have ht0 : Tendsto ψ Filter.atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have ht1 : Tendsto (fun k ↦ ψ (Q k)) Filter.atTop (𝓝 0) :=
      ht0.comp hQ_strict.tendsto_atTop
    have hconst : (fun k ↦ ψ (Q k)) = fun _ ↦ (1 : ℝ) := funext fun k ↦
      Set.indicator_of_mem (show Q k ∈ Set.range Q from ⟨k, rfl⟩) _
    rw [hconst] at ht1
    exact one_ne_zero (tendsto_const_nhds_iff.mp ht1)
  have hweighted_sum : Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ)) := by
    let g : ℕ → ℝ := fun q ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ)
    change Summable g
    have hsupp : ∀ q : ℕ, q ∉ Set.range Q → g q = 0 := fun q hq ↦ by
      simp [g, ψ, Set.indicator_of_notMem hq]
    have hg_comp : Summable (fun k : ℕ ↦ g (Q k)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hψ_nn _)) (Nat.cast_nonneg _)
      · have hψk : ψ (Q k) = 1 :=
          Set.indicator_of_mem (show Q k ∈ Set.range Q from ⟨k, rfl⟩) _
        simpa [g, hψk, mul_one, Q] using hQ_le k
    have h_ind : Set.indicator (Set.range Q) g = g := Set.indicator_eq_self.mpr
      fun q hq ↦ by by_contra hmem; exact hq (hsupp q hmem)
    have h_sub : Summable (fun x : Set.range Q ↦ g x.val) :=
      (Equiv.ofInjective Q hQ_strict.injective).summable_iff.mp hg_comp
    rw [← h_ind]
    exact (summable_subtype_iff_indicator (s := Set.range Q)).mp h_sub
  exact ⟨ψ, hψ_nn, hψ_nsum,
    volume_coprimeApproximableSet_eq_zero_of_summable (fun q _ ↦ hψ_nn q) hweighted_sum⟩

/-- **Sharpness counterexample (necessity of nonnegativity, under standard Lean axioms)**: when
$\psi \equiv -1$,
every level-$q$ coprime resonant set is empty, so $\mathcal{W}^{\mathrm{cop}}(-1) = \emptyset$. -/
theorem coprimeApproximableSet_neg_one_eq_empty :
    coprimeApproximableSet (fun _ ↦ -1) = ∅ := by
  ext x
  simp only [mem_coprimeApproximableSet_iff_frequently, mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨q, -, a, -, ha⟩ := hx.exists
  linarith [abs_nonneg ((q : ℝ) * x - a)]

/-- For $\psi \equiv -1$, the weighted series $\sum_q \varphi(q)\psi(q)/q$ nonetheless diverges,
confirming that the nonnegativity hypothesis on $\psi$ in Duffin–Schaeffer's theorem is
essential. -/
theorem not_summable_totient_mul_neg_one_div :
    ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * (-1 : ℝ) / (q : ℝ)) := fun hsum ↦ by
  have ht0 := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2)
  have hp_mem := hN p ((le_max_left N 2).trans hpN)
  rw [dist_zero_right, Real.norm_eq_abs] at hp_mem
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (le_max_right N 2).trans hpN
  have hp_pos : (0 : ℝ) < p := by linarith
  have htot : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [htot, mul_neg_one, abs_div, abs_neg, abs_of_pos hp_pos,
    abs_of_nonneg (by linarith)] at hp_mem
  have hge : (1 / 2 : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]; linarith
  linarith

end StandardAxioms

end TauCeti
