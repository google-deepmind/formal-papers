module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.Inhomogeneous
public import Mathlib.Data.Nat.Totient
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.MeasureTheory.Covering.LiminfLimsup
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Weak Inhomogeneous Duffin–Schaeffer Conjecture and Metric Estimates

This module develops the one-dimensional inhomogeneous $\Psi$-approximable set
$\mathcal{W}_{\mathrm{inhom}}(\gamma, \Psi) \subseteq \mathbb{R}$ consisting of real numbers
$\alpha$ for which $\|n\alpha - \gamma\| < \Psi(n)$ holds for infinitely many $n \ge 1$, together
with the canonical `Prop` formulation of the weak inhomogeneous Duffin–Schaeffer conjecture
(`TauCeti.WeakInhomogeneousDuffinSchaeffer`) and unconditional results proved under standard Lean
axioms:

- **Inhomogeneous resonant sets and $\limsup$ set** (`TauCeti.inhomResonantSet`,
  `TauCeti.inhomApproximableSet`): membership characterizations, shift/translation symmetries,
  monotonicity, and equivalence with `DiophantineApproximation.inhomApproximableSet 1 1`.
- **Canonical open-conjecture predicate** (`TauCeti.WeakInhomogeneousDuffinSchaefferAt`,
  `TauCeti.WeakInhomogeneousDuffinSchaeffer`): if $\Psi(n) \ge 0$ for all $n \ge 1$ and
  $\sum_{n=1}^\infty \frac{\varphi(n)}{n}\Psi(n) = \infty$, then $\alpha \in
  \mathcal{W}_{\mathrm{inhom}}(\gamma, \Psi)$ for Lebesgue almost every $\alpha \in \mathbb{R}$.
- **Unconditional measure-zero and full-measure results**:
  - `TauCeti.volume_inhomApproximableSet_eq_zero_of_summable`: first Borel–Cantelli convergent
    half when $\sum_n \Psi(n) < \infty$.
  - `TauCeti.ae_mem_inhomApproximableSet_const` and
    `TauCeti.weakInhomogeneousDuffinSchaefferAt_const`: unconditional full-measure base case for
    every positive constant $\Psi \equiv c > 0$ via Kronecker's approximation theorem.
  - `TauCeti.inhomApproximableSet_eq_univ_of_half_lt_frequently`: full-space membership when
    $\Psi(n) > 1/2$ infinitely often.
  - Sharpness counterexamples (`TauCeti.inhomApproximableSet_neg_one_eq_empty`,
    `TauCeti.not_summable_totient_mul_const_div`, `TauCeti.zero_notMem_inhomApproximableSet_half`)
    confirming the necessity of nonnegativity and of the almost-everywhere quantifier.

## Main declarations

- `TauCeti.inhomResonantSet`, `TauCeti.inhomApproximableSet`,
  `TauCeti.mem_diophantineInhomApproximableSet_one_one_iff`: level-$n$ inhomogeneous resonant set,
  $\limsup$ approximable set on $\mathbb{R}$, and $1 \times 1$ unit-cube bridge.
- `TauCeti.WeakInhomogeneousDuffinSchaefferAt`, `TauCeti.WeakInhomogeneousDuffinSchaeffer`:
  canonical `Prop` predicates for the weak inhomogeneous Duffin–Schaeffer conjecture.
- `TauCeti.volume_inhomResonantSet_inter_Ico_le`,
  `TauCeti.volume_inhomApproximableSet_eq_zero_of_summable`: measure bound and convergent
  Borel–Cantelli theorem.
- `TauCeti.ae_mem_inhomApproximableSet_const`, `TauCeti.weakInhomogeneousDuffinSchaefferAt_const`,
  `TauCeti.inhomApproximableSet_eq_univ_of_half_lt_frequently`: unconditional positive results.
- `TauCeti.inhomApproximableSet_neg_one_eq_empty`, `TauCeti.not_summable_totient_mul_const_div`,
  `TauCeti.zero_notMem_inhomApproximableSet_half`: hypothesis-sharpness counterexamples.

## References

* Sam Chow, Owen Jones, *A note on the $p$-adic inhomogeneous Littlewood conjecture*,
  arXiv:2610.15809 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal Topology

namespace TauCeti

/-! ### Inhomogeneous Resonant Sets and Approximable Sets -/

section Definitions

/-- The level-`n` inhomogeneous resonant set $\mathcal{A}_{\mathrm{inhom}}(\gamma, \Psi, n)
\subseteq \mathbb{R}$ consisting of real numbers $\alpha$ satisfying
$\|n\alpha - \gamma\| < \Psi(n)$ (empty at $n = 0$). -/
@[expose] def inhomResonantSet (γ : ℝ) (Ψ : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {α : ℝ | 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n}

/-- Explicit set-builder formula for `TauCeti.inhomResonantSet`. -/
theorem inhomResonantSet_def (γ : ℝ) (Ψ : ℕ → ℝ) (n : ℕ) :
    inhomResonantSet γ Ψ n =
      {α : ℝ | 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n} :=
  rfl

/-- Membership characterization for `TauCeti.inhomResonantSet γ Ψ n`. -/
@[simp, grind =]
theorem mem_inhomResonantSet {γ : ℝ} {Ψ : ℕ → ℝ} {n : ℕ} {α : ℝ} :
    α ∈ inhomResonantSet γ Ψ n ↔ 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n :=
  Iff.rfl

/-- At `n = 0`, `TauCeti.inhomResonantSet γ Ψ 0` is empty. -/
@[simp]
theorem inhomResonantSet_zero (γ : ℝ) (Ψ : ℕ → ℝ) : inhomResonantSet γ Ψ 0 = ∅ := by
  ext α
  simp

/-- When $\Psi(n) \le 0$, the level-$n$ inhomogeneous resonant set is empty. -/
theorem inhomResonantSet_eq_empty_of_nonpos {γ : ℝ} {Ψ : ℕ → ℝ} {n : ℕ} (hΨ : Ψ n ≤ 0) :
    inhomResonantSet γ Ψ n = ∅ := by
  ext α
  simp only [mem_inhomResonantSet, mem_empty_iff_false, iff_false, not_and]
  exact fun _ hlt ↦ (Real.distInt_nonneg _).not_gt (hlt.trans_le hΨ)

/-- Integer-translation invariance of `TauCeti.inhomResonantSet`. -/
theorem add_intCast_mem_inhomResonantSet_iff {γ : ℝ} {Ψ : ℕ → ℝ} {n : ℕ} {α : ℝ} (z : ℤ) :
    α + (z : ℝ) ∈ inhomResonantSet γ Ψ n ↔ α ∈ inhomResonantSet γ Ψ n := by
  simp only [mem_inhomResonantSet]
  refine and_congr_right fun _ ↦ ?_
  have hEq : (n : ℝ) * (α + (z : ℝ)) - γ = ((n : ℝ) * α - γ) + (((n : ℤ) * z : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hEq, Real.distInt_add_intCast]

/-- Simultaneous negation symmetry of `TauCeti.inhomResonantSet`. -/
theorem neg_mem_inhomResonantSet_neg_iff {γ : ℝ} {Ψ : ℕ → ℝ} {n : ℕ} {α : ℝ} :
    (-α) ∈ inhomResonantSet (-γ) Ψ n ↔ α ∈ inhomResonantSet γ Ψ n := by
  simp only [mem_inhomResonantSet]
  refine and_congr_right fun _ ↦ ?_
  rw [show (n : ℝ) * (-α) - (-γ) = -((n : ℝ) * α - γ) by ring, Real.distInt_neg]

/-- Shifting the inhomogeneous parameter $\gamma$ by an integer does not change
`TauCeti.inhomResonantSet`. -/
@[simp]
theorem inhomResonantSet_add_intCast_shift (γ : ℝ) (m : ℤ) (Ψ : ℕ → ℝ) (n : ℕ) :
    inhomResonantSet (γ + (m : ℝ)) Ψ n = inhomResonantSet γ Ψ n := by
  ext α
  simp only [mem_inhomResonantSet, sub_add_eq_sub_sub, Real.distInt_sub_intCast]

/-- The one-dimensional inhomogeneous $\Psi$-approximable set
$\mathcal{W}_{\mathrm{inhom}}(\gamma, \Psi) \subseteq \mathbb{R}$, defined as the limit superior
$\limsup_{n \to \infty} \mathcal{A}_{\mathrm{inhom}}(\gamma, \Psi, n)$. -/
@[expose] def inhomApproximableSet (γ : ℝ) (Ψ : ℕ → ℝ) : Set ℝ :=
  Filter.limsup (inhomResonantSet γ Ψ) Filter.atTop

/-- Explicit `Filter.limsup` formula for `TauCeti.inhomApproximableSet`. -/
theorem inhomApproximableSet_def (γ : ℝ) (Ψ : ℕ → ℝ) :
    inhomApproximableSet γ Ψ = Filter.limsup (inhomResonantSet γ Ψ) Filter.atTop :=
  rfl

/-- Filter-frequent membership characterization of `TauCeti.inhomApproximableSet γ Ψ` along
`Filter.atTop`. -/
@[grind =]
theorem mem_inhomApproximableSet_iff_frequently {γ : ℝ} {Ψ : ℕ → ℝ} {α : ℝ} :
    α ∈ inhomApproximableSet γ Ψ ↔
      ∃ᶠ n : ℕ in Filter.atTop, 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n := by
  simp [inhomApproximableSet, mem_limsup_iff_frequently_mem]

/-- Infinitely-many-solutions characterization of `TauCeti.inhomApproximableSet γ Ψ`. -/
theorem mem_inhomApproximableSet_iff_infinite {γ : ℝ} {Ψ : ℕ → ℝ} {α : ℝ} :
    α ∈ inhomApproximableSet γ Ψ ↔
      {n : ℕ | 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n}.Infinite := by
  rw [mem_inhomApproximableSet_iff_frequently, Nat.frequently_atTop_iff_infinite]

/-- Integer-translation invariance of `TauCeti.inhomApproximableSet`. -/
theorem add_intCast_mem_inhomApproximableSet_iff {γ : ℝ} {Ψ : ℕ → ℝ} {α : ℝ} (z : ℤ) :
    α + (z : ℝ) ∈ inhomApproximableSet γ Ψ ↔ α ∈ inhomApproximableSet γ Ψ := by
  simp only [inhomApproximableSet_def, mem_limsup_iff_frequently_mem,
    add_intCast_mem_inhomResonantSet_iff]

/-- Simultaneous negation symmetry of `TauCeti.inhomApproximableSet`. -/
theorem neg_mem_inhomApproximableSet_neg_iff {γ : ℝ} {Ψ : ℕ → ℝ} {α : ℝ} :
    (-α) ∈ inhomApproximableSet (-γ) Ψ ↔ α ∈ inhomApproximableSet γ Ψ := by
  simp only [inhomApproximableSet_def, mem_limsup_iff_frequently_mem,
    neg_mem_inhomResonantSet_neg_iff]

/-- Shifting $\gamma$ by an integer does not change `TauCeti.inhomApproximableSet`. -/
@[simp]
theorem inhomApproximableSet_add_intCast_shift (γ : ℝ) (m : ℤ) (Ψ : ℕ → ℝ) :
    inhomApproximableSet (γ + (m : ℝ)) Ψ = inhomApproximableSet γ Ψ := by
  rw [inhomApproximableSet_def, inhomApproximableSet_def]
  congr 1
  funext n
  exact inhomResonantSet_add_intCast_shift γ m Ψ n

/-- Eventual pointwise monotonicity of `TauCeti.inhomApproximableSet` in $\Psi$. -/
theorem inhomApproximableSet_mono_eventually {γ : ℝ} {Ψ₁ Ψ₂ : ℕ → ℝ}
    (hΨ : ∀ᶠ n in Filter.atTop, 1 ≤ n → Ψ₁ n ≤ Ψ₂ n) :
    inhomApproximableSet γ Ψ₁ ⊆ inhomApproximableSet γ Ψ₂ := fun _ hα ↦ by
  rw [mem_inhomApproximableSet_iff_frequently] at hα ⊢
  exact (hα.and_eventually hΨ).mono fun _ ⟨⟨hn, hlt⟩, hle⟩ ↦ ⟨hn, hlt.trans_le (hle hn)⟩

/-- Pointwise monotonicity of `TauCeti.inhomApproximableSet` on $n \ge 1$. -/
theorem inhomApproximableSet_mono {γ : ℝ} {Ψ₁ Ψ₂ : ℕ → ℝ}
    (hΨ : ∀ n, 1 ≤ n → Ψ₁ n ≤ Ψ₂ n) :
    inhomApproximableSet γ Ψ₁ ⊆ inhomApproximableSet γ Ψ₂ :=
  inhomApproximableSet_mono_eventually (Eventually.of_forall hΨ)

/-- Bridge relating the canonical $1 \times 1$ metric linear-form approximable set
`DiophantineApproximation.inhomApproximableSet 1 1` on $[0, 1)$ with `TauCeti.inhomApproximableSet`
at $\pm \gamma$. -/
theorem mem_diophantineInhomApproximableSet_one_one_iff {γ : ℝ} {ψ : ℕ → ℝ}
    {x : Fin 1 × Fin 1 → ℝ} :
    x ∈ DiophantineApproximation.inhomApproximableSet 1 1 (fun _ ↦ γ) ψ ↔
      x (0, 0) ∈ Set.Ico 0 1 ∧
        (x (0, 0) ∈ inhomApproximableSet γ ψ ∨ x (0, 0) ∈ inhomApproximableSet (-γ) ψ) := by
  have hx_cube : x ∈ DiophantineApproximation.unitCube (Fin 1 × Fin 1) ↔
      x (0, 0) ∈ Set.Ico 0 1 := by
    simp only [DiophantineApproximation.mem_unitCube, Prod.forall, Fin.forall_fin_one, Set.mem_Ico]
  have hlevel : ∀ (n : ℕ) (hn : 1 ≤ n) (hx : x (0, 0) ∈ Set.Ico 0 1),
      (∃ q ∈ Int.shellFinset (Fin 1) n,
        x ∈ DiophantineApproximation.inhomLinearFormSet 1 1 (fun _ ↦ γ) q (ψ (Int.supNorm q))) ↔
      (x (0, 0) ∈ inhomResonantSet γ ψ n ∨ x (0, 0) ∈ inhomResonantSet (-γ) ψ n) := by
    intro n hn hx
    have hpos : ∀ q : Fin 1 → ℤ, q = (fun _ ↦ (n : ℤ)) → Int.supNorm q = n := fun q hq ↦ by
      rw [hq, Int.supNorm_fin_one]; simp
    have hneg : ∀ q : Fin 1 → ℤ, q = (fun _ ↦ -(n : ℤ)) → Int.supNorm q = n := fun q hq ↦ by
      rw [hq, Int.supNorm_fin_one]; simp
    have hdist : ∀ (c : ℝ),
        Real.distInt ((n : ℝ) * x (0, 0) - c) < ψ n ↔
          ∃ p : ℤ, |(n : ℝ) * x (0, 0) - (p : ℝ) - c| < ψ n := fun c ↦ by
      refine ⟨fun h ↦ ⟨round ((n : ℝ) * x (0, 0) - c), by
          rw [Real.distInt_def] at h; simpa [sub_right_comm] using h⟩,
        fun ⟨p, hp⟩ ↦ (Real.distInt_le_abs_sub_int _ p).trans_lt (by
          simpa [sub_right_comm] using hp)⟩
    constructor
    · rintro ⟨q, hq_sh, -, p, hp⟩
      have hsup : (q 0).natAbs = n := by
        simpa [Int.supNorm_fin_one] using Int.mem_shellFinset.mp hq_sh
      rcases Int.natAbs_eq (q 0) with hq0 | hq0
      · have hq_eq : q = fun _ ↦ (n : ℤ) := funext fun i ↦ by rw [Fin.eq_zero i, hq0, hsup]
        left; refine ⟨hn, (hdist γ).mpr ⟨p 0, ?_⟩⟩
        have h0 := hp 0
        rw [hpos q hq_eq] at h0
        simpa [hq_eq, DiophantineApproximation.realLinearForm_apply] using h0
      · have hq_eq : q = fun _ ↦ -(n : ℤ) := funext fun i ↦ by
          rw [Fin.eq_zero i]; linarith [show (q 0) = -(n : ℤ) by omega]
        right; refine ⟨hn, (hdist (-γ)).mpr ⟨-p 0, ?_⟩⟩
        have h0 := hp 0
        rw [hneg q hq_eq] at h0
        simp only [hq_eq, DiophantineApproximation.realLinearForm_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Int.cast_neg, Int.cast_natCast] at h0
        have hsub : (n : ℝ) * x (0, 0) - ((-p 0 : ℤ) : ℝ) - -γ =
            -(-(n : ℝ) * x (0, 0) - (p 0 : ℝ) - γ) := by push_cast; ring
        rwa [hsub, abs_neg]
    · rintro (hres | hres)
      · obtain ⟨p0, hp0⟩ := (hdist γ).mp (mem_inhomResonantSet.mp hres).2
        refine ⟨fun _ ↦ (n : ℤ), Int.mem_shellFinset.mpr (hpos _ rfl), hx_cube.mpr hx,
          fun _ ↦ p0, fun j ↦ ?_⟩
        fin_cases j
        simpa [DiophantineApproximation.realLinearForm_apply, hpos _ rfl] using hp0
      · obtain ⟨p0, hp0⟩ := (hdist (-γ)).mp (mem_inhomResonantSet.mp hres).2
        refine ⟨fun _ ↦ -(n : ℤ), Int.mem_shellFinset.mpr (hneg _ rfl), hx_cube.mpr hx,
          fun _ ↦ -p0, fun j ↦ ?_⟩
        obtain rfl : j = 0 := Fin.eq_zero j
        simp only [DiophantineApproximation.realLinearForm_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Int.cast_neg, Int.cast_natCast, hneg _ rfl]
        rwa [show -(n : ℝ) * x (0, 0) - -((p0 : ℤ) : ℝ) - γ =
          -((n : ℝ) * x (0, 0) - (p0 : ℝ) - -γ) by ring, abs_neg]
  rw [DiophantineApproximation.inhomApproximableSet_eq_shellLimsup,
    ProbabilityTheory.mem_shellLimsup]
  constructor
  · intro h
    obtain ⟨_, _, _, _, hx_in, _⟩ := h 0
    have hx : x (0, 0) ∈ Set.Ico 0 1 := hx_cube.mp hx_in
    refine ⟨hx, ?_⟩
    have hfreq : ∃ᶠ n : ℕ in Filter.atTop,
        x (0, 0) ∈ inhomResonantSet γ ψ n ∨ x (0, 0) ∈ inhomResonantSet (-γ) ψ n := by
      rw [Filter.frequently_atTop]; intro Q
      obtain ⟨n, hn, q, hq, hmem⟩ := h Q
      exact ⟨n, le_trans (Nat.le_add_right Q 1) hn,
        (hlevel n (le_trans (Nat.le_add_left 1 Q) hn) hx).mp ⟨q, hq, hmem⟩⟩
    simpa only [inhomApproximableSet_def, mem_limsup_iff_frequently_mem,
      frequently_or_distrib] using hfreq
  · rintro ⟨hx, hmem⟩ Q
    have hfreq : ∃ᶠ n : ℕ in Filter.atTop,
        x (0, 0) ∈ inhomResonantSet γ ψ n ∨ x (0, 0) ∈ inhomResonantSet (-γ) ψ n := by
      simpa only [inhomApproximableSet_def, mem_limsup_iff_frequently_mem,
        frequently_or_distrib] using hmem
    obtain ⟨n, hn, hn_mem⟩ := (Filter.frequently_atTop.mp hfreq) (Q + 1)
    exact ⟨n, hn, (hlevel n (le_trans (Nat.le_add_left 1 Q) hn) hx).mpr hn_mem⟩

end Definitions

/-! ### Canonical Weak Inhomogeneous Duffin–Schaeffer Predicates -/

section Conjecture

/-- Object-wise **weak inhomogeneous Duffin–Schaeffer property** at $(\gamma, \Psi)$: if
$\Psi(n) \ge 0$ for all $n \ge 1$ and $\sum_{n=1}^\infty \frac{\varphi(n)}{n} \Psi(n) = \infty$,
then for Lebesgue almost every $\alpha \in \mathbb{R}$ there exist infinitely many $n \ge 1$ with
$\|n\alpha - \gamma\| < \Psi(n)$. -/
@[expose] def WeakInhomogeneousDuffinSchaefferAt (γ : ℝ) (Ψ : ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ n → 0 ≤ Ψ n) →
    ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * Ψ n / (n : ℝ)) →
    ∀ᵐ α : ℝ, α ∈ inhomApproximableSet γ Ψ

/-- Definitional unfolding of `TauCeti.WeakInhomogeneousDuffinSchaefferAt`. -/
theorem weakInhomogeneousDuffinSchaefferAt_def (γ : ℝ) (Ψ : ℕ → ℝ) :
    WeakInhomogeneousDuffinSchaefferAt γ Ψ ↔
      ((∀ n, 1 ≤ n → 0 ≤ Ψ n) →
        ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * Ψ n / (n : ℝ)) →
        ∀ᵐ α : ℝ, α ∈ inhomApproximableSet γ Ψ) :=
  Iff.rfl

/-- Explicit `Infinite`-solution equivalence for `TauCeti.WeakInhomogeneousDuffinSchaefferAt`. -/
theorem weakInhomogeneousDuffinSchaefferAt_iff (γ : ℝ) (Ψ : ℕ → ℝ) :
    WeakInhomogeneousDuffinSchaefferAt γ Ψ ↔
      ((∀ n, 1 ≤ n → 0 ≤ Ψ n) →
        ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * Ψ n / (n : ℝ)) →
        ∀ᵐ α : ℝ, {n : ℕ | 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n}.Infinite) := by
  simp only [weakInhomogeneousDuffinSchaefferAt_def, mem_inhomApproximableSet_iff_infinite]

/-- The **Weak Inhomogeneous Duffin–Schaeffer Conjecture** (Chow–Technau 2024; OpenAI 2026+): for
every $\gamma \in \mathbb{R}$ and every $\Psi : \mathbb{N} \to [0, \infty)$ satisfying
$\sum_{n=1}^\infty \frac{\varphi(n)}{n}\Psi(n) = \infty$, almost every $\alpha \in \mathbb{R}$
satisfies $\|n\alpha - \gamma\| < \Psi(n)$ for infinitely many $n \ge 1$. -/
@[expose] def WeakInhomogeneousDuffinSchaeffer : Prop :=
  ∀ (γ : ℝ) (Ψ : ℕ → ℝ), WeakInhomogeneousDuffinSchaefferAt γ Ψ

/-- Definitional unfolding of `TauCeti.WeakInhomogeneousDuffinSchaeffer`. -/
theorem weakInhomogeneousDuffinSchaeffer_def :
    WeakInhomogeneousDuffinSchaeffer ↔
      ∀ (γ : ℝ) (Ψ : ℕ → ℝ), WeakInhomogeneousDuffinSchaefferAt γ Ψ :=
  Iff.rfl

/-- Explicit quantified equivalence for `TauCeti.WeakInhomogeneousDuffinSchaeffer`. -/
theorem weakInhomogeneousDuffinSchaeffer_iff :
    WeakInhomogeneousDuffinSchaeffer ↔
      ∀ (γ : ℝ) (Ψ : ℕ → ℝ),
        (∀ n, 1 ≤ n → 0 ≤ Ψ n) →
        ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * Ψ n / (n : ℝ)) →
        ∀ᵐ α : ℝ, {n : ℕ | 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n}.Infinite := by
  simp only [weakInhomogeneousDuffinSchaeffer_def, weakInhomogeneousDuffinSchaefferAt_iff]

/-- Elimination lemma yielding almost-everywhere membership in `TauCeti.inhomApproximableSet γ Ψ`
under `TauCeti.WeakInhomogeneousDuffinSchaeffer`. -/
theorem WeakInhomogeneousDuffinSchaeffer.ae_mem (hDS : WeakInhomogeneousDuffinSchaeffer)
    {γ : ℝ} {Ψ : ℕ → ℝ} (hΨ : ∀ n, 1 ≤ n → 0 ≤ Ψ n)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * Ψ n / (n : ℝ))) :
    ∀ᵐ α : ℝ, α ∈ inhomApproximableSet γ Ψ :=
  hDS γ Ψ hΨ hdiv

/-- Elimination lemma yielding almost-everywhere infinitude of solutions to
$\|n\alpha - \gamma\| < \Psi(n)$ under `TauCeti.WeakInhomogeneousDuffinSchaeffer`. -/
theorem WeakInhomogeneousDuffinSchaeffer.ae_infinite (hDS : WeakInhomogeneousDuffinSchaeffer)
    {γ : ℝ} {Ψ : ℕ → ℝ} (hΨ : ∀ n, 1 ≤ n → 0 ≤ Ψ n)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * Ψ n / (n : ℝ))) :
    ∀ᵐ α : ℝ, {n : ℕ | 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n}.Infinite :=
  (weakInhomogeneousDuffinSchaeffer_iff.mp hDS) γ Ψ hΨ hdiv

end Conjecture

/-! ### Unconditional Convergent Theorem, Base Cases, and Sharpness -/

section Unconditional

private lemma univ_eq_iUnion_Ico_translates :
    (univ : Set ℝ) = ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' Ico 0 1 := by
  ext x
  simp only [mem_univ, mem_iUnion, mem_preimage, mem_Ico, true_iff]
  refine ⟨-⌊x⌋, ?_, ?_⟩
  · simp only [Int.cast_neg]; linarith [Int.floor_le x]
  · simp only [Int.cast_neg]; linarith [Int.lt_floor_add_one x]

/-- Measure bound on $[0, 1)$ for the level-`n` inhomogeneous resonant set (`n ≥ 1`):
`volume (inhomResonantSet γ Ψ n ∩ Ico 0 1) ≤ ENNReal.ofReal (2 * Ψ n)`. -/
theorem volume_inhomResonantSet_inter_Ico_le (γ : ℝ) (Ψ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    volume (inhomResonantSet γ Ψ n ∩ Ico 0 1) ≤ ENNReal.ofReal (2 * Ψ n) := by
  let q : Fin 1 → ℤ := fun _ ↦ (n : ℤ)
  have hq : q ≠ 0 := fun h ↦ by have := congrFun h 0; simp [q] at this; omega
  let S : Set (Fin 1 × Fin 1 → ℝ) :=
    DiophantineApproximation.inhomLinearFormSet 1 1 (fun _ ↦ γ) q (Ψ n)
  let c : ℝ → (Fin 1 × Fin 1 → ℝ) := fun α _ ↦ α
  let _ : Unique (Fin 1 × Fin 1) :=
    ⟨⟨(0, 0)⟩, fun p ↦ Prod.ext (Fin.eq_zero p.1) (Fin.eq_zero p.2)⟩
  have hc_mp : MeasurePreserving c (volume : Measure ℝ) (volume : Measure (Fin 1 × Fin 1 → ℝ)) :=
    (volume_preserving_funUnique (Fin 1 × Fin 1) ℝ).symm
  have hsub : inhomResonantSet γ Ψ n ∩ Ico 0 1 ⊆ c ⁻¹' S := by
    rintro α ⟨hres, hico⟩
    refine ⟨DiophantineApproximation.mem_unitCube.mpr fun _ ↦ hico,
      fun _ ↦ round ((n : ℝ) * α - γ), fun j ↦ ?_⟩
    fin_cases j
    have hdist := (mem_inhomResonantSet.mp hres).2
    rw [Real.distInt_def] at hdist
    simpa [c, q, DiophantineApproximation.realLinearForm_apply, sub_right_comm] using hdist
  calc volume (inhomResonantSet γ Ψ n ∩ Ico 0 1)
      ≤ volume (c ⁻¹' S) := measure_mono hsub
    _ = volume S :=
        hc_mp.measure_preimage
          (DiophantineApproximation.measurableSet_inhomLinearFormSet 1 1 _ q _).nullMeasurableSet
    _ = ENNReal.ofReal (min 1 (2 * Ψ n)) := by
        simpa [S] using DiophantineApproximation.volume_inhomLinearFormSet_eq_pow_min
          (n := 1) (m := 1) (fun _ ↦ γ) hq (Ψ n)
    _ ≤ ENNReal.ofReal (2 * Ψ n) := ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- **Convergent inhomogeneous Khintchine/Borel–Cantelli theorem** (under standard Lean axioms):
if $\Psi : \mathbb{N} \to \mathbb{R}$ satisfies $\Psi(n) \ge 0$ for all $n \ge 1$ and
$\sum_{n=0}^\infty \Psi(n) < \infty$, then $\mathcal{W}_{\mathrm{inhom}}(\gamma, \Psi)$ has
Lebesgue measure zero for every $\gamma \in \mathbb{R}$. -/
theorem volume_inhomApproximableSet_eq_zero_of_summable (γ : ℝ) {Ψ : ℕ → ℝ}
    (hΨ : ∀ n, 1 ≤ n → 0 ≤ Ψ n) (hsum : Summable Ψ) :
    volume (inhomApproximableSet γ Ψ) = 0 := by
  have hico : volume (inhomApproximableSet γ Ψ ∩ Ico 0 1) = 0 := by
    have hinter : inhomApproximableSet γ Ψ ∩ Ico 0 1 ⊆
        Filter.limsup (fun n : ℕ ↦ inhomResonantSet γ Ψ n ∩ Ico 0 1) Filter.atTop := by
      rintro α ⟨hα, hα_ico⟩
      rw [inhomApproximableSet_def, mem_limsup_iff_frequently_mem] at hα
      exact mem_limsup_iff_frequently_mem.2 (hα.mono fun _ hn ↦ ⟨hn, hα_ico⟩)
    refine measure_mono_null hinter (measure_limsup_atTop_eq_zero ?_)
    have hsum2 : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else 2 * Ψ n) := by
      rw [← summable_nat_add_iff 1]
      simpa using (summable_nat_add_iff 1).mpr (hsum.mul_left 2)
    have hnn2 : ∀ n : ℕ, 0 ≤ if n = 0 then (0 : ℝ) else 2 * Ψ n := fun n ↦ by
      split_ifs with hn
      · exact le_rfl
      · exact mul_nonneg zero_le_two (hΨ n (Nat.pos_of_ne_zero hn))
    have hbound : ∀ n : ℕ, volume (inhomResonantSet γ Ψ n ∩ Ico 0 1) ≤
        ENNReal.ofReal (if n = 0 then (0 : ℝ) else 2 * Ψ n) := by
      rintro (_ | n)
      · simp
      · simpa using volume_inhomResonantSet_inter_Ico_le γ Ψ (Nat.succ_pos n)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn2 hsum2]
    exact ENNReal.ofReal_ne_top
  have hcov : inhomApproximableSet γ Ψ ⊆
      ⋃ z : ℤ, (fun α : ℝ ↦ α + (z : ℝ)) ⁻¹' (inhomApproximableSet γ Ψ ∩ Ico 0 1) :=
    fun α hα ↦ by
      obtain ⟨z, hz⟩ := mem_iUnion.mp (univ_eq_iUnion_Ico_translates ▸ mem_univ α)
      exact mem_iUnion.mpr ⟨z, (add_intCast_mem_inhomApproximableSet_iff z).mpr hα, hz⟩
  refine measure_mono_null hcov (measure_iUnion_null_iff.mpr fun z ↦ ?_)
  rwa [measure_preimage_add_right]

/-- Every irrational $\alpha$ belongs to `TauCeti.inhomApproximableSet γ (fun _ ↦ c)` whenever
`0 < c`, by Kronecker's approximation theorem. -/
theorem mem_inhomApproximableSet_const_of_irrational {α γ c : ℝ} (hα : Irrational α)
    (hc : 0 < c) :
    α ∈ inhomApproximableSet γ (fun _ ↦ c) := by
  have hrel : ∀ x : ℤ × (Fin 1 → ℤ),
      (x.1 : ℝ) + ∑ i : Fin 1, (x.2 i : ℝ) * (fun _ : Fin 1 ↦ α) i = 0 → x = 0 := by
    rintro ⟨a, b⟩ h
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    have hb0 : b 0 = 0 := by
      by_contra hne
      exact hα.ne_rat (-a / (b 0)) (by
        push_cast
        exact (eq_div_iff (Int.cast_ne_zero.mpr hne)).mpr (by linarith))
    have ha0 : a = 0 := by
      have h' : (a : ℝ) = 0 := by simpa [hb0] using h
      exact_mod_cast h'
    exact Prod.ext ha0 (funext fun i ↦ by fin_cases i; exact hb0)
  have hinf := TauCeti.kronecker_approximation_nat hrel (fun _ ↦ γ) (half_pos hc)
  rw [mem_inhomApproximableSet_iff_frequently, Nat.frequently_atTop_iff_infinite]
  refine (hinf.sdiff (Set.finite_singleton 0)).mono ?_
  rintro n ⟨⟨x, hx⟩, hn0⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by simpa using hn0)
  have hdist : Real.distInt ((n : ℝ) * α - γ) ≤ c / 2 := by
    have h0 := hx 0
    have hle : Real.distInt ((n : ℝ) * α - γ) ≤ |((n : ℝ) * α - γ) - (x 0 : ℝ)| :=
      Real.distInt_le_abs_sub_int _ (x 0)
    refine hle.trans ?_
    simpa [sub_right_comm, mul_comm] using h0
  exact ⟨hn1, hdist.trans_lt (half_lt_self hc)⟩

/-- **Unconditional constant base case** (under standard Lean axioms): for every $\gamma \in
\mathbb{R}$ and every positive constant $c > 0$, almost every $\alpha \in \mathbb{R}$ lies in
`TauCeti.inhomApproximableSet γ (fun _ ↦ c)`. -/
theorem ae_mem_inhomApproximableSet_const (γ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ α : ℝ, α ∈ inhomApproximableSet γ (fun _ ↦ c) := by
  have hrat : ∀ᵐ α : ℝ, α ∉ Set.range ((↑) : ℚ → ℝ) :=
    (Set.countable_range ((↑) : ℚ → ℝ)).ae_notMem volume
  filter_upwards [hrat] with α hα
  exact mem_inhomApproximableSet_const_of_irrational (by simpa [Irrational] using hα) hc

/-- For every $\gamma \in \mathbb{R}$ and every positive constant $c > 0$,
`TauCeti.WeakInhomogeneousDuffinSchaefferAt γ (fun _ ↦ c)` holds unconditionally in Lean with
standard axioms. -/
theorem weakInhomogeneousDuffinSchaefferAt_const (γ : ℝ) {c : ℝ} (hc : 0 < c) :
    WeakInhomogeneousDuffinSchaefferAt γ (fun _ ↦ c) := fun _ _ ↦
  ae_mem_inhomApproximableSet_const γ hc

/-- If $1/2 < \Psi(n)$ for infinitely many $n \ge 1$, then
`TauCeti.inhomApproximableSet γ Ψ = Set.univ`. -/
theorem inhomApproximableSet_eq_univ_of_half_lt_frequently (γ : ℝ) {Ψ : ℕ → ℝ}
    (hΨ : ∃ᶠ n : ℕ in Filter.atTop, 1 ≤ n ∧ 1 / 2 < Ψ n) :
    inhomApproximableSet γ Ψ = Set.univ := by
  ext α
  simp only [mem_inhomApproximableSet_iff_frequently, mem_univ, iff_true]
  exact hΨ.mono fun n ⟨hn, hlt⟩ ↦ ⟨hn, (Real.distInt_le_half _).trans_lt hlt⟩

/-- **Sharpness counterexample (necessity of nonnegativity)**: for $\Psi \equiv -1$,
$\mathcal{W}_{\mathrm{inhom}}(\gamma, -1) = \emptyset$. -/
theorem inhomApproximableSet_neg_one_eq_empty (γ : ℝ) :
    inhomApproximableSet γ (fun _ ↦ -1) = ∅ := by
  ext α
  simp only [mem_inhomApproximableSet_iff_frequently, mem_empty_iff_false, iff_false]
  intro hα
  obtain ⟨n, -, hn⟩ := hα.exists
  linarith [Real.distInt_nonneg ((n : ℝ) * α - γ)]

/-- For any nonzero constant $c \ne 0$, the totient-weighted series
$\sum_{n=1}^\infty \frac{\varphi(n)}{n} c$ diverges (showing nonnegativity is essential for
`c = -1`, and giving divergence for positive constants). -/
theorem not_summable_totient_mul_const_div {c : ℝ} (hc : c ≠ 0) :
    ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * c / (n : ℝ)) := fun hsum ↦ by
  have ht0 := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht0.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < |c| / 4)))
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2)
  have hp_mem := hN p ((le_max_left N 2).trans hpN)
  rw [dist_zero_right, Real.norm_eq_abs] at hp_mem
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (le_max_right N 2).trans hpN
  have hp_pos : (0 : ℝ) < p := by linarith
  have htot : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [htot, abs_div, abs_mul, abs_of_pos hp_pos, abs_of_nonneg (by linarith : 0 ≤ (p : ℝ) - 1)]
    at hp_mem
  have hge : (1 / 2 : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]; linarith
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hmul : |c| / 2 ≤ ((p : ℝ) - 1) * |c| / (p : ℝ) := by
    calc |c| / 2 = (1 / 2 : ℝ) * |c| := by ring
      _ ≤ (((p : ℝ) - 1) / (p : ℝ)) * |c| := mul_le_mul_of_nonneg_right hge hc_pos.le
      _ = ((p : ℝ) - 1) * |c| / (p : ℝ) := by ring
  linarith

/-- **Sharpness counterexample (necessity of almost-everywhere vs. everywhere)**: at $\gamma = 1/2$
and $\Psi \equiv 1/4$, the totient-weighted series diverges and almost every $\alpha$ belongs to
$\mathcal{W}_{\mathrm{inhom}}(1/2, 1/4)$, yet $\alpha = 0$ is excluded. -/
theorem zero_notMem_inhomApproximableSet_half :
    (0 : ℝ) ∉ inhomApproximableSet (1 / 2 : ℝ) (fun _ ↦ 1 / 4) := by
  rw [mem_inhomApproximableSet_iff_frequently]
  intro h0
  obtain ⟨n, -, hn⟩ := h0.exists
  have hdist : Real.distInt ((n : ℝ) * 0 - (1 / 2 : ℝ)) = 1 / 2 := by
    rw [mul_zero, zero_sub, Real.distInt_neg]
    calc Real.distInt (1 / 2 : ℝ) = |(1 / 2 : ℝ) - round (1 / 2 : ℝ)| := Real.distInt_def _
      _ = |(1 / 2 : ℝ) - 1| := by
        have hr : round (1 / 2 : ℝ) = 1 := by simp
        rw [hr]
        norm_num
      _ = 1 / 2 := by norm_num
  rw [hdist] at hn
  norm_num at hn

end Unconditional

end TauCeti
