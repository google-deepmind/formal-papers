module

public import PaperLib.Probability.LevyProcess.LevyKhintchine

import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.LevyConvergence

/-!
# Infinitely Divisible Probability Measures

Develops the foundational theory of infinitely divisible probability measures on measurable
commutative additive monoids and on Euclidean space $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`),
built on `Measure.convolutionPower` and `TauCeti.exists_probabilityMeasure_of_tendsto_charFun`:

1. **Definition and algebraic stability** (`IsInfinitelyDivisible`, `IsInfinitelyDivisible.conv`,
   `IsInfinitelyDivisible.map`, `isInfinitelyDivisible_dirac_zero`,
   `IsConvSemigroup.isInfinitelyDivisible`, `isInfinitelyDivisible_levyKhintchineSemigroup`).
2. **Nonvanishing characteristic functions and continuous logarithms** (Sato Lemmas 7.5–7.6):
   `IsInfinitelyDivisible.charFun_ne_zero`, `IsInfinitelyDivisible.logCharFun`,
   `IsInfinitelyDivisible.charFun_root_eq_exp_div`, `IsInfinitelyDivisible.root_unique`.
3. **Closure under weak convergence** (Sato Lemma 7.8):
   `isInfinitelyDivisible_of_tendsto_charFun`.

## Main declarations

* `ProbabilityTheory.IsInfinitelyDivisible`, `ProbabilityTheory.isInfinitelyDivisible_def`,
  `ProbabilityTheory.isInfinitelyDivisible_iff`,
  `ProbabilityTheory.IsConvSemigroup.isInfinitelyDivisible`,
  `ProbabilityTheory.isInfinitelyDivisible_levyKhintchineSemigroup`.
* `ProbabilityTheory.IsInfinitelyDivisible.charFun_ne_zero`,
  `ProbabilityTheory.IsInfinitelyDivisible.logCharFun`,
  `ProbabilityTheory.IsInfinitelyDivisible.root_unique`.
* `ProbabilityTheory.isInfinitelyDivisible_of_tendsto_charFun`.

## References

* David Berger, Alexander Lindner, *A Cram\'er--Wold device for infinite divisibility of
  $\mathbb{Z}^d$-valued distributions*, arXiv:2011.08530 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set BoundedContinuousFunction Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology ComplexConjugate

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Definition and basic properties of infinite divisibility -/

section Basic

variable {E : Type*} [AddCommMonoid E] [MeasurableSpace E]

/-- A measure $\mu$ on a measurable commutative additive monoid $E$ is infinitely divisible if it
is a probability measure and admits a probability $n$-th convolution root for every $n > 0$. -/
def IsInfinitelyDivisible (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ n : ℕ, 0 < n → ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ν.convolutionPower n = μ

/-- Defining equation for `ProbabilityTheory.IsInfinitelyDivisible`. -/
theorem isInfinitelyDivisible_def (μ : Measure E) : IsInfinitelyDivisible μ ↔
    IsProbabilityMeasure μ ∧
      ∀ n : ℕ, 0 < n → ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ν.convolutionPower n = μ := Iff.rfl

@[simp, grind =]
theorem isInfinitelyDivisible_iff (μ : Measure E) : IsInfinitelyDivisible μ ↔
    IsProbabilityMeasure μ ∧
      ∀ n : ℕ, 0 < n → ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ν.convolutionPower n = μ := Iff.rfl

/-- Every infinitely divisible measure is a probability measure. -/
theorem IsInfinitelyDivisible.isProbabilityMeasure {μ : Measure E}
    (hμ : IsInfinitelyDivisible μ) : IsProbabilityMeasure μ := hμ.1

/-- An infinitely divisible measure admits a probability $n$-th convolution root for $n > 0$. -/
theorem IsInfinitelyDivisible.exists_root {μ : Measure E} (hμ : IsInfinitelyDivisible μ)
    {n : ℕ} (hn : 0 < n) : ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ν.convolutionPower n = μ :=
  hμ.2 n hn

private lemma convolutionPower_conv [MeasurableAdd₂ E] (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (n : ℕ) : (μ ∗ ν).convolutionPower n = μ.convolutionPower n ∗ ν.convolutionPower n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ, Measure.convolutionPower_succ,
      ih, Measure.conv_assoc, ← Measure.conv_assoc (ν.convolutionPower n),
      Measure.conv_comm (ν.convolutionPower n) μ, Measure.conv_assoc, ← Measure.conv_assoc]

/-- The convolution of two infinitely divisible measures is infinitely divisible. -/
theorem IsInfinitelyDivisible.conv [MeasurableAdd₂ E] {μ₁ μ₂ : Measure E}
    (h₁ : IsInfinitelyDivisible μ₁) (h₂ : IsInfinitelyDivisible μ₂) :
    IsInfinitelyDivisible (μ₁ ∗ μ₂) := by
  let := h₁.isProbabilityMeasure; let := h₂.isProbabilityMeasure
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨ν₁, _, rfl⟩ := h₁.exists_root hn; obtain ⟨ν₂, _, rfl⟩ := h₂.exists_root hn
  exact ⟨ν₁ ∗ ν₂, inferInstance, convolutionPower_conv ν₁ ν₂ n⟩

/-- The pushforward of an infinitely divisible measure along a measurable additive homomorphism is
infinitely divisible. -/
theorem IsInfinitelyDivisible.map [MeasurableAdd₂ E] {F : Type*} [AddCommMonoid F]
    [MeasurableSpace F] [MeasurableAdd₂ F] {μ : Measure E} (hμ : IsInfinitelyDivisible μ)
    (f : E →+ F) (hf : Measurable f) : IsInfinitelyDivisible (μ.map f) := by
  let := hμ.isProbabilityMeasure
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨ν, _, rfl⟩ := hμ.exists_root hn
  exact ⟨ν.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,
    (Measure.map_convolutionPower ν f hf n).symm⟩

/-- The Dirac mass at zero is infinitely divisible. -/
theorem isInfinitelyDivisible_dirac_zero [MeasurableAdd₂ E] :
    IsInfinitelyDivisible (Measure.dirac (0 : E)) :=
  ⟨inferInstance, fun n _ ↦ ⟨Measure.dirac 0, inferInstance, Measure.convolutionPower_dirac_zero n⟩⟩

/-- Every marginal of a convolution semigroup is infinitely divisible. -/
theorem IsConvSemigroup.isInfinitelyDivisible {P : ℝ≥0 → Measure E}
    (hP : IsConvSemigroup P) (t : ℝ≥0) : IsInfinitelyDivisible (P t) := by
  refine ⟨hP.isProbabilityMeasure t, fun n hn ↦ ⟨P (t / (n : ℝ≥0)), hP.isProbabilityMeasure _, ?_⟩⟩
  have hpow : ∀ k : ℕ, (P (t / (n : ℝ≥0))).convolutionPower k = P ((k : ℝ≥0) * (t / (n : ℝ≥0))) :=
    fun k ↦ by
      induction k with
      | zero => simpa using hP.zero.symm
      | succ k ih =>
        rw [Measure.convolutionPower_succ, ih, ← hP.conv, Nat.cast_succ, add_mul, one_mul]
  rw [hpow n, mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn.ne')]

/-- Every marginal of `levyKhintchineSemigroup τ` is infinitely divisible. -/
theorem isInfinitelyDivisible_levyKhintchineSemigroup {d : ℕ} (τ : LevyTriplet d) (t : ℝ≥0) :
    IsInfinitelyDivisible (levyKhintchineSemigroup τ t) :=
  (isConvSemigroup_levyKhintchineSemigroup τ).isInfinitelyDivisible t

end Basic

/-! ### Shared Euclidean and Fourier helpers -/

section Helpers

variable {d : ℕ}


private lemma eq_zero_of_exp_eq_one {φ : Euc d → ℂ} (hφc : Continuous φ) (hφ0 : φ 0 = 0)
    (hφexp : ∀ u, Complex.exp (φ u) = 1) (u : Euc d) : φ u = 0 := by
  have hTeq : {v | φ v = 0} = {v | ‖φ v‖ < 1} := by
    ext v; simp only [Set.mem_ofPred_eq]; refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hφexp v)
    by_cases hk0 : k = 0
    · simp [hk, hk0]
    · exfalso; have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at h
      nlinarith [Real.pi_gt_three]
  have hT_univ : {v | φ v = 0} = Set.univ :=
    (isClopen_iff.mp ⟨isClosed_eq hφc continuous_const, hTeq ▸ isOpen_lt hφc.norm continuous_const⟩
      ).resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨0, hφ0⟩)
  change u ∈ {v | φ v = 0}; rw [hT_univ]; trivial

end Helpers

/-! ### Nonvanishing characteristic function and unique continuous logarithm -/

section LogCharFun

variable {d : ℕ}

private lemma charFun_map_neg (μ : Measure (Euc d)) (u : Euc d) :
    charFun (μ.map fun x ↦ -x) u = conj (charFun μ u) := by
  rw [show (fun x : Euc d ↦ -x) = ((-1 : ℝ) • ·) by ext x i; simp,
    charFun_map_smul, neg_one_smul, charFun_neg]

private lemma charFun_symm_of_convolutionPower {μ ν : Measure (Euc d)} [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 0 < n) (hpow : ν.convolutionPower n = μ) (u : Euc d) :
    charFun (ν ∗ ν.map fun x ↦ -x) u = ((‖charFun μ u‖ ^ (2 / (n : ℝ)) : ℝ) : ℂ) := by
  have : IsProbabilityMeasure (ν.map fun x ↦ -x) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hp : ‖charFun ν u‖ ^ n = ‖charFun μ u‖ := by
    rw [← norm_pow, ← Measure.charFun_convolutionPower, hpow]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [charFun_conv, charFun_map_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]; congr 1
  conv_lhs =>
    rw [← Real.rpow_two, ← mul_div_cancel₀ (2 : ℝ) hn'.ne', Real.rpow_mul (norm_nonneg _),
      Real.rpow_natCast, hp]

private lemma existsUnique_continuous_log {f : Euc d → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ u, f u ≠ 0) :
    ∃! ψ : Euc d → ℂ, Continuous ψ ∧ ψ 0 = 0 ∧ ∀ u, f u = Complex.exp (ψ u) := by
  have hsimply : IsSimplyConnected (Set.univ : Set (Euc d)) :=
    (Homeomorph.Set.univ (Euc d)).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨g, hgc, hgexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsimply isOpen_univ
    hf.continuousOn (by rintro ⟨u, -, hu⟩; exact hfne u hu)
  have hgc' : Continuous g := continuousOn_univ.mp hgc
  have hg0 : Complex.exp (g 0) = 1 := by simpa [hf0] using hgexp (Set.mem_univ (0 : _))
  refine ⟨fun u ↦ g u - g 0, ⟨hgc'.sub continuous_const, sub_self _, fun u ↦ by
    rw [Complex.exp_sub, hg0, div_one]; exact (hgexp (Set.mem_univ u)).symm⟩, ?_⟩
  rintro ψ ⟨hψc, hψ0, hψexp⟩; funext u
  exact sub_eq_zero.mp (eq_zero_of_exp_eq_one (hψc.sub (hgc'.sub continuous_const)) (by simp [hψ0])
    (fun v ↦ by
      simp only [Pi.sub_apply]
      rw [Complex.exp_sub, ← hψexp v, Complex.exp_sub, hg0, div_one,
        show Complex.exp (g v) = f v from hgexp (Set.mem_univ v), div_self (hfne v)]) u)

/-- **Nonvanishing characteristic function** (Sato Lemma 7.5): the characteristic function of any
infinitely divisible probability measure on $\mathbb{R}^d$ never vanishes. -/
theorem IsInfinitelyDivisible.charFun_ne_zero {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) (u : EuclideanSpace ℝ (Fin d)) : charFun μ u ≠ 0 := by
  let := hμ.isProbabilityMeasure
  choose ν hνprob hνpow using fun k : ℕ ↦ hμ.exists_root (Nat.succ_pos k)
  let σ : ℕ → ProbabilityMeasure (Euc d) := fun k ↦
    let := hνprob k
    let : IsProbabilityMeasure ((ν k).map fun x ↦ -x) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
    ⟨ν k ∗ (ν k).map fun x ↦ -x, inferInstance⟩
  let g : Euc d → ℂ := fun v ↦ if charFun μ v = 0 then 0 else 1
  have htend : ∀ v, Tendsto (fun k ↦ charFun (σ k : Measure (Euc d)) v) atTop (𝓝 (g v)) :=
    fun v ↦ by
      simp_rw [show ∀ k, charFun (σ k : Measure (Euc d)) v =
          ((‖charFun μ v‖ ^ (2 / ((k : ℝ) + 1)) : ℝ) : ℂ) from fun k ↦ by
        let := hνprob k; dsimp only [σ, ProbabilityMeasure.coe_mk]
        simpa [Nat.cast_succ] using charFun_symm_of_convolutionPower (Nat.succ_pos k) (hνpow k) v]
      by_cases hv : charFun μ v = 0
      · simp only [g, hv, ↓reduceIte, norm_zero]
        exact tendsto_const_nhds.congr fun k ↦ by
          simp [Real.zero_rpow (by positivity : (2 : ℝ) / ((k : ℝ) + 1) ≠ 0)]
      · simp only [g, hv, ↓reduceIte]
        have hexp : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hr : Tendsto (fun k : ℕ ↦ ‖charFun μ v‖ ^ (2 / ((k : ℝ) + 1))) atTop (𝓝 1) := by
          simpa only [Function.comp_def, Real.rpow_zero] using
            (Real.continuousAt_const_rpow (norm_pos_iff.mpr hv).ne').tendsto.comp hexp
        simpa only [Function.comp_def, Complex.ofReal_one] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hg_cont0 : ContinuousAt g 0 := (continuousAt_const (y := (1 : ℂ))).congr <| by
    filter_upwards [continuous_charFun.continuousAt.eventually_ne (by simp : charFun μ 0 ≠ 0)]
      with v hv; simp [g, hv]
  obtain ⟨ρ, ⟨hρchar, _⟩, _⟩ := TauCeti.exists_probabilityMeasure_of_tendsto_charFun hg_cont0 htend
  have hg_cont : Continuous g := hρchar ▸ continuous_charFun
  have hS_univ : {v | g v = 1} = Set.univ :=
    (isClopen_iff.mp ⟨isClosed_eq hg_cont continuous_const,
      (show {v | g v = 1} = {v | g v ≠ 0} by
        ext v; simp only [g, Set.mem_ofPred_eq]; split_ifs <;> simp) ▸
        isOpen_ne_fun hg_cont continuous_const⟩).resolve_left
      (Set.ne_empty_iff_nonempty.mpr ⟨0, by simp [g]⟩)
  have hu : g u = 1 := by change u ∈ {v | g v = 1}; rw [hS_univ]; trivial
  intro h0; simp [g, h0] at hu

/-- **Unique continuous logarithm of an infinitely divisible characteristic function**
(Sato Lemma 7.6). -/
theorem IsInfinitelyDivisible.existsUnique_continuous_log_charFun
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ) :
    ∃! ψ : EuclideanSpace ℝ (Fin d) → ℂ,
      Continuous ψ ∧ ψ 0 = 0 ∧ ∀ u, charFun μ u = Complex.exp (ψ u) :=
  let := hμ.isProbabilityMeasure
  existsUnique_continuous_log continuous_charFun (by simp) hμ.charFun_ne_zero

/-- The canonical continuous logarithm $\psi : \mathbb{R}^d \to \mathbb{C}$ of the characteristic
function of an infinitely divisible probability measure $\mu$, normalized by $\psi(0) = 0$. -/
def IsInfinitelyDivisible.logCharFun {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  hμ.existsUnique_continuous_log_charFun.exists.choose

/-- Continuity of `IsInfinitelyDivisible.logCharFun`. -/
@[fun_prop] theorem IsInfinitelyDivisible.continuous_logCharFun
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ) :
    Continuous hμ.logCharFun := hμ.existsUnique_continuous_log_charFun.exists.choose_spec.1

@[simp, grind =] theorem IsInfinitelyDivisible.logCharFun_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ) :
    hμ.logCharFun 0 = 0 := hμ.existsUnique_continuous_log_charFun.exists.choose_spec.2.1

/-- Exponential identity $\widehat{\mu}(u) = \exp(\psi(u))$. -/
theorem IsInfinitelyDivisible.exp_logCharFun {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) (u : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (hμ.logCharFun u) = charFun μ u :=
  (hμ.existsUnique_continuous_log_charFun.exists.choose_spec.2.2 u).symm

/-- Uniqueness characterization of `IsInfinitelyDivisible.logCharFun`. -/
theorem IsInfinitelyDivisible.logCharFun_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψc : Continuous ψ)
    (hψ0 : ψ 0 = 0) (hψexp : ∀ u, charFun μ u = Complex.exp (ψ u)) : ψ = hμ.logCharFun :=
  hμ.existsUnique_continuous_log_charFun.unique ⟨hψc, hψ0, hψexp⟩
    hμ.existsUnique_continuous_log_charFun.exists.choose_spec

/-- Hermitian symmetry $\psi(-u) = \overline{\psi(u)}$. -/
theorem IsInfinitelyDivisible.logCharFun_neg {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) (u : EuclideanSpace ℝ (Fin d)) :
    hμ.logCharFun (-u) = star (hμ.logCharFun u) := by
  have hconj : (fun v ↦ conj (hμ.logCharFun (-v))) = hμ.logCharFun :=
    hμ.logCharFun_eq (Complex.continuous_conj.comp (hμ.continuous_logCharFun.comp continuous_neg))
      (by simp) fun v ↦ by rw [Complex.exp_conj, hμ.exp_logCharFun, charFun_neg, Complex.conj_conj]
  simpa using (congrFun hconj (-u)).symm

/-- For every $n > 0$ and probability $n$-th convolution root $\nu$ of $\mu$,
$\widehat{\nu}(u) = \exp(\psi(u)/n)$. -/
theorem IsInfinitelyDivisible.charFun_root_eq_exp_div {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    (hpow : ν.convolutionPower n = μ) (u : EuclideanSpace ℝ (Fin d)) :
    charFun ν u = Complex.exp (hμ.logCharFun u / (n : ℂ)) := by
  have hνne : ∀ v, charFun ν v ≠ 0 := fun v h0 ↦
    hμ.charFun_ne_zero v (by rw [← hpow, Measure.charFun_convolutionPower, h0, zero_pow hn.ne'])
  obtain ⟨φ, ⟨hφc, hφ0, hφexp⟩, _⟩ := existsUnique_continuous_log continuous_charFun (by simp) hνne
  have hmul : (fun v ↦ (n : ℂ) * φ v) = hμ.logCharFun :=
    hμ.logCharFun_eq (continuous_const.mul hφc) (by simp [hφ0]) fun v ↦ by
      rw [Complex.exp_natCast_mul, ← hφexp v, ← Measure.charFun_convolutionPower, hpow]
  rw [hφexp u, ← congrFun hmul u, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Uniqueness of the probability $n$-th convolution root of an infinitely divisible measure. -/
theorem IsInfinitelyDivisible.root_unique {μ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {n : ℕ} (hn : 0 < n) (h₁ : ν₁.convolutionPower n = μ) (h₂ : ν₂.convolutionPower n = μ) :
    ν₁ = ν₂ :=
  Measure.ext_of_charFun <| funext fun u ↦ by
    rw [hμ.charFun_root_eq_exp_div hn h₁ u, hμ.charFun_root_eq_exp_div hn h₂ u]

end LogCharFun

/-! ### Closure of infinite divisibility under weak convergence -/

section WeakClosure

variable {d : ℕ}

private lemma conv_closedBall_compl_le {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a b : EuclideanSpace ℝ (Fin d))
    {r s : ℝ} :
    (μ ∗ ν) (Metric.closedBall (a + b) (r + s))ᶜ ≤
      μ (Metric.closedBall a r)ᶜ + ν (Metric.closedBall b s)ᶜ := by
  have hm : ∀ (c : EuclideanSpace ℝ (Fin d)) (t : ℝ), MeasurableSet (Metric.closedBall c t)ᶜ :=
    fun _ _ ↦ Metric.isClosed_closedBall.measurableSet.compl
  let one : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := 1
  rw [← lintegral_indicator_one (hm _ _),
    Measure.lintegral_conv (measurable_one.indicator (hm _ _))]
  calc _ ≤ ∫⁻ x, ∫⁻ y, ((Metric.closedBall a r)ᶜ.indicator one x +
        (Metric.closedBall b s)ᶜ.indicator one y) ∂ν ∂μ :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ by
          by_cases hx : x ∈ (Metric.closedBall a r)ᶜ
          · rw [Set.indicator_of_mem hx]; exact (Set.indicator_le_self _ _ _).trans le_self_add
          · by_cases hy : y ∈ (Metric.closedBall b s)ᶜ
            · rw [Set.indicator_of_mem hy]; exact (Set.indicator_le_self _ _ _).trans le_add_self
            · rw [Set.indicator_of_notMem _ _, Set.indicator_of_notMem hx,
                Set.indicator_of_notMem hy, add_zero]
              simp only [Set.mem_compl_iff, not_not, Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
              calc ‖(x + y) - (a + b)‖ = ‖(x - a) + (y - b)‖ := by abel_nf
                _ ≤ ‖x - a‖ + ‖y - b‖ := norm_add_le _ _
                _ ≤ r + s := add_le_add hx hy
    _ = μ (Metric.closedBall a r)ᶜ + ν (Metric.closedBall b s)ᶜ := by
        simp [one, lintegral_add_left (measurable_one.indicator (hm a r)), lintegral_const,
          lintegral_indicator_one (hm a r), lintegral_indicator_one (hm b s)]

private lemma convolutionPower_closedBall_compl_le {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (m : ℕ) :
    ν.convolutionPower m (Metric.closedBall (m • a) (m * r))ᶜ ≤
      (m : ℝ≥0∞) * ν (Metric.closedBall a r)ᶜ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Measure.convolutionPower_succ, add_nsmul, one_nsmul, Nat.cast_succ, add_mul, one_mul,
      Nat.cast_succ, add_mul, one_mul]
    exact (conv_closedBall_compl_le (m • a) a).trans (add_le_add ih le_rfl)

/-- **Closure of infinite divisibility under weak convergence** (Sato Lemma 7.8). -/
theorem isInfinitelyDivisible_of_tendsto_charFun
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} (hμ : ∀ k, IsInfinitelyDivisible (μ k))
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    (htend : ∀ u, Tendsto (fun k ↦ charFun (μ k) u) atTop (𝓝 (charFun μ₀ u))) :
    IsInfinitelyDivisible μ₀ := by
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ (hμ k).isProbabilityMeasure
  have ht_μ := isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt htend
  have htb : ∀ {ρ : ℕ → Measure (EuclideanSpace ℝ (Fin d))}, IsTightMeasureSet (Set.range ρ) →
      ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ R : ℝ, ∀ k, ρ k (Metric.closedBall 0 R)ᶜ ≤ ε := fun {ρ} ht {_} hε ↦ by
    obtain ⟨K, hKc, hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht _ hε
    obtain ⟨R, hKR⟩ := hKc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    exact ⟨R, fun k ↦ (measure_mono (Set.compl_subset_compl.mpr hKR)).trans (hKm _ ⟨k, rfl⟩)⟩
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  choose ν hνprob hνpow using fun k ↦ (hμ k).exists_root hn
  have : ∀ k, IsProbabilityMeasure (ν k) := hνprob
  let σ : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun k ↦ ν k ∗ (ν k).map (-·)
  have : ∀ k, IsProbabilityMeasure ((ν k).map fun x ↦ -x) := fun k ↦
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have : ∀ k, IsProbabilityMeasure (σ k) := fun k ↦ inferInstanceAs (IsProbabilityMeasure (_ ∗ _))
  have ht_σ : IsTightMeasureSet (Set.range σ) := isTightMeasureSet_of_tendsto_charFun
    (f := fun u ↦ ((‖charFun μ₀ u‖ ^ (2 / (n : ℝ)) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_charFun.norm.rpow_const fun _ ↦
      Or.inr (by positivity))).continuousAt fun u ↦ by
      simp_rw [show ∀ k, charFun (σ k) u = ((‖charFun (μ k) u‖ ^ (2 / (n : ℝ)) : ℝ) : ℂ) from
        fun k ↦ charFun_symm_of_convolutionPower hn (hνpow k) u]
      exact (Complex.continuous_ofReal.tendsto _).comp
        (((htend u).norm).rpow_const (Or.inr (by positivity)))
  have hσ_app : ∀ (k : ℕ) {s : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet s →
      σ k s = ∫⁻ y, ∫⁻ x, s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) ∂(ν k) ∂(ν k) :=
    fun k {s} hs ↦ by
      rw [← lintegral_indicator_one hs, Measure.lintegral_conv (measurable_one.indicator hs)]
      have hm : ∀ x : EuclideanSpace ℝ (Fin d),
          Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
            s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x + y) :=
        fun _ ↦ (measurable_one.indicator hs).comp (measurable_const.add measurable_id)
      simp_rw [lintegral_map (hm _) measurable_neg, ← sub_eq_add_neg]
      exact lintegral_lintegral_swap
        ((measurable_one.indicator hs).comp measurable_sub).aemeasurable
  obtain ⟨R₀, hR₀⟩ := htb ht_σ (ε := 1 / 4) (by norm_num)
  have hex_a : ∀ k, ∃ a, 1 / 2 ≤ ν k (Metric.closedBall a R₀) := fun k ↦ by
    by_contra hall; push Not at hall
    have hlt : σ k (Metric.closedBall 0 R₀) ≤ 1 / 2 := by
      rw [hσ_app k Metric.isClosed_closedBall.measurableSet]
      calc _ = ∫⁻ y, ν k (Metric.closedBall y R₀) ∂(ν k) := lintegral_congr fun y ↦ by
              rw [← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
              exact lintegral_congr fun x ↦ by simp [Set.indicator, dist_eq_norm]
        _ ≤ ∫⁻ _, (1 / 2 : ℝ≥0∞) ∂(ν k) := lintegral_mono fun y ↦ (hall y).le
        _ = 1 / 2 := by simp
    have h1 : (1 : ℝ≥0∞) ≤ 1 / 2 + 1 / 4 := calc
      (1 : ℝ≥0∞) = σ k Set.univ := measure_univ.symm
      _ = σ k (Metric.closedBall 0 R₀) + σ k (Metric.closedBall 0 R₀)ᶜ :=
            (measure_add_measure_compl Metric.isClosed_closedBall.measurableSet).symm
      _ ≤ 1 / 2 + 1 / 4 := add_le_add hlt (hR₀ k)
    have h1r := ENNReal.toReal_mono (by finiteness) h1
    simp [ENNReal.toReal_add] at h1r; norm_num at h1r
  choose a ha using hex_a
  have hshift : ∀ k R, ν k (Metric.closedBall (a k) (R + R₀))ᶜ ≤ 2 * σ k (Metric.closedBall 0 R)ᶜ :=
    fun k R ↦ by
      have h1 : (1 / 2 : ℝ≥0∞) * ν k (Metric.closedBall (a k) (R + R₀))ᶜ ≤
          σ k (Metric.closedBall 0 R)ᶜ := by
        rw [hσ_app k Metric.isClosed_closedBall.measurableSet.compl]
        calc _ ≤ ν k (Metric.closedBall (a k) R₀) * ν k (Metric.closedBall (a k) (R + R₀))ᶜ :=
                by gcongr; exact ha k
          _ = ∫⁻ y, (Metric.closedBall (a k) R₀).indicator
                (fun _ ↦ ν k (Metric.closedBall (a k) (R + R₀))ᶜ) y ∂(ν k) := by
                rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_const,
                  Measure.restrict_apply_univ, mul_comm]
          _ ≤ _ := lintegral_mono fun y ↦ by
                by_cases hy : y ∈ Metric.closedBall (a k) R₀
                · rw [Set.indicator_of_mem hy,
                    ← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet.compl]
                  refine lintegral_mono fun x ↦ ?_
                  by_cases hx : x ∈ (Metric.closedBall (a k) (R + R₀))ᶜ
                  · have hxy : x - y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := by
                      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm,
                        sub_zero] at hx hy ⊢
                      linarith [norm_sub_le_norm_sub_add_norm_sub x y (a k)]
                    simp [hx, hxy]
                  · simp [hx]
                · simp [hy]
      have h2 : (2 : ℝ≥0∞) * ((1 / 2) * ν k (Metric.closedBall (a k) (R + R₀))ᶜ) ≤
          2 * σ k (Metric.closedBall 0 R)ᶜ := by gcongr
      rwa [← mul_assoc, show (2 : ℝ≥0∞) * (1 / 2) = 1 by rw [one_div, ENNReal.mul_inv_cancel] <;>
        simp, one_mul] at h2
  obtain ⟨R₁, hR₁⟩ := htb ht_σ (ε := (8 * (n : ℝ≥0∞))⁻¹)
    (ENNReal.inv_pos.mpr (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n)))
  obtain ⟨R₂, hR₂⟩ := htb ht_μ (ε := 1 / 4) (by norm_num)
  set C : ℝ := R₁ + R₀ + R₂ / (n : ℝ)
  have ha_le : ∀ k, ‖a k‖ ≤ C := fun k ↦ by
    have hm1 : μ k (Metric.closedBall (n • a k) (n * (R₁ + R₀)))ᶜ ≤ 1 / 4 := by
      rw [← hνpow k]
      calc _ ≤ (n : ℝ≥0∞) * ν k (Metric.closedBall (a k) (R₁ + R₀))ᶜ :=
              convolutionPower_closedBall_compl_le (a k) (R₁ + R₀) n
        _ ≤ (n : ℝ≥0∞) * (2 * (8 * (n : ℝ≥0∞))⁻¹) := by
              gcongr; exact (hshift k R₁).trans (by gcongr; exact hR₁ k)
        _ = 1 / 4 := by
              have : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
              rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by norm_num)]
              simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
                ENNReal.toReal_ofNat, ENNReal.toReal_div, ENNReal.toReal_one]
              have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp; ring
    have hne : (Metric.closedBall (n • a k) (n * (R₁ + R₀)) ∩ Metric.closedBall 0 R₂).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) =
          (Metric.closedBall (n • a k) (n * (R₁ + R₀)))ᶜ ∪ (Metric.closedBall 0 R₂)ᶜ := by
        rw [← Set.compl_inter, hempty, Set.compl_empty]
      have h1 : (1 : ℝ≥0∞) ≤ 1 / 4 + 1 / 4 :=
        (measure_univ.symm.trans_le (huniv ▸ measure_union_le _ _)).trans (add_le_add hm1 (hR₂ k))
      have h1r := ENNReal.toReal_mono (by finiteness) h1
      simp [ENNReal.toReal_add] at h1r; norm_num at h1r
    obtain ⟨x, hx1, hx2⟩ := hne
    simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hx1 hx2
    have hna : (n : ℝ) * ‖a k‖ ≤ (n : ℝ) * (R₁ + R₀) + R₂ := by
      calc (n : ℝ) * ‖a k‖ = ‖n • a k‖ := by
            rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
        _ = ‖x - (x - n • a k)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖x - n • a k‖ := norm_sub_le _ _
        _ ≤ R₂ + n * (R₁ + R₀) := add_le_add hx2 hx1
        _ = (n : ℝ) * (R₁ + R₀) + R₂ := add_comm _ _
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [show C = ((n : ℝ) * (R₁ + R₀) + R₂) / (n : ℝ) by dsimp only [C]; field_simp [hn'.ne']]
    exact (le_div_iff₀' hn').mpr hna
  have htight_ν : IsTightMeasureSet (Set.range ν) :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε ↦ by
      obtain ⟨R, hR⟩ := htb ht_σ (ε := ε / 2) (ENNReal.div_pos hε.ne' (by norm_num))
      refine ⟨Metric.closedBall 0 (R + R₀ + C), isCompact_closedBall _ _, ?_⟩
      rintro - ⟨k, rfl⟩
      have hsub : Metric.closedBall (a k) (R + R₀) ⊆ Metric.closedBall 0 (R + R₀ + C) := by
        intro x hx; simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hx ⊢
        calc ‖x‖ = ‖(x - a k) + a k‖ := by abel_nf
          _ ≤ ‖x - a k‖ + ‖a k‖ := norm_add_le _ _
          _ ≤ R + R₀ + C := add_le_add hx (ha_le k)
      calc ν k (Metric.closedBall 0 (R + R₀ + C))ᶜ
          ≤ ν k (Metric.closedBall (a k) (R + R₀))ᶜ :=
              measure_mono (Set.compl_subset_compl.mpr hsub)
        _ ≤ 2 * σ k (Metric.closedBall 0 R)ᶜ := hshift k R
        _ ≤ 2 * (ε / 2) := by gcongr; exact hR k
        _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  let νP : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun k ↦ ⟨ν k, hνprob k⟩
  obtain ⟨ν₀, -, hcluster⟩ := (isCompact_closure_of_isTightMeasureSet (htight_ν.subset <| by
    rintro - ⟨ρ, ⟨k, rfl⟩, rfl⟩; exact Set.mem_range_self k)) (f := map νP atTop)
    (tendsto_principal.mpr (.of_forall fun k ↦ subset_closure (Set.mem_range_self k)))
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  refine ⟨(ν₀ : Measure _), ν₀.prop, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  rw [Measure.charFun_convolutionPower]
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim
    (innerProbChar u)
  simp only [← charFun_eq_integral_innerProbChar] at hint
  exact tendsto_nhds_unique ((hint.pow n).congr fun k ↦ by
    change charFun (ν k) u ^ n = charFun (μ k) u
    rw [← Measure.charFun_convolutionPower, hνpow k]) ((htend u).mono_left hU)

end WeakClosure

end ProbabilityTheory
