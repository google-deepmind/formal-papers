/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Analysis.Ultradifferentiable.Weight
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.Analysis.Analytic.Complexification.Basic

/-!
# Denjoy–Carleman Function Classes, Weighted Norms, and Basic Stability

This module develops the core theory of Denjoy–Carleman classes `C^M(U)` on open sets
`U ⊆ Fin d → ℝ` for factorial-free weight sequences `M : ℕ → ℝ`.

## Main declarations

* `Ultradifferentiable.HasDenjoyCarlemanBoundsOn`, `Ultradifferentiable.denjoyCarlemanNorm`,
  `Ultradifferentiable.IsDenjoyCarlemanOn`, `Ultradifferentiable.IsDenjoyCarlemanAt`:
  weighted Denjoy–Carleman derivative bounds, weighted seminorm `‖·‖_{M,B,K}`, and `C^M`
  regularity on open sets and at points, together with equivalence of `|α|!` and `α!`
  normalizations (`isDenjoyCarlemanOn_iff_multiIndexFactorial`).
* `Ultradifferentiable.sum_multiIndex_choose_of_degree_eq`,
  `Ultradifferentiable.partialDerivVec_mul`,
  `Ultradifferentiable.partialDerivVec_add_index`: multi-index Vandermonde identity, Leibniz rule,
  and iterated partial-derivative composition for `partialDerivVec`.
* Closure of `C^M` under constants, coordinate projections, polynomials, sums, negatives,
  differences, scalar multiples, products, partial differentiation (under `IsDiffStable`),
  and real-analytic inclusion (`isDenjoyCarlemanOn_of_analyticOnNhd`), plus non-vacuity witnesses.

## Source correspondence

* `def:QDC`, `eq:class-bound`, `eq:weighted-norm`: `HasDenjoyCarlemanBoundsOn`,
  `denjoyCarlemanNorm`, `IsDenjoyCarlemanOn`, `IsDenjoyCarlemanAt`,
  `isDenjoyCarlemanOn_iff_multiIndexFactorial`.
* `rem:QDCbasic-properties`: closure under algebra operations, differentiation, and
  real-analytic inclusion.
-/

open Filter Finset Function Metric Set Topology
open scoped ContDiff Nat

namespace Ultradifferentiable

@[expose] public section

/-! ### Definitions, weighted seminorms, and factorial normalization -/

/-- Uniform Denjoy–Carleman derivative bounds on a set `K ⊆ Fin d → ℝ` with constants `A, B > 0`:
`|∂^α f(x)| ≤ A * B ^ |α| * |α|! * M |α|` for all `α : MultiIndex d` and `x ∈ K`. -/
def HasDenjoyCarlemanBoundsOn {d : ℕ} (M : ℕ → ℝ) (K : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) (A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ ∀ (α : MultiIndex d), ∀ x ∈ K,
    |partialDerivVec ℝ α f x| ≤ A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree

theorem hasDenjoyCarlemanBoundsOn_def {d : ℕ} (M : ℕ → ℝ) (K : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) (A B : ℝ) :
    HasDenjoyCarlemanBoundsOn M K f A B =
      (0 < A ∧ 0 < B ∧ ∀ (α : MultiIndex d), ∀ x ∈ K,
        |partialDerivVec ℝ α f x| ≤ A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) :=
  rfl

@[simp, grind =]
theorem hasDenjoyCarlemanBoundsOn_iff {d : ℕ} (M : ℕ → ℝ) (K : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) (A B : ℝ) :
    HasDenjoyCarlemanBoundsOn M K f A B ↔
      0 < A ∧ 0 < B ∧ ∀ (α : MultiIndex d), ∀ x ∈ K,
        |partialDerivVec ℝ α f x| ≤ A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree :=
  Iff.rfl

/-- Weighted Denjoy–Carleman seminorm
`‖f‖_{M,B,K} = sup_{α, x ∈ K} |∂^α f(x)| / (B ^ |α| * |α|! * M |α|)`. -/
noncomputable def denjoyCarlemanNorm {d : ℕ} (M : ℕ → ℝ) (B : ℝ) (K : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (α : MultiIndex d) (x : Fin d → ℝ), x ∈ K ∧
    r = |partialDerivVec ℝ α f x| / (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree)}

theorem denjoyCarlemanNorm_def {d : ℕ} (M : ℕ → ℝ) (B : ℝ) (K : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    denjoyCarlemanNorm M B K f =
      sSup {r : ℝ | ∃ (α : MultiIndex d) (x : Fin d → ℝ), x ∈ K ∧
        r = |partialDerivVec ℝ α f x| / (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree)} :=
  rfl

/-- Denjoy–Carleman class `C^M(U)` on a set `U ⊆ Fin d → ℝ`: `f` is `C^∞` on `U` and satisfies
uniform Denjoy–Carleman derivative bounds on every compact subset `K ⊆ U`. -/
def IsDenjoyCarlemanOn {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∀ K ⊆ U, IsCompact K → ∃ A B, HasDenjoyCarlemanBoundsOn M K f A B

theorem isDenjoyCarlemanOn_def {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    IsDenjoyCarlemanOn M U f =
      (ContDiffOn ℝ ∞ f U ∧ ∀ K ⊆ U, IsCompact K → ∃ A B, HasDenjoyCarlemanBoundsOn M K f A B) :=
  rfl

@[simp, grind =]
theorem isDenjoyCarlemanOn_iff {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    IsDenjoyCarlemanOn M U f ↔
      ContDiffOn ℝ ∞ f U ∧ ∀ K ⊆ U, IsCompact K → ∃ A B, HasDenjoyCarlemanBoundsOn M K f A B :=
  Iff.rfl

/-- Local Denjoy–Carleman regularity at a point `x₀ ∈ Fin d → ℝ`. -/
def IsDenjoyCarlemanAt {d : ℕ} (M : ℕ → ℝ) (x₀ : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ U ∈ 𝓝 x₀, IsOpen U ∧ IsDenjoyCarlemanOn M U f

theorem isDenjoyCarlemanAt_def {d : ℕ} (M : ℕ → ℝ) (x₀ : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    IsDenjoyCarlemanAt M x₀ f = (∃ U ∈ 𝓝 x₀, IsOpen U ∧ IsDenjoyCarlemanOn M U f) := rfl

@[simp, grind =]
theorem isDenjoyCarlemanAt_iff {d : ℕ} (M : ℕ → ℝ) (x₀ : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    IsDenjoyCarlemanAt M x₀ f ↔ ∃ U ∈ 𝓝 x₀, IsOpen U ∧ IsDenjoyCarlemanOn M U f := Iff.rfl

section BasicBoundsAndNorm

variable {d : ℕ} {M : ℕ → ℝ} {K K' U V : Set (Fin d → ℝ)} {f g : (Fin d → ℝ) → ℝ} {A B : ℝ}

private lemma dcDenom_pos (hM : IsWeightSeq M) (hB : 0 < B) (α : MultiIndex d) :
    0 < B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by
  have h3 := hM.pos α.degree; positivity

theorem HasDenjoyCarlemanBoundsOn.mono_subset (h : HasDenjoyCarlemanBoundsOn M K f A B)
    (hsub : K' ⊆ K) : HasDenjoyCarlemanBoundsOn M K' f A B :=
  ⟨h.1, h.2.1, fun α x hx ↦ h.2.2 α x (hsub hx)⟩

theorem HasDenjoyCarlemanBoundsOn.mono_constants (hM : IsWeightSeq M)
    (h : HasDenjoyCarlemanBoundsOn M K f A B) {A' B' : ℝ} (hA : A ≤ A') (hB : B ≤ B') :
    HasDenjoyCarlemanBoundsOn M K f A' B' := by
  have hA' : 0 < A' := lt_of_lt_of_le h.1 hA
  refine ⟨hA', lt_of_lt_of_le h.2.1 hB, fun α x hx ↦ (h.2.2 α x hx).trans ?_⟩
  have hpow : B ^ α.degree ≤ B' ^ α.degree := pow_le_pow_left₀ h.2.1.le hB _
  have hB0 : 0 ≤ B ^ α.degree := pow_nonneg h.2.1.le _
  have hMk : 0 ≤ M α.degree := (hM.pos _).le
  gcongr

theorem HasDenjoyCarlemanBoundsOn.congr_of_eventuallyEq (h : HasDenjoyCarlemanBoundsOn M K f A B)
    (heq : ∀ x ∈ K, f =ᶠ[𝓝 x] g) : HasDenjoyCarlemanBoundsOn M K g A B :=
  ⟨h.1, h.2.1, fun α x hx ↦ by
    rw [← partialDerivVec_congr_of_eventuallyEq (heq x hx) α]; exact h.2.2 α x hx⟩

theorem HasDenjoyCarlemanBoundsOn.bddAbove (hM : IsWeightSeq M)
    (h : HasDenjoyCarlemanBoundsOn M K f A B) :
    BddAbove {r : ℝ | ∃ (α : MultiIndex d) (x : Fin d → ℝ), x ∈ K ∧
      r = |partialDerivVec ℝ α f x| / (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree)} := by
  refine ⟨A, ?_⟩
  rintro _ ⟨α, x, hx, rfl⟩
  rw [div_le_iff₀ (dcDenom_pos hM h.2.1 α)]
  simpa [mul_assoc] using h.2.2 α x hx

theorem denjoyCarlemanNorm_nonneg (hM : IsWeightSeq M) (hB : 0 < B) (hK : K.Nonempty)
    (hbdd : BddAbove {r : ℝ | ∃ (α : MultiIndex d) (x : Fin d → ℝ), x ∈ K ∧
      r = |partialDerivVec ℝ α f x| / (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree)}) :
    0 ≤ denjoyCarlemanNorm M B K f := by
  rcases hK with ⟨x, hx⟩
  let S : Set ℝ := {r : ℝ | ∃ (α : MultiIndex d) (x : Fin d → ℝ), x ∈ K ∧
    r = |partialDerivVec ℝ α f x| / (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree)}
  have hmem : |partialDerivVec ℝ (0 : MultiIndex d) f x| /
      (B ^ (0 : MultiIndex d).degree * ((0 : MultiIndex d).degree.factorial : ℝ) *
        M (0 : MultiIndex d).degree) ∈ S := ⟨0, x, hx, rfl⟩
  exact (div_nonneg (abs_nonneg _) (dcDenom_pos hM hB 0).le).trans (le_csSup hbdd hmem)

theorem denjoyCarlemanNorm_le_of_bounds (hM : IsWeightSeq M)
    (h : HasDenjoyCarlemanBoundsOn M K f A B) : denjoyCarlemanNorm M B K f ≤ A := by
  by_cases hK : K.Nonempty
  · rcases hK with ⟨x₀, hx₀⟩
    refine csSup_le ⟨_, 0, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨α, x, hx, rfl⟩
    rw [div_le_iff₀ (dcDenom_pos hM h.2.1 α)]
    simpa [mul_assoc] using h.2.2 α x hx
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    have hempty : {r : ℝ | ∃ (α : MultiIndex d) (x : Fin d → ℝ), x ∈ K ∧
        r = |partialDerivVec ℝ α f x| / (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree)} =
        ∅ := by ext r; simp [hK]
    rw [denjoyCarlemanNorm_def, hempty, Real.sSup_empty]
    exact h.1.le

theorem abs_partialDerivVec_le_denjoyCarlemanNorm (hM : IsWeightSeq M)
    (h : HasDenjoyCarlemanBoundsOn M K f A B) (α : MultiIndex d) {x : Fin d → ℝ} (hx : x ∈ K) :
    |partialDerivVec ℝ α f x| ≤
      denjoyCarlemanNorm M B K f * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by
  have hle : |partialDerivVec ℝ α f x| ≤
      denjoyCarlemanNorm M B K f * (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) :=
    (div_le_iff₀ (dcDenom_pos hM h.2.1 α)).mp
      (le_csSup (h.bddAbove hM) ⟨α, x, hx, rfl⟩)
  linarith [show denjoyCarlemanNorm M B K f * (B ^ α.degree * (α.degree.factorial : ℝ) *
      M α.degree) =
      denjoyCarlemanNorm M B K f * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree by ring]

/-- Characterization of `denjoyCarlemanNorm M B K f ≤ C` without `sSup` junk values. -/
theorem denjoyCarlemanNorm_le_iff (hM : IsWeightSeq M) (hB : 0 < B) {C : ℝ} (hC : 0 < C) :
    HasDenjoyCarlemanBoundsOn M K f C B ↔
      (∃ A, HasDenjoyCarlemanBoundsOn M K f A B) ∧ denjoyCarlemanNorm M B K f ≤ C := by
  refine ⟨fun h ↦ ⟨⟨C, h⟩, denjoyCarlemanNorm_le_of_bounds hM h⟩, ?_⟩
  rintro ⟨⟨A, hA⟩, hle⟩
  refine ⟨hC, hB, fun α x hx ↦ (abs_partialDerivVec_le_denjoyCarlemanNorm hM hA α hx).trans ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hle (dcDenom_pos hM hB α).le
  linarith [show denjoyCarlemanNorm M B K f * (B ^ α.degree * (α.degree.factorial : ℝ) *
      M α.degree) = denjoyCarlemanNorm M B K f * B ^ α.degree * (α.degree.factorial : ℝ) *
      M α.degree by ring,
    show C * (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) =
      C * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree by ring]

@[simp]
theorem denjoyCarlemanNorm_zero (M : ℕ → ℝ) (B : ℝ) (K : Set (Fin d → ℝ)) :
    denjoyCarlemanNorm M B K (0 : (Fin d → ℝ) → ℝ) = 0 := by
  by_cases hK : K.Nonempty
  · have hset : {r : ℝ | ∃ (α : MultiIndex d) (x : Fin d → ℝ), x ∈ K ∧
        r = |partialDerivVec ℝ α (0 : (Fin d → ℝ) → ℝ) x| /
          (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree)} = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, partialDerivVec_zero_fun, abs_zero, zero_div,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, _, hr⟩ ↦ hr, fun hr ↦ by rcases hK with ⟨x, hx⟩; exact ⟨0, x, hx, hr⟩⟩
    rw [denjoyCarlemanNorm_def, hset, csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    have hempty : {r : ℝ | ∃ (α : MultiIndex d) (x : Fin d → ℝ), x ∈ K ∧
        r = |partialDerivVec ℝ α (0 : (Fin d → ℝ) → ℝ) x| /
          (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree)} = ∅ := by ext r; simp [hK]
    rw [denjoyCarlemanNorm_def, hempty, Real.sSup_empty]

@[simp]
theorem denjoyCarlemanNorm_neg (M : ℕ → ℝ) (B : ℝ) (K : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    denjoyCarlemanNorm M B K (-f) = denjoyCarlemanNorm M B K f := by
  simp [denjoyCarlemanNorm_def]

theorem denjoyCarlemanNorm_smul (hM : IsWeightSeq M) (hB : 0 < B) (hK : K.Nonempty)
    (hcd : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (c : ℝ)
    (hbdd : ∃ A, HasDenjoyCarlemanBoundsOn M K f A B) :
    denjoyCarlemanNorm M B K (c • f) = |c| * denjoyCarlemanNorm M B K f := by
  rcases hbdd with ⟨A, hA⟩
  by_cases hc : c = 0
  · subst hc; simp
  · have hcf_bdd : HasDenjoyCarlemanBoundsOn M K (c • f) (|c| * A) B := by
      refine ⟨mul_pos (abs_pos.mpr hc) hA.1, hB, fun α x hx ↦ ?_⟩
      rw [partialDerivVec_smul c ((hcd x hx).of_le (by norm_cast; exact le_top)),
        smul_eq_mul, abs_mul]
      calc |c| * |partialDerivVec ℝ α f x|
          ≤ |c| * (A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) :=
            mul_le_mul_of_nonneg_left (hA.2.2 α x hx) (abs_nonneg c)
        _ = (|c| * A) * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by ring
    rcases hK with ⟨x₀, hx₀⟩
    refine le_antisymm (csSup_le ⟨_, 0, x₀, hx₀, rfl⟩ ?_) ?_
    · rintro _ ⟨α, x, hx, rfl⟩
      rw [partialDerivVec_smul c ((hcd x hx).of_le (by norm_cast; exact le_top)),
        smul_eq_mul, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (hA.bddAbove hM) ⟨α, x, hx, rfl⟩) (abs_nonneg c)
    · rw [← le_div_iff₀' (abs_pos.mpr hc)]
      refine csSup_le ⟨_, 0, x₀, hx₀, rfl⟩ ?_
      rintro _ ⟨α, x, hx, rfl⟩
      rw [le_div_iff₀' (abs_pos.mpr hc), ← mul_div_assoc, ← abs_mul, ← smul_eq_mul,
        ← partialDerivVec_smul c ((hcd x hx).of_le (by norm_cast; exact le_top))]
      exact le_csSup (hcf_bdd.bddAbove hM) ⟨α, x, hx, rfl⟩

theorem denjoyCarlemanNorm_add_le (hM : IsWeightSeq M) (hB : 0 < B)
    (hfcd : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hgcd : ∀ x ∈ K, ContDiffAt ℝ ∞ g x)
    (hf : ∃ A, HasDenjoyCarlemanBoundsOn M K f A B)
    (hg : ∃ A, HasDenjoyCarlemanBoundsOn M K g A B) :
    denjoyCarlemanNorm M B K (f + g) ≤
      denjoyCarlemanNorm M B K f + denjoyCarlemanNorm M B K g := by
  rcases hf with ⟨Af, hAf⟩; rcases hg with ⟨Ag, hAg⟩
  by_cases hK : K.Nonempty
  · rcases hK with ⟨x₀, hx₀⟩
    refine csSup_le ⟨_, 0, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨α, x, hx, rfl⟩
    have hden := dcDenom_pos hM hB α
    rw [partialDerivVec_add ((hfcd x hx).of_le (by norm_cast; exact le_top))
      ((hgcd x hx).of_le (by norm_cast; exact le_top))]
    calc |partialDerivVec ℝ α f x + partialDerivVec ℝ α g x| /
            (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree)
        ≤ (|partialDerivVec ℝ α f x| + |partialDerivVec ℝ α g x|) /
            (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) :=
          div_le_div_of_nonneg_right (abs_add_le _ _) hden.le
      _ = |partialDerivVec ℝ α f x| / (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) +
          |partialDerivVec ℝ α g x| / (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) :=
          add_div _ _ _
      _ ≤ denjoyCarlemanNorm M B K f + denjoyCarlemanNorm M B K g :=
          add_le_add (le_csSup (hAf.bddAbove hM) ⟨α, x, hx, rfl⟩)
            (le_csSup (hAg.bddAbove hM) ⟨α, x, hx, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    have hempty : ∀ h : (Fin d → ℝ) → ℝ, {r : ℝ | ∃ (α : MultiIndex d) (x : Fin d → ℝ),
        x ∈ K ∧ r = |partialDerivVec ℝ α h x| /
          (B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree)} = ∅ := fun h ↦ by
      ext r; simp [hK]
    simp [denjoyCarlemanNorm_def, hempty]

theorem IsDenjoyCarlemanOn.contDiffOn (h : IsDenjoyCarlemanOn M U f) :
    ContDiffOn ℝ ∞ f U := h.1

theorem IsDenjoyCarlemanOn.mono (h : IsDenjoyCarlemanOn M U f) (hsub : V ⊆ U) :
    IsDenjoyCarlemanOn M V f :=
  ⟨h.1.mono hsub, fun K hKV hKc ↦ h.2 K (hKV.trans hsub) hKc⟩

theorem IsDenjoyCarlemanOn.congr_of_eqOn (hU : IsOpen U) (h : IsDenjoyCarlemanOn M U f)
    (heq : EqOn f g U) : IsDenjoyCarlemanOn M U g :=
  ⟨h.1.congr fun x hx ↦ (heq hx).symm, fun K hKU hKc ↦ by
    obtain ⟨A, B, hAB⟩ := h.2 K hKU hKc
    exact ⟨A, B, hAB.congr_of_eventuallyEq fun x hx ↦
      eventually_of_mem (hU.mem_nhds (hKU hx)) heq⟩⟩

theorem IsDenjoyCarlemanOn.congr_expEquiv {N : ℕ → ℝ} (hMN : ExpEquiv M N)
    (h : IsDenjoyCarlemanOn M U f) : IsDenjoyCarlemanOn N U f := by
  rcases hMN with ⟨C, hC1, hC⟩
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨h.1, fun K hKU hKc ↦ ?_⟩
  obtain ⟨A, B, hA, hB, hbd⟩ := h.2 K hKU hKc
  refine ⟨A, B * C, hA, mul_pos hB hC0, fun α x hx ↦ ?_⟩
  have hMNk : M α.degree ≤ C ^ α.degree * N α.degree := by
    have hmul := mul_le_mul_of_nonneg_left (hC α.degree).1 (pow_nonneg hC0.le α.degree)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hC0.ne', one_pow, one_mul] at hmul
  calc |partialDerivVec ℝ α f x|
      ≤ A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := hbd α x hx
    _ ≤ A * B ^ α.degree * (α.degree.factorial : ℝ) * (C ^ α.degree * N α.degree) :=
        mul_le_mul_of_nonneg_left hMNk (by positivity)
    _ = A * (B * C) ^ α.degree * (α.degree.factorial : ℝ) * N α.degree := by rw [mul_pow]; ring

theorem IsDenjoyCarlemanAt.congr_of_eventuallyEq {x₀ : Fin d → ℝ}
    (h : IsDenjoyCarlemanAt M x₀ f) (heq : f =ᶠ[𝓝 x₀] g) :
    IsDenjoyCarlemanAt M x₀ g := by
  rcases h with ⟨U, hU_nhds, hU_open, hU_dc⟩
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp heq
  refine ⟨U ∩ V, Filter.inter_mem hU_nhds (hV_open.mem_nhds hxV), hU_open.inter hV_open, ?_⟩
  exact (hU_dc.mono inter_subset_left).congr_of_eqOn (hU_open.inter hV_open) fun x hx ↦ hV_sub hx.2

theorem IsDenjoyCarlemanAt.contDiffAt {x₀ : Fin d → ℝ} (h : IsDenjoyCarlemanAt M x₀ f) :
    ContDiffAt ℝ ∞ f x₀ := by
  rcases h with ⟨_, hU_nhds, _, hU_dc⟩; exact hU_dc.1.contDiffAt hU_nhds

theorem IsDenjoyCarlemanOn.isDenjoyCarlemanAt (hU : IsOpen U)
    (h : IsDenjoyCarlemanOn M U f) {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ U) :
    IsDenjoyCarlemanAt M x₀ f :=
  ⟨U, hU.mem_nhds hx₀, hU, h⟩

end BasicBoundsAndNorm

/-! ### Factorial normalization equivalence (`α!` vs `|α|!`) and Vandermonde identity -/

section FactorialEquiv

private lemma choose_mul_choose_le_choose_add (a b c d : ℕ) :
    a.choose b * c.choose d ≤ (a + c).choose (b + d) := by
  rw [Nat.add_choose_eq]
  have hmem : (b, d) ∈ Finset.antidiagonal (b + d) := Finset.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦ a.choose ij.1 * c.choose ij.2)
    (fun _ _ ↦ Nat.zero_le _) hmem

/-- Multi-index binomial coefficients are bounded by scalar binomial coefficients of total degree:
`α.choose β ≤ α.degree.choose β.degree`. -/
theorem multiIndex_choose_le_degree_choose {d : ℕ} (α β : MultiIndex d) :
    α.choose β ≤ α.degree.choose β.degree := by
  have haux : ∀ (s : Finset (Fin d)),
      (∏ i ∈ s, (α i).choose (β i)) ≤ (∑ i ∈ s, α i).choose (∑ i ∈ s, β i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, Finset.sum_insert has]
      exact (Nat.mul_le_mul_left _ ih).trans (choose_mul_choose_le_choose_add _ _ _ _)
  simpa [MultiIndex.choose_def, MultiIndex.degree_def] using haux Finset.univ

/-- Multi-index Vandermonde identity: summing `α.choose β` over `β ≤ α` of degree `j` gives
`α.degree.choose j`. -/
theorem sum_multiIndex_choose_of_degree_eq :
    ∀ {d : ℕ} (α : MultiIndex d) (j : ℕ),
      ∑ β ∈ (MultiIndex.iicFinset α).filter (fun β ↦ β.degree = j), α.choose β =
        α.degree.choose j
  | 0, α, j => by
    have hα : α = 0 := funext fun i ↦ Fin.elim0 i
    subst hα
    by_cases hj : j = 0
    · subst hj
      have hset : ((MultiIndex.iicFinset (0 : MultiIndex 0)).filter
          (fun β ↦ β.degree = 0)) = {0} := by
        ext β; simp [MultiIndex.mem_iicFinset_iff, show β = 0 from funext fun i ↦ Fin.elim0 i]
      rw [hset, Finset.sum_singleton, MultiIndex.choose_self, MultiIndex.degree_zero,
        Nat.choose_zero_right]
    · have hset : ((MultiIndex.iicFinset (0 : MultiIndex 0)).filter
          (fun β ↦ β.degree = j)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro β _
        rw [show β = 0 from funext fun i ↦ Fin.elim0 i, MultiIndex.degree_zero]
        exact Ne.symm hj
      rw [hset, Finset.sum_empty, MultiIndex.degree_zero, Nat.choose_eq_zero_of_lt (by omega)]
  | d + 1, α, j => by
    let α' : MultiIndex d := fun i ↦ α i.succ
    have hdeg : α.degree = α 0 + α'.degree := by
      simp [MultiIndex.degree_def, Fin.sum_univ_succ, α']
    rw [hdeg, Nat.add_choose_eq]
    have hfilt_anti : ∑ p ∈ Finset.antidiagonal j, (α 0).choose p.1 * α'.degree.choose p.2 =
        ∑ p ∈ (Finset.antidiagonal j).filter (fun p ↦ p.1 ≤ α 0),
          (α 0).choose p.1 * α'.degree.choose p.2 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
      have hgt : α 0 < p.1 := by simp only [Finset.mem_filter, not_and, not_le] at hp; exact hp ‹_›
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hfilt_anti]
    have hih : ∀ p ∈ (Finset.antidiagonal j).filter (fun p ↦ p.1 ≤ α 0),
        (α 0).choose p.1 * α'.degree.choose p.2 =
          ∑ β' ∈ (MultiIndex.iicFinset α').filter (fun β' ↦ β'.degree = p.2),
            (α 0).choose p.1 * α'.choose β' := fun p _ ↦ by
      rw [← Finset.mul_sum, sum_multiIndex_choose_of_degree_eq α' p.2]
    rw [Finset.sum_congr rfl hih, Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun x _ ↦ Fin.cons (α := fun _ ↦ ℕ) x.1.1 x.2) ?_ ?_ ?_ ?_
    · rintro ⟨⟨k, m⟩, β'⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
        MultiIndex.mem_iicFinset_iff] at hx ⊢
      refine ⟨fun i ↦ Fin.cases hx.1.2 (fun r ↦ hx.2.1 r) i, ?_⟩
      change ∑ i : Fin (d + 1), Fin.cons (α := fun _ ↦ ℕ) k β' i = j
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      change k + β'.degree = j
      rw [hx.2.2, hx.1.1]
    · rintro ⟨⟨k₁, m₁⟩, β₁'⟩ h1 ⟨⟨k₂, m₂⟩, β₂'⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at h1 h2
      have hk : k₁ = k₂ := by simpa using congr_fun heq 0
      have hβ : β₁' = β₂' := funext fun r ↦ by simpa using congr_fun heq r.succ
      have hm : m₁ = m₂ := by omega
      cases hk; cases hm; cases hβ; rfl
    · intro β hβ
      simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hβ
      let β' : MultiIndex d := fun r ↦ β r.succ
      refine ⟨⟨(β 0, β'.degree), β'⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
          MultiIndex.mem_iicFinset_iff]
        have h1 : β 0 + β'.degree = j := by
          have h := hβ.2; simp only [MultiIndex.degree_def, Fin.sum_univ_succ] at h
          simpa [MultiIndex.degree_def, β'] using h
        have h2 : β' ≤ α' := fun r ↦ hβ.1 r.succ
        exact ⟨⟨h1, hβ.1 0⟩, h2, trivial⟩
      · ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    · rintro ⟨⟨k, m⟩, β'⟩ _
      simp [MultiIndex.choose_def, Fin.prod_univ_succ, α']

/-- Multi-index factorial is bounded by total-degree factorial: `α! ≤ |α|!`. -/
theorem multiIndex_factorial_le_degree_factorial {d : ℕ} (α : MultiIndex d) :
    α.factorial ≤ α.degree.factorial := by
  have hspec : α.factorial * Nat.multinomial Finset.univ α = α.degree.factorial := by
    simpa [MultiIndex.factorial_def, MultiIndex.degree_def] using
      Nat.multinomial_spec Finset.univ α
  rw [← hspec]
  exact Nat.le_mul_of_pos_right _ (Nat.multinomial_pos Finset.univ α)

/-- Total-degree factorial is bounded by `d ^ |α| * α!`. -/
theorem degree_factorial_le_pow_mul_multiIndex_factorial {d : ℕ} (α : MultiIndex d) :
    α.degree.factorial ≤ d ^ α.degree * α.factorial := by
  have hspec : α.factorial * Nat.multinomial Finset.univ α = α.degree.factorial := by
    simpa [MultiIndex.factorial_def, MultiIndex.degree_def] using
      Nat.multinomial_spec Finset.univ α
  rw [← hspec, mul_comm]
  refine Nat.mul_le_mul_right _ ?_
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (s := (Finset.univ : Finset (Fin d)))
    (n := α.degree) (f := fun _ : Fin d ↦ (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    one_pow, Finset.prod_const_one] at hpow
  rw [hpow]
  have hmem : α ∈ Finset.piAntidiag Finset.univ α.degree := by
    simp [Finset.mem_piAntidiag, MultiIndex.degree_def]
  exact Finset.single_le_sum (f := fun f ↦ Nat.multinomial Finset.univ f)
    (fun _ _ ↦ Nat.zero_le _) hmem

/-- Equivalence of `|α|!` and `α!` normalizations in the definition of `IsDenjoyCarlemanOn`. -/
theorem isDenjoyCarlemanOn_iff_multiIndexFactorial {d : ℕ} {M : ℕ → ℝ} (hM : IsWeightSeq M)
    {U : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} :
    IsDenjoyCarlemanOn M U f ↔
      ContDiffOn ℝ ∞ f U ∧ ∀ K ⊆ U, IsCompact K →
        ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∀ (α : MultiIndex d), ∀ x ∈ K,
          |partialDerivVec ℝ α f x| ≤ A * B ^ α.degree * (α.factorial : ℝ) * M α.degree := by
  constructor
  · rintro ⟨hcd, hbd⟩
    refine ⟨hcd, fun K hKU hKc ↦ ?_⟩
    obtain ⟨A, B, hA, hB, h⟩ := hbd K hKU hKc
    refine ⟨A, hA, B * max (d : ℝ) 1, mul_pos hB (by positivity), fun α x hx ↦ ?_⟩
    have hfac1 : (α.degree.factorial : ℝ) ≤ (d : ℝ) ^ α.degree * (α.factorial : ℝ) := by
      exact_mod_cast degree_factorial_le_pow_mul_multiIndex_factorial α
    have hfac : (α.degree.factorial : ℝ) ≤ (max (d : ℝ) 1) ^ α.degree * (α.factorial : ℝ) :=
      hfac1.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg d) (le_max_left _ _) _) (Nat.cast_nonneg _))
    have hMk := (hM.pos α.degree).le
    calc |partialDerivVec ℝ α f x|
        ≤ A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := h α x hx
      _ ≤ A * B ^ α.degree * ((max (d : ℝ) 1) ^ α.degree * (α.factorial : ℝ)) * M α.degree := by
          gcongr
      _ = A * (B * max (d : ℝ) 1) ^ α.degree * (α.factorial : ℝ) * M α.degree := by
          rw [mul_pow]; ring
  · rintro ⟨hcd, hbd⟩
    refine ⟨hcd, fun K hKU hKc ↦ ?_⟩
    obtain ⟨A, hA, B, hB, h⟩ := hbd K hKU hKc
    refine ⟨A, B, hA, hB, fun α x hx ↦ (h α x hx).trans ?_⟩
    have hfac : (α.factorial : ℝ) ≤ (α.degree.factorial : ℝ) :=
      Nat.cast_le.mpr (multiIndex_factorial_le_degree_factorial α)
    have hMk := (hM.pos α.degree).le
    gcongr

end FactorialEquiv

/-! ### Multi-index partial derivative calculus (Leibniz rule and composition) -/

section PartialDerivCalculus

variable {d : ℕ}

/-- Constant functions have vanishing positive-degree partial derivatives. -/
theorem partialDerivVec_const (c : ℝ) (α : MultiIndex d) (x : Fin d → ℝ) :
    partialDerivVec ℝ α (fun _ : Fin d → ℝ ↦ c) x = if α = 0 then c else 0 := by
  by_cases hα : α = 0
  · subst hα; simp [partialDerivVec_zero]
  · simp only [hα, ↓reduceIte, partialDerivVec_def]
    rw [iteratedFDeriv_const_of_ne (by rwa [ne_eq, MultiIndex.degree_eq_zero_iff])]; simp

private lemma iteratedFDeriv_clm_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {m : ℕ} (hm : 2 ≤ m) (x : E) :
    iteratedFDeriv ℝ m L x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  have hfderiv : fderiv ℝ (L : E → F) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  have hconst : iteratedFDeriv ℝ (k + 1) (fderiv ℝ (L : E → F)) x = 0 := by
    rw [hfderiv, iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (Nat.succ_ne_zero k) L]; rfl
  rw [hconst]; simp

/-- Partial derivatives of a coordinate projection `x ↦ x i`. -/
theorem partialDerivVec_proj (i : Fin d) (α : MultiIndex d) (x : Fin d → ℝ) :
    partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ y i) x =
      if α = 0 then x i else if α = Pi.single i 1 then 1 else 0 := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change partialDerivVec ℝ α L x = _
  by_cases h0 : α = 0
  · subst h0; simp [L]
  · simp only [h0, ↓reduceIte]
    have hdeg_pos : 1 ≤ α.degree :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, MultiIndex.degree_eq_zero_iff])
    by_cases h1 : α.degree = 1
    · have hex : ∃ j : Fin d, α = Pi.single j 1 := by
        have ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by by_contra! h; exact h0 (funext h)
        refine ⟨j, funext fun k ↦ ?_⟩
        by_cases hkj : k = j
        · subst hkj; have := MultiIndex.apply_le_degree α k; simp only [Pi.single_eq_same]; omega
        · simp only [Pi.single_eq_of_ne hkj]
          have hsum : α j + α k ≤ α.degree := by
            simpa [MultiIndex.degree_def] using Finset.add_le_sum (f := α)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ k) (Ne.symm hkj)
          omega
      rcases hex with ⟨j, rfl⟩
      have hpd := partialDerivVec_single_add (𝕜 := ℝ) (f := L) (x := x) j 0
        (L.contDiff.contDiffAt.of_le le_top)
      simp only [add_zero] at hpd
      have h0L : partialDerivVec ℝ (0 : MultiIndex d) L = L := funext (partialDerivVec_zero L)
      rw [hpd, h0L, L.fderiv]
      by_cases hji : j = i
      · subst hji; simp [L]
      · have hne : (Pi.single j 1 : MultiIndex d) ≠ Pi.single i 1 := fun h ↦ by
          have := congr_fun h j; simp [hji] at this
        simp [L, hne, Pi.single_eq_of_ne (Ne.symm hji)]
    · have hne : α ≠ Pi.single i 1 := fun h ↦ by subst h; simp at h1
      have hge2 : 2 ≤ α.degree := by omega
      simp only [hne, ↓reduceIte, partialDerivVec_def, iteratedFDeriv_clm_eq_zero L hge2,
        zero_apply]

/-- Composition of multi-index partial derivatives:
`∂^{β + α} f(x) = ∂^β (∂^α f)(x)` when `f` is `C^{|β| + |α|}` at `x`. -/
theorem partialDerivVec_add_index {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (β α : MultiIndex d) (hf : ContDiffAt ℝ (β.degree + α.degree : ℕ) f x) :
    partialDerivVec ℝ (β + α) f x = partialDerivVec ℝ β (partialDerivVec ℝ α f) x := by
  induction hn : β.degree generalizing β x with
  | zero =>
    have hβ : β = 0 := MultiIndex.eq_zero_of_degree_eq_zero hn
    subst hβ; simp [partialDerivVec_zero]
  | succ n ih =>
    have hβ_ne : β ≠ 0 := by intro h; subst h; simp at hn
    have ⟨i, hi⟩ : ∃ i : Fin d, 0 < β i := by
      by_contra! h; exact hβ_ne (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
    let β' : MultiIndex d := β - Pi.single i 1
    have hβ_eq : β = Pi.single i 1 + β' := by
      ext j; by_cases hji : j = i
      · subst hji; simp [β']; omega
      · simp [β', hji]
    have hβ'_deg : β'.degree = n := by
      have h := congr_arg MultiIndex.degree hβ_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hn] at h; omega
    have hcd_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + α.degree : ℕ) f y := by
      have hne_infty : ((β.degree + α.degree : ℕ) : WithTop ℕ∞) ≠ ∞ :=
        fun h ↦ ENat.natCast_ne_top _ (WithTop.coe_injective h)
      filter_upwards [hf.eventually hne_infty] with y hy
      exact hy.of_le (by norm_cast; omega)
    have hcd_α : ContDiffAt ℝ (n + 1 : ℕ) (partialDerivVec ℝ α f) x := by
      have hf' : ContDiffAt ℝ (α.degree + (n + 1) : ℕ) f x := by simpa [hn, add_comm] using hf
      have hiter : ContDiffAt ℝ (n + 1 : ℕ) (iteratedFDeriv ℝ α.degree f) x :=
        hf'.iteratedFDeriv_right (by norm_cast; omega)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin d → ℝ) ℝ
        (fun k ↦ Pi.single (α.coordFun k) 1)).contDiff.contDiffAt.comp x hiter
    rw [hβ_eq, add_assoc]
    have h1 := partialDerivVec_single_add (𝕜 := ℝ) (f := f) (x := x) i (β' + α)
      (by simpa [MultiIndex.degree_add, hβ'_deg, hn, add_assoc, add_comm, add_left_comm] using hf)
    have h2 := partialDerivVec_single_add (𝕜 := ℝ) (f := partialDerivVec ℝ α f) (x := x) i β'
      (by simpa [hβ'_deg] using hcd_α)
    rw [h1, h2]
    have hev : partialDerivVec ℝ (β' + α) f =ᶠ[𝓝 x]
        partialDerivVec ℝ β' (partialDerivVec ℝ α f) := by
      filter_upwards [hcd_ev] with y hy; exact ih β' (by rwa [hβ'_deg]) hβ'_deg
    rw [hev.fderiv_eq]

/-- **Multi-index Leibniz rule**: at any point `x` where `f` and `g` are `C^{|α|}`,
`∂^α (f * g)(x) = ∑_{β ≤ α} C(α, β) ∂^β f(x) ∂^{α - β} g(x)`. -/
theorem partialDerivVec_mul {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (α : MultiIndex d) (hf : ContDiffAt ℝ α.degree f x) (hg : ContDiffAt ℝ α.degree g x) :
    partialDerivVec ℝ α (f * g) x =
      ∑ β ∈ MultiIndex.iicFinset α,
        (α.choose β : ℝ) * partialDerivVec ℝ β f x * partialDerivVec ℝ (α - β) g x := by
  induction hn : α.degree generalizing α x with
  | zero =>
    have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hn
    subst hα
    have hset : MultiIndex.iicFinset (0 : MultiIndex d) = {0} := by ext β; simp
    have h0sub : (0 - 0 : MultiIndex d) = 0 := funext fun _ ↦ rfl
    rw [hset, Finset.sum_singleton, h0sub]
    simp [partialDerivVec_zero, MultiIndex.choose_self]
  | succ n ih =>
    have hα_ne : α ≠ 0 := by intro h; subst h; simp at hn
    have ⟨i, hi⟩ : ∃ i : Fin d, 0 < α i := by
      by_contra! h; exact hα_ne (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
    let e : MultiIndex d := Pi.single i 1
    let α' : MultiIndex d := α - e
    have hα_eq : α = e + α' := by
      ext j; by_cases hji : j = i
      · subst hji; simp [α', e]; omega
      · simp [α', e, hji]
    have hα'_deg : α'.degree = n := by
      have h := congr_arg MultiIndex.degree hα_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hn] at h; omega
    have hfg : ContDiffAt ℝ (α'.degree + 1 : ℕ) (f * g) x := by
      rw [hα'_deg, ← hn]; exact hf.mul hg
    rw [hα_eq, partialDerivVec_single_add (𝕜 := ℝ) (f := f * g) (x := x) i α' hfg]
    have hf_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ α'.degree f y := by
      have hne_infty : ((α.degree : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp
      filter_upwards [hf.eventually hne_infty] with y hy; exact hy.of_le (by norm_cast; omega)
    have hg_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ α'.degree g y := by
      have hne_infty : ((α.degree : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp
      filter_upwards [hg.eventually hne_infty] with y hy; exact hy.of_le (by norm_cast; omega)
    have hev : partialDerivVec ℝ α' (f * g) =ᶠ[𝓝 x]
        fun y ↦ ∑ β ∈ MultiIndex.iicFinset α',
          (α'.choose β : ℝ) * partialDerivVec ℝ β f y * partialDerivVec ℝ (α' - β) g y := by
      filter_upwards [hf_ev, hg_ev] with y hyf hyg; exact ih α' hyf hyg hα'_deg
    rw [hev.fderiv_eq]
    have hdiff_pd : ∀ {h : (Fin d → ℝ) → ℝ} (γ : MultiIndex d),
        ContDiffAt ℝ (γ.degree + 1 : ℕ) h x →
        HasFDerivAt (partialDerivVec ℝ γ h) (fderiv ℝ (partialDerivVec ℝ γ h) x) x :=
      fun {h} γ hh ↦ ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin γ.degree ↦ Fin d → ℝ) ℝ
        (fun k ↦ Pi.single (γ.coordFun k) 1)).contDiff.contDiffAt.comp x
        (hh.iteratedFDeriv_right (m := 1) (by norm_cast; omega))).differentiableAt
        one_ne_zero |>.hasFDerivAt
    have hterm_diff : ∀ β ∈ MultiIndex.iicFinset α',
        HasFDerivAt (fun y ↦ (α'.choose β : ℝ) * partialDerivVec ℝ β f y *
            partialDerivVec ℝ (α' - β) g y)
          ((α'.choose β : ℝ) •
            ((partialDerivVec ℝ β f x) • fderiv ℝ (partialDerivVec ℝ (α' - β) g) x +
             (partialDerivVec ℝ (α' - β) g x) • fderiv ℝ (partialDerivVec ℝ β f) x)) x := by
      intro β hβ
      have hβle : β ≤ α' := MultiIndex.mem_iicFinset_iff.mp hβ
      have hβdeg : β.degree ≤ α'.degree := Finset.sum_le_sum fun j _ ↦ hβle j
      have hsubdeg : (α' - β).degree ≤ α'.degree := by rw [MultiIndex.degree_sub hβle]; omega
      have hmul := (hdiff_pd β (hf.of_le (by norm_cast; omega))).fun_mul
        (hdiff_pd (α' - β) (hg.of_le (by norm_cast; omega)))
      simpa only [mul_assoc] using hmul.const_mul (α'.choose β : ℝ)
    rw [(HasFDerivAt.fun_sum (u := MultiIndex.iicFinset α') hterm_diff).fderiv, sum_apply]
    let F : MultiIndex d → ℝ := fun γ ↦
      partialDerivVec ℝ γ f x * partialDerivVec ℝ (e + α' - γ) g x
    have hrhs_terms :
        ∑ β ∈ MultiIndex.iicFinset α',
          (((α'.choose β : ℝ) •
            ((partialDerivVec ℝ β f x) • fderiv ℝ (partialDerivVec ℝ (α' - β) g) x +
             (partialDerivVec ℝ (α' - β) g x) • fderiv ℝ (partialDerivVec ℝ β f) x))
            (Pi.single i 1)) =
        ∑ β ∈ MultiIndex.iicFinset α',
          (α'.choose β : ℝ) * partialDerivVec ℝ (e + β) f x * partialDerivVec ℝ (α' - β) g x +
        ∑ β ∈ MultiIndex.iicFinset α',
          (α'.choose β : ℝ) * partialDerivVec ℝ β f x * partialDerivVec ℝ (e + (α' - β)) g x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hβle : β ≤ α' := MultiIndex.mem_iicFinset_iff.mp hβ
      have hβdeg : β.degree ≤ α'.degree := Finset.sum_le_sum fun j _ ↦ hβle j
      have hsubdeg : (α' - β).degree ≤ α'.degree := by rw [MultiIndex.degree_sub hβle]; omega
      rw [smul_apply, add_apply, smul_apply, smul_apply,
        ← partialDerivVec_single_add i β (hf.of_le (by norm_cast; omega)),
        ← partialDerivVec_single_add i (α' - β) (hg.of_le (by norm_cast; omega))]
      simp only [smul_eq_mul, e]; ring
    rw [hrhs_terms]
    have hsum1 :
        ∑ β ∈ MultiIndex.iicFinset α',
          (α'.choose β : ℝ) * partialDerivVec ℝ (e + β) f x * partialDerivVec ℝ (α' - β) g x =
        ∑ γ ∈ MultiIndex.iicFinset (e + α'),
          (if 1 ≤ γ i then (α'.choose (γ - e) : ℝ) else 0) * F γ := by
      symm
      have hite : ∀ γ ∈ MultiIndex.iicFinset (e + α'),
          (if 1 ≤ γ i then (α'.choose (γ - e) : ℝ) else 0) * F γ =
            if 1 ≤ γ i then (α'.choose (γ - e) : ℝ) * F γ else 0 := fun γ _ ↦ by
        rw [ite_mul, zero_mul]
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
      refine Finset.sum_bij (fun γ _ ↦ γ - e) ?_ ?_ ?_ ?_
      · intro γ hγ
        simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hγ ⊢
        intro j; by_cases hji : j = i
        · subst hji; have := hγ.1 j; simp only [e, Pi.add_apply, Pi.single_eq_same] at this
          simp only [e, Pi.sub_apply, Pi.single_eq_same]; omega
        · simpa [e, hji] using hγ.1 j
      · intro γ₁ hγ₁ γ₂ hγ₂ heq
        simp only [Finset.mem_filter] at hγ₁ hγ₂; ext j; have hj := congr_fun heq j
        by_cases hji : j = i
        · subst hji; simp only [Pi.sub_apply, e, Pi.single_eq_same] at hj; omega
        · simpa [e, hji] using hj
      · intro β hβ
        refine ⟨e + β, ?_, by ext j; simp [e]⟩
        simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff]
        refine ⟨fun j ↦ ?_, by simp [e]⟩
        have hle_j : β j ≤ α' j := MultiIndex.mem_iicFinset_iff.mp hβ j
        simp only [Pi.add_apply]; omega
      · intro γ hγ
        simp only [Finset.mem_filter] at hγ
        have hge : e + (γ - e) = γ := by
          ext j; by_cases hji : j = i
          · subst hji; simp [e]; omega
          · simp [e, hji]
        have hsub : α' - (γ - e) = e + α' - γ := by
          ext j; by_cases hji : j = i
          · subst hji; simp [e]; omega
          · simp [e, hji]
        simp only [F, hge, hsub, mul_assoc]
    have hsum2 :
        ∑ β ∈ MultiIndex.iicFinset α',
          (α'.choose β : ℝ) * partialDerivVec ℝ β f x * partialDerivVec ℝ (e + (α' - β)) g x =
        ∑ γ ∈ MultiIndex.iicFinset (e + α'),
          (if γ ≤ α' then (α'.choose γ : ℝ) else 0) * F γ := by
      symm
      have hite : ∀ γ ∈ MultiIndex.iicFinset (e + α'),
          (if γ ≤ α' then (α'.choose γ : ℝ) else 0) * F γ =
            if γ ≤ α' then (α'.choose γ : ℝ) * F γ else 0 := fun γ _ ↦ by
        rw [ite_mul, zero_mul]
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
      have hfilt : (MultiIndex.iicFinset (e + α')).filter (fun γ ↦ γ ≤ α') =
          MultiIndex.iicFinset α' := by
        ext γ; simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff, and_iff_right_iff_imp]
        exact fun hle j ↦ (hle j).trans (Nat.le_add_left _ _)
      rw [hfilt]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hsub : e + (α' - β) = e + α' - β := by
        ext j
        have hle_j : β j ≤ α' j := MultiIndex.mem_iicFinset_iff.mp hβ j
        simp only [Pi.add_apply, Pi.sub_apply]; omega
      simp only [F, hsub, mul_assoc]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [← add_mul]
    have hγle : γ ≤ e + α' := MultiIndex.mem_iicFinset_iff.mp hγ
    have hnat :
        (if 1 ≤ γ i then α'.choose (γ - e) else 0) +
          (if γ ≤ α' then α'.choose γ else 0) = (e + α').choose γ := by
      have hprod_erase : ∏ j ∈ Finset.univ.erase i, ((e + α') j).choose (γ j) =
          ∏ j ∈ Finset.univ.erase i, (α' j).choose (γ j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [e, Finset.ne_of_mem_erase hj]
      have hprod_sub : ∏ j ∈ Finset.univ.erase i, (α' j).choose ((γ - e) j) =
          ∏ j ∈ Finset.univ.erase i, (α' j).choose (γ j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [e, Finset.ne_of_mem_erase hj]
      have hle_iff : γ ≤ α' ↔ γ i ≤ α' i :=
        ⟨fun h ↦ h i, fun hi' j ↦ by
          by_cases hji : j = i
          · subst hji; exact hi'
          · simpa [e, hji] using hγle j⟩
      rw [MultiIndex.choose_eq_mul_prod_erase (e + α') γ i, hprod_erase]
      have h1 : (if γ ≤ α' then α'.choose γ else 0) =
          (α' i).choose (γ i) * ∏ j ∈ Finset.univ.erase i, (α' j).choose (γ j) := by
        by_cases hle : γ ≤ α'
        · simp [hle, MultiIndex.choose_eq_mul_prod_erase α' γ i]
        · have hgt : α' i < γ i := by rw [hle_iff] at hle; omega
          simp [hle, Nat.choose_eq_zero_of_lt hgt]
      rw [h1]
      by_cases hγi : 1 ≤ γ i
      · simp only [hγi, ↓reduceIte, MultiIndex.choose_eq_mul_prod_erase α' (γ - e) i, hprod_sub,
          ← add_mul]
        congr 1
        obtain ⟨m, hm⟩ : ∃ m, γ i = m + 1 := ⟨γ i - 1, by omega⟩
        have hsub_i : (γ - e) i = m := by simp [e, hm]
        rw [hsub_i, hm, Pi.add_apply, show e i = 1 from by simp [e], add_comm 1 (α' i),
          Nat.choose_succ_succ, add_comm]
      · have hγi0 : γ i = 0 := by omega
        simp [hγi0, e]
    have hcoeff : (if 1 ≤ γ i then (α'.choose (γ - e) : ℝ) else 0) +
        (if γ ≤ α' then (α'.choose γ : ℝ) else 0) = ((e + α').choose γ : ℝ) := by
      exact_mod_cast hnat
    rw [hcoeff]; simp [F, mul_assoc]

end PartialDerivCalculus

/-! ### Basic stability of `IsDenjoyCarlemanOn` -/

section BasicStability

variable {d : ℕ} {M : ℕ → ℝ} {U : Set (Fin d → ℝ)} {f g : (Fin d → ℝ) → ℝ}

theorem isDenjoyCarlemanOn_const (hM : IsWeightSeq M) (c : ℝ) :
    IsDenjoyCarlemanOn M U (fun _ ↦ c) := by
  refine ⟨contDiffOn_const, fun K _ _ ↦ ⟨max |c| 1, 1, by positivity, zero_lt_one,
    fun α x _ ↦ ?_⟩⟩
  rw [partialDerivVec_const]
  by_cases hα : α = 0
  · subst hα; simp [hM.zero_eq]
  · simp only [hα, ↓reduceIte, abs_zero]; have := (hM.pos α.degree).le; positivity

theorem isDenjoyCarlemanOn_zero (hM : IsWeightSeq M) :
    IsDenjoyCarlemanOn M U (0 : (Fin d → ℝ) → ℝ) := isDenjoyCarlemanOn_const hM 0

theorem isDenjoyCarlemanOn_one (hM : IsWeightSeq M) :
    IsDenjoyCarlemanOn M U (1 : (Fin d → ℝ) → ℝ) := isDenjoyCarlemanOn_const hM 1

theorem isDenjoyCarlemanOn_proj (hM : IsWeightSeq M) (i : Fin d) :
    IsDenjoyCarlemanOn M U (fun x : Fin d → ℝ ↦ x i) := by
  refine ⟨(contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).contDiffOn, fun K _ hKc ↦ ?_⟩
  obtain ⟨R, hR⟩ := hKc.exists_bound_of_continuousOn
    (continuous_apply i : Continuous fun x : Fin d → ℝ ↦ x i).continuousOn
  refine ⟨max (max R 0) 1, 1, by positivity, zero_lt_one, fun α x hx ↦ ?_⟩
  rw [partialDerivVec_proj]
  by_cases h0 : α = 0
  · subst h0
    simp only [↓reduceIte, MultiIndex.degree_zero, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, hM.zero_eq]
    exact (by simpa [Real.norm_eq_abs] using hR x hx : |x i| ≤ R).trans
      ((le_max_left R 0).trans (le_max_left _ 1))
  · simp only [h0, ↓reduceIte]
    by_cases h1 : α = Pi.single i 1
    · subst h1
      simp only [↓reduceIte, abs_one, MultiIndex.degree_single, pow_one, mul_one,
        Nat.factorial_one, Nat.cast_one]
      nlinarith [hM.one_le 1, le_max_right (max R 0) 1]
    · simp only [h1, ↓reduceIte, abs_zero]; have := (hM.pos α.degree).le; positivity

theorem IsDenjoyCarlemanOn.neg (h : IsDenjoyCarlemanOn M U f) :
    IsDenjoyCarlemanOn M U (-f) := by
  refine ⟨h.1.neg, fun K hKU hKc ↦ ?_⟩
  obtain ⟨A, B, hA, hB, hbd⟩ := h.2 K hKU hKc
  exact ⟨A, B, hA, hB, fun α x hx ↦ by simpa [partialDerivVec_neg, abs_neg] using hbd α x hx⟩

theorem IsDenjoyCarlemanOn.smul (hU : IsOpen U) (c : ℝ)
    (h : IsDenjoyCarlemanOn M U f) : IsDenjoyCarlemanOn M U (c • f) := by
  refine ⟨h.1.const_smul c, fun K hKU hKc ↦ ?_⟩
  obtain ⟨A, B, hA, hB, hbd⟩ := h.2 K hKU hKc
  refine ⟨max |c| 1 * A, B, mul_pos (by positivity) hA, hB, fun α x hx ↦ ?_⟩
  rw [partialDerivVec_smul c
      ((h.1.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by norm_cast; exact le_top)),
    smul_eq_mul, abs_mul]
  calc |c| * |partialDerivVec ℝ α f x|
      ≤ max |c| 1 * (A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) :=
        mul_le_mul (le_max_left _ _) (hbd α x hx) (abs_nonneg _) (by positivity)
    _ = max |c| 1 * A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by ring

theorem IsDenjoyCarlemanOn.add (hM : IsWeightSeq M) (hU : IsOpen U)
    (hf : IsDenjoyCarlemanOn M U f) (hg : IsDenjoyCarlemanOn M U g) :
    IsDenjoyCarlemanOn M U (f + g) := by
  refine ⟨hf.1.add hg.1, fun K hKU hKc ↦ ?_⟩
  obtain ⟨Af, Bf, hAf⟩ := hf.2 K hKU hKc
  obtain ⟨Ag, Bg, hAg⟩ := hg.2 K hKU hKc
  let B := max Bf Bg
  have hAf' : HasDenjoyCarlemanBoundsOn M K f Af B :=
    hAf.mono_constants hM le_rfl (le_max_left _ _)
  have hAg' : HasDenjoyCarlemanBoundsOn M K g Ag B :=
    hAg.mono_constants hM le_rfl (le_max_right _ _)
  refine ⟨Af + Ag, B, add_pos hAf.1 hAg.1, lt_of_lt_of_le hAf.2.1 (le_max_left _ _),
    fun α x hx ↦ ?_⟩
  rw [partialDerivVec_add
      ((hf.1.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by norm_cast; exact le_top))
      ((hg.1.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by norm_cast; exact le_top))]
  calc |partialDerivVec ℝ α f x + partialDerivVec ℝ α g x|
      ≤ |partialDerivVec ℝ α f x| + |partialDerivVec ℝ α g x| := abs_add_le _ _
    _ ≤ Af * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree +
        Ag * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree :=
        add_le_add (hAf'.2.2 α x hx) (hAg'.2.2 α x hx)
    _ = (Af + Ag) * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by ring

theorem IsDenjoyCarlemanOn.sub (hM : IsWeightSeq M) (hU : IsOpen U)
    (hf : IsDenjoyCarlemanOn M U f) (hg : IsDenjoyCarlemanOn M U g) :
    IsDenjoyCarlemanOn M U (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hM hU hg.neg

/-- Product stability of `C^M(U)` via the multi-index Leibniz rule and supermultiplicativity
`M j * M k ≤ M (j + k)`. -/
theorem IsDenjoyCarlemanOn.mul (hM : IsWeightSeq M) (hU : IsOpen U)
    (hf : IsDenjoyCarlemanOn M U f) (hg : IsDenjoyCarlemanOn M U g) :
    IsDenjoyCarlemanOn M U (f * g) := by
  refine ⟨hf.1.mul hg.1, fun K hKU hKc ↦ ?_⟩
  obtain ⟨Af, Bf, hAf⟩ := hf.2 K hKU hKc
  obtain ⟨Ag, Bg, hAg⟩ := hg.2 K hKU hKc
  let B := max Bf Bg
  have hB : 0 < B := lt_of_lt_of_le hAf.2.1 (le_max_left _ _)
  have hAf' : HasDenjoyCarlemanBoundsOn M K f Af B :=
    hAf.mono_constants hM le_rfl (le_max_left _ _)
  have hAg' : HasDenjoyCarlemanBoundsOn M K g Ag B :=
    hAg.mono_constants hM le_rfl (le_max_right _ _)
  have hAf0 : 0 < Af := hAf.1
  have hAg0 : 0 < Ag := hAg.1
  refine ⟨Af * Ag, 2 * B, mul_pos hAf0 hAg0, by positivity, fun α x hx ↦ ?_⟩
  rw [partialDerivVec_mul α
      ((hf.1.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by norm_cast; exact le_top))
      ((hg.1.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by norm_cast; exact le_top))]
  have hterm : ∀ β ∈ MultiIndex.iicFinset α,
      |(α.choose β : ℝ) * partialDerivVec ℝ β f x * partialDerivVec ℝ (α - β) g x| ≤
        Af * Ag * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by
    intro β hβ
    have hβle : β ≤ α := MultiIndex.mem_iicFinset_iff.mp hβ
    have hβdeg : β.degree ≤ α.degree := Finset.sum_le_sum fun j _ ↦ hβle j
    have hdeg_add : β.degree + (α - β).degree = α.degree := by
      rw [MultiIndex.degree_sub hβle]; omega
    have hchoose_fac : (α.choose β : ℝ) * (β.degree.factorial : ℝ) *
        ((α - β).degree.factorial : ℝ) ≤ (α.degree.factorial : ℝ) := by
      have hnat : α.choose β * β.degree.factorial * (α - β).degree.factorial ≤
          α.degree.factorial := by
        calc α.choose β * β.degree.factorial * (α - β).degree.factorial
            ≤ α.degree.choose β.degree * β.degree.factorial * (α - β).degree.factorial := by
              have := multiIndex_choose_le_degree_choose α β; gcongr
          _ = α.degree.choose β.degree * β.degree.factorial * (α.degree - β.degree).factorial := by
              rw [MultiIndex.degree_sub hβle]
          _ = α.degree.factorial := Nat.choose_mul_factorial_mul_factorial hβdeg
      exact_mod_cast hnat
    have hMmul : M β.degree * M (α - β).degree ≤ M α.degree := by
      rw [← hdeg_add]; exact hM.mul_le_add _ _
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hfb := hAf'.2.2 β x hx
    have hgb := hAg'.2.2 (α - β) x hx
    have hnnf : 0 ≤ (α.choose β : ℝ) *
        (Af * B ^ β.degree * (β.degree.factorial : ℝ) * M β.degree) := by
      have := (hM.pos β.degree).le; positivity
    calc (α.choose β : ℝ) * |partialDerivVec ℝ β f x| * |partialDerivVec ℝ (α - β) g x|
        ≤ (α.choose β : ℝ) *
            (Af * B ^ β.degree * (β.degree.factorial : ℝ) * M β.degree) *
            (Ag * B ^ (α - β).degree * ((α - β).degree.factorial : ℝ) * M (α - β).degree) := by
          gcongr
      _ = (Af * Ag) * (B ^ β.degree * B ^ (α - β).degree) *
            ((α.choose β : ℝ) * (β.degree.factorial : ℝ) * ((α - β).degree.factorial : ℝ)) *
            (M β.degree * M (α - β).degree) := by ring
      _ ≤ (Af * Ag) * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by
          rw [← pow_add, hdeg_add]
          have hnn1 : 0 ≤ (Af * Ag) * B ^ α.degree := by positivity
          have hnn2 : 0 ≤ M β.degree * M (α - β).degree :=
            mul_nonneg (hM.pos _).le (hM.pos _).le
          gcongr
      _ = Af * Ag * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by ring
  have hcard : ((MultiIndex.iicFinset α).card : ℝ) ≤ (2 : ℝ) ^ α.degree := by
    have hnat : (MultiIndex.iicFinset α).card ≤ 2 ^ α.degree := by
      rw [MultiIndex.card_iicFinset, MultiIndex.degree_def, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun j _ ↦ by
        induction α j with
        | zero => simp
        | succ k ih => rw [pow_succ]; omega
    exact_mod_cast hnat
  calc |∑ β ∈ MultiIndex.iicFinset α,
          (α.choose β : ℝ) * partialDerivVec ℝ β f x * partialDerivVec ℝ (α - β) g x|
      ≤ ∑ β ∈ MultiIndex.iicFinset α,
          |(α.choose β : ℝ) * partialDerivVec ℝ β f x * partialDerivVec ℝ (α - β) g x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _β ∈ MultiIndex.iicFinset α,
          (Af * Ag * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) :=
        Finset.sum_le_sum hterm
    _ = ((MultiIndex.iicFinset α).card : ℝ) *
          (Af * Ag * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ α.degree *
          (Af * Ag * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) := by
        have hMk := (hM.pos α.degree).le
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = Af * Ag * (2 * B) ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by
        rw [mul_pow]; ring

/-- Every multivariate polynomial belongs to `C^M(U)` for every weight sequence `M`. -/
theorem isDenjoyCarlemanOn_mvPolynomial (hM : IsWeightSeq M) (hU : IsOpen U)
    (p : MvPolynomial (Fin d) ℝ) :
    IsDenjoyCarlemanOn M U (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using isDenjoyCarlemanOn_const (U := U) hM a
  | add p q hp hq =>
    have heq : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x (p + q)) =
        (fun x ↦ MvPolynomial.eval x p) + (fun x ↦ MvPolynomial.eval x q) := by ext x; simp
    rw [heq]; exact hp.add hM hU hq
  | mul_X p i hp =>
    have heq : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X i)) =
        (fun x ↦ MvPolynomial.eval x p) * (fun x ↦ x i) := by ext x; simp
    rw [heq]; exact hp.mul hM hU (isDenjoyCarlemanOn_proj hM i)

/-- Partial differentiation preserves `C^M(U)` under differentiation stability `IsDiffStable M`. -/
theorem IsDenjoyCarlemanOn.partialDerivVec (hM : IsWeightSeq M) (hD : IsDiffStable M)
    (hU : IsOpen U) (hf : IsDenjoyCarlemanOn M U f) (γ : MultiIndex d) :
    IsDenjoyCarlemanOn M U (_root_.partialDerivVec ℝ γ f) := by
  have hcd : ContDiffOn ℝ ∞ (_root_.partialDerivVec ℝ γ f) U := fun x hx ↦
    (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin γ.degree ↦ Fin d → ℝ) ℝ
      (fun k ↦ Pi.single (γ.coordFun k) 1)).contDiff.of_le le_top).contDiffAt.comp x
      ((hf.1.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := (⊤ : ℕ∞))
        (by norm_cast))).contDiffWithinAt
  refine ⟨hcd, fun K hKU hKc ↦ ?_⟩
  obtain ⟨A, B, hA, hB, hbd⟩ := hf.2 K hKU hKc
  obtain ⟨D, hD1, hshift⟩ := hD.exists_shift_le
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  let s := γ.degree
  let A' := A * (2 * B) ^ s * (s.factorial : ℝ) * D ^ (s * (s + 1) / 2)
  let B' := 2 * B * D ^ s
  refine ⟨A', B', by positivity, by positivity, fun α x hx ↦ ?_⟩
  rw [← partialDerivVec_add_index α γ
    ((hf.1.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by norm_cast; exact le_top))]
  have h1 := hbd (α + γ) x hx
  rw [MultiIndex.degree_add] at h1
  have hfac : ((α.degree + s).factorial : ℝ) ≤
      (2 : ℝ) ^ (α.degree + s) * (α.degree.factorial : ℝ) * (s.factorial : ℝ) := by
    have hnat : (α.degree + s).factorial ≤
        2 ^ (α.degree + s) * α.degree.factorial * s.factorial := by
      have hch := Nat.choose_mul_factorial_mul_factorial (n := α.degree + s) (k := α.degree)
        (Nat.le_add_right _ _)
      rw [Nat.add_sub_cancel_left] at hch
      have hle := Nat.choose_le_two_pow (α.degree + s) α.degree
      calc (α.degree + s).factorial
          = (α.degree + s).choose α.degree * α.degree.factorial * s.factorial := hch.symm
        _ ≤ 2 ^ (α.degree + s) * α.degree.factorial * s.factorial := by gcongr
    exact_mod_cast hnat
  have hMs := hshift α.degree s
  calc |_root_.partialDerivVec ℝ (α + γ) f x|
      ≤ A * B ^ (α.degree + s) * ((α.degree + s).factorial : ℝ) * M (α.degree + s) := h1
    _ ≤ A * B ^ (α.degree + s) *
          ((2 : ℝ) ^ (α.degree + s) * (α.degree.factorial : ℝ) * (s.factorial : ℝ)) *
          (D ^ (s * α.degree + s * (s + 1) / 2) * M α.degree) := by
        have hnn2 : 0 ≤ M (α.degree + s) := (hM.pos _).le; gcongr
    _ = A' * B' ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by
        dsimp only [A', B']
        rw [pow_add, pow_add, pow_add, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm s α.degree]
        ring

/-- Every real-analytic function on an open set `U` belongs to `C^M(U)` for every weight
sequence `M`. -/
theorem isDenjoyCarlemanOn_of_analyticOnNhd (hM : IsWeightSeq M) (hU : IsOpen U)
    (hf : AnalyticOnNhd ℝ f U) : IsDenjoyCarlemanOn M U f := by
  refine ⟨(hf.contDiffOn hU.uniqueDiffOn).of_le le_top, fun K hKU hKc ↦ ?_⟩
  have hloc : ∀ x ∈ K, ∃ r > (0 : ℝ), ∃ A > (0 : ℝ), ∀ y ∈ ball x r, ∀ α : MultiIndex d,
      |partialDerivVec ℝ α f y| ≤
        A * (2 / r) ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by
    intro x hx
    obtain ⟨r₀, hr₀, F, hF_an, hF_real, _⟩ := (hf x (hKU hx)).exists_complexification
    have hcl : closedBall (ofRealPi x) (3 * r₀ / 4) ⊆ ball (ofRealPi x) r₀ :=
      closedBall_subset_ball (by linarith)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (ofRealPi x) (3 * r₀ / 4)).exists_bound_of_continuousOn
      (hF_an.continuousOn.mono hcl)
    let r := r₀ / 4
    have hr : 0 < r := by positivity
    refine ⟨r, hr, max C 1, by positivity, fun y hy α ↦ ?_⟩
    have hy_sub : closedBall (ofRealPi y) (r₀ / 2) ⊆ ball (ofRealPi x) (3 * r₀ / 4) := by
      intro z hz; rw [mem_ball]
      have h1 : dist z (ofRealPi y) ≤ r₀ / 2 := mem_closedBall.mp hz
      have h2 : dist (ofRealPi y) (ofRealPi x) < r₀ / 4 := by
        rw [dist_ofRealPi]; exact mem_ball.mp hy
      linarith [dist_triangle z (ofRealPi y) (ofRealPi x)]
    have hball_sub : ball x r ⊆ ball x r₀ := ball_subset_ball (by dsimp [r]; linarith)
    have hbd := norm_partialDerivVec_real_le_of_bound (𝕜 := ℝ) (f := f) (F := F)
      (U := ball (ofRealPi x) (3 * r₀ / 4)) (x := y) (r := r₀ / 2) (M := max C 1)
      isOpen_ball (hF_an.mono (ball_subset_closedBall.trans hcl)).differentiableOn
      (by positivity) hy_sub (fun z hz ↦ (hC z (ball_subset_closedBall hz)).trans (le_max_left _ _))
      (eventually_of_mem (isOpen_ball.mem_nhds (hball_sub hy))
        fun w hw ↦ (hF_real w hw).trans (cplxEmbed_ofReal ℝ (f w)).symm) α
    rw [Real.norm_eq_abs] at hbd
    have hfac : (α.factorial : ℝ) ≤ (α.degree.factorial : ℝ) :=
      Nat.cast_le.mpr (multiIndex_factorial_le_degree_factorial α)
    have hr_inv : (r₀ / 2)⁻¹ ≤ 2 / r := by dsimp only [r]; field_simp [hr₀.ne']; linarith
    have h1 : max C 1 * (α.factorial : ℝ) * (r₀ / 2)⁻¹ ^ α.degree ≤
        max C 1 * (α.degree.factorial : ℝ) * (2 / r) ^ α.degree := by gcongr
    calc |partialDerivVec ℝ α f y|
        ≤ max C 1 * (α.factorial : ℝ) * (r₀ / 2)⁻¹ ^ α.degree := hbd
      _ ≤ max C 1 * (α.degree.factorial : ℝ) * (2 / r) ^ α.degree := h1
      _ ≤ max C 1 * (α.degree.factorial : ℝ) * (2 / r) ^ α.degree * M α.degree :=
          le_mul_of_one_le_right (by positivity) (hM.one_le α.degree)
      _ = max C 1 * (2 / r) ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by ring
  choose r hr A hA hbd using fun x : K ↦ hloc x.val x.property
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun x : K ↦ ball x.val (r x)) (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩)
  let Amax : ℝ := 1 + ∑ x ∈ s, A x
  let Bmax : ℝ := 1 + ∑ x ∈ s, (2 / r x)
  have hAmax : 0 < Amax :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun z _ ↦ (hA z).le)
  have hBmax : 0 < Bmax := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun z _ ↦ div_nonneg (by norm_num) (hr z).le)
  refine ⟨Amax, Bmax, hAmax, hBmax, fun α y hy ↦ ?_⟩
  obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp (hs hy)
  have hAle : A x ≤ Amax := (Finset.single_le_sum (fun z _ ↦ (hA z).le) hxs).trans
    (by dsimp [Amax]; linarith)
  have hBle : 2 / r x ≤ Bmax :=
    (Finset.single_le_sum (fun z _ ↦ div_nonneg (by norm_num) (hr z).le) hxs).trans
      (by dsimp [Bmax]; linarith)
  refine (hbd x y hyx α).trans ?_
  have hMk := (hM.pos α.degree).le
  have hr2 : 0 ≤ 2 / r x := div_nonneg (by norm_num) (hr x).le
  have hpow : (2 / r x) ^ α.degree ≤ Bmax ^ α.degree := pow_le_pow_left₀ hr2 hBle _
  have hpow0 : 0 ≤ (2 / r x) ^ α.degree := pow_nonneg hr2 _
  gcongr

/-- Non-vacuity and non-tautology witness: on `ℝ^1`, the constant function `1` is `C^M` on `univ`,
while `x ↦ |x 0|` is not `C^M` on `univ` (it fails to be differentiable at `0`). -/
theorem exists_isDenjoyCarlemanOn_and_not {M : ℕ → ℝ} (hM : IsWeightSeq M) :
    (∃ f : (Fin 1 → ℝ) → ℝ, IsDenjoyCarlemanOn M Set.univ f) ∧
      (∃ g : (Fin 1 → ℝ) → ℝ, ¬ IsDenjoyCarlemanOn M Set.univ g) := by
  refine ⟨⟨1, isDenjoyCarlemanOn_one hM⟩, ⟨fun x ↦ |x 0|, fun h ↦ ?_⟩⟩
  have hdiff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have h1 : DifferentiableAt ℝ (fun x : Fin 1 → ℝ ↦ |x 0|) (0 : Fin 1 → ℝ) :=
      ((h.1.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ 0))).of_le
        (by norm_cast : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (0 : ℝ) :=
      differentiableAt_pi.mpr fun _ ↦ differentiableAt_id
    simpa [Function.comp_def] using h1.comp (0 : ℝ) h2
  exact not_differentiableAt_abs_zero hdiff

end BasicStability

end

end Ultradifferentiable
