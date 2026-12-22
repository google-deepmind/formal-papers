/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.FractionalUnnesting
public import PaperLib.ModelTheory.OMinimality.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.ZMod
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-!
# Monic-Polynomial `anStarFamily`-Term Root Selection, Uniform Connected Covers, and CAD Slices

Provides the three core auxiliary pillars for the Denef–van den Dries–Macintyre–Marker subanalytic
elimination theorem (`SubanalyticElimination.lean`):

1. **Monic-Polynomial Piecewise `Real.anStarFamily`-Term Root Selection**
   (`Real.exists_isTermFun_roots_monic`): for every degree `d ≥ 1`, finitely many
   `Real.anStarFamily`-term functions `ρ_1, ..., ρ_N : (Fin d → ℝ) → ℝ` cover every real root of
   every monic degree-`d` polynomial `T^d + ∑_{i < d} a_i T^i`.
2. **Uniform Preconnected Fiber Covers** (`Real.HasUniformConnectedCover`): closure under unions,
   base pullbacks, continuous fiber images, connected-component lifting, and the 1D bridge to
   `Set.HasIntervalComplexityLe`.
3. **Semialgebraic-Analytic Preimages and Finite-Fiber CAD Graphs**: pulling back a semialgebraic
   set along a real-analytic map on `Real.unitCube n` yields a finite union of
   `Real.IsBasicAnalyticUnit`s, and every semialgebraic set in `ℝ^{p+1}` with finite `0`-th
   coordinate fibers is a finite union of graphs of continuous functions on semialgebraic sets.

## Main declarations

* `Real.exists_isTermFun_roots_monic`
* `Real.HasUniformConnectedCover`
* `Real.hasIntervalComplexityLe_of_hasUniformConnectedCover_one`
* `Real.isSemialgebraic_preimage_analytic_eq_finite_union_basic`
* `Real.exists_finite_cad_graph_of_finite_fibers`
-/

@[expose] public section

open Filter Topology Polynomial FirstOrder FirstOrder.Language

namespace Real

/-! ### 1. Monic-Polynomial Piecewise `Real.anStarFamily`-Term Root Selection -/

/-- Cauchy root bound: every real root `u` of a monic polynomial with coefficients in `[-1, 1]`
satisfies `|u| ≤ 2`. -/
private lemma abs_le_two_of_eval_monicOfCoeff_eq_zero {d : ℕ} {e : Fin d → ℝ}
    (he : e ∈ unitCube d) {u : ℝ} (hu : (TauCeti.Polynomial.monicOfCoeff e).eval u = 0) :
    |u| ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hu_pos : 0 < |u| - 1 := by linarith
  have heval : u ^ d = -(∑ i : Fin d, e i * u ^ (i : ℕ)) := by
    rw [TauCeti.Polynomial.eval_monicOfCoeff] at hu
    linarith
  have hbound : |u| ^ d ≤ ∑ i : Fin d, |u| ^ (i : ℕ) := by
    calc |u| ^ d = |u ^ d| := (abs_pow u d).symm
      _ = |∑ i : Fin d, e i * u ^ (i : ℕ)| := by rw [heval, abs_neg]
      _ ≤ ∑ i : Fin d, |e i * u ^ (i : ℕ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, |u| ^ (i : ℕ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hei : |e i| ≤ 1 := abs_le.mpr (mem_unitCube_iff.mp he i)
        rw [abs_mul, abs_pow]
        calc |e i| * |u| ^ (i : ℕ) ≤ 1 * |u| ^ (i : ℕ) :=
              mul_le_mul_of_nonneg_right hei (pow_nonneg (abs_nonneg u) _)
          _ = |u| ^ (i : ℕ) := one_mul _
  have hgeom : (∑ i : Fin d, |u| ^ (i : ℕ)) * (|u| - 1) = |u| ^ d - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ |u| ^ k) d]
    exact geom_sum_mul |u| d
  have hstrict : |u| ^ d * (|u| - 1) ≤ (∑ i : Fin d, |u| ^ (i : ℕ)) * (|u| - 1) :=
    mul_le_mul_of_nonneg_right hbound hu_pos.le
  have hpow_ge : 1 ≤ |u| ^ d := one_le_pow₀ (by linarith)
  nlinarith

/-- The `(d - 1)`-th coefficient of `(X - C u) ^ d` equals `-d * u`. -/
private lemma coeff_X_sub_C_pow_pred {d : ℕ} (hd : 1 ≤ d) (u : ℝ) :
    ((Polynomial.X - Polynomial.C u) ^ d).coeff (d - 1) = -(d : ℝ) * u := by
  rw [sub_eq_add_neg, ← map_neg Polynomial.C, add_pow]
  change (Polynomial.lcoeff ℝ (d - 1))
      (∑ m ∈ Finset.range (d + 1),
        Polynomial.X ^ m * Polynomial.C (-u) ^ (d - m) * (d.choose m : ℝ[X])) = -(d : ℝ) * u
  rw [map_sum]
  change (∑ m ∈ Finset.range (d + 1),
      (Polynomial.X ^ m * Polynomial.C (-u) ^ (d - m) * (d.choose m : ℝ[X])).coeff (d - 1)) =
    -(d : ℝ) * u
  rw [Finset.sum_eq_single (d - 1)]
  · have hsub : d - (d - 1) = 1 := by omega
    have hch : d.choose (d - 1) = d := by
      rw [← Nat.choose_symm (by omega : d - 1 ≤ d), hsub, Nat.choose_one_right]
    rw [hsub, pow_one, hch, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, mul_comm,
      Polynomial.coeff_C_mul_X_pow]
    simp; ring
  · intro m hm hne
    rw [← Polynomial.C_eq_natCast, mul_assoc, ← map_pow, ← map_mul, mul_comm,
      Polynomial.coeff_C_mul_X_pow]
    simp [Ne.symm hne]
  · intro hnotmem
    exact False.elim (hnotmem (Finset.mem_range.mpr (by omega)))

/-- If `d ≥ 2`, `e (d - 1) = 0`, some `e j₀ ≠ 0`, and `u` is a root of `monicOfCoeff e`, then
the root multiplicity `k` of `u` satisfies `1 ≤ k < d`. -/
private lemma rootMultiplicity_bounds_of_depressed {d : ℕ} (hd : 2 ≤ d) {e : Fin d → ℝ}
    (hdep : e ⟨d - 1, by omega⟩ = 0) {j₀ : Fin d} (hj₀ : e j₀ ≠ 0) {u : ℝ}
    (hu : (TauCeti.Polynomial.monicOfCoeff e).eval u = 0) :
    1 ≤ (TauCeti.Polynomial.monicOfCoeff e).rootMultiplicity u ∧
      (TauCeti.Polynomial.monicOfCoeff e).rootMultiplicity u < d := by
  set P : ℝ[X] := TauCeti.Polynomial.monicOfCoeff e
  have hP_monic : P.Monic := TauCeti.Polynomial.monic_monicOfCoeff e
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = d := TauCeti.Polynomial.natDegree_monicOfCoeff e
  have hge1 : 1 ≤ P.rootMultiplicity u :=
    Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hP_ne).mpr hu)
  refine ⟨hge1, ?_⟩
  by_contra hnotlt
  push Not at hnotlt
  have hle : P.rootMultiplicity u ≤ d := by
    have hdeg_le := Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd P u) hP_ne
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, hP_deg] at hdeg_le
    exact hdeg_le
  have heq_d : P.rootMultiplicity u = d := le_antisymm hle hnotlt
  have hdvd : (Polynomial.X - Polynomial.C u) ^ d ∣ P :=
    heq_d ▸ Polynomial.pow_rootMultiplicity_dvd P u
  rcases hdvd with ⟨q, hq⟩
  have hX_monic : ((Polynomial.X - Polynomial.C u) ^ d).Monic := (Polynomial.monic_X_sub_C u).pow d
  have hX_deg : ((Polynomial.X - Polynomial.C u) ^ d).natDegree = d := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hq_ne : q ≠ 0 := fun h0 ↦ hP_ne (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have hsum : P.natDegree = ((Polynomial.X - Polynomial.C u) ^ d).natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul hX_monic.ne_zero hq_ne]
    omega
  have hq_lead : q.leadingCoeff = 1 := by
    have h1 : P.leadingCoeff = ((Polynomial.X - Polynomial.C u) ^ d).leadingCoeff *
        q.leadingCoeff := by rw [hq, Polynomial.leadingCoeff_mul]
    rw [hP_monic.leadingCoeff, hX_monic.leadingCoeff, one_mul] at h1
    exact h1.symm
  have hq_one : q = 1 := by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hc0 : q.coeff 0 = 1 := by
      rw [← hq_deg]; exact hq_lead
    rw [hC, hc0, map_one]
  have hP_eq : P = (Polynomial.X - Polynomial.C u) ^ d := by rw [hq, hq_one, mul_one]
  have hcoeff_pred : P.coeff (d - 1) = -(d : ℝ) * u := by
    rw [hP_eq]; exact coeff_X_sub_C_pow_pred (by omega) u
  have hcoeff_zero : P.coeff (d - 1) = 0 := by
    simpa only [P] using (TauCeti.Polynomial.coeff_monicOfCoeff e ⟨d - 1, by omega⟩).trans hdep
  have hu0 : u = 0 := by
    have hmul : (d : ℝ) * u = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hP_Xd : P = Polynomial.X ^ d := by rw [hP_eq, hu0, map_zero, sub_zero]
  have hj0_zero : e j₀ = 0 := by
    have h1 : P.coeff j₀.val = e j₀ := TauCeti.Polynomial.coeff_monicOfCoeff e j₀
    rw [← h1, hP_Xd, Polynomial.coeff_X_pow]
    simp [j₀.isLt.ne]
  exact hj₀ hj0_zero

/-- Explicit Tschirnhaus-shifted coefficients `tschirnhausCoeff d hd a` such that
`(monicOfCoeff (tschirnhausCoeff d hd a)).eval s = (monicOfCoeff a).eval (s - a (d-1) / d)` and
the `(d - 1)`-th coefficient vanishes identically. -/
private noncomputable def tschirnhausCoeff (d : ℕ) (hd : 2 ≤ d) (a : Fin d → ℝ) (k : Fin d) : ℝ :=
  let μ := -a ⟨d - 1, by omega⟩ / (d : ℝ)
  (d.choose k.val : ℝ) * μ ^ (d - k.val) +
    ∑ j : Fin d,
      if k.val ≤ j.val then a j * (j.val.choose k.val : ℝ) * μ ^ (j.val - k.val) else 0

private lemma isTermFun_tschirnhausCoeff (d : ℕ) (hd : 2 ≤ d) (k : Fin d) :
    IsTermFun anStarFamily (fun a : Fin d → ℝ ↦ tschirnhausCoeff d hd a k) := by
  have hμ : IsTermFun anStarFamily (fun a : Fin d → ℝ ↦ -a ⟨d - 1, by omega⟩ / (d : ℝ)) := by
    have heq : (fun a : Fin d → ℝ ↦ -a ⟨d - 1, by omega⟩ / (d : ℝ)) =
        fun a ↦ ((d : ℝ)⁻¹) * (-a ⟨d - 1, by omega⟩) := by ext a; ring
    rw [heq]
    exact (IsTermFun.const ((d : ℝ)⁻¹)).mul (IsTermFun.proj ⟨d - 1, by omega⟩).neg
  refine ((IsTermFun.const (d.choose k.val : ℝ)).mul (hμ.pow (d - k.val))).add
    (IsTermFun.finset_sum Finset.univ _ fun j _ ↦ ?_)
  by_cases hkj : k.val ≤ j.val
  · simp only [hkj, ↓reduceIte]
    exact (((IsTermFun.proj j).mul (IsTermFun.const (j.val.choose k.val : ℝ))).mul
      (hμ.pow (j.val - k.val)))
  · simp only [hkj, ↓reduceIte]
    exact IsTermFun.zero

private lemma tschirnhausCoeff_pred_eq_zero (d : ℕ) (hd : 2 ≤ d) (a : Fin d → ℝ) :
    tschirnhausCoeff d hd a ⟨d - 1, by omega⟩ = 0 := by
  dsimp only [tschirnhausCoeff]
  have hsum : (∑ j : Fin d,
      if d - 1 ≤ j.val then a j * (j.val.choose (d - 1) : ℝ) *
        (-a ⟨d - 1, by omega⟩ / (d : ℝ)) ^ (j.val - (d - 1)) else 0) = a ⟨d - 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
    · simp [Nat.choose_self]
    · intro j _ hne
      have hjlt : ¬ (d - 1 ≤ j.val) :=
        fun hle ↦ hne (Fin.ext (by have := j.isLt; dsimp only; omega))
      simp [hjlt]
    · intro hnotmem; exact False.elim (hnotmem (Finset.mem_univ _))
  rw [hsum]
  have hsub : d - (d - 1) = 1 := by omega
  have hch : d.choose (d - 1) = d := by
    rw [← Nat.choose_symm (by omega : d - 1 ≤ d), hsub, Nat.choose_one_right]
  rw [hsub, hch, pow_one]
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  field_simp [hd_ne]
  ring

private lemma eval_monicOfCoeff_tschirnhaus (d : ℕ) (hd : 2 ≤ d) (a : Fin d → ℝ) (s : ℝ) :
    (TauCeti.Polynomial.monicOfCoeff (tschirnhausCoeff d hd a)).eval s =
      (TauCeti.Polynomial.monicOfCoeff a).eval (s + (-a ⟨d - 1, by omega⟩ / (d : ℝ))) := by
  set μ : ℝ := -a ⟨d - 1, by omega⟩ / (d : ℝ)
  rw [TauCeti.Polynomial.eval_monicOfCoeff, TauCeti.Polynomial.eval_monicOfCoeff]
  have hpow_d : (s + μ) ^ d =
      s ^ d + ∑ k : Fin d, (d.choose k.val : ℝ) * μ ^ (d - k.val) * s ^ k.val := by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
      Nat.cast_one, mul_one, add_comm, ← Fin.sum_univ_eq_sum_range]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpow_j : ∀ j : Fin d,
      a j * (s + μ) ^ j.val =
        ∑ k : Fin d,
          (if k.val ≤ j.val then
            a j * (j.val.choose k.val : ℝ) * μ ^ (j.val - k.val) else 0) * s ^ k.val := by
    intro j
    rw [add_pow, Finset.mul_sum]
    rw [Finset.sum_subset (s₁ := Finset.range (j.val + 1)) (s₂ := Finset.range d)
      (fun x hx ↦ Finset.mem_range.mpr
        (by have h := Finset.mem_range.mp hx; have := j.isLt; omega))
      (fun x _ hnot ↦ by
        have hlt : ¬ (x ≤ j.val) := fun h ↦ hnot (Finset.mem_range.mpr (by omega))
        have hch0 : j.val.choose x = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch0])]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : k.val ≤ j.val
    · simp only [hkj, ↓reduceIte]; ring
    · simp only [hkj, ↓reduceIte, zero_mul]
      have hch0 : j.val.choose k.val = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch0]
  rw [hpow_d]
  simp_rw [hpow_j, tschirnhausCoeff, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

/-- **Monic-Polynomial Piecewise `Real.anStarFamily`-Term Root Selection**: for every `d ≥ 1`,
finitely many `Real.anStarFamily`-term functions on `Fin d → ℝ` cover every real root of every
monic degree-`d` polynomial. -/
theorem exists_isTermFun_roots_monic (d : ℕ) (hd : 1 ≤ d) :
    ∃ (N : ℕ) (ρ : Fin N → (Fin d → ℝ) → ℝ),
      (∀ i, IsTermFun anStarFamily (ρ i)) ∧
      ∀ (a : Fin d → ℝ) (t : ℝ),
        (TauCeti.Polynomial.monicOfCoeff a).eval t = 0 → ∃ i, ρ i a = t := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      refine ⟨1, fun _ a ↦ -a 0, fun _ ↦ (IsTermFun.proj 0).neg, fun a t ht ↦ ?_⟩
      rw [TauCeti.Polynomial.eval_monicOfCoeff, Fin.sum_univ_one] at ht
      exact ⟨0, by simp only [Fin.val_zero, pow_one, pow_zero, mul_one] at ht; linarith⟩
    · have hd2 : 2 ≤ d := by omega
      -- Step A: Cover roots of depressed monic polynomials on each compact face `Z_{j₀, σ}`.
      have hCompactFace : ∀ (j₀ : Fin d) (σ : Bool),
          ∃ (M : ℕ) (ψ : Fin M → (Fin d → ℝ) → ℝ),
            (∀ i, IsTermFun anStarFamily (ψ i)) ∧
            ∀ (e : Fin d → ℝ) (u : ℝ), e ∈ unitCube d → e ⟨d - 1, by omega⟩ = 0 →
              e j₀ = (if σ then (1 : ℝ) else -1) →
              (TauCeti.Polynomial.monicOfCoeff e).eval u = 0 → ∃ i, ψ i e = u := by
        intro j₀ σ
        set sgn : ℝ := if σ then 1 else -1
        have hsgn_ne : sgn ≠ 0 := by cases σ <;> norm_num [sgn]
        let evalF : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ (TauCeti.Polynomial.monicOfCoeff p.1).eval p.2
        have hevalF_an : ∀ p : (Fin d → ℝ) × ℝ, AnalyticAt ℝ evalF p := by
          intro p
          have heq : evalF = fun q : (Fin d → ℝ) × ℝ ↦
              q.2 ^ d + ∑ i : Fin d, q.1 i * q.2 ^ (i : ℕ) := by
            ext q; exact TauCeti.Polynomial.eval_monicOfCoeff q.1 q.2
          rw [heq]
          refine (analyticAt_snd.pow d).add (Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ?_)
          exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).analyticAt
            p.1).comp analyticAt_fst).mul (analyticAt_snd.pow (i : ℕ))
        have hevalF_cont : Continuous evalF :=
          continuous_iff_continuousAt.mpr fun p ↦ (hevalF_an p).continuousAt
        let Z : Set ((Fin d → ℝ) × ℝ) :=
          {p | p.1 ∈ unitCube d ∧ p.2 ∈ Set.Icc (-2 : ℝ) 2 ∧ p.1 ⟨d - 1, by omega⟩ = 0 ∧
            p.1 j₀ = sgn ∧ evalF p = 0}
        have hZ_compact : IsCompact Z := by
          have hbox : IsCompact (unitCube d ×ˢ Set.Icc (-2 : ℝ) 2) :=
            (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
          have hclosed : IsClosed {p : (Fin d → ℝ) × ℝ |
              p.1 ⟨d - 1, by omega⟩ = 0 ∧ p.1 j₀ = sgn ∧ evalF p = 0} :=
            (isClosed_eq ((continuous_apply _).comp continuous_fst) continuous_const).inter
              ((isClosed_eq ((continuous_apply j₀).comp continuous_fst) continuous_const).inter
                (isClosed_eq hevalF_cont continuous_const))
          have hZeq : Z = (unitCube d ×ˢ Set.Icc (-2 : ℝ) 2) ∩
              {p : (Fin d → ℝ) × ℝ | p.1 ⟨d - 1, by omega⟩ = 0 ∧ p.1 j₀ = sgn ∧ evalF p = 0} := by
            ext p; simp [Z, and_assoc]
          rw [hZeq]
          exact hbox.inter_right hclosed
        have hLocal : ∀ p₀ ∈ Z, ∃ (δ : ℝ) (M₀ : ℕ) (ψ₀ : Fin M₀ → (Fin d → ℝ) → ℝ),
            0 < δ ∧ (∀ i, IsTermFun anStarFamily (ψ₀ i)) ∧
            ∀ p ∈ Z, p ∈ Metric.ball p₀.1 δ ×ˢ Metric.ball p₀.2 δ → ∃ i, ψ₀ i p.1 = p.2 := by
          intro p₀ hp₀
          rcases hp₀ with ⟨_, _, hdep₀, hj₀_eq, hroot₀⟩
          have hmult := rootMultiplicity_bounds_of_depressed hd2 hdep₀
            (hj₀_eq.symm ▸ hsgn_ne) hroot₀
          set k := (TauCeti.Polynomial.monicOfCoeff p₀.1).rootMultiplicity p₀.2
          have hord : analyticOrderAt (fun t ↦ evalF (p₀.1, t)) p₀.2 = k :=
            Polynomial.analyticOrderAt_eval
              (TauCeti.Polynomial.monic_monicOfCoeff p₀.1).ne_zero p₀.2
          obtain ⟨c, U, hc_an, _, hU_an, hU0, hfac⟩ :=
            (hevalF_an p₀).exists_weierstrassPreparation_real hord
          obtain ⟨M₀, ρ₀, hρ₀_term, hρ₀_cov⟩ := ih k hmult.2 hmult.1
          have hU_ne : ∀ᶠ p in 𝓝 p₀, U p ≠ 0 := hU_an.continuousAt.eventually_ne hU0
          choose rc hrc_pos hrc_an using fun i : Fin k ↦ (hc_an i).exists_ball_analyticOnNhd
          have hnhd_prod : ∀ᶠ p in 𝓝 p₀,
              evalF p = (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i p.1)).eval (p.2 - p₀.2) *
                U p ∧ U p ≠ 0 := hfac.and hU_ne
          rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnhd_prod
          obtain ⟨P₁, hP₁, P₂, hP₂, hP12⟩ := hnhd_prod
          obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hP₁
          obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hP₂
          have hk_pos : 0 < k := hmult.1
          have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty :=
            ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
          let r_min : ℝ := min (min r₁ r₂) (Finset.univ.inf' hne_fin rc)
          have hr_min_pos : 0 < r_min := by
            refine lt_min (lt_min hr₁_pos hr₂_pos) ?_
            rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hrc_pos i
          let δ : ℝ := r_min / 2
          have hδ_pos : 0 < δ := half_pos hr_min_pos
          let a_box : Fin d → ℝ := fun j ↦ p₀.1 j - δ
          let b_box : Fin d → ℝ := fun j ↦ p₀.1 j + δ
          have hbox_sub : ∀ i : Fin k, compactBox a_box b_box ⊆ Metric.ball p₀.1 (rc i) := by
            intro i e he
            rw [Metric.mem_ball, dist_pi_lt_iff (hrc_pos i)]
            intro j
            have hj := mem_compactBox_iff.mp he j
            have hdist : dist (e j) (p₀.1 j) ≤ δ := by
              rw [Real.dist_eq, abs_le]; dsimp only [a_box, b_box] at hj; constructor <;> linarith
            have hle : r_min ≤ rc i :=
              (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
            exact hdist.trans_lt (by dsimp only [δ]; linarith)
          choose T hT_term hT_eq using fun i : Fin k ↦
            exists_isTermFun_eqOn_compactBox ((hrc_an i).mono (hbox_sub i))
          let ψ₀ : Fin M₀ → (Fin d → ℝ) → ℝ := fun r e ↦ p₀.2 + ρ₀ r (fun i ↦ T i e)
          refine ⟨δ, M₀, ψ₀, hδ_pos, fun r ↦
            (IsTermFun.const p₀.2).add ((hρ₀_term r).comp_vec fun i ↦
              (hT_term i).mono fun n ↦ (restrictedAnalyticFamily_subset_anInvFamily n).trans
                (anInvFamily_subset_anStarFamily n)),
            fun p hpZ hpball ↦ ?_⟩
          have hp1_r1 : p.1 ∈ Metric.ball p₀.1 r₁ := Metric.ball_subset_ball
            (by
              have h1 : r_min ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
              dsimp only [δ]; linarith) hpball.1
          have hp2_r2 : p.2 ∈ Metric.ball p₀.2 r₂ := Metric.ball_subset_ball
            (by
              have h2 : r_min ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
              dsimp only [δ]; linarith) hpball.2
          have hfacp := hP12 (hr₁_sub hp1_r1) (hr₂_sub hp2_r2)
          have hp1_box : p.1 ∈ compactBox a_box b_box := by
            rw [mem_compactBox_iff]
            intro j
            have hj := (dist_pi_lt_iff hδ_pos).mp (Metric.mem_ball.mp hpball.1) j
            rw [Real.dist_eq, abs_lt] at hj
            dsimp only [a_box, b_box]; constructor <;> linarith
          have hTc : (fun i ↦ T i p.1) = fun i ↦ c i p.1 := funext fun i ↦ hT_eq i hp1_box
          have hzero :
              (TauCeti.Polynomial.monicOfCoeff (fun i ↦ T i p.1)).eval (p.2 - p₀.2) = 0 := by
            rw [hTc]
            have hprod0 : (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i p.1)).eval (p.2 - p₀.2) *
                U p = 0 := hfacp.1.symm.trans hpZ.2.2.2.2
            exact (mul_eq_zero.mp hprod0).resolve_right hfacp.2
          obtain ⟨r, hr⟩ := hρ₀_cov (fun i ↦ T i p.1) (p.2 - p₀.2) hzero
          exact ⟨r, by dsimp only [ψ₀]; rw [hr]; ring⟩
        choose δ M₀ ψ₀ hδ_pos hψ₀_term hψ₀_cov using fun p : Z ↦ hLocal p.val p.property
        obtain ⟨s, hs⟩ := hZ_compact.elim_finite_subcover
          (fun p : Z ↦ Metric.ball p.val.1 (δ p) ×ˢ Metric.ball p.val.2 (δ p))
          (fun p ↦ Metric.isOpen_ball.prod Metric.isOpen_ball)
          (fun p hp ↦ Set.mem_iUnion.mpr
            ⟨⟨p, hp⟩, Metric.mem_ball_self (hδ_pos ⟨p, hp⟩), Metric.mem_ball_self (hδ_pos ⟨p, hp⟩)⟩)
        let ι := Σ p : s, Fin (M₀ p.val)
        have hfin : Fintype ι := inferInstance
        let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
        refine ⟨Fintype.card ι, fun idx ↦ ψ₀ (eqv idx).1.val (eqv idx).2,
          fun idx ↦ hψ₀_term (eqv idx).1.val (eqv idx).2, fun e u he hdep hj0 hroot ↦ ?_⟩
        have hu_Icc : u ∈ Set.Icc (-2 : ℝ) 2 :=
          abs_le.mp (abs_le_two_of_eval_monicOfCoeff_eq_zero he hroot)
        have hpZ : (e, u) ∈ Z := ⟨he, hu_Icc, hdep, hj0, hroot⟩
        rcases Set.mem_iUnion₂.mp (hs hpZ) with ⟨p, hps, hpball⟩
        obtain ⟨r, hr⟩ := hψ₀_cov p (e, u) hpZ hpball
        refine ⟨eqv.symm ⟨⟨p, hps⟩, r⟩, ?_⟩
        dsimp only; rw [Equiv.apply_symm_apply]; exact hr
      -- Step B: Scale depressed polynomials onto `Z_{j₀, σ}`, union with `0`, compose with
      -- Tschirnhaus shift.
      choose M ψ hψ_term hψ_cov using hCompactFace
      let μFun : (Fin d → ℝ) → ℝ := fun a ↦ -a ⟨d - 1, by omega⟩ / (d : ℝ)
      have hμ_term : IsTermFun anStarFamily μFun := by
        have heq : μFun = fun a ↦ ((d : ℝ)⁻¹) * (-a ⟨d - 1, by omega⟩) := by ext a; ring
        rw [heq]; exact (IsTermFun.const ((d : ℝ)⁻¹)).mul (IsTermFun.proj ⟨d - 1, by omega⟩).neg
      let scaleM : Fin d → Bool → (Fin d → ℝ) → ℝ := fun j₀ σ c ↦
        rootUnaryFun (d - j₀.val - 1) (fun _ ↦ (if σ then (1 : ℝ) else -1) * c j₀)
      let scaleVec : Fin d → Bool → Fin d → (Fin d → ℝ) → ℝ := fun j₀ σ j c ↦
        c j * (scaleM j₀ σ c)⁻¹ ^ (d - j.val)
      have hscaleM_term : ∀ j₀ σ, IsTermFun anStarFamily (scaleM j₀ σ) := fun j₀ σ ↦
        ((IsTermFun.const (if σ then (1 : ℝ) else -1)).mul (IsTermFun.proj j₀)).root_anStar _
      have hscaleVec_term : ∀ j₀ σ j, IsTermFun anStarFamily (scaleVec j₀ σ j) := fun j₀ σ j ↦
        (IsTermFun.proj j).mul ((hscaleM_term j₀ σ).inv_anStar.pow (d - j.val))
      let ι := Option (Σ (j₀ : Fin d) (σ : Bool), Fin (M j₀ σ))
      have hfin : Fintype ι := inferInstance
      let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      let ρ_dep : ι → (Fin d → ℝ) → ℝ := fun
        | none => fun _ ↦ 0
        | some ⟨j₀, σ, i⟩ => fun c ↦ scaleM j₀ σ c * ψ j₀ σ i (fun j ↦ scaleVec j₀ σ j c)
      let ρ : Fin (Fintype.card ι) → (Fin d → ℝ) → ℝ := fun idx a ↦
        μFun a + ρ_dep (eqv idx) (tschirnhausCoeff d hd2 a)
      refine ⟨Fintype.card ι, ρ, fun idx ↦ ?_, fun a t ht ↦ ?_⟩
      · refine hμ_term.add (IsTermFun.comp_vec ?_ fun k ↦ isTermFun_tschirnhausCoeff d hd2 k)
        cases hidx : eqv idx with
        | none => exact IsTermFun.zero
        | some p =>
          rcases p with ⟨j₀, σ, i⟩
          exact (hscaleM_term j₀ σ).mul ((hψ_term j₀ σ i).comp_vec (hscaleVec_term j₀ σ))
      · let c : Fin d → ℝ := tschirnhausCoeff d hd2 a
        let s : ℝ := t - μFun a
        have hc_dep : c ⟨d - 1, by omega⟩ = 0 := tschirnhausCoeff_pred_eq_zero d hd2 a
        have hs_root : (TauCeti.Polynomial.monicOfCoeff c).eval s = 0 := by
          rw [eval_monicOfCoeff_tschirnhaus d hd2 a s]
          simpa only [s, μFun, sub_add_cancel] using ht
        by_cases hzero : ∀ j : Fin d, c j = 0
        · have hs0 : s = 0 := by
            rw [TauCeti.Polynomial.eval_monicOfCoeff] at hs_root
            have hsum0 : ∑ i : Fin d, c i * s ^ (i : ℕ) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, zero_mul]
            rw [hsum0, add_zero] at hs_root
            exact eq_zero_of_pow_eq_zero hs_root
          refine ⟨eqv.symm none, ?_⟩
          dsimp only [ρ]
          rw [Equiv.apply_symm_apply]
          dsimp only [ρ_dep]
          linarith
        · push Not at hzero
          rcases hzero with ⟨j₁, hj₁⟩
          let g : Fin d → ℝ := fun j ↦ |c j| ^ (((d - j.val : ℕ) : ℝ)⁻¹)
          have hne_d : (Finset.univ : Finset (Fin d)).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ g hne_d
          have hg1_pos : 0 < g j₁ := Real.rpow_pos_of_pos (abs_pos.mpr hj₁) _
          have hM_pos : 0 < g j₀ := hg1_pos.trans_le (hj₀_max j₁ (Finset.mem_univ j₁))
          have hcj0_ne : c j₀ ≠ 0 := by
            intro h0
            have hpos_exp : (0 : ℝ) < ((d - j₀.val : ℕ) : ℝ)⁻¹ := by
              have hsub : 0 < d - j₀.val := by omega
              positivity
            have hg0 : g j₀ = 0 := by
              dsimp only [g]; rw [h0, abs_zero, Real.zero_rpow hpos_exp.ne']
            linarith
          let σ : Bool := decide (0 < c j₀)
          let sgn : ℝ := if σ then 1 else -1
          have hsgn_abs : sgn * c j₀ = |c j₀| := by
            by_cases hpos : 0 < c j₀
            · simp [sgn, σ, hpos, abs_of_pos hpos]
            · have hneg : c j₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hcj0_ne
              simp [sgn, σ, hpos, abs_of_neg hneg]
          have hd_sub_eq : d - j₀.val - 1 + 1 = d - j₀.val := by omega
          have hscaleM_eq : scaleM j₀ σ c = g j₀ := by
            dsimp only [scaleM, g]
            rw [rootUnaryFun_of_pos _ (by rw [hsgn_abs]; exact abs_pos.mpr hcj0_ne),
              hsgn_abs, hd_sub_eq]
          let e : Fin d → ℝ := fun j ↦ scaleVec j₀ σ j c
          have he_cube : e ∈ unitCube d := by
            rw [mem_unitCube_iff]
            intro j
            rw [← abs_le]
            dsimp only [e, scaleVec]
            rw [hscaleM_eq, abs_mul, abs_pow, abs_inv, abs_of_pos hM_pos]
            have hle_g : g j ≤ g j₀ := hj₀_max j (Finset.mem_univ j)
            have hpow_le : |c j| ≤ g j₀ ^ (d - j.val) := by
              have hpow_g : g j ^ (d - j.val) = |c j| := by
                dsimp only [g]
                rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
                have hne_exp : ((d - j.val : ℕ) : ℝ) ≠ 0 := by
                  have hsub : 0 < d - j.val := by omega
                  positivity
                rw [inv_mul_cancel₀ hne_exp, Real.rpow_one]
              rw [← hpow_g]
              exact pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) hle_g (d - j.val)
            have hMpow_pos : 0 < g j₀ ^ (d - j.val) := pow_pos hM_pos (d - j.val)
            rw [inv_pow]
            calc |c j| * (g j₀ ^ (d - j.val))⁻¹ ≤ g j₀ ^ (d - j.val) * (g j₀ ^ (d - j.val))⁻¹ :=
                  mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr hMpow_pos.le)
              _ = 1 := mul_inv_cancel₀ hMpow_pos.ne'
          have he_dep : e ⟨d - 1, by omega⟩ = 0 := by
            dsimp only [e, scaleVec]; rw [hc_dep, zero_mul]
          have he_j0 : e j₀ = sgn := by
            dsimp only [e, scaleVec]
            rw [hscaleM_eq]
            have hMpow : g j₀ ^ (d - j₀.val) = |c j₀| := by
              dsimp only [g]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
              have hne_exp : ((d - j₀.val : ℕ) : ℝ) ≠ 0 := by
                have hsub : 0 < d - j₀.val := by omega
                positivity
              rw [inv_mul_cancel₀ hne_exp, Real.rpow_one]
            rw [inv_pow, hMpow, ← hsgn_abs]
            have hsgn_sq : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
            have habs_ne : sgn * c j₀ ≠ 0 := by rw [hsgn_abs]; exact (abs_pos.mpr hcj0_ne).ne'
            calc c j₀ * (sgn * c j₀)⁻¹ = (sgn * (sgn * c j₀)) * (sgn * c j₀)⁻¹ := by
                  rw [← mul_assoc, hsgn_sq, one_mul]
              _ = sgn := mul_inv_cancel_right₀ habs_ne sgn
          have he_root : (TauCeti.Polynomial.monicOfCoeff e).eval (s / g j₀) = 0 := by
            rw [TauCeti.Polynomial.eval_monicOfCoeff]
            rw [TauCeti.Polynomial.eval_monicOfCoeff] at hs_root
            have hterm : ∀ j : Fin d,
                e j * (s / g j₀) ^ (j : ℕ) = (c j * s ^ (j : ℕ)) * (g j₀)⁻¹ ^ d := by
              intro j
              dsimp only [e, scaleVec]
              rw [hscaleM_eq, div_eq_mul_inv, mul_pow]
              have hexp : d - j.val + j.val = d := Nat.sub_add_cancel j.isLt.le
              calc c j * (g j₀)⁻¹ ^ (d - j.val) * (s ^ j.val * (g j₀)⁻¹ ^ j.val)
                  = c j * s ^ j.val * ((g j₀)⁻¹ ^ (d - j.val) * (g j₀)⁻¹ ^ j.val) := by ring
                _ = c j * s ^ j.val * (g j₀)⁻¹ ^ d := by rw [← pow_add, hexp]
            simp_rw [hterm, ← Finset.sum_mul]
            rw [div_eq_mul_inv, mul_pow, ← add_mul, hs_root, zero_mul]
          obtain ⟨i, hi⟩ := hψ_cov j₀ σ e (s / g j₀) he_cube he_dep he_j0 he_root
          refine ⟨eqv.symm (some ⟨j₀, σ, i⟩), ?_⟩
          dsimp only [ρ]
          rw [Equiv.apply_symm_apply]
          dsimp only [ρ_dep]
          change μFun a + scaleM j₀ σ c * ψ j₀ σ i e = t
          rw [hscaleM_eq, hi, mul_div_cancel₀ _ hM_pos.ne']
          dsimp only [s]; ring

/-! ### 2. Uniform Preconnected Fiber Covers and 1D Interval Complexity -/

/-- A subset `B ⊆ ℝ^{m + k}` admits a *uniform connected cover* over `ℝ^m` if there is a finite
`M : ℕ` such that every fiber `{y | Fin.append x y ∈ B}` is covered by `M` preconnected sets. -/
def HasUniformConnectedCover {m k : ℕ} (B : Set (Fin (m + k) → ℝ)) : Prop :=
  ∃ (M : ℕ) (C : Fin M → (Fin m → ℝ) → Set (Fin k → ℝ)),
    (∀ i x, IsPreconnected (C i x)) ∧
    ∀ x : Fin m → ℝ, {y : Fin k → ℝ | Fin.append x y ∈ B} = ⋃ i : Fin M, C i x

lemma hasUniformConnectedCover_def {m k : ℕ} (B : Set (Fin (m + k) → ℝ)) :
    HasUniformConnectedCover B =
      ∃ (M : ℕ) (C : Fin M → (Fin m → ℝ) → Set (Fin k → ℝ)),
        (∀ i x, IsPreconnected (C i x)) ∧
        ∀ x : Fin m → ℝ, {y : Fin k → ℝ | Fin.append x y ∈ B} = ⋃ i : Fin M, C i x := rfl

lemma HasUniformConnectedCover.of_eq {m k : ℕ} {B₁ B₂ : Set (Fin (m + k) → ℝ)}
    (h : HasUniformConnectedCover B₁) (heq : B₁ = B₂) : HasUniformConnectedCover B₂ := heq ▸ h

lemma HasUniformConnectedCover.empty (m k : ℕ) :
    HasUniformConnectedCover (∅ : Set (Fin (m + k) → ℝ)) :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun _ ↦ by ext y; simp⟩

lemma HasUniformConnectedCover.of_k_zero {m : ℕ} (B : Set (Fin (m + 0) → ℝ)) :
    HasUniformConnectedCover B :=
  ⟨1, fun _ x ↦ {y : Fin 0 → ℝ | Fin.append x y ∈ B},
    fun _ _ ↦ (Set.subsingleton_of_subsingleton).isPreconnected, fun _ ↦ by ext y; simp⟩

lemma HasUniformConnectedCover.union {m k : ℕ} {B₁ B₂ : Set (Fin (m + k) → ℝ)}
    (h₁ : HasUniformConnectedCover B₁) (h₂ : HasUniformConnectedCover B₂) :
    HasUniformConnectedCover (B₁ ∪ B₂) := by
  rcases h₁ with ⟨M₁, C₁, hC₁, hEq₁⟩
  rcases h₂ with ⟨M₂, C₂, hC₂, hEq₂⟩
  refine ⟨M₁ + M₂, Fin.append C₁ C₂, fun idx x ↦ ?_, fun x ↦ ?_⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
    · simpa only [Fin.append_left] using hC₁ a x
    · simpa only [Fin.append_right] using hC₂ b x
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    have hy1 : Fin.append x y ∈ B₁ ↔ ∃ a : Fin M₁, y ∈ C₁ a x := by
      simpa only [Set.mem_ofPred_eq, Set.mem_iUnion] using Set.ext_iff.mp (hEq₁ x) y
    have hy2 : Fin.append x y ∈ B₂ ↔ ∃ b : Fin M₂, y ∈ C₂ b x := by
      simpa only [Set.mem_ofPred_eq, Set.mem_iUnion] using Set.ext_iff.mp (hEq₂ x) y
    rw [hy1, hy2]
    constructor
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨Fin.castAdd M₂ a, by simpa only [Fin.append_left] using ha⟩
      · exact ⟨Fin.natAdd M₁ b, by simpa only [Fin.append_right] using hb⟩
    · rintro ⟨idx, hy⟩
      refine Fin.addCases (fun a ha ↦ Or.inl ⟨a, ?_⟩) (fun b hb ↦ Or.inr ⟨b, ?_⟩) idx hy
      · simpa only [Fin.append_left] using ha
      · simpa only [Fin.append_right] using hb

lemma HasUniformConnectedCover.iUnion_fin {m k n : ℕ} {B : Fin n → Set (Fin (m + k) → ℝ)}
    (hB : ∀ i, HasUniformConnectedCover (B i)) : HasUniformConnectedCover (⋃ i, B i) := by
  induction n with
  | zero => exact (HasUniformConnectedCover.empty m k).of_eq (by ext z; simp)
  | succ n ih =>
    have hU : (⋃ i : Fin (n + 1), B i) = B 0 ∪ ⋃ i : Fin n, B i.succ := by
      ext z; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
    rw [hU]
    exact (hB 0).union (ih fun i ↦ hB i.succ)

lemma HasUniformConnectedCover.preimage_base {m m' k : ℕ} {B : Set (Fin (m + k) → ℝ)}
    (hB : HasUniformConnectedCover B) (φ : (Fin m' → ℝ) → (Fin m → ℝ)) :
    HasUniformConnectedCover
      {z : Fin (m' + k) → ℝ | Fin.append (φ (z ∘ Fin.castAdd k)) (z ∘ Fin.natAdd m') ∈ B} := by
  rcases hB with ⟨M, C, hC, hEq⟩
  refine ⟨M, fun i x ↦ C i (φ x), fun i x ↦ hC i (φ x), fun x ↦ ?_⟩
  ext y
  have hcomp1 : Fin.append x y ∘ Fin.castAdd k = x := funext (Fin.append_left x y)
  have hcomp2 : Fin.append x y ∘ Fin.natAdd m' = y := funext (Fin.append_right x y)
  simpa only [Set.mem_ofPred_eq, hcomp1, hcomp2] using Set.ext_iff.mp (hEq (φ x)) y

lemma HasUniformConnectedCover.inter_base {m k : ℕ} {B : Set (Fin (m + k) → ℝ)}
    (hB : HasUniformConnectedCover B) (X : Set (Fin m → ℝ)) :
    HasUniformConnectedCover {z : Fin (m + k) → ℝ | z ∈ B ∧ z ∘ Fin.castAdd k ∈ X} := by
  classical
  rcases hB with ⟨M, C, hC, hEq⟩
  refine ⟨M, fun i x ↦ if x ∈ X then C i x else ∅, fun i x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    split_ifs
    · exact hC i x
    · exact isPreconnected_empty
  · ext y
    have hcomp : Fin.append x y ∘ Fin.castAdd k = x := funext (Fin.append_left x y)
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hcomp]
    by_cases hx : x ∈ X
    · simp only [hx, and_true, ↓reduceIte]
      simpa only [Set.mem_ofPred_eq, Set.mem_iUnion] using Set.ext_iff.mp (hEq x) y
    · simp [hx]

lemma HasUniformConnectedCover.image_fiber {m k₁ k₂ : ℕ} {B : Set (Fin (m + k₁) → ℝ)}
    (hB : HasUniformConnectedCover B) (Ψ : (Fin m → ℝ) → (Fin k₁ → ℝ) → (Fin k₂ → ℝ))
    (hΨ : ∀ x : Fin m → ℝ, ContinuousOn (Ψ x) {y : Fin k₁ → ℝ | Fin.append x y ∈ B}) :
    HasUniformConnectedCover
      {z : Fin (m + k₂) → ℝ |
        ∃ y : Fin k₁ → ℝ, Fin.append (z ∘ Fin.castAdd k₂) y ∈ B ∧
          z ∘ Fin.natAdd m = Ψ (z ∘ Fin.castAdd k₂) y} := by
  rcases hB with ⟨M, C, hC, hEq⟩
  refine ⟨M, fun i x ↦ Ψ x '' C i x, fun i x ↦ ?_, fun x ↦ ?_⟩
  · have hsub : C i x ⊆ {y : Fin k₁ → ℝ | Fin.append x y ∈ B} := by
      rw [hEq x]; exact Set.subset_iUnion (fun j ↦ C j x) i
    exact (hC i x).image (Ψ x) ((hΨ x).mono hsub)
  · ext w
    have h1 : Fin.append x w ∘ Fin.castAdd k₂ = x := funext (Fin.append_left x w)
    have h2 : Fin.append x w ∘ Fin.natAdd m = w := funext (Fin.append_right x w)
    simp only [Set.mem_ofPred_eq, h1, h2, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨y, hyB, rfl⟩
      have hyU : y ∈ ⋃ i : Fin M, C i x := (hEq x) ▸ hyB
      rcases Set.mem_iUnion.mp hyU with ⟨i, hi⟩
      exact ⟨i, y, hi, rfl⟩
    · rintro ⟨i, y, hi, rfl⟩
      have hyB : Fin.append x y ∈ B := by
        change y ∈ {y | Fin.append x y ∈ B}
        rw [hEq x]; exact Set.mem_iUnion.mpr ⟨i, hi⟩
      exact ⟨y, hyB, rfl⟩

/-- **Connected-Component Lifting**: if `Z ⊆ U` has a uniform connected cover over `ℝ^m` and meets
every connected component of every fiber `U_x`, then `U` has a uniform connected cover. -/
theorem HasUniformConnectedCover.of_meets_components {m k : ℕ}
    {U Z : Set (Fin (m + k) → ℝ)} (hZU : Z ⊆ U) (hZ : HasUniformConnectedCover Z)
    (hmeet : ∀ (x : Fin m → ℝ) (y : Fin k → ℝ), Fin.append x y ∈ U →
      ∃ z ∈ connectedComponentIn {w : Fin k → ℝ | Fin.append x w ∈ U} y,
        Fin.append x z ∈ Z) :
    HasUniformConnectedCover U := by
  classical
  rcases hZ with ⟨M, D, hD_conn, hD_eq⟩
  let E : Fin M → (Fin m → ℝ) → Set (Fin k → ℝ) := fun i x ↦
    if h : (D i x).Nonempty then
      connectedComponentIn {w : Fin k → ℝ | Fin.append x w ∈ U} h.choose
    else ∅
  refine ⟨M, E, fun i x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [E]
    split_ifs
    · exact isPreconnected_connectedComponentIn
    · exact isPreconnected_empty
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hyU
      obtain ⟨z, hz_comp, hzZ⟩ := hmeet x y hyU
      have hzD : z ∈ ⋃ i : Fin M, D i x := (hD_eq x) ▸ hzZ
      rcases Set.mem_iUnion.mp hzD with ⟨i, hi⟩
      have hne : (D i x).Nonempty := ⟨z, hi⟩
      refine ⟨i, ?_⟩
      dsimp only [E]
      simp only [hne, ↓reduceDIte]
      have hDi_sub : D i x ⊆ {w : Fin k → ℝ | Fin.append x w ∈ U} := fun w hw ↦ by
        have hwZ : w ∈ {w | Fin.append x w ∈ Z} := (hD_eq x).symm ▸ Set.mem_iUnion.mpr ⟨i, hw⟩
        exact hZU hwZ
      have hp_comp : hne.choose ∈
          connectedComponentIn {w : Fin k → ℝ | Fin.append x w ∈ U} z :=
        (hD_conn i x).subset_connectedComponentIn hi hDi_sub hne.choose_spec
      have hcomp_eq :
          connectedComponentIn {w : Fin k → ℝ | Fin.append x w ∈ U} hne.choose =
            connectedComponentIn {w : Fin k → ℝ | Fin.append x w ∈ U} y :=
        (connectedComponentIn_eq hp_comp).symm.trans (connectedComponentIn_eq hz_comp).symm
      rw [hcomp_eq]
      exact mem_connectedComponentIn hyU
    · rintro ⟨i, hyE⟩
      dsimp only [E] at hyE
      split_ifs at hyE with hne
      · exact connectedComponentIn_subset {w : Fin k → ℝ | Fin.append x w ∈ U} hne.choose hyE
      · exact False.elim hyE

/-- Every preconnected subset of `ℝ` has interval complexity at most `2`. -/
theorem hasIntervalComplexityLe_two_of_isPreconnected {C : Set ℝ} (hC : IsPreconnected C) :
    C.HasIntervalComplexityLe 2 := by
  have hord : C.OrdConnected := isPreconnected_iff_ordConnected.mp hC
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact (Set.hasIntervalComplexityLe_zero_iff.mpr rfl).mono (Nat.zero_le 2)
  · by_cases hbl : BddBelow C
    · by_cases hba : BddAbove C
      · set a := sInf C
        set b := sSup C
        have hIoo_sub : Set.Ioo a b ⊆ C := fun x ⟨hax, hxb⟩ ↦ by
          obtain ⟨u, huC, hux⟩ := exists_lt_of_csInf_lt hne hax
          obtain ⟨v, hvC, hxv⟩ := exists_lt_of_lt_csSup hne hxb
          exact hord.out huC hvC ⟨hux.le, hxv.le⟩
        refine ⟨C ∩ {a, b}, {Set.Ioo a b}, ?_, ?_, fun I hI ↦ ?_, ?_⟩
        · calc (C ∩ {a, b}).encard ≤ ({a, b} : Set ℝ).encard :=
              Set.encard_le_encard Set.inter_subset_right
            _ ≤ 2 := by
              calc ({a, b} : Set ℝ).encard = ({a} ∪ {b} : Set ℝ).encard := by
                    rw [Set.singleton_union]
                _ ≤ ({a} : Set ℝ).encard + ({b} : Set ℝ).encard := Set.encard_union_le _ _
                _ = 2 := by norm_num
        · simp
        · rw [Set.mem_singleton_iff.mp hI]; exact .Ioo a b
        · ext x
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.sUnion_singleton]
          constructor
          · intro hx
            have hax : a ≤ x := csInf_le hbl hx
            have hxb : x ≤ b := le_csSup hba hx
            rcases eq_or_lt_of_le hax with rfl | hax'
            · exact Or.inl ⟨hx, Or.inl rfl⟩
            · rcases eq_or_lt_of_le hxb with rfl | hxb'
              · exact Or.inl ⟨hx, Or.inr rfl⟩
              · exact Or.inr ⟨hax', hxb'⟩
          · rintro (⟨hx, _⟩ | hx)
            · exact hx
            · exact hIoo_sub hx
      · set a := sInf C
        have hIoi_sub : Set.Ioi a ⊆ C := fun x hax ↦ by
          obtain ⟨u, huC, hux⟩ := exists_lt_of_csInf_lt hne hax
          have hnotub : ¬ (∀ y ∈ C, y ≤ x) := fun h ↦ hba ⟨x, h⟩
          push Not at hnotub
          obtain ⟨v, hvC, hxv⟩ := hnotub
          exact hord.out huC hvC ⟨hux.le, hxv.le⟩
        refine ⟨C ∩ {a}, {Set.Ioi a}, ?_, ?_, fun I hI ↦ ?_, ?_⟩
        · exact (Set.encard_le_encard Set.inter_subset_right).trans (by simp)
        · simp
        · rw [Set.mem_singleton_iff.mp hI]; exact .Ioi a
        · ext x
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff, Set.sUnion_singleton]
          constructor
          · intro hx
            rcases eq_or_lt_of_le (csInf_le hbl hx) with rfl | hax'
            · exact Or.inl ⟨hx, rfl⟩
            · exact Or.inr hax'
          · rintro (⟨hx, _⟩ | hx)
            · exact hx
            · exact hIoi_sub hx
    · by_cases hba : BddAbove C
      · set b := sSup C
        have hIio_sub : Set.Iio b ⊆ C := fun x hxb ↦ by
          have hnotlb : ¬ (∀ y ∈ C, x ≤ y) := fun h ↦ hbl ⟨x, h⟩
          push Not at hnotlb
          obtain ⟨u, huC, hux⟩ := hnotlb
          obtain ⟨v, hvC, hxv⟩ := exists_lt_of_lt_csSup hne hxb
          exact hord.out huC hvC ⟨hux.le, hxv.le⟩
        refine ⟨C ∩ {b}, {Set.Iio b}, ?_, ?_, fun I hI ↦ ?_, ?_⟩
        · exact (Set.encard_le_encard Set.inter_subset_right).trans (by simp)
        · simp
        · rw [Set.mem_singleton_iff.mp hI]; exact .Iio b
        · ext x
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff, Set.sUnion_singleton]
          constructor
          · intro hx
            rcases eq_or_lt_of_le (le_csSup hba hx) with rfl | hxb'
            · exact Or.inl ⟨hx, rfl⟩
            · exact Or.inr hxb'
          · rintro (⟨hx, _⟩ | hx)
            · exact hx
            · exact hIio_sub hx
      · have huniv : C = Set.univ := by
          ext x
          refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
          have hnotlb : ¬ (∀ y ∈ C, x ≤ y) := fun h ↦ hbl ⟨x, h⟩
          have hnotub : ¬ (∀ y ∈ C, y ≤ x) := fun h ↦ hba ⟨x, h⟩
          push Not at hnotlb hnotub
          obtain ⟨u, huC, hux⟩ := hnotlb
          obtain ⟨v, hvC, hxv⟩ := hnotub
          exact hord.out huC hvC ⟨hux.le, hxv.le⟩
        refine ⟨∅, {Set.univ}, by simp, by simp, fun I hI ↦ ?_, by simp [huniv]⟩
        rw [Set.mem_singleton_iff.mp hI]; exact .univ

/-- Binary union preserves bounded interval complexity additively. -/
theorem hasIntervalComplexityLe_union {S₁ S₂ : Set ℝ} {k₁ k₂ : ℕ}
    (h₁ : S₁.HasIntervalComplexityLe k₁) (h₂ : S₂.HasIntervalComplexityLe k₂) :
    (S₁ ∪ S₂).HasIntervalComplexityLe (k₁ + k₂) := by
  rcases h₁ with ⟨P₁, ℐ₁, hP₁, hℐ₁, hI₁, rfl⟩
  rcases h₂ with ⟨P₂, ℐ₂, hP₂, hℐ₂, hI₂, rfl⟩
  refine ⟨P₁ ∪ P₂, ℐ₁ ∪ ℐ₂, ?_, ?_, fun I hI ↦ hI.elim (hI₁ I) (hI₂ I), ?_⟩
  · calc (P₁ ∪ P₂).encard ≤ P₁.encard + P₂.encard := Set.encard_union_le P₁ P₂
      _ ≤ (k₁ : ℕ∞) + k₂ := add_le_add hP₁ hP₂
      _ = ((k₁ + k₂ : ℕ) : ℕ∞) := by norm_cast
  · calc (ℐ₁ ∪ ℐ₂).encard ≤ ℐ₁.encard + ℐ₂.encard := Set.encard_union_le ℐ₁ ℐ₂
      _ ≤ (k₁ : ℕ∞) + k₂ := add_le_add hℐ₁ hℐ₂
      _ = ((k₁ + k₂ : ℕ) : ℕ∞) := by norm_cast
  · rw [Set.sUnion_union]
    ext x
    simp only [Set.mem_union, Set.mem_sUnion]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

/-- Any 1-variable fiber family admitting a uniform connected cover has uniform interval
complexity. -/
theorem hasIntervalComplexityLe_of_hasUniformConnectedCover_one {m : ℕ}
    {B : Set (Fin (m + 1) → ℝ)} (hB : HasUniformConnectedCover B) :
    ∃ M : ℕ, ∀ x : Fin m → ℝ, {y : ℝ | Fin.snoc x y ∈ B}.HasIntervalComplexityLe M := by
  rcases hB with ⟨M, C, hC, hEq⟩
  refine ⟨2 * M, fun x ↦ ?_⟩
  have hfib : {y : ℝ | Fin.snoc x y ∈ B} = ⋃ i : Fin M, (fun v : Fin 1 → ℝ ↦ v 0) '' C i x := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    have hsnoc : Fin.snoc x y = Fin.append x ![y] := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hl : Fin.last m = Fin.natAdd m (0 : Fin 1) := by ext; simp
        rw [Fin.snoc_last, hl, Fin.append_right]; rfl
      · have hc : j.castSucc = Fin.castAdd 1 j := rfl
        rw [Fin.snoc_castSucc, hc, Fin.append_left]
    rw [hsnoc]
    have hmem : Fin.append x ![y] ∈ B ↔ ∃ i : Fin M, ![y] ∈ C i x := by
      simpa only [Set.mem_ofPred_eq, Set.mem_iUnion] using Set.ext_iff.mp (hEq x) ![y]
    rw [hmem]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, ![y], hi, rfl⟩
    · rintro ⟨i, v, hv, rfl⟩
      have hv_eq : v = ![v 0] := by ext a; fin_cases a; rfl
      exact ⟨i, hv_eq ▸ hv⟩
  rw [hfib]
  have hbound : ∀ (n : ℕ) (D : Fin n → Set ℝ), (∀ i, IsPreconnected (D i)) →
      (⋃ i : Fin n, D i).HasIntervalComplexityLe (2 * n) := by
    intro n D hD
    induction n with
    | zero => exact (Set.hasIntervalComplexityLe_zero_iff.mpr (by ext; simp)).mono (le_refl 0)
    | succ n ih =>
      have hU : (⋃ i : Fin (n + 1), D i) = D 0 ∪ ⋃ i : Fin n, D i.succ := by
        ext y; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
      rw [hU]
      have h1 := hasIntervalComplexityLe_union
        (hasIntervalComplexityLe_two_of_isPreconnected (hD 0))
        (ih (fun i ↦ D i.succ) (fun i ↦ hD i.succ))
      exact h1.mono (by omega)
  exact hbound M (fun i ↦ (fun v : Fin 1 → ℝ ↦ v 0) '' C i x)
    fun i ↦ (hC i x).image _ (continuous_apply 0).continuousOn

/-! ### 3. Semialgebraic-Analytic Preimages and Finite-Fiber CAD Graphs -/

/-- Pulling back a semialgebraic subset `S ⊆ ℝ^p` along a function `φ : (Fin n → ℝ) → (Fin p → ℝ)`
real-analytic on `Real.unitCube n` yields a finite union of `Real.IsBasicAnalyticUnit`s. -/
theorem isSemialgebraic_preimage_analytic_eq_finite_union_basic {n p : ℕ}
    {S : Set (Fin p → ℝ)} (hS : TauCeti.IsSemialgebraic S)
    {φ : (Fin n → ℝ) → (Fin p → ℝ)} (hφ : AnalyticOnNhd ℝ φ (unitCube n)) :
    ∃ (N : ℕ) (B : Fin N → Set (Fin n → ℝ)),
      (∀ i, IsBasicAnalyticUnit (B i)) ∧
      {z : Fin n → ℝ | z ∈ unitCube n ∧ φ z ∈ S} = ⋃ i : Fin N, B i := by
  classical
  obtain ⟨l, q, Φ, hSeq⟩ := hS.exists_eq_setOf_sign_eval
  have hq_an : ∀ j : Fin l, AnalyticOnNhd ℝ (fun z ↦ MvPolynomial.eval (φ z) (q j)) (unitCube n) :=
    fun j ↦ (AnalyticOnNhd.eval_mvPolynomial (q j)).comp hφ (Set.mapsTo_univ _ _)
  let signs : Finset (Fin l → SignType) := Finset.univ.filter Φ
  let eqv : Fin signs.card ≃ signs := (Fintype.equivFinOfCardEq (Fintype.card_coe signs)).symm
  let cell : (Fin l → SignType) → Set (Fin n → ℝ) := fun σ ↦
    {z | z ∈ unitCube n ∧ ∀ j : Fin l, SignType.sign (MvPolynomial.eval (φ z) (q j)) = σ j}
  have hcell_basic : ∀ σ : Fin l → SignType, IsBasicAnalyticUnit (cell σ) := by
    intro σ
    have hrec : ∀ (k : ℕ) (f : Fin k → (Fin n → ℝ) → ℝ) (s : Fin k → SignType),
        (∀ j, AnalyticOnNhd ℝ (f j) (unitCube n)) →
        IsBasicAnalyticUnit {z | z ∈ unitCube n ∧ ∀ j : Fin k, SignType.sign (f j z) = s j} := by
      intro k f s hf
      induction k with
      | zero => exact (IsBasicAnalyticUnit.of_unitCube n).of_eq (by ext z; simp)
      | succ k ih =>
        have hsplit : {z | z ∈ unitCube n ∧ ∀ j : Fin (k + 1), SignType.sign (f j z) = s j} =
            {z | z ∈ unitCube n ∧ SignType.sign (f 0 z) = s 0} ∩
              {z | z ∈ unitCube n ∧ ∀ j : Fin k, SignType.sign (f j.succ z) = s j.succ} := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.forall_fin_succ]; tauto
        rw [hsplit]
        refine IsBasicAnalyticUnit.inter ?_ (ih (fun j ↦ f j.succ) (fun j ↦ s j.succ)
          (fun j ↦ hf j.succ))
        cases hs0 : s 0 with
        | zero =>
          refine (IsBasicAnalyticUnit.eq_zero (hf 0)).of_eq ?_
          ext z; simp only [Set.mem_ofPred_eq]
          refine and_congr_right fun _ ↦ ?_
          rcases lt_trichotomy (f 0 z) 0 with h | h | h
          · simp [sign_neg h, h.ne]
          · simp [h]
          · simp [sign_pos h, h.ne']
        | pos =>
          refine (IsBasicAnalyticUnit.pos (hf 0)).of_eq ?_
          ext z; simp only [Set.mem_ofPred_eq]
          refine and_congr_right fun _ ↦ ?_
          rcases lt_trichotomy (f 0 z) 0 with h | h | h
          · simp [sign_neg h, not_lt.mpr h.le]
          · simp [h]
          · simp [sign_pos h, h]
        | neg =>
          refine (IsBasicAnalyticUnit.pos (hf 0).neg).of_eq ?_
          ext z; simp only [Set.mem_ofPred_eq]
          refine and_congr_right fun _ ↦ ?_
          rcases lt_trichotomy (f 0 z) 0 with h | h | h
          · simp [sign_neg h, h]
          · simp [h]
          · simp [sign_pos h, not_lt.mpr h.le]
    exact hrec l (fun j z ↦ MvPolynomial.eval (φ z) (q j)) σ hq_an
  refine ⟨signs.card, fun i ↦ cell (eqv i).val, fun i ↦ hcell_basic (eqv i).val, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hSeq]
  constructor
  · rintro ⟨hz, hΦ⟩
    let σ : Fin l → SignType := fun j ↦ SignType.sign (MvPolynomial.eval (φ z) (q j))
    have hσ_mem : σ ∈ signs := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hΦ⟩
    refine ⟨eqv.symm ⟨σ, hσ_mem⟩, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact ⟨hz, fun _ ↦ rfl⟩
  · rintro ⟨i, hz, hsig⟩
    have hΦ_true : Φ (eqv i).val := (Finset.mem_filter.mp (eqv i).property).2
    have hfun : (fun j ↦ SignType.sign (MvPolynomial.eval (φ z) (q j))) = (eqv i).val :=
      funext hsig
    exact ⟨hz, hfun.symm ▸ hΦ_true⟩

/-- **Finite-Fiber CAD Graph Decomposition**: every semialgebraic set `S ⊆ ℝ^{p+1}` whose vertical
fibers `{t | Fin.cons t w ∈ S}` are all finite is a finite union of graphs of continuous functions
defined on semialgebraic base sets `C_i ⊆ ℝ^p`. -/
theorem exists_finite_cad_graph_of_finite_fibers {p : ℕ} {S : Set (Fin (p + 1) → ℝ)}
    (hS : TauCeti.IsSemialgebraic S)
    (hfin : ∀ w : Fin p → ℝ, {t : ℝ | Fin.cons t w ∈ S}.Finite) :
    ∃ (N : ℕ) (C : Fin N → Set (Fin p → ℝ)) (θ : Fin N → (Fin p → ℝ) → ℝ),
      (∀ i, TauCeti.IsSemialgebraic (C i)) ∧
      (∀ i, ContinuousOn (θ i) (C i)) ∧
      S = ⋃ i : Fin N, {z : Fin (p + 1) → ℝ | Fin.tail z ∈ C i ∧ z 0 = θ i (Fin.tail z)} := by
  classical
  obtain ⟨𝒞, h𝒞, hsub⟩ := hS.exists_isCAD_subset_or_disjoint
  let 𝒞S : Set (Set (Fin (p + 1) → ℝ)) := {E ∈ 𝒞 | E ⊆ S}
  have h𝒞S_fin : 𝒞S.Finite := h𝒞.finite.subset fun E hE ↦ hE.1
  have hS_eq : S = ⋃₀ 𝒞S := (h𝒞.sUnion_sep_subset hsub).symm
  have hCellGraph : ∀ E ∈ 𝒞S, ∃ θ : (Fin p → ℝ) → ℝ,
      TauCeti.IsSemialgebraic (Fin.tail '' E) ∧
      ContinuousOn θ (Fin.tail '' E) ∧
      E = {z : Fin (p + 1) → ℝ | Fin.tail z ∈ Fin.tail '' E ∧ z 0 = θ (Fin.tail z)} := by
    intro E hE
    have hE_semi : TauCeti.IsSemialgebraic (Fin.tail '' E) :=
      h𝒞.image_tail.isSemialgebraic (Set.mem_image_of_mem (Set.image Fin.tail) hE.1)
    have hE_fin : ∀ w : Fin p → ℝ, {t : ℝ | Fin.cons t w ∈ E}.Finite :=
      fun w ↦ (hfin w).subset fun t ht ↦ hE.2 ht
    have hE_inj : Set.InjOn Fin.tail E := h𝒞.injOn_tail_of_finite hE.1 hE_fin
    obtain ⟨g, hg_cont, hg_mem⟩ := h𝒞.exists_continuous_cons_mem hE.1
    let θ : (Fin p → ℝ) → ℝ := fun w ↦ if hw : w ∈ Fin.tail '' E then g ⟨w, hw⟩ else 0
    have hθ_cont : ContinuousOn θ (Fin.tail '' E) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hreq : (Fin.tail '' E).domRestrict θ = g := by
        ext ⟨w, hw⟩
        change θ w = g ⟨w, hw⟩
        dsimp only [θ]
        simp only [hw, ↓reduceDIte]
      rw [hreq]; exact hg_cont
    refine ⟨θ, hE_semi, hθ_cont, ?_⟩
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hzE
      have htz : Fin.tail z ∈ Fin.tail '' E := Set.mem_image_of_mem Fin.tail hzE
      have hconsE : Fin.cons (g ⟨Fin.tail z, htz⟩) (Fin.tail z) ∈ E := hg_mem ⟨Fin.tail z, htz⟩
      have heq_z : Fin.cons (g ⟨Fin.tail z, htz⟩) (Fin.tail z) = z :=
        hE_inj hconsE hzE (by simp)
      refine ⟨htz, ?_⟩
      have hz0 : z 0 = g ⟨Fin.tail z, htz⟩ := by
        simpa using congrArg (fun v : Fin (p + 1) → ℝ ↦ v 0) heq_z.symm
      dsimp only [θ]
      simp only [htz, ↓reduceDIte, hz0]
    · rintro ⟨htz, hz0⟩
      have hconsE : Fin.cons (g ⟨Fin.tail z, htz⟩) (Fin.tail z) ∈ E := hg_mem ⟨Fin.tail z, htz⟩
      have hz0' : z 0 = g ⟨Fin.tail z, htz⟩ := by
        dsimp only [θ] at hz0
        simpa only [htz, ↓reduceDIte] using hz0
      have heq_z : Fin.cons (g ⟨Fin.tail z, htz⟩) (Fin.tail z) = z := by
        rw [← hz0', Fin.cons_self_tail]
      exact heq_z ▸ hconsE
  have hfin_ft : Fintype 𝒞S := h𝒞S_fin.fintype
  let eqv : Fin (Fintype.card 𝒞S) ≃ 𝒞S := (Fintype.equivFin 𝒞S).symm
  choose θ hC_semi hθ_cont hE_eq using fun E : 𝒞S ↦ hCellGraph E.val E.property
  refine ⟨Fintype.card 𝒞S, fun i ↦ Fin.tail '' (eqv i).val, fun i ↦ θ (eqv i),
    fun i ↦ hC_semi (eqv i), fun i ↦ hθ_cont (eqv i), ?_⟩
  rw [hS_eq]
  ext z
  simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨E, hE, hzE⟩
    refine ⟨eqv.symm ⟨E, hE⟩, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact (Set.ext_iff.mp (hE_eq ⟨E, hE⟩) z).mp hzE
  · rintro ⟨i, hz⟩
    exact ⟨(eqv i).val, (eqv i).property, (Set.ext_iff.mp (hE_eq (eqv i)) z).mpr hz⟩

end Real
