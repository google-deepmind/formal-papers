/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Generalized Model-Space Bases, Reproducing Kernels, and Cauchy Integrals

Generalizes the finite-Blaschke model space $K_B = (B H^2)^\perp$ Jordan basis and dimension
theory from uniform pole multiplicity to arbitrary distinct poles
$\alpha : \mathrm{Fin}\, N \to \mathbb{C}$ in the open unit disc with arbitrary nonnegative
multiplicities $n : \mathrm{Fin}\, N \to \mathbb{N}$, together with generalized Szegő kernel
inner-product reproducing formulas, adjoint analytic Toeplitz actions on generalized Szegő kernels
and model spaces, Cauchy integral representations for derivatives of
`TauCeti.HardySpace.diskFunction`, and concrete mixed-multiplicity witnesses.

## Main declarations

- `TauCeti.poleTuple`, `TauCeti.poleTuple_def`, `TauCeti.poleTuple_mem_ball`,
  `TauCeti.finiteBlaschkeProd_poleTuple`, `TauCeti.card_filter_poleTuple`:
  variable-multiplicity pole tuples via `finSigmaFinEquiv` and Blaschke product factorization.
- `TauCeti.genSzegoKernel_mem_modelSpace_poleTuple`, `TauCeti.modelSpace_poleTuple_eq_span`,
  `TauCeti.linearIndependent_genSzegoKernel_poleTuple`, `TauCeti.modelSpacePoleBasis`,
  `TauCeti.coe_modelSpacePoleBasis`, `TauCeti.finrank_modelSpace_poleTuple`:
  Jordan basis and complex dimension $\sum_i n_i$ of $K_{B_{\alpha, n}}$.
- `TauCeti.HardySpace.inner_genSzegoKernel_genSzegoKernel`,
  `TauCeti.HardySpace.adjoint_toeplitz_genSzegoKernel`,
  `TauCeti.HardySpace.adjoint_toeplitz_mem_modelSpace`:
  kernel-kernel pairing, explicit adjoint Toeplitz action on generalized Szegő kernels, and
  $T_a^*$-invariance of finite-Blaschke model spaces for $a \in H^\infty(\mathbb{T})$.
- `TauCeti.HardySpace.iteratedDeriv_diskFunction_eq_circleIntegral`,
  `TauCeti.HardySpace.inner_genSzegoKernel_eq_intervalIntegral_of_continuousOn`:
  interior Cauchy circle-integral and boundary interval-integral representations.

## References

* Tran Duc-Anh, *Une note sur l'article de S. Takahashi*, arXiv:1412.0027 (2014) (source
  licensed under CC0 1.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal Polynomial

namespace TauCeti

/-! ### Private Helpers -/

private def polyToHardy (P : ℂ[X]) : HardySpace :=
  ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • hardyBasis k

private lemma diskFunction_polyToHardy (P : ℂ[X]) {z : ℂ} (hz : ‖z‖ < 1) :
    (polyToHardy P).diskFunction z = P.eval z := by
  have hsum_disk : ∀ (s : Finset ℕ) (f : ℕ → HardySpace),
      (∑ k ∈ s, f k).diskFunction z = ∑ k ∈ s, (f k).diskFunction z := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, HardySpace.diskFunction_add _ _ hz, ih, Finset.sum_insert ha]
  dsimp only [polyToHardy]
  rw [hsum_disk]
  simp_rw [HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis]
  exact (P.eval_eq_sum_range z).symm

private lemma contDiffAt_poly_eval (Q : ℂ[X]) (w : ℂ) :
    ContDiffAt ℂ ⊤ (fun z : ℂ ↦ Q.eval z) w := by
  have hfn : (fun z : ℂ ↦ Q.eval z) =
      fun z : ℂ ↦ ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * z ^ i :=
    funext fun z ↦ Q.eval_eq_sum_range z
  rw [hfn]
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_id.pow i)

private lemma iteratedDeriv_sub_pow (a : ℂ) (d j : ℕ) (z : ℂ) :
    iteratedDeriv j (fun u : ℂ ↦ (u - a) ^ d) z = (d.descFactorial j : ℂ) * (z - a) ^ (d - j) := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun u : ℂ ↦ (u - a) ^ d) =
        fun u : ℂ ↦ (d.descFactorial j : ℂ) * (u - a) ^ (d - j) from funext ih,
      deriv_const_mul_field]
    have hd : HasDerivAt (fun u : ℂ ↦ (u - a) ^ (d - j))
        (((d - j : ℕ) : ℂ) * (z - a) ^ (d - j - 1)) z := by
      simpa using ((hasDerivAt_id z).sub_const a).fun_pow (d - j)
    rw [hd.deriv]
    by_cases hdj : d ≤ j
    · rw [Nat.sub_eq_zero_of_le hdj, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_le hdj)]
      simp
    · have hdesc : ((d.descFactorial (j + 1) : ℕ) : ℂ) =
          ((d - j : ℕ) : ℂ) * (d.descFactorial j : ℂ) := by
        exact_mod_cast Nat.descFactorial_succ d j
      rw [show d - j - 1 = d - (j + 1) by omega, hdesc]; ring

private lemma iteratedDeriv_sub_pow_self (a : ℂ) (d j : ℕ) :
    iteratedDeriv j (fun z : ℂ ↦ (z - a) ^ d) a =
      if j = d then (d.factorial : ℂ) else 0 := by
  rw [iteratedDeriv_sub_pow, sub_self]
  by_cases hjd : j = d
  · subst hjd; simp [Nat.descFactorial_self]
  · rw [ite_eq_right hjd]
    rcases lt_or_gt_of_ne hjd with hlt | hgt
    · rw [zero_pow (by omega), mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp

private lemma iteratedDeriv_sub_pow_mul_lt {g : ℂ → ℂ} {a : ℂ} (hg : ContDiffAt ℂ ⊤ g a)
    {d r : ℕ} (hrd : r < d) :
    iteratedDeriv r (fun z : ℂ ↦ (z - a) ^ d * g z) a = 0 := by
  have hf : ContDiffAt ℂ r (fun z : ℂ ↦ (z - a) ^ d) a :=
    ((contDiffAt_id.sub contDiffAt_const).pow d).of_le le_top
  change iteratedDeriv r ((fun z : ℂ ↦ (z - a) ^ d) * g) a = 0
  rw [iteratedDeriv_mul hf (hg.of_le le_top)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hlt : j < d := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hrd
  rw [iteratedDeriv_sub_pow_self, ite_eq_right hlt.ne, mul_zero, zero_mul]

private lemma iteratedDeriv_sub_pow_mul_self {g : ℂ → ℂ} {a : ℂ} (hg : ContDiffAt ℂ ⊤ g a)
    (d : ℕ) :
    iteratedDeriv d (fun z : ℂ ↦ (z - a) ^ d * g z) a = (d.factorial : ℂ) * g a := by
  have hf : ContDiffAt ℂ d (fun z : ℂ ↦ (z - a) ^ d) a :=
    ((contDiffAt_id.sub contDiffAt_const).pow d).of_le le_top
  change iteratedDeriv d ((fun z : ℂ ↦ (z - a) ^ d) * g) a = _
  rw [iteratedDeriv_mul hf (hg.of_le le_top), Finset.sum_eq_single d]
  · rw [iteratedDeriv_sub_pow_self, ite_eq_left rfl, Nat.choose_self, Nat.sub_self,
      iteratedDeriv_zero]; simp
  · intro j _ hjd; rw [iteratedDeriv_sub_pow_self, ite_eq_right hjd, mul_zero, zero_mul]
  · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd

/-! ### Section 1: Variable-Multiplicity Pole Tuples and Jordan Basis -/

section PoleTuple

/-- Expand a pole list `α : Fin N → ℂ` with nonnegative multiplicities `n : Fin N → ℕ` into a
flat tuple of length `∑ i : Fin N, n i` via `finSigmaFinEquiv`. -/
def poleTuple {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ) : Fin (∑ i : Fin N, n i) → ℂ :=
  fun idx ↦ α (finSigmaFinEquiv.symm idx).1

/-- Definitional unfolding of `TauCeti.poleTuple`. -/
theorem poleTuple_def {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ) :
    poleTuple α n = fun idx ↦ α (finSigmaFinEquiv.symm idx).1 :=
  (rfl)

/-- Evaluating `poleTuple α n` at `finSigmaFinEquiv p` returns `α p.1`. -/
@[simp]
theorem poleTuple_finSigmaFinEquiv {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ)
    (p : (i : Fin N) × Fin (n i)) :
    poleTuple α n (finSigmaFinEquiv p) = α p.1 := by
  simp [poleTuple_def]

/-- Every entry of `poleTuple α n` lies in `Metric.ball (0 : ℂ) 1` when every `α i` does. -/
theorem poleTuple_mem_ball {N : ℕ} {α : Fin N → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (n : Fin N → ℕ) :
    ∀ idx : Fin (∑ i : Fin N, n i), poleTuple α n idx ∈ Metric.ball (0 : ℂ) 1 :=
  fun idx ↦ hα (finSigmaFinEquiv.symm idx).1

/-- The finite Blaschke product of `poleTuple α n` factors as
$\prod_{i=1}^N b_{\alpha_i}(z)^{n_i}$. -/
theorem finiteBlaschkeProd_poleTuple {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ) (z : ℂ) :
    Complex.finiteBlaschkeProd (poleTuple α n) z =
      ∏ i : Fin N, Complex.blaschkeFactor (α i) z ^ n i := by
  rw [Complex.finiteBlaschkeProd_apply]
  calc ∏ idx : Fin (∑ i : Fin N, n i), Complex.blaschkeFactor (poleTuple α n idx) z
      = ∏ p : (i : Fin N) × Fin (n i), Complex.blaschkeFactor (α p.1) z :=
        Fintype.prod_equiv finSigmaFinEquiv.symm _ _ fun _ ↦ rfl
    _ = ∏ i : Fin N, ∏ _ : Fin (n i), Complex.blaschkeFactor (α i) z :=
        Fintype.prod_sigma (fun p : (i : Fin N) × Fin (n i) ↦ Complex.blaschkeFactor (α p.1) z)
    _ = ∏ i : Fin N, Complex.blaschkeFactor (α i) z ^ n i := by simp [Finset.prod_const]

/-- Multiplicity count of `w : ℂ` inside `poleTuple α n`. -/
theorem card_filter_poleTuple {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ) (w : ℂ) :
    (by classical exact
        (Finset.univ.filter (fun idx : Fin (∑ i : Fin N, n i) ↦
          poleTuple α n idx = w)).card) =
      ∑ i : Fin N, (if α i = w then n i else 0) := by
  classical
  have h1 : (Finset.univ.filter (fun idx : Fin (∑ i : Fin N, n i) ↦
      poleTuple α n idx = w)).card =
      ∑ idx : Fin (∑ i : Fin N, n i), if poleTuple α n idx = w then 1 else 0 := by
    rw [Finset.card_filter]
  have h2 : (∑ idx : Fin (∑ i : Fin N, n i), if poleTuple α n idx = w then 1 else 0) =
      ∑ p : (i : Fin N) × Fin (n i), if α p.1 = w then 1 else 0 :=
    Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun _ ↦ rfl
  have h3 : (∑ p : (i : Fin N) × Fin (n i), if α p.1 = w then 1 else 0) =
      ∑ i : Fin N, ∑ _ : Fin (n i), if α i = w then 1 else 0 :=
    Fintype.sum_sigma (fun p : (i : Fin N) × Fin (n i) ↦ if α p.1 = w then 1 else 0)
  rw [h1, h2, h3]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : α i = w <;> simp [hi]

/-- For injective `α`, the multiplicity of `α i` in `poleTuple α n` equals `n i`. -/
theorem card_filter_poleTuple_apply {N : ℕ} {α : Fin N → ℂ}
    (hα_inj : Function.Injective α) (n : Fin N → ℕ) (i : Fin N) :
    (by classical exact
        (Finset.univ.filter (fun idx : Fin (∑ j : Fin N, n j) ↦
          poleTuple α n idx = α i)).card) = n i := by
  classical
  rw [card_filter_poleTuple, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : α j ≠ α i := fun heq ↦ hji (hα_inj heq)
    simp [hne]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Any point outside the range of `α` has multiplicity `0` in `poleTuple α n`. -/
theorem card_filter_poleTuple_eq_zero {N : ℕ} {α : Fin N → ℂ} (n : Fin N → ℕ)
    {w : ℂ} (hw : ∀ i : Fin N, α i ≠ w) :
    (by classical exact
        (Finset.univ.filter (fun idx : Fin (∑ j : Fin N, n j) ↦
          poleTuple α n idx = w)).card) = 0 := by
  classical
  rw [card_filter_poleTuple]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hw i)

/-- Every generalized Szegő kernel `genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2` for
`p : (i : Fin N) × Fin (n i)` lies in `modelSpace (poleTuple α n) _`. -/
theorem genSzegoKernel_mem_modelSpace_poleTuple {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) {n : Fin N → ℕ}
    (p : (i : Fin N) × Fin (n i)) :
    HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2 ∈
      modelSpace (poleTuple α n) (poleTuple_mem_ball hα_ball n) := by
  classical
  rw [modelSpace_def, Submodule.mem_orthogonal]
  intro f hf
  rw [inner_eq_zero_symm, HardySpace.inner_genSzegoKernel]
  have hvan := (mem_range_toeplitz_blaschkeBoundaryMultiplier_iff
    (poleTuple α n) (poleTuple_mem_ball hα_ball n) f).mp hf
  have hle : n p.1 ≤ (Finset.univ.filter
      (fun idx : Fin (∑ i : Fin N, n i) ↦ poleTuple α n idx = α p.1)).card := by
    have hsum : n p.1 ≤ ∑ i : Fin N, (if α i = α p.1 then n i else 0) := by
      simpa using Finset.single_le_sum (f := fun i : Fin N ↦ if α i = α p.1 then n i else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.1)
    convert hsum using 1
    exact card_filter_poleTuple α n (α p.1)
  have hk : (p.2 : ℕ) < (Finset.univ.filter
      (fun idx : Fin (∑ i : Fin N, n i) ↦ poleTuple α n idx = α p.1)).card :=
    lt_of_lt_of_le p.2.isLt hle
  rw [hvan (α p.1) (hα_ball p.1) p.2 hk, mul_zero]

/-- For distinct poles `α : Fin N → ℂ` in `Metric.ball (0 : ℂ) 1` and multiplicities
`n : Fin N → ℕ`, the model space `modelSpace (poleTuple α n) _` equals the complex span of
the generalized Szegő kernels `genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2`. -/
theorem modelSpace_poleTuple_eq_span {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    (n : Fin N → ℕ) :
    modelSpace (poleTuple α n) (poleTuple_mem_ball hα_ball n) =
      Submodule.span ℂ (Set.range fun p : (i : Fin N) × Fin (n i) ↦
        HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2) := by
  classical
  let S : Submodule ℂ HardySpace :=
    Submodule.span ℂ (Set.range fun p : (i : Fin N) × Fin (n i) ↦
      HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2)
  have hfin : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have : CompleteSpace S := (Submodule.isComplete_of_finiteDimensional S).completeSpace_coe
  have hS_orth : Sᗮ =
      LinearMap.range (toeplitz (blaschkeBoundaryMultiplier (poleTuple α n)
        (poleTuple_mem_ball hα_ball n))).toLinearMap := by
    ext f
    rw [mem_range_toeplitz_blaschkeBoundaryMultiplier_iff, Submodule.mem_orthogonal]
    constructor
    · intro hf w hw k hk
      have hcard : (Finset.univ.filter
          (fun idx : Fin (∑ i : Fin N, n i) ↦ poleTuple α n idx = w)).card =
          ∑ i : Fin N, if α i = w then n i else 0 := by
        simpa using card_filter_poleTuple α n w
      rw [hcard] at hk
      by_cases hex : ∃ i : Fin N, α i = w
      · obtain ⟨i, rfl⟩ := hex
        have hsum_i : (∑ j : Fin N, if α j = α i then n j else 0) = n i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            have hne : α j ≠ α i := fun heq ↦ hji (hα_inj heq)
            simp [hne]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum_i] at hk
        have h0 := hf (HardySpace.genSzegoKernel ⟨α i, hα_ball i⟩ k)
          (Submodule.subset_span ⟨⟨i, ⟨k, hk⟩⟩, rfl⟩)
        rw [HardySpace.inner_genSzegoKernel] at h0
        exact (mul_eq_zero.mp h0).resolve_left
          (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      · have hzero : (∑ i : Fin N, if α i = w then n i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun heq ↦ hex ⟨i, heq⟩
        rw [hzero] at hk
        omega
    · intro hvan g hg
      induction hg using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨⟨i, r⟩, rfl⟩ := hx
        rw [HardySpace.inner_genSzegoKernel]
        have hcard : (Finset.univ.filter
            (fun idx : Fin (∑ j : Fin N, n j) ↦ poleTuple α n idx = α i)).card = n i := by
          simpa using card_filter_poleTuple_apply hα_inj n i
        have hk : (r : ℕ) < (Finset.univ.filter
            (fun idx : Fin (∑ j : Fin N, n j) ↦ poleTuple α n idx = α i)).card :=
          hcard.symm ▸ r.isLt
        rw [hvan (α i) (hα_ball i) r hk, mul_zero]
      | zero => simp
      | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c _ _ hx => rw [inner_smul_left, hx, mul_zero]
  rw [modelSpace_def, ← hS_orth, Submodule.orthogonal_orthogonal]

/-- The generalized Szegő kernels `genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2` indexed by
`p : (i : Fin N) × Fin (n i)` are linearly independent over `ℂ` when `α` is injective. -/
theorem linearIndependent_genSzegoKernel_poleTuple {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    (n : Fin N → ℕ) :
    LinearIndependent ℂ (fun p : (i : Fin N) × Fin (n i) ↦
      HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨i₀, r₀⟩
  suffices ∀ d : ℕ, ∀ r : Fin (n i₀), n i₀ - 1 - r.val = d → c ⟨i₀, r⟩ = 0 from
    this (n i₀ - 1 - r₀.val) r₀ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hr
    let Q : ℂ[X] := ∏ j ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (α j)) ^ n j
    let P : ℂ[X] := (Polynomial.X - Polynomial.C (α i₀)) ^ r.val * Q
    have hinner : ⟪∑ p : (i : Fin N) × Fin (n i),
        c p • HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2, polyToHardy P⟫_ℂ = 0 := by
      rw [hc, inner_zero_left]
    rw [sum_inner] at hinner
    have hev_P (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
        (polyToHardy P).diskFunction =ᶠ[𝓝 w] fun z ↦ P.eval z :=
      eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hw,
        fun z hz ↦ diskFunction_polyToHardy P (mem_ball_zero_iff.mp hz)⟩
    have hterm_zero (p : (i : Fin N) × Fin (n i)) (hp : p ≠ ⟨i₀, r⟩) :
        ⟪c p • HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2, polyToHardy P⟫_ℂ = 0 := by
      rw [inner_smul_left, HardySpace.inner_genSzegoKernel,
        (hev_P (α p.1) (hα_ball p.1)).iteratedDeriv_eq]
      by_cases hi : p.1 = i₀
      · rcases p with ⟨pi, pr⟩
        dsimp only at hi
        subst hi
        rcases lt_or_gt_of_ne
            (fun h : pr.val = r.val ↦ hp (congrArg (Sigma.mk pi) (Fin.ext h))) with hlt | hgt
        · have hfn : (fun z : ℂ ↦ P.eval z) = fun z : ℂ ↦ (z - α pi) ^ r.val * Q.eval z :=
            funext fun z ↦ by simp [P]
          rw [hfn, iteratedDeriv_sub_pow_mul_lt (contDiffAt_poly_eval Q (α pi)) hlt,
            mul_zero, mul_zero]
        · have hcp0 : c ⟨pi, pr⟩ = 0 := by
            have hlt_val : r.val < pr.val := Fin.lt_def.mp hgt
            have hpr_lt : pr.val < n pi := pr.isLt
            exact ih (n pi - 1 - pr.val) (by omega) pr rfl
          rw [hcp0, map_zero, zero_mul]
      · have hmem : p.1 ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
        let Q' : ℂ[X] := (Polynomial.X - Polynomial.C (α i₀)) ^ r.val *
          ∏ j ∈ (Finset.univ.erase i₀).erase p.1, (Polynomial.X - Polynomial.C (α j)) ^ n j
        have hfn : (fun z : ℂ ↦ P.eval z) = fun z : ℂ ↦ (z - α p.1) ^ n p.1 * Q'.eval z :=
          funext fun z ↦ by
            dsimp only [P, Q, Q']
            rw [← Finset.mul_prod_erase _ _ hmem]
            simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]; ring
        rw [hfn, iteratedDeriv_sub_pow_mul_lt (contDiffAt_poly_eval Q' (α p.1)) p.2.isLt,
          mul_zero, mul_zero]
    rw [Finset.sum_eq_single ⟨i₀, r⟩ (fun p _ hp ↦ hterm_zero p hp)
      (fun h ↦ absurd (Finset.mem_univ _) h), inner_smul_left,
      HardySpace.inner_genSzegoKernel, (hev_P (α i₀) (hα_ball i₀)).iteratedDeriv_eq] at hinner
    have hfn : (fun z : ℂ ↦ P.eval z) = fun z : ℂ ↦ (z - α i₀) ^ r.val * Q.eval z :=
      funext fun z ↦ by simp [P]
    have hrf : (r.val.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r.val)
    rw [hfn, iteratedDeriv_sub_pow_mul_self (contDiffAt_poly_eval Q (α i₀)) r.val] at hinner
    dsimp only at hinner
    rw [inv_mul_cancel_left₀ hrf] at hinner
    have hQ_ne : Q.eval (α i₀) ≠ 0 := by
      dsimp only [Q]; rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero (n j)
        (sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hj).1 (hα_inj heq.symm))
    exact (map_eq_zero (starRingEnd ℂ)).mp ((mul_eq_zero.mp hinner).resolve_right hQ_ne)

/-- The Jordan basis of `modelSpace (poleTuple α n) _` indexed by `(i : Fin N) × Fin (n i)`,
formed by the generalized Szegő kernels `genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2`. -/
def modelSpacePoleBasis {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    (n : Fin N → ℕ) :
    Module.Basis ((i : Fin N) × Fin (n i)) ℂ
      (modelSpace (poleTuple α n) (poleTuple_mem_ball hα_ball n)) :=
  Module.Basis.mk
    (v := fun p : (i : Fin N) × Fin (n i) ↦
      ⟨HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2,
        genSzegoKernel_mem_modelSpace_poleTuple hα_ball p⟩)
    ((linearIndependent_genSzegoKernel_poleTuple hα_ball hα_inj n).of_comp
      (modelSpace (poleTuple α n) (poleTuple_mem_ball hα_ball n)).subtype)
    (by
      intro ⟨f, hf⟩ _
      have hf_span : f ∈ Submodule.span ℂ (Set.range fun p : (i : Fin N) × Fin (n i) ↦
          HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2) := by
        rwa [← modelSpace_poleTuple_eq_span hα_ball hα_inj n]
      have hsub : ∀ g (hg : g ∈ Submodule.span ℂ (Set.range fun p : (i : Fin N) × Fin (n i) ↦
          HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2)),
          ⟨g, (modelSpace_poleTuple_eq_span hα_ball hα_inj n).symm ▸ hg⟩ ∈
            Submodule.span ℂ (Set.range fun p : (i : Fin N) × Fin (n i) ↦
              (⟨HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2,
                genSzegoKernel_mem_modelSpace_poleTuple hα_ball p⟩ :
                modelSpace (poleTuple α n) (poleTuple_mem_ball hα_ball n))) := by
        intro g hg
        induction hg using Submodule.span_induction with
        | mem _ hx => obtain ⟨p, rfl⟩ := hx; exact Submodule.subset_span ⟨p, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
        | smul c _ _ ihx => exact Submodule.smul_mem _ c ihx
      exact hsub f hf_span)

/-- Coercing a basis vector of `modelSpacePoleBasis` to `HardySpace` recovers the corresponding
generalized Szegő kernel. -/
@[simp]
theorem coe_modelSpacePoleBasis {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    (n : Fin N → ℕ) (p : (i : Fin N) × Fin (n i)) :
    (modelSpacePoleBasis hα_ball hα_inj n p : HardySpace) =
      HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2 := by
  simp [modelSpacePoleBasis]

/-- The complex dimension of `modelSpace (poleTuple α n) _` for distinct poles $\alpha_i$
with multiplicities $n_i$ equals $\sum_{i=1}^N n_i$. -/
theorem finrank_modelSpace_poleTuple {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    (n : Fin N → ℕ) :
    Module.finrank ℂ (modelSpace (poleTuple α n) (poleTuple_mem_ball hα_ball n)) =
      ∑ i : Fin N, n i := by
  rw [Module.finrank_eq_card_basis (modelSpacePoleBasis hα_ball hα_inj n), Fintype.card_sigma]
  simp [Fintype.card_fin]

end PoleTuple

/-! ### Section 2: Generalized Szegő Kernel Reproducing and Adjoint-Multiplier Formulas -/

section AdjointAndKernel

/-- Inner product of two generalized Szegő kernels expressed via the $l$-th derivative at $\beta$
of the disk function of $k_{\alpha, k}$. -/
theorem HardySpace.inner_genSzegoKernel_genSzegoKernel {α β : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (hβ : β ∈ Metric.ball (0 : ℂ) 1) (k l : ℕ) :
    ⟪HardySpace.genSzegoKernel ⟨β, hβ⟩ l, HardySpace.genSzegoKernel ⟨α, hα⟩ k⟫_ℂ =
      ((l.factorial : ℂ)⁻¹) *
        iteratedDeriv l (fun z : ℂ ↦ z ^ k / (1 - starRingEnd ℂ α * z) ^ (k + 1)) β := by
  have hev : (HardySpace.genSzegoKernel ⟨α, hα⟩ k).diskFunction =ᶠ[𝓝 β]
      fun z : ℂ ↦ z ^ k / (1 - starRingEnd ℂ α * z) ^ (k + 1) :=
    eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hβ,
      fun z hz ↦ HardySpace.diskFunction_genSzegoKernel ⟨α, hα⟩ k (mem_ball_zero_iff.mp hz)⟩
  rw [HardySpace.inner_genSzegoKernel, hev.iteratedDeriv_eq]

/-- Action of the adjoint Toeplitz operator $T_a^*$ ($a \in H^\infty(\mathbb{T})$) on a
generalized Szegő kernel $k_{w, m}$. -/
theorem HardySpace.adjoint_toeplitz_genSzegoKernel
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra)
    (w : Metric.ball (0 : ℂ) 1) (m : ℕ) :
    ContinuousLinearMap.adjoint (toeplitz a) (HardySpace.genSzegoKernel w m) =
      ∑ i ∈ Finset.range (m + 1),
        starRingEnd ℂ (((m - i).factorial : ℂ)⁻¹ *
          iteratedDeriv (m - i) (toeplitz a (hardyBasis 0)).diskFunction w) •
          HardySpace.genSzegoKernel w i := by
  refine ext_inner_right ℂ fun f ↦ ?_
  let A : ℂ → ℂ := (toeplitz a (hardyBasis 0)).diskFunction
  have hA : ContDiffAt ℂ m A w :=
    (((toeplitz a (hardyBasis 0)).analyticOnNhd_diskFunction w w.property).contDiffAt).of_le le_top
  have hF : ContDiffAt ℂ m f.diskFunction w :=
    ((f.analyticOnNhd_diskFunction w w.property).contDiffAt).of_le le_top
  have hev : (toeplitz a f).diskFunction =ᶠ[𝓝 (w : ℂ)] fun z ↦ A z * f.diskFunction z :=
    eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds w.property,
      fun z hz ↦ diskFunction_toeplitz_apply ha f (mem_ball_zero_iff.mp hz)⟩
  rw [ContinuousLinearMap.adjoint_inner_left, HardySpace.inner_genSzegoKernel,
    hev.iteratedDeriv_eq]
  change ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (A * f.diskFunction) w = _
  rw [iteratedDeriv_mul hA hF, Finset.mul_sum, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [inner_smul_left, HardySpace.inner_genSzegoKernel, Complex.conj_conj,
    Nat.sub_sub_self him]
  have hcoef : ((m.factorial : ℂ)⁻¹) * (m.choose (m - i) : ℂ) =
      ((m - i).factorial : ℂ)⁻¹ * (i.factorial : ℂ)⁻¹ := by
    have hmul : (m - i).factorial * i.factorial * m.choose (m - i) = m.factorial := by
      calc (m - i).factorial * i.factorial * m.choose (m - i)
          = m.choose i * i.factorial * (m - i).factorial := by
            rw [Nat.choose_symm him]; ring
        _ = m.factorial := Nat.choose_mul_factorial_mul_factorial him
    have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmi0 : ((m - i).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
    have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hmulC : ((m - i).factorial : ℂ) * (i.factorial : ℂ) * (m.choose (m - i) : ℂ) =
        (m.factorial : ℂ) := by exact_mod_cast hmul
    field_simp [hm0, hmi0, hi0]
    linear_combination hmulC
  calc ((m.factorial : ℂ)⁻¹) *
        ((m.choose (m - i) : ℂ) * iteratedDeriv (m - i) A w *
          iteratedDeriv i f.diskFunction w)
      = (((m.factorial : ℂ)⁻¹) * (m.choose (m - i) : ℂ)) * iteratedDeriv (m - i) A w *
          iteratedDeriv i f.diskFunction w := by ring
    _ = (((m - i).factorial : ℂ)⁻¹ * iteratedDeriv (m - i) A w) *
          ((i.factorial : ℂ)⁻¹ * iteratedDeriv i f.diskFunction w) := by
        rw [hcoef]; ring

/-- Every finite-Blaschke model space `modelSpace σ hσ` is invariant under the adjoint Toeplitz
operator `ContinuousLinearMap.adjoint (toeplitz a)` for any $a \in H^\infty(\mathbb{T})$. -/
theorem HardySpace.adjoint_toeplitz_mem_modelSpace
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra)
    {q : ℕ} {σ : Fin q → ℂ} {hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1}
    {f : HardySpace} (hf : f ∈ modelSpace σ hσ) :
    ContinuousLinearMap.adjoint (toeplitz a) f ∈ modelSpace σ hσ := by
  rw [modelSpace_def, Submodule.mem_orthogonal] at hf ⊢
  rintro _ ⟨g, rfl⟩
  let B := blaschkeBoundaryMultiplier σ hσ
  have hB : B ∈ hardyMultiplierAlgebra := blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra σ hσ
  have hcomm : toeplitz a (toeplitz B g) = toeplitz B (toeplitz a g) := by
    change (toeplitz a ∘L toeplitz B) g = (toeplitz B ∘L toeplitz a) g
    rw [toeplitz_comp_of_analytic a B ((mem_hardyMultiplierAlgebra_iff B).mp hB),
      toeplitz_comp_of_analytic B a ((mem_hardyMultiplierAlgebra_iff a).mp ha), mul_comm a B]
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪toeplitz a (toeplitz B g), f⟫_ℂ = 0
  rw [hcomm]
  exact hf _ ⟨toeplitz a g, rfl⟩

end AdjointAndKernel

/-! ### Section 3: Cauchy Integral Representations for `HardySpace` -/

section CauchyIntegral

/-- Cauchy integral formula for derivatives of `f.diskFunction` on concentric circles
$C(0, r)$ with $\|α\| < r < 1$. -/
theorem HardySpace.iteratedDeriv_diskFunction_eq_circleIntegral (f : HardySpace)
    {α : ℂ} {r : ℝ} (hα : ‖α‖ < r) (hr : r < 1) (m : ℕ) :
    ((m.factorial : ℂ)⁻¹) * iteratedDeriv m f.diskFunction α =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(0, r), f.diskFunction z / (z - α) ^ (m + 1) := by
  have hdiff : DifferentiableOn ℂ f.diskFunction (Metric.closedBall 0 r) :=
    f.differentiableOn_diskFunction.mono (Metric.closedBall_subset_ball hr)
  have hα_ball : α ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr hα
  have hci := hdiff.circleIntegral_one_div_sub_pow_smul m hα_ball
  have hintegrand :
      (∮ z in C(0, r), (1 / (z - α) ^ (m + 1)) • f.diskFunction z) =
        ∮ z in C(0, r), f.diskFunction z / (z - α) ^ (m + 1) :=
    circleIntegral.integral_congr (lt_of_le_of_lt (norm_nonneg α) hα).le fun z _ ↦ by
      rw [smul_eq_mul, one_div, inv_mul_eq_div]
  rw [hintegrand] at hci
  rw [hci, smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hpi, Complex.I_ne_zero, hmf]

/-- Boundary interval-integral representation of `⟪HardySpace.genSzegoKernel ⟨α, hα⟩ m, f⟫_ℂ`
whenever $F : \mathbb{C} \to \mathbb{C}$ is continuous on the closed unit disc and agrees with
`f.diskFunction` on the open unit disc. -/
theorem HardySpace.inner_genSzegoKernel_eq_intervalIntegral_of_continuousOn
    {f : HardySpace} {F : ℂ → ℂ}
    (hFc : ContinuousOn F (Metric.closedBall 0 1))
    (hFeq : Set.EqOn F f.diskFunction (Metric.ball 0 1))
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (m : ℕ) :
    ⟪HardySpace.genSzegoKernel ⟨α, hα⟩ m, f⟫_ℂ =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F (Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * (m : ℂ) * θ) /
            (1 - α * Complex.exp (-Complex.I * θ)) ^ (m + 1) := by
  have hev : f.diskFunction =ᶠ[𝓝 α] F :=
    eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hα,
      fun z hz ↦ (hFeq hz).symm⟩
  rw [HardySpace.inner_genSzegoKernel, hev.iteratedDeriv_eq]
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    f.differentiableOn_diskFunction.congr hFeq
  have hF_dc : DiffContOnCl ℂ F (Metric.ball 0 1) :=
    ⟨hF_diff, by simpa only [closure_ball (0 : ℂ) one_ne_zero] using hFc⟩
  have hci := hF_dc.circleIntegral_one_div_sub_pow_smul m hα
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hleft : ((m.factorial : ℂ)⁻¹) * iteratedDeriv m F α =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, 1), (1 / (z - α) ^ (m + 1)) • F z := by
    rw [hci, smul_eq_mul]
    field_simp [hpi, Complex.I_ne_zero, hmf]
  rw [hleft, circleIntegral]
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 1) θ • ((1 / (circleMap 0 1 θ - α) ^ (m + 1)) • F (circleMap 0 1 θ)) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        F (Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * (m : ℂ) * θ) /
          (1 - α * Complex.exp (-Complex.I * θ)) ^ (m + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    let ζ : ℂ := Complex.exp (Complex.I * θ)
    have hζ_eq : circleMap 0 1 θ = ζ := by
      simp [circleMap, ζ, mul_comm]
    have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
    have hζ_inv : ζ⁻¹ = Complex.exp (-Complex.I * θ) := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hζ_neg_m : (ζ ^ m)⁻¹ = Complex.exp (-Complex.I * (m : ℂ) * θ) := by
      rw [← inv_pow, hζ_inv, ← Complex.exp_natCast_mul]
      congr 1; ring
    have hsub : ζ - α = ζ * (1 - α * Complex.exp (-Complex.I * θ)) := by
      rw [← hζ_inv]; field_simp [hζ_ne]
    rw [deriv_circleMap, hζ_eq, smul_eq_mul, smul_eq_mul, hsub, mul_pow,
      show ζ ^ (m + 1) = ζ * ζ ^ m by rw [pow_succ'], one_div, mul_inv, mul_inv]
    calc ζ * Complex.I *
          (ζ⁻¹ * (ζ ^ m)⁻¹ * ((1 - α * Complex.exp (-Complex.I * θ)) ^ (m + 1))⁻¹ * F ζ)
        = Complex.I *
            (F ζ * (ζ ^ m)⁻¹ * ((1 - α * Complex.exp (-Complex.I * θ)) ^ (m + 1))⁻¹) *
            (ζ * ζ⁻¹) := by ring
      _ = Complex.I * (F ζ * Complex.exp (-Complex.I * (m : ℂ) * θ) /
            (1 - α * Complex.exp (-Complex.I * θ)) ^ (m + 1)) := by
          rw [mul_inv_cancel₀ hζ_ne, mul_one, hζ_neg_m, div_eq_mul_inv]
  rw [hcongr, ← mul_assoc]
  congr 1
  field_simp [hpi, Complex.I_ne_zero]

end CauchyIntegral

/-! ### Section 4: Concrete Mixed-Multiplicity and Kernel Witnesses -/

section Witnesses

private lemma mem_ball_zero_and_half (i : Fin 2) :
    (![(0 : ℂ), (1 / 2 : ℂ)] i) ∈ Metric.ball (0 : ℂ) 1 := by
  fin_cases i
  · simp [Metric.mem_ball]
  · norm_num [Metric.mem_ball, dist_zero_right]

private lemma inj_zero_and_half : Function.Injective ![(0 : ℂ), (1 / 2 : ℂ)] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Mixed-multiplicity model space witness: for distinct poles $0, 1/2 \in B(0, 1)$ with
multiplicities $n = (2, 1)$, the model space has complex dimension $3$. -/
theorem finrank_modelSpace_mixed_two_one :
    Module.finrank ℂ (modelSpace (poleTuple (N := 2) ![(0 : ℂ), (1 / 2 : ℂ)] ![2, 1])
      (poleTuple_mem_ball (fun i : Fin 2 ↦ by
        fin_cases i
        · simp [Metric.mem_ball]
        · norm_num [Metric.mem_ball, dist_zero_right]) ![2, 1])) = 3 := by
  rw [finrank_modelSpace_poleTuple mem_ball_zero_and_half inj_zero_and_half ![2, 1]]
  simp [Fin.sum_univ_two]

/-- Zero-multiplicity edge-case witness: for poles $0, 1/2 \in B(0, 1)$ with multiplicities
$n = (2, 0)$, the model space has complex dimension $2$. -/
theorem finrank_modelSpace_mixed_two_zero :
    Module.finrank ℂ (modelSpace (poleTuple (N := 2) ![(0 : ℂ), (1 / 2 : ℂ)] ![2, 0])
      (poleTuple_mem_ball (fun i : Fin 2 ↦ by
        fin_cases i
        · simp [Metric.mem_ball]
        · norm_num [Metric.mem_ball, dist_zero_right]) ![2, 0])) = 2 := by
  rw [finrank_modelSpace_poleTuple mem_ball_zero_and_half inj_zero_and_half ![2, 0]]
  simp [Fin.sum_univ_two]

/-- Concrete generalized Szegő kernel pairing witness:
$\langle k_{0, 2}, k_{1/2, 0} \rangle = 1/4$. -/
theorem inner_genSzegoKernel_zero_two_half_zero :
    ⟪HardySpace.genSzegoKernel ⟨0, mem_ball_self zero_lt_one⟩ 2,
      HardySpace.genSzegoKernel
        ⟨1 / 2, by norm_num [Metric.mem_ball, dist_zero_right]⟩ 0⟫_ℂ = (1 / 4 : ℂ) := by
  rw [HardySpace.inner_genSzegoKernel_genSzegoKernel _ _ 0 2]
  have hfn : (fun z : ℂ ↦ z ^ 0 / (1 - starRingEnd ℂ (1 / 2 : ℂ) * z) ^ (0 + 1)) =
      fun z : ℂ ↦ (1 - (1 / 2 : ℂ) * z)⁻¹ := by
    funext z; simp [Complex.conj_ofNat]
  have hd1 : iteratedDeriv 1 (fun z : ℂ ↦ (1 - (1 / 2 : ℂ) * z)⁻¹) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ (1 / 2 : ℂ) * ((1 - (1 / 2 : ℂ) * z) ^ 2)⁻¹ := by
    refine eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun z hz ↦ ?_
    have hne : 1 - (1 / 2 : ℂ) * z ≠ 0 := by
      have h := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (mem_ball_zero_and_half 1)
      simpa [Complex.conj_ofNat] using h
    rw [iteratedDeriv_one]
    have hlin : HasDerivAt (fun u : ℂ ↦ 1 - (1 / 2 : ℂ) * u) (-(1 / 2 : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (1 / 2 : ℂ)).const_sub 1
    exact ((hlin.inv hne).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 (fun z : ℂ ↦ (1 - (1 / 2 : ℂ) * z)⁻¹) 0 = (1 / 2 : ℂ) := by
    rw [iteratedDeriv_succ, hd1.deriv_eq]
    have hlin : HasDerivAt (fun u : ℂ ↦ 1 - (1 / 2 : ℂ) * u) (-(1 / 2 : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (1 / 2 : ℂ)).const_sub 1
    have hsq : HasDerivAt (fun u : ℂ ↦ (1 - (1 / 2 : ℂ) * u) ^ 2) (-1 : ℂ) 0 := by
      simpa using (hlin.fun_pow 2).congr_deriv (by ring)
    have hinv := (hsq.fun_inv (by norm_num)).const_mul (1 / 2 : ℂ)
    rw [hinv.deriv]; norm_num
  rw [hfn, hd2]; norm_num [Nat.factorial]

/-- Concrete adjoint-Toeplitz coherence witness: applying `adjoint_toeplitz_genSzegoKernel` to
the forward shift symbol $z$ at $w = 1/2$ and $m = 1$ recovers
$S^* k_{1/2, 1} = k_{1/2, 0} + \frac{1}{2} k_{1/2, 1}$. -/
theorem adjoint_toeplitz_fourierLp_one_genSzegoKernel_half_one :
    ContinuousLinearMap.adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1))
        (HardySpace.genSzegoKernel
          ⟨1 / 2, by norm_num [Metric.mem_ball, dist_zero_right]⟩ 1) =
      HardySpace.genSzegoKernel
          ⟨1 / 2, by norm_num [Metric.mem_ball, dist_zero_right]⟩ 0 +
        (1 / 2 : ℂ) • HardySpace.genSzegoKernel
          ⟨1 / 2, by norm_num [Metric.mem_ball, dist_zero_right]⟩ 1 := by
  have ha : AddCircle.fourierLp (T := 1) ∞ 1 ∈ hardyMultiplierAlgebra :=
    (fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one
  rw [HardySpace.adjoint_toeplitz_genSzegoKernel ha
    ⟨1 / 2, by norm_num [Metric.mem_ball, dist_zero_right]⟩ 1,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hev : (toeplitz (AddCircle.fourierLp (T :=
      1) ∞ 1) (hardyBasis 0)).diskFunction =ᶠ[𝓝 (1 / 2 : ℂ)]
      id :=
    eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1,
      isOpen_ball.mem_nhds (mem_ball_zero_and_half 1), fun z _ ↦ by
        rw [toeplitz_fourierLp_one_hardyBasis, HardySpace.diskFunction_hardyBasis, pow_one, id]⟩
  simp only [Nat.sub_zero, Nat.sub_self, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_mul, iteratedDeriv_zero, hev.deriv_eq, iteratedDeriv_one]
  rw [hev.eq_of_nhds, id_eq, deriv_id, map_one, one_smul, map_div₀, map_one, Complex.conj_ofNat]

/-- Concrete interval-integral reproducing witness: pairing `genSzegoKernel ⟨0, _⟩ 1` with
`hardyBasis 1` via `inner_genSzegoKernel_eq_intervalIntegral_of_continuousOn` evaluates to `1`. -/
theorem inner_genSzegoKernel_zero_one_hardyBasis_one_via_integral :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * (1 : ℂ) * θ) /
            (1 - 0 * Complex.exp (-Complex.I * θ)) ^ (1 + 1) = 1 := by
  have h := HardySpace.inner_genSzegoKernel_eq_intervalIntegral_of_continuousOn
    (f := hardyBasis 1) (F := id) continuousOn_id
    (fun z _ ↦ by rw [id_eq, HardySpace.diskFunction_hardyBasis, pow_one])
    (mem_ball_self zero_lt_one) 1
  have hinner :
      ⟪HardySpace.genSzegoKernel ⟨0, mem_ball_self zero_lt_one⟩ 1, hardyBasis 1⟫_ℂ = 1 := by
    rw [HardySpace.inner_genSzegoKernel]
    have hfn : (hardyBasis 1).diskFunction = id := by
      ext z; rw [HardySpace.diskFunction_hardyBasis, pow_one, id_eq]
    rw [hfn, iteratedDeriv_one, deriv_id]; norm_num [Nat.factorial]
  simpa [id_eq] using h.symm.trans hinner

end Witnesses

end TauCeti
