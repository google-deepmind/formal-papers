/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Homogeneous Systems, Signed-Power Graph Identities, and Finite-Time Lyapunov Stability

Foundational analytical and graph-combinatorial tools for finite-time stability of nonlinear and
homogeneous dynamical systems:

1. **Odd-rational signed powers (`ODE.signedPow_natOdd_div_natOdd`)**: rational root identity
   `(ODE.signedPow ((q : ℝ) / p) x) ^ p = x ^ q` for positive odd integers `p` and `q`,
   extending `ODE.signedPow` from `PaperLib.Analysis.PlanarHamiltonian.Basic`.
2. **Symmetric graph-Laplacian signed-power identities and connected walk bounds**:
   `Finset.sum_symm_mul_signedPow_sub`, `Finset.sum_symm_self_mul_signedPow_sub`,
   `Finset.sum_symm_signedPow_sub_eq_zero`, and
   `SimpleGraph.Connected.sum_sq_le_card_mul_sum_adj_sq`.
3. **Standard-dilation homogeneity and finite-time Lyapunov decay**:
   `ODE.IsHomogeneousFun`, `ODE.IsHomogeneousVectorField`, trajectory rescaling, and the
   finite-time Lyapunov sublevel and settling-time estimate `ODE.finiteTime_lyapunov_decay`.
4. **Bhat--Bernstein homogeneous finite-time stability theorem**:
   `ODE.not_exists_finiteTime_zero_of_isHomogeneousVectorField_nonneg` (necessity of negative
   homogeneity degree $q < 0$) and `ODE.exists_finiteTime_zero_of_isHomogeneousVectorField_neg`
   (finite-time convergence with homogeneous settling-time bound $C \|x_0\|^{-q}$ from
   asymptotic stability and $q < 0$).
5. **Active and sharpness witnesses**: explicit scalar finite-time signed square-root witness and
   exponential non-finite-time sharpness witness at homogeneity degree $q = 0$.

## Main declarations

* `ODE.signedPow_natOdd_div_natOdd`.
* `Finset.sum_symm_mul_signedPow_sub`, `Finset.sum_symm_self_mul_signedPow_sub`,
  `Finset.sum_symm_signedPow_sub_eq_zero`,
  `SimpleGraph.Connected.sum_sq_le_card_mul_sum_adj_sq`.
* `ODE.IsHomogeneousFun`, `ODE.isHomogeneousFun_def`, `ODE.isHomogeneousFun_iff`,
  `ODE.IsHomogeneousVectorField`, `ODE.isHomogeneousVectorField_def`,
  `ODE.isHomogeneousVectorField_iff`, `ODE.IsHomogeneousVectorField.hasDerivAt_smul_comp`,
  `ODE.finiteTime_lyapunov_decay`.
* `ODE.not_exists_finiteTime_zero_of_isHomogeneousVectorField_nonneg`,
  `ODE.exists_finiteTime_zero_of_isHomogeneousVectorField_neg`.
* `ODE.signedPow_neg_sqrt_finiteTime_witness`, `ODE.linear_not_finiteTime_sharpness_witness`.

## References

* Liang Zhang, *Finite-time enclosing control for multiple moving targets: a continuous
  estimator approach*, arXiv:2202.00347 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### 1. Odd-Rational Signed Power Identity -/

namespace ODE

/-- For positive odd integers `p` and `q`, `(ODE.signedPow ((q : ℝ) / p) x) ^ p = x ^ q`. -/
theorem signedPow_natOdd_div_natOdd (x : ℝ) {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hp0 : 0 < p) (hq0 : 0 < q) :
    (signedPow ((q : ℝ) / p) x) ^ p = x ^ q := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedPow_of_neg hx, hp.neg_pow, ← Real.rpow_natCast ((-x) ^ ((q : ℝ) / p)) p,
      ← Real.rpow_mul (neg_nonneg.mpr hx.le), div_mul_cancel₀ _ hp_pos.ne', Real.rpow_natCast,
      hq.neg_pow, neg_neg]
  · simp [hp0.ne', hq0.ne']
  · rw [signedPow_of_pos hx, ← Real.rpow_natCast (x ^ ((q : ℝ) / p)) p,
      ← Real.rpow_mul hx.le, div_mul_cancel₀ _ hp_pos.ne', Real.rpow_natCast]

end ODE

/-! ### 2. Symmetric Graph-Laplacian Signed-Power Identities and Walk Bounds -/

namespace Finset

/-- Symmetrization identity for weighted double sums with odd-signed difference powers:
for symmetric `a i j = a j i`,
`∑ i ∈ s, ∑ j ∈ s, a i j * c i * ODE.signedPow α (b i - b j)` equals
`(1 / 2) * ∑ i ∈ s, ∑ j ∈ s, a i j * (c i - c j) * ODE.signedPow α (b i - b j)`. -/
theorem sum_symm_mul_signedPow_sub {ι : Type*} (s : Finset ι) (a : ι → ι → ℝ)
    (ha : ∀ i ∈ s, ∀ j ∈ s, a i j = a j i) (b c : ι → ℝ) (α : ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, a i j * c i * ODE.signedPow α (b i - b j) =
      (1 / 2) * ∑ i ∈ s, ∑ j ∈ s, a i j * (c i - c j) * ODE.signedPow α (b i - b j) := by
  have hswap : ∑ i ∈ s, ∑ j ∈ s, a i j * c i * ODE.signedPow α (b i - b j) =
      -(∑ i ∈ s, ∑ j ∈ s, a i j * c j * ODE.signedPow α (b i - b j)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hneg : b j - b i = -(b i - b j) := by ring
    rw [ha i hi j hj, hneg, ODE.signedPow_neg]
    ring
  have hsplit : ∑ i ∈ s, ∑ j ∈ s, a i j * (c i - c j) * ODE.signedPow α (b i - b j) =
      (∑ i ∈ s, ∑ j ∈ s, a i j * c i * ODE.signedPow α (b i - b j)) -
      (∑ i ∈ s, ∑ j ∈ s, a i j * c j * ODE.signedPow α (b i - b j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Self-weighted symmetrization identity:
`∑ i ∈ s, ∑ j ∈ s, a i j * b i * ODE.signedPow α (b i - b j)` equals
`(1 / 2) * ∑ i ∈ s, ∑ j ∈ s, a i j * |b i - b j| ^ (1 + α)` for symmetric `a` and `α ≠ -1`. -/
theorem sum_symm_self_mul_signedPow_sub {ι : Type*} (s : Finset ι) (a : ι → ι → ℝ)
    (ha : ∀ i ∈ s, ∀ j ∈ s, a i j = a j i) (b : ι → ℝ) {α : ℝ} (hα : α ≠ -1) :
    ∑ i ∈ s, ∑ j ∈ s, a i j * b i * ODE.signedPow α (b i - b j) =
      (1 / 2) * ∑ i ∈ s, ∑ j ∈ s, a i j * |b i - b j| ^ (1 + α) := by
  rw [sum_symm_mul_signedPow_sub s a ha b b α]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, ODE.mul_signedPow_eq_abs_rpow hα, add_comm α 1]

/-- Skew-symmetry cancellation: for symmetric `a`,
`∑ i ∈ s, ∑ j ∈ s, a i j * ODE.signedPow α (b i - b j) = 0`. -/
theorem sum_symm_signedPow_sub_eq_zero {ι : Type*} (s : Finset ι) (a : ι → ι → ℝ)
    (ha : ∀ i ∈ s, ∀ j ∈ s, a i j = a j i) (b : ι → ℝ) (α : ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, a i j * ODE.signedPow α (b i - b j) = 0 := by
  have h1 := sum_symm_mul_signedPow_sub s a ha b (fun _ ↦ 1) α
  simpa using h1

end Finset

namespace SimpleGraph

private lemma norm_sub_sq_le_walk_length_mul_sum_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {E : Type*} [SeminormedAddCommGroup E]
    (x : V → E) {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    ‖x u - x v‖ ^ 2 ≤ (p.length : ℝ) ^ 2 *
      ∑ i : V, ∑ j : V, if G.Adj i j then ‖x i - x j‖ ^ 2 else 0 := by
  let S : ℝ := ∑ i : V, ∑ j : V, if G.Adj i j then ‖x i - x j‖ ^ 2 else 0
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> positivity
  have h_aux : ∀ {a b : V} (q : G.Walk a b),
      q.IsPath → ‖x a - x b‖ ≤ (q.length : ℝ) * Real.sqrt S := by
    intro a b q hq
    induction q with
    | nil => simp
    | @cons a c b hadj q' ih =>
      have hq' : q'.IsPath := hq.of_cons
      have h_step_sq : ‖x a - x c‖ ^ 2 ≤ S := by
        have h_inner : ‖x a - x c‖ ^ 2 ≤ ∑ j : V, if G.Adj a j then ‖x a - x j‖ ^ 2 else 0 := by
          have hmem : c ∈ Finset.univ := Finset.mem_univ c
          have hle := Finset.single_le_sum
            (f := fun j : V ↦ if G.Adj a j then ‖x a - x j‖ ^ 2 else 0)
            (fun j _ ↦ by split_ifs <;> positivity) hmem
          simpa [hadj] using hle
        exact h_inner.trans (Finset.single_le_sum
          (f := fun i : V ↦ ∑ j : V, if G.Adj i j then ‖x i - x j‖ ^ 2 else 0)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ a))
      have h_step : ‖x a - x c‖ ≤ Real.sqrt S := Real.le_sqrt_of_sq_le h_step_sq
      calc ‖x a - x b‖ = ‖(x a - x c) + (x c - x b)‖ := by congr 1; abel
        _ ≤ ‖x a - x c‖ + ‖x c - x b‖ := norm_add_le _ _
        _ ≤ Real.sqrt S + (q'.length : ℝ) * Real.sqrt S := add_le_add h_step (ih hq')
        _ = ((q'.cons hadj).length : ℝ) * Real.sqrt S := by
          simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
          ring
  have hlin := h_aux p hp
  calc ‖x u - x v‖ ^ 2 ≤ ((p.length : ℝ) * Real.sqrt S) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlin 2
    _ = (p.length : ℝ) ^ 2 * (Real.sqrt S) ^ 2 := by ring
    _ = (p.length : ℝ) ^ 2 * S := by rw [Real.sq_sqrt hS_nonneg]

/-- On any finite connected simple graph `G` with `n = Fintype.card V` vertices, the all-pairs
squared discrepancy is bounded by `n ^ 4` times the edge-summed squared discrepancy. -/
theorem Connected.sum_sq_le_card_mul_sum_adj_sq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {E : Type*} [SeminormedAddCommGroup E] (x : V → E) :
    ∑ i : V, ∑ j : V, ‖x i - x j‖ ^ 2 ≤
      (Fintype.card V : ℝ) ^ 4 * ∑ i : V, ∑ j : V, if G.Adj i j then ‖x i - x j‖ ^ 2 else 0 := by
  classical
  let S : ℝ := ∑ i : V, ∑ j : V, if G.Adj i j then ‖x i - x j‖ ^ 2 else 0
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> positivity
  have h_pair : ∀ i j : V, ‖x i - x j‖ ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 * S := by
    intro i j
    obtain ⟨w⟩ := hG i j
    let p := w.toPath
    have hlen : p.val.length ≤ Fintype.card V := p.property.length_lt.le
    calc ‖x i - x j‖ ^ 2 ≤ (p.val.length : ℝ) ^ 2 * S :=
          norm_sub_sq_le_walk_length_mul_sum_adj x p.val p.property
      _ ≤ (Fintype.card V : ℝ) ^ 2 * S :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hlen) 2) hS_nonneg
  calc ∑ i : V, ∑ j : V, ‖x i - x j‖ ^ 2
      ≤ ∑ _i : V, ∑ _j : V, (Fintype.card V : ℝ) ^ 2 * S :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h_pair i j
    _ = (Fintype.card V : ℝ) ^ 4 * S := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end SimpleGraph

/-! ### 3. Standard-Dilation Homogeneity and Finite-Time Lyapunov Decay -/

namespace ODE

section Homogeneity

/-- Homogeneity of a scalar function `V : E → ℝ` of degree `l` with respect to the standard
dilation `x ↦ c • x` (`c > 0`): `V (c • x) = c ^ l * V x`. -/
@[expose] def IsHomogeneousFun {E : Type*} [SMul ℝ E] (l : ℝ) (V : E → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ x : E, V (c • x) = c ^ l * V x

/-- Explicit defining formula for `ODE.IsHomogeneousFun`. -/
theorem isHomogeneousFun_def {E : Type*} [SMul ℝ E] (l : ℝ) (V : E → ℝ) :
    IsHomogeneousFun l V = (∀ c : ℝ, 0 < c → ∀ x : E, V (c • x) = c ^ l * V x) := rfl

@[simp, grind =]
theorem isHomogeneousFun_iff {E : Type*} [SMul ℝ E] {l : ℝ} {V : E → ℝ} :
    IsHomogeneousFun l V ↔ ∀ c : ℝ, 0 < c → ∀ x : E, V (c • x) = c ^ l * V x := Iff.rfl

/-- Homogeneity of a vector field `f : E → E` of degree `q` with respect to the standard
dilation `x ↦ c • x` (`c > 0`): `f (c • x) = c ^ (q + 1) • f x`. -/
@[expose] def IsHomogeneousVectorField {E : Type*} [SMul ℝ E] (q : ℝ) (f : E → E) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ x : E, f (c • x) = c ^ (q + 1) • f x

/-- Explicit defining formula for `ODE.IsHomogeneousVectorField`. -/
theorem isHomogeneousVectorField_def {E : Type*} [SMul ℝ E] (q : ℝ) (f : E → E) :
    IsHomogeneousVectorField q f =
      (∀ c : ℝ, 0 < c → ∀ x : E, f (c • x) = c ^ (q + 1) • f x) := rfl

@[simp, grind =]
theorem isHomogeneousVectorField_iff {E : Type*} [SMul ℝ E] {q : ℝ} {f : E → E} :
    IsHomogeneousVectorField q f ↔
      ∀ c : ℝ, 0 < c → ∀ x : E, f (c • x) = c ^ (q + 1) • f x := Iff.rfl

/-- Trajectory rescaling symmetry for a standard-dilation homogeneous vector field of degree `q`:
if `x` solves `x'(t) = f (x t)` for `t ≥ t₀`, then for any `c > 0`,
`τ ↦ c • x (t₀ + c ^ q * τ)` solves `y'(τ) = f (y τ)` for `τ ≥ 0`. -/
theorem IsHomogeneousVectorField.hasDerivAt_smul_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ} {f : E → E} (hf : IsHomogeneousVectorField q f)
    {x : ℝ → E} {t₀ : ℝ} (hx : ∀ t ≥ t₀, HasDerivAt x (f (x t)) t) {c : ℝ} (hc : 0 < c) :
    ∀ τ ≥ 0, HasDerivAt (fun s ↦ c • x (t₀ + c ^ q * s)) (f (c • x (t₀ + c ^ q * τ))) τ := by
  intro τ hτ
  have hcq_nonneg : 0 ≤ c ^ q := Real.rpow_nonneg hc.le q
  have ht_ge : t₀ ≤ t₀ + c ^ q * τ := le_add_of_nonneg_right (mul_nonneg hcq_nonneg hτ)
  have hinner : HasDerivAt (fun s : ℝ ↦ t₀ + c ^ q * s) (c ^ q) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (c ^ q)).const_add t₀
  have hcomp : HasDerivAt (fun s : ℝ ↦ x (t₀ + c ^ q * s)) (c ^ q • f (x (t₀ + c ^ q * τ))) τ := by
    simpa [Function.comp_def] using (hx (t₀ + c ^ q * τ) ht_ge).scomp τ hinner
  refine (hcomp.const_smul c).congr_deriv ?_
  rw [hf c hc, smul_smul, Real.rpow_add_one hc.ne', mul_comm]

end Homogeneity

section FiniteTimeLyapunov

/-- **Finite-time Lyapunov stability and sublevel entrance theorem**:
if `v : ℝ → ℝ` is continuous and nonnegative on `[0, ∞)` and satisfies
`v'(t) ≤ -c * (v t) ^ α` whenever `t > 0` and `v t > 0` (`c > 0`, `0 < α < 1`), then:
1. `v t = 0` for all `t ≥ (v 0) ^ (1 - α) / (c * (1 - α))`, and
2. for every `0 < γ < v 0`, `v t < γ` for all `t > ((v 0) ^ (1 - α) - γ ^ (1 - α)) / (c * (1 - α))`.
-/
theorem finiteTime_lyapunov_decay {v v' : ℝ → ℝ} {c α : ℝ} (hc : 0 < c) (hα₀ : 0 < α)
    (hα₁ : α < 1) (hv_cont : ContinuousOn v (Ici 0)) (hv_nonneg : ∀ t ≥ 0, 0 ≤ v t)
    (hv_deriv : ∀ t > 0, 0 < v t → HasDerivAt v (v' t) t ∧ v' t ≤ -c * v t ^ α) :
    (∀ t ≥ v 0 ^ (1 - α) / (c * (1 - α)), v t = 0) ∧
      ∀ γ : ℝ, 0 < γ → γ < v 0 →
        ∀ t > (v 0 ^ (1 - α) - γ ^ (1 - α)) / (c * (1 - α)), v t < γ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hc1α : 0 < c * (1 - α) := mul_pos hc h1α
  let w : ℝ → ℝ := fun t ↦ v t ^ (1 - α) + c * (1 - α) * t
  have hw_cont : ContinuousOn w (Ici 0) :=
    (hv_cont.rpow_const fun _ _ ↦ Or.inr h1α.le).add (Continuous.continuousOn (by fun_prop))
  have hw_deriv_pos : ∀ t > 0, 0 < v t → ∃ dw : ℝ, HasDerivAt w dw t ∧ dw ≤ 0 := by
    intro t ht hvt
    obtain ⟨hvd, hvle⟩ := hv_deriv t ht hvt
    have hrp : HasDerivAt (fun s ↦ v s ^ (1 - α))
        (v' t * (1 - α) * v t ^ ((1 - α) - 1)) t :=
      hvd.rpow_const (Or.inl hvt.ne')
    have hlin_t : HasDerivAt (fun s : ℝ ↦ c * (1 - α) * s) (c * (1 - α)) t := by
      simpa using (hasDerivAt_id t).const_mul (c * (1 - α))
    refine ⟨v' t * (1 - α) * v t ^ ((1 - α) - 1) + c * (1 - α), hrp.add hlin_t, ?_⟩
    have hmul : v' t * (1 - α) * v t ^ ((1 - α) - 1) ≤
        (-c * v t ^ α) * (1 - α) * v t ^ ((1 - α) - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvle h1α.le)
        (Real.rpow_nonneg hvt.le _)
    have hpow_cancel : v t ^ α * v t ^ ((1 - α) - 1) = 1 := by
      rw [← Real.rpow_add hvt]
      have hexp : α + ((1 - α) - 1) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hsimp : (-c * v t ^ α) * (1 - α) * v t ^ ((1 - α) - 1) = -(c * (1 - α)) := by
      calc (-c * v t ^ α) * (1 - α) * v t ^ ((1 - α) - 1)
          = -(c * (1 - α)) * (v t ^ α * v t ^ ((1 - α) - 1)) := by ring
        _ = -(c * (1 - α)) := by rw [hpow_cancel, mul_one]
    linarith
  have hw_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → (∀ t ∈ Ioo a b, 0 < v t) → w b ≤ w a := by
    intro a b ha hab hv_pos
    have hanti : AntitoneOn w (Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
        (hw_cont.mono fun _ hr ↦ ha.trans hr.1) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        obtain ⟨dw, hdw, _⟩ := hw_deriv_pos t (ha.trans_lt ht.1) (hv_pos t ht)
        exact hdw.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        obtain ⟨dw, hdw, hdw0⟩ := hw_deriv_pos t (ha.trans_lt ht.1) (hv_pos t ht)
        rwa [hdw.deriv]
    exact hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hv_anti : AntitoneOn v (Ici 0) := by
    intro a ha b hb hab
    by_contra hnot
    have hlt : v a < v b := not_le.mp hnot
    let Z : Set ℝ := {s ∈ Icc a b | v s ≤ v a}
    have hZ_closed : IsClosed Z :=
      (hv_cont.mono fun r (hr : r ∈ Icc a b) ↦ ha.trans hr.1).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hmem : sSup Z ∈ Z :=
      hZ_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, le_rfl⟩ ⟨b, fun _ h ↦ h.1.2⟩
    have hs_lt : sSup Z < b := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
    have hgt : ∀ s ∈ Ioc (sSup Z) b, v a < v s := fun s hs ↦ by
      by_contra hle
      exact (not_le_of_gt hs.1)
        (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
    have hge_va : v a ≤ v (sSup Z) := by
      have hc_at : ContinuousWithinAt v (Ioc (sSup Z) b) (sSup Z) :=
        (hv_cont (sSup Z) (ha.trans hmem.1.1)).mono fun s hs ↦
          ha.trans (hmem.1.1.trans hs.1.le)
      have hne : (𝓝[Ioc (sSup Z) b] (sSup Z)).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hs_lt]; infer_instance
      exact ge_of_tendsto hc_at (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s hs).le)
    have hvs_eq : v (sSup Z) = v a := le_antisymm hmem.2 hge_va
    have hpos_Ioo : ∀ s ∈ Ioo (sSup Z) b, 0 < v s := fun s hs ↦
      (hv_nonneg a ha).trans_lt (hgt s ⟨hs.1, hs.2.le⟩)
    have hwb := hw_mono (ha.trans hmem.1.1) hs_lt.le hpos_Ioo
    dsimp only [w] at hwb
    rw [hvs_eq] at hwb
    have hrp_lt : v a ^ (1 - α) < v b ^ (1 - α) :=
      Real.rpow_lt_rpow (hv_nonneg a ha) hlt h1α
    nlinarith
  let Tstar : ℝ := v 0 ^ (1 - α) / (c * (1 - α))
  have hTstar_nonneg : 0 ≤ Tstar :=
    div_nonneg (Real.rpow_nonneg (hv_nonneg 0 le_rfl) _) hc1α.le
  have hv_Tstar : v Tstar = 0 := by
    by_contra hne
    have hpos_T : 0 < v Tstar := lt_of_le_of_ne (hv_nonneg Tstar hTstar_nonneg) (Ne.symm hne)
    have hpos_Ioo : ∀ t ∈ Ioo (0 : ℝ) Tstar, 0 < v t := fun t ht ↦
      hpos_T.trans_le (hv_anti ht.1.le hTstar_nonneg ht.2.le)
    have hw_le := hw_mono le_rfl hTstar_nonneg hpos_Ioo
    dsimp only [w, Tstar] at hw_le
    have hcancel : c * (1 - α) * (v 0 ^ (1 - α) / (c * (1 - α))) = v 0 ^ (1 - α) :=
      mul_div_cancel₀ _ hc1α.ne'
    linarith [Real.rpow_pos_of_pos hpos_T (1 - α)]
  have h_zero_part : ∀ t ≥ Tstar, v t = 0 := fun t ht ↦
    le_antisymm (hv_Tstar ▸ hv_anti hTstar_nonneg (hTstar_nonneg.trans ht) ht)
      (hv_nonneg t (hTstar_nonneg.trans ht))
  refine ⟨h_zero_part, fun γ hγ_pos hγlt t ht ↦ ?_⟩
  by_contra hge
  have hvt_ge : γ ≤ v t := not_lt.mp hge
  have ht_nonneg : 0 ≤ t := by
    have hnum_pos : 0 < v 0 ^ (1 - α) - γ ^ (1 - α) :=
      sub_pos.mpr (Real.rpow_lt_rpow hγ_pos.le hγlt h1α)
    exact ((div_pos hnum_pos hc1α).trans ht).le
  have hpos_Ioo : ∀ s ∈ Ioo (0 : ℝ) t, 0 < v s := fun s hs ↦
    (hγ_pos.trans_le hvt_ge).trans_le (hv_anti hs.1.le ht_nonneg hs.2.le)
  have hw_le := hw_mono le_rfl ht_nonneg hpos_Ioo
  dsimp only [w] at hw_le
  have hγ_rpow : γ ^ (1 - α) ≤ v t ^ (1 - α) := Real.rpow_le_rpow hγ_pos.le hvt_ge h1α.le
  have hmul_gt : v 0 ^ (1 - α) - γ ^ (1 - α) < c * (1 - α) * t := by
    have h := (div_lt_iff₀ hc1α).mp ht
    linarith
  linarith

end FiniteTimeLyapunov

/-! ### 4. Bhat--Bernstein Homogeneous Finite-Time Stability Theorem -/

section BhatBernstein

/-- **Necessity of negative homogeneity degree (`q < 0`)**: if `f : E → E` is continuous and
homogeneous of degree `q ≥ 0` with respect to the standard dilation on a proper real normed space
`E`, then `f` is locally Lipschitz at `0` and no trajectory starting at `x 0 ≠ 0` can reach `0`
in finite time. -/
theorem not_exists_finiteTime_zero_of_isHomogeneousVectorField_nonneg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {q : ℝ} {f : E → E}
    (hf_hom : IsHomogeneousVectorField q f) (hf_cont : Continuous f) (hq : 0 ≤ q)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t > 0, HasDerivAt x (f (x t)) t) (hx₀ : x 0 ≠ 0) :
    ∀ t ≥ 0, x t ≠ 0 := by
  have hcomp_bdd : BddAbove ((fun z : E ↦ ‖f z‖) '' Metric.closedBall (0 : E) 1) :=
    ((isCompact_closedBall (0 : E) 1).image (continuous_norm.comp hf_cont)).bddAbove
  let M : ℝ := max (sSup ((fun z : E ↦ ‖f z‖) '' Metric.closedBall (0 : E) 1)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_bound_unit : ∀ z : E, ‖z‖ = 1 → ‖f z‖ ≤ M := fun z hz ↦
    (le_csSup hcomp_bdd ⟨z, by simp [hz], rfl⟩).trans (le_max_left _ _)
  have hf_zero : f (0 : E) = 0 := by
    have h2 : f (0 : E) = (2 : ℝ) ^ (q + 1) • f (0 : E) := by
      simpa [smul_zero] using hf_hom 2 (by norm_num) 0
    have hsub : ((2 : ℝ) ^ (q + 1) - 1) • f (0 : E) = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (q + 1) := Real.one_lt_rpow (by norm_num) (by linarith)
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgt.ne')
  have hf_lip0 : ∀ z : E, ‖z‖ ≤ 1 → ‖f z‖ ≤ M * ‖z‖ := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0, hf_zero]
    · have hnr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hunit : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnr.le), inv_mul_cancel₀ hnr.ne']
      have hdecomp : z = ‖z‖ • (‖z‖⁻¹ • z) := by
        rw [smul_smul, mul_inv_cancel₀ hnr.ne', one_smul]
      calc ‖f z‖ = ‖f (‖z‖ • (‖z‖⁻¹ • z))‖ := by rw [← hdecomp]
        _ = ‖‖z‖ ^ (q + 1) • f (‖z‖⁻¹ • z)‖ := by rw [hf_hom ‖z‖ hnr]
        _ = ‖z‖ ^ (q + 1) * ‖f (‖z‖⁻¹ • z)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hnr.le _)]
        _ ≤ ‖z‖ ^ (q + 1) * M :=
            mul_le_mul_of_nonneg_left (hf_bound_unit _ hunit) (Real.rpow_nonneg hnr.le _)
        _ ≤ ‖z‖ ^ (1 : ℝ) * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM_pos.le
            exact Real.rpow_le_rpow_of_exponent_ge hnr hz (by linarith)
        _ = M * ‖z‖ := by rw [Real.rpow_one, mul_comm]
  intro t ht hxt
  let Z : Set ℝ := {s ∈ Icc (0 : ℝ) t | x s = 0}
  have hZ_closed : IsClosed Z :=
    (hx_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let tstar : ℝ := sInf Z
  have hmem : tstar ∈ Z := hZ_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hxt⟩ ⟨0, fun _ h ↦ h.1.1⟩
  have htstar_pos : 0 < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ hx₀ (h ▸ hmem.2))
  have hcont0 : ContinuousWithinAt x (Icc 0 tstar) tstar :=
    (hx_cont tstar hmem.1.1).mono fun _ h ↦ h.1
  have hlim0 : Tendsto x (𝓝[Icc 0 tstar] tstar) (𝓝 0) := hmem.2 ▸ hcont0
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 1 zero_lt_one
  let a : ℝ := max (tstar - δ / 2) (tstar / 2)
  have ha_lt : a < tstar := max_lt (by linarith) (by linarith)
  have ha_pos : 0 < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have ha_ne : x a ≠ 0 := fun hxa ↦
    (not_le_of_gt ha_lt)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨ha_pos.le, ha_lt.le.trans hmem.1.2⟩, hxa⟩)
  have h_in_ball : ∀ s ∈ Icc a tstar, ‖x s‖ ≤ 1 := by
    intro s hs
    have hs_mem : s ∈ Icc (0 : ℝ) tstar := ⟨ha_pos.le.trans hs.1, hs.2⟩
    have hdist : dist s tstar < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
      have hge : tstar - δ / 2 ≤ s := (le_max_left _ _).trans hs.1
      linarith
    have hx_dist := hδ_lt hs_mem hdist
    rw [dist_zero_right] at hx_dist
    exact hx_dist.le
  let w : ℝ → E := fun τ ↦ x (-τ)
  have hsub_neg : ∀ τ ∈ Icc (-tstar) (-a), -τ ∈ Icc a tstar := fun τ hτ ↦
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hw_cont : ContinuousOn w (Icc (-tstar) (-a)) :=
    hx_cont.comp continuous_neg.continuousOn fun τ hτ ↦ ha_pos.le.trans (hsub_neg τ hτ).1
  have hw_deriv : ∀ τ ∈ Ico (-tstar) (-a), HasDerivAt w (-f (w τ)) τ := by
    intro τ hτ
    have hτ_pos : 0 < -τ := lt_of_lt_of_le ha_pos (hsub_neg τ (Ico_subset_Icc_self hτ)).1
    have hc := (hx_deriv (-τ) hτ_pos).scomp τ (hasDerivAt_neg τ)
    simpa [w, Function.comp_def] using hc
  have hint_le : ∀ s ∈ Icc (-tstar) (-a), ‖w s‖ ≤ 0 + ∫ τ in (-tstar)..s, M * ‖w τ‖ := by
    intro s hs
    have hsub_s : Icc (-tstar) s ⊆ Icc (-tstar) (-a) := Icc_subset_Icc_right hs.2
    have h_ftc : w s - w (-tstar) = ∫ τ in (-tstar)..s, -f (w τ) := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hw_cont.mono hsub_s) (fun τ hτ ↦ hw_deriv τ ⟨hτ.1.le, hτ.2.trans_le hs.2⟩) ?_).symm
      exact ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hs.1]
        exact continuous_neg.comp_continuousOn (hf_cont.comp_continuousOn (hw_cont.mono hsub_s)))
    have hw0 : w (-tstar) = 0 := by simp [w, hmem.2]
    rw [hw0, sub_zero] at h_ftc
    rw [h_ftc, zero_add]
    calc ‖∫ τ in (-tstar)..s, -f (w τ)‖
        ≤ ∫ τ in (-tstar)..s, ‖-f (w τ)‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ τ in (-tstar)..s, M * ‖w τ‖ := by
          refine intervalIntegral.integral_mono_on hs.1
            (ContinuousOn.intervalIntegrable (by
              rw [uIcc_of_le hs.1]
              exact (continuous_neg.comp_continuousOn
                (hf_cont.comp_continuousOn (hw_cont.mono hsub_s))).norm))
            (ContinuousOn.intervalIntegrable (by
              rw [uIcc_of_le hs.1]
              exact continuousOn_const.mul (hw_cont.mono hsub_s).norm)) fun τ hτ ↦ ?_
          rw [norm_neg]
          exact hf_lip0 (w τ) (h_in_ball (-τ) (hsub_neg τ (hsub_s hτ)))
  have hgron := TauCeti.le_mul_exp_integral_of_le_add_integral_mul
    (u := fun s ↦ ‖w s‖) (β := fun _ ↦ M) (a := -tstar) (b := -a) (α := 0) (t := -a)
    continuousOn_const.integrableOn_Icc (Eventually.of_forall fun _ ↦ hM_pos.le)
    (continuousOn_const.mul hw_cont.norm).integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hint_le))
    (right_mem_Icc.mpr (neg_le_neg ha_lt.le))
    (hint_le (-a) (right_mem_Icc.mpr (neg_le_neg ha_lt.le)))
  simp only [zero_mul, norm_le_zero_iff, w, neg_neg] at hgron
  exact ha_ne hgron

private lemma exists_subseq_tendstoUniformlyOn_Icc_of_lipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (x : ℕ → ℝ → E) (hx_cont : ∀ k, ContinuousOn (x k) (Ici 0))
    (hx_ball : ∀ k, ∀ t ≥ 0, ‖x k t‖ ≤ 1)
    {M : ℝ} (hM : 0 < M) (hx_lip : ∀ k, ∀ s ≥ 0, ∀ t ≥ 0, ‖x k s - x k t‖ ≤ M * |s - t|)
    {T : ℝ} (hT : 0 ≤ T) (ψ : ℕ → ℕ) :
    ∃ (g : C(Icc (0 : ℝ) T, E)) (χ : ℕ → ℕ), StrictMono χ ∧
      TendstoUniformlyOn (fun n t ↦ x (ψ (χ n)) t)
        (fun t ↦ g ⟨max (min t T) 0,
          ⟨le_max_right _ _, max_le (min_le_right _ _) hT⟩⟩) atTop (Icc 0 T) := by
  let incl : Icc (0 : ℝ) T → Ici (0 : ℝ) := fun t ↦ ⟨t.val, t.property.1⟩
  have hincl : Continuous incl := continuous_subtypeVal.subtype_mk _
  let seq : ℕ → C(Icc (0 : ℝ) T, E) := fun n ↦
    ⟨fun t ↦ x (ψ n) t.val,
      (continuousOn_iff_continuous_domRestrict.mp (hx_cont (ψ n))).comp hincl⟩
  have hequi : Equicontinuous fun n ↦ ⇑(seq n) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / M, div_pos hε hM, fun s hst n ↦ ?_⟩
    have hdist : dist (seq n t) (seq n s) ≤ M * dist s t := by
      rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      exact hx_lip (ψ n) t.val t.property.1 s.val s.property.1
    calc dist (seq n t) (seq n s) ≤ M * dist s t := hdist
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hst hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have hcomp : IsCompact (closure (range seq)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun t ↦
      ⟨Metric.closedBall (0 : E) 1, isCompact_closedBall 0 1, fun n ↦ by
        dsimp [seq]
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hx_ball (ψ n) t.val t.property.1⟩
  obtain ⟨g, _, χ, hχ_mono, hχ_tend⟩ :=
    hcomp.isSeqCompact fun n ↦ subset_closure ⟨n, rfl⟩
  refine ⟨g, χ, hχ_mono, ?_⟩
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff] at hχ_tend
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hχ_tend ε hε] with n hn t ht
  have hclamp : max (min t T) 0 = t := by
    rw [min_eq_left ht.2, max_eq_left ht.1]
  have h_eq_g : g ⟨max (min t T) 0,
      ⟨le_max_right _ _, max_le (min_le_right _ _) hT⟩⟩ = g ⟨t, ht⟩ := by
    congr 1
    exact Subtype.ext hclamp
  rw [h_eq_g]
  exact hn ⟨t, ht⟩

private lemma exists_subseq_tendstoUniformlyOn_Ici_of_lipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (x : ℕ → ℝ → E) (hx_cont : ∀ k, ContinuousOn (x k) (Ici 0))
    (hx_ball : ∀ k, ∀ t ≥ 0, ‖x k t‖ ≤ 1)
    {M : ℝ} (hM : 0 < M) (hx_lip : ∀ k, ∀ s ≥ 0, ∀ t ≥ 0, ‖x k s - x k t‖ ≤ M * |s - t|) :
    ∃ (y0 : ℝ → E) (φ : ℕ → ℕ), Continuous y0 ∧ StrictMono φ ∧
      ∀ T ≥ 0, TendstoUniformlyOn (fun n t ↦ x (φ n) t) y0 atTop (Icc 0 T) := by
  have h_ex : ∀ (N : ℕ) (ψ : ℕ → ℕ),
      ∃ (yN : ℝ → E) (χ : ℕ → ℕ), Continuous yN ∧ StrictMono χ ∧
        TendstoUniformlyOn (fun n t ↦ x (ψ (χ n)) t) yN atTop (Icc 0 ((N : ℝ) + 1)) := by
    intro N ψ
    let T : ℝ := (N : ℝ) + 1
    have hT : 0 ≤ T := by positivity
    obtain ⟨g, χ, hχ, hunif⟩ :=
      exists_subseq_tendstoUniformlyOn_Icc_of_lipschitz x hx_cont hx_ball hM hx_lip hT ψ
    let clamp : ℝ → Icc (0 : ℝ) T := fun t ↦ ⟨max (min t T) 0,
      ⟨le_max_right _ _, max_le (min_le_right _ _) hT⟩⟩
    have hclamp_cont : Continuous clamp :=
      Continuous.subtype_mk ((continuous_id.min continuous_const).max continuous_const) _
    exact ⟨fun t ↦ g (clamp t), χ, g.continuous.comp hclamp_cont, hχ, hunif⟩
  let step : ∀ N : ℕ, (Σ' (ψ : ℕ → ℕ), StrictMono ψ ×' (ℝ → E)) →
      Σ' (ψ : ℕ → ℕ), StrictMono ψ ×' (ℝ → E) := fun N prev ↦
    let h := h_ex (N + 1) prev.1
    ⟨prev.1 ∘ Classical.choose (Classical.choose_spec h),
      ⟨prev.2.1.comp (Classical.choose_spec (Classical.choose_spec h)).2.1,
        Classical.choose h⟩⟩
  let h0 := h_ex 0 id
  let tower : ℕ → Σ' (ψ : ℕ → ℕ), StrictMono ψ ×' (ℝ → E) :=
    Nat.rec ⟨Classical.choose (Classical.choose_spec h0),
      ⟨(Classical.choose_spec (Classical.choose_spec h0)).2.1, Classical.choose h0⟩⟩ step
  have htower_mono : ∀ N : ℕ, StrictMono (tower N).1 := by
    intro N
    induction N with
    | zero => exact (Classical.choose_spec (Classical.choose_spec h0)).2.1
    | succ N ih =>
      dsimp [tower, step]
      exact ih.comp (Classical.choose_spec (Classical.choose_spec
        (h_ex (N + 1) (tower N).1))).2.1
  have htower_cont : ∀ N : ℕ, Continuous (tower N).2.2 := by
    intro N
    induction N with
    | zero => exact (Classical.choose_spec (Classical.choose_spec h0)).1
    | succ N _ =>
      dsimp [tower, step]
      exact (Classical.choose_spec (Classical.choose_spec
        (h_ex (N + 1) (tower N).1))).1
  have htower_unif : ∀ N : ℕ,
      TendstoUniformlyOn (fun n t ↦ x ((tower N).1 n) t) (tower N).2.2 atTop
        (Icc 0 ((N : ℝ) + 1)) := by
    intro N
    induction N with
    | zero => exact (Classical.choose_spec (Classical.choose_spec h0)).2.2
    | succ N _ =>
      dsimp [tower, step]
      exact (Classical.choose_spec (Classical.choose_spec
        (h_ex (N + 1) (tower N).1))).2.2
  have htower_subseq : ∀ M N : ℕ, M ≤ N →
      ∃ η : ℕ → ℕ, StrictMono η ∧ (tower N).1 = (tower M).1 ∘ η := by
    intro M N hMN
    induction hMN with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k _ ih =>
      obtain ⟨η, hη, heq⟩ := ih
      let χk := Classical.choose (Classical.choose_spec (h_ex (k + 1) (tower k).1))
      have hχk : StrictMono χk :=
        (Classical.choose_spec (Classical.choose_spec (h_ex (k + 1) (tower k).1))).2.1
      refine ⟨η ∘ χk, hη.comp hχk, ?_⟩
      change (tower k).1 ∘ χk = (tower M).1 ∘ (η ∘ χk)
      rw [heq]
      rfl
  have htower_agree : ∀ M N : ℕ, M ≤ N → ∀ t ∈ Icc (0 : ℝ) ((M : ℝ) + 1),
      (tower N).2.2 t = (tower M).2.2 t := by
    intro M N hMN t ht
    obtain ⟨η, hη, heq⟩ := htower_subseq M N hMN
    have h1 : Tendsto (fun n ↦ x ((tower N).1 n) t) atTop (𝓝 ((tower N).2.2 t)) :=
      (htower_unif N).tendsto_at ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.add_le_add_right hMN 1)⟩
    have h2 : Tendsto (fun n ↦ x ((tower M).1 (η n)) t) atTop (𝓝 ((tower M).2.2 t)) :=
      ((htower_unif M).tendsto_at ht).comp hη.tendsto_atTop
    have h_fn_eq : (fun n ↦ x ((tower N).1 n) t) = (fun n ↦ x ((tower M).1 (η n)) t) := by
      ext n; rw [heq]; rfl
    rw [h_fn_eq] at h1
    exact tendsto_nhds_unique h1 h2
  let φ : ℕ → ℕ := fun k ↦ (tower k).1 k
  have hφ_mono : StrictMono φ := by
    intro a b hab
    obtain ⟨η, hη, heq⟩ := htower_subseq a b hab.le
    have h_eq_b : φ b = (tower a).1 (η b) := congrFun heq b
    rw [h_eq_b]
    exact (htower_mono a) (lt_of_le_of_lt (hη.id_le a) (hη hab))
  let y0 : ℝ → E := fun t ↦ (tower (Nat.ceil (max t 0))).2.2 t
  have hy0_eq : ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) + 1), y0 t = (tower N).2.2 t := by
    intro N t ht
    let K : ℕ := Nat.ceil (max t 0)
    have hK_le : K ≤ N + 1 := by
      dsimp [K]
      rw [Nat.ceil_le, max_eq_left ht.1]
      push_cast
      exact ht.2
    have hceil : t ≤ (K : ℝ) + 1 := by
      have h1 : max t 0 ≤ (K : ℝ) := Nat.le_ceil _
      rw [max_eq_left ht.1] at h1
      linarith
    have h1 := htower_agree K (N + 1) hK_le t ⟨ht.1, hceil⟩
    have h2 := htower_agree N (N + 1) (Nat.le_succ N) t ht
    exact h1.symm.trans h2
  have hy0_cont : Continuous y0 := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht0 : t < 0
    · have hev : y0 =ᶠ[𝓝 t] (tower 0).2.2 := by
        filter_upwards [Iio_mem_nhds ht0] with s hs
        dsimp [y0]
        rw [max_eq_right hs.le, Nat.ceil_zero]
      exact (htower_cont 0).continuousAt.congr_of_eventuallyEq hev
    · have ht_nonneg : 0 ≤ t := not_lt.mp ht0
      let N : ℕ := Nat.ceil t + 1
      have ht_mem : t ∈ Iio ((N : ℝ) + 1) := by
        rw [mem_Iio]
        dsimp [N]
        push_cast
        linarith [Nat.le_ceil t]
      by_cases ht_eq0 : t = 0
      · subst ht_eq0
        have hev : y0 =ᶠ[𝓝 (0 : ℝ)] (tower 0).2.2 := by
          filter_upwards [Iio_mem_nhds zero_lt_one] with s hs
          rcases le_or_gt 0 s with hs0 | hs0
          · exact hy0_eq 0 s ⟨hs0, by linarith [show s < 1 from hs]⟩
          · dsimp [y0]
            rw [max_eq_right hs0.le, Nat.ceil_zero]
        exact (htower_cont 0).continuousAt.congr_of_eventuallyEq hev
      · have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg (Ne.symm ht_eq0)
        have hev : y0 =ᶠ[𝓝 t] (tower N).2.2 := by
          filter_upwards [Ioo_mem_nhds ht_pos ht_mem] with s hs
          exact hy0_eq N s ⟨hs.1.le, hs.2.le⟩
        exact (htower_cont N).continuousAt.congr_of_eventuallyEq hev
  refine ⟨y0, φ, hy0_cont, hφ_mono, fun T hT ↦ ?_⟩
  let N : ℕ := Nat.ceil T
  have hT_le : T ≤ (N : ℝ) + 1 := by linarith [Nat.le_ceil T]
  have h_sub_N : TendstoUniformlyOn (fun n t ↦ x ((tower N).1 n) t) y0 atTop (Icc 0 T) := by
    have hunif := (htower_unif N).mono (Icc_subset_Icc_right hT_le)
    refine hunif.congr_right fun t ht ↦ ?_
    exact (hy0_eq N t ⟨ht.1, ht.2.trans hT_le⟩).symm
  rw [Metric.tendstoUniformlyOn_iff] at h_sub_N ⊢
  intro ε hε
  have h_ev := h_sub_N ε hε
  rw [Filter.eventually_atTop] at h_ev ⊢
  obtain ⟨N₀, hN₀⟩ := h_ev
  refine ⟨max N N₀, fun n hn t ht ↦ ?_⟩
  have hn_ge_N : N ≤ n := le_trans (le_max_left N N₀) hn
  have hn_ge_N₀ : N₀ ≤ n := le_trans (le_max_right N N₀) hn
  obtain ⟨η, hη, heq⟩ := htower_subseq N n hn_ge_N
  have h_phi : φ n = (tower N).1 (η n) := congrFun heq n
  rw [h_phi]
  exact hN₀ (η n) (le_trans hn_ge_N₀ (hη.id_le n)) t ht

private lemma exists_uniform_sphere_contraction_of_isHomogeneousVectorField {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → E}
    (hf_cont : Continuous f)
    (hlyap : ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε)
    (hattr : ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → Tendsto x atTop (𝓝 0)) :
    ∃ r₀ > 0, ∃ T₀ > 0, ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → ‖x 0‖ = r₀ → ‖x T₀‖ ≤ r₀ / 2 := by
  obtain ⟨δ₁, hδ₁, hlyap₁⟩ := hlyap 1 zero_lt_one
  let r₀ : ℝ := min (δ₁ / 2) (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by norm_num)
  have hr₀_lt_δ₁ : r₀ < δ₁ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨r₀, hr₀_pos, ?_⟩
  by_contra hno
  push Not at hno
  have hex_seq : ∀ k : ℕ, ∃ x : ℝ → E, ContinuousOn x (Ici 0) ∧
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) ∧ ‖x 0‖ = r₀ ∧ r₀ / 2 < ‖x ((k : ℝ) + 1)‖ :=
    fun k ↦ hno ((k : ℝ) + 1) (by positivity)
  choose x hx_cont hx_deriv hx_init hx_far using hex_seq
  have hx_ball1 : ∀ k : ℕ, ∀ t ≥ 0, ‖x k t‖ ≤ 1 := fun k t ht ↦
    (hlyap₁ (x k) (hx_cont k) (hx_deriv k) (by rw [hx_init k]; exact hr₀_lt_δ₁) t ht).le
  have hcomp_bdd : BddAbove ((fun z : E ↦ ‖f z‖) '' Metric.closedBall (0 : E) 1) :=
    ((isCompact_closedBall (0 : E) 1).image (continuous_norm.comp hf_cont)).bddAbove
  let M : ℝ := max (sSup ((fun z : E ↦ ‖f z‖) '' Metric.closedBall (0 : E) 1)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_bound : ∀ k : ℕ, ∀ t ≥ 0, ‖f (x k t)‖ ≤ M := fun k t ht ↦
    (le_csSup hcomp_bdd ⟨x k t, by simp [hx_ball1 k t ht], rfl⟩).trans (le_max_left _ _)
  have hx_lip : ∀ k : ℕ, ∀ s ≥ 0, ∀ t ≥ 0, ‖x k s - x k t‖ ≤ M * |s - t| := by
    intro k s hs t ht
    wlog hst : s ≤ t generalizing s t
    · have h := this t ht s hs (le_of_not_ge hst)
      rwa [norm_sub_rev, abs_sub_comm] at h
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := x k) (f' := fun u ↦ f (x k u)) (s := Icc s t) (C := M)
      (fun u hu ↦ (hx_deriv k u (hs.trans hu.1)).hasDerivWithinAt)
      (fun u hu ↦ hf_bound k u (hs.trans hu.1)) (convex_Icc s t)
      (right_mem_Icc.mpr hst) (left_mem_Icc.mpr hst)
    rwa [Real.norm_eq_abs] at hmv
  obtain ⟨y0, φ, hy0_cont, hφ_mono, h_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Ici_of_lipschitz x hx_cont hx_ball1 hM_pos hx_lip
  have hy0_int : ∀ s ≥ 0, y0 s = y0 0 + ∫ u in (0 : ℝ)..s, f (y0 u) := by
    intro s hs
    have h_int_n : ∀ n : ℕ,
        x (φ n) s = x (φ n) 0 + ∫ u in (0 : ℝ)..s, f (x (φ n) u) := by
      intro n
      have hd : ∀ u ∈ uIcc (0 : ℝ) s, HasDerivAt (x (φ n)) (f (x (φ n) u)) u := by
        intro u hu
        rw [uIcc_of_le hs] at hu
        exact hx_deriv (φ n) u hu.1
      have hint : IntervalIntegrable (fun u ↦ f (x (φ n) u)) volume 0 s :=
        ((hf_cont.comp_continuousOn (hx_cont (φ n))).mono (uIcc_of_le hs ▸
          Icc_subset_Ici_self)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, add_sub_cancel]
    have h_lim_int : Tendsto (fun n ↦ ∫ u in (0 : ℝ)..s, f (x (φ n) u)) atTop
        (𝓝 (∫ u in (0 : ℝ)..s, f (y0 u))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ M) ?_ ?_ (intervalIntegrable_const) ?_
      · exact Eventually.of_forall fun n ↦
          ((hf_cont.comp_continuousOn (hx_cont (φ n))).mono (by
            rw [uIoc_of_le hs]
            exact Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
              measurableSet_uIoc
      · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le hs] at hu
          exact hf_bound (φ n) u hu.1.le
      · exact Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le hs] at hu
          have hu_mem : u ∈ Icc (0 : ℝ) s := ⟨hu.1.le, hu.2⟩
          exact hf_cont.continuousAt.tendsto.comp ((h_unif s hs).tendsto_at hu_mem)
    have h_lhs : Tendsto (fun n ↦ x (φ n) s) atTop (𝓝 (y0 s)) :=
      (h_unif s hs).tendsto_at (right_mem_Icc.mpr hs)
    have h_rhs : Tendsto (fun n ↦ x (φ n) 0 + ∫ u in (0 : ℝ)..s, f (x (φ n) u)) atTop
        (𝓝 (y0 0 + ∫ u in (0 : ℝ)..s, f (y0 u))) :=
      ((h_unif s hs).tendsto_at (left_mem_Icc.mpr hs)).add h_lim_int
    exact tendsto_nhds_unique h_lhs (h_rhs.congr fun n ↦ (h_int_n n).symm)
  let xstar : ℝ → E := fun t ↦ y0 0 + ∫ u in (0 : ℝ)..t, f (y0 u)
  have hxstar_eq_y0 : ∀ t ≥ 0, xstar t = y0 t := fun t ht ↦ (hy0_int t ht).symm
  have hxstar_deriv : ∀ t ≥ 0, HasDerivAt xstar (f (xstar t)) t := by
    intro t ht
    have hftc := intervalIntegral.integral_hasDerivAt_right
      ((hf_cont.comp hy0_cont).intervalIntegrable 0 t)
      ((hf_cont.comp hy0_cont).stronglyMeasurableAtFilter volume (𝓝 t))
      (hf_cont.comp hy0_cont).continuousAt
    have hd : HasDerivAt xstar (f (y0 t)) t := by
      simpa [xstar] using hftc.const_add (y0 0)
    rwa [← hxstar_eq_y0 t ht] at hd
  have hxstar_cont : ContinuousOn xstar (Ici 0) := fun t ht ↦
    (hxstar_deriv t ht).continuousAt.continuousWithinAt
  have hlim_zero : Tendsto xstar atTop (𝓝 0) := hattr xstar hxstar_cont hxstar_deriv
  obtain ⟨δ₂, hδ₂, hlyap₂⟩ := hlyap (r₀ / 4) (by positivity)
  obtain ⟨Tstar, hTstar_close, hTstar_pos⟩ :=
    ((hlim_zero.eventually (Metric.ball_mem_nhds (0 : E) (half_pos hδ₂))).and
      (eventually_gt_atTop (0 : ℝ))).exists
  have h_pt_Tstar : Tendsto (fun n ↦ x (φ n) Tstar) atTop (𝓝 (y0 Tstar)) :=
    (h_unif Tstar hTstar_pos.le).tendsto_at (right_mem_Icc.mpr hTstar_pos.le)
  rw [← hxstar_eq_y0 Tstar hTstar_pos.le] at h_pt_Tstar
  obtain ⟨N, hN_close, hN_ge⟩ :=
    ((h_pt_Tstar.eventually (Metric.ball_mem_nhds (xstar Tstar) (half_pos hδ₂))).and
      (eventually_ge_atTop (Nat.ceil Tstar))).exists
  have hT_le_phi : Tstar ≤ (φ N : ℝ) + 1 := by
    have h1 : Tstar ≤ (Nat.ceil Tstar : ℝ) := Nat.le_ceil Tstar
    have h2 : (Nat.ceil Tstar : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge
    have h3 : (N : ℝ) ≤ (φ N : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le N)
    linarith
  have h_init_shift : ‖x (φ N) Tstar‖ < δ₂ := by
    have h1 : dist (x (φ N) Tstar) (xstar Tstar) < δ₂ / 2 := hN_close
    have h2 : dist (xstar Tstar) 0 < δ₂ / 2 := hTstar_close
    rw [dist_eq_norm] at h1
    rw [dist_zero_right] at h2
    calc ‖x (φ N) Tstar‖ = ‖(x (φ N) Tstar - xstar Tstar) + xstar Tstar‖ := by congr 1; abel
      _ ≤ ‖x (φ N) Tstar - xstar Tstar‖ + ‖xstar Tstar‖ := norm_add_le _ _
      _ < δ₂ / 2 + δ₂ / 2 := add_lt_add h1 h2
      _ = δ₂ := add_halves δ₂
  let xshift : ℝ → E := fun s ↦ x (φ N) (Tstar + s)
  have hxshift_cont : ContinuousOn xshift (Ici 0) :=
    (hx_cont (φ N)).comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦ by
      rw [mem_Ici] at hs
      change 0 ≤ Tstar + s
      linarith
  have hxshift_deriv : ∀ s ≥ 0, HasDerivAt xshift (f (xshift s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun u : ℝ ↦ Tstar + u) 1 s := by
      simpa using (hasDerivAt_id s).const_add Tstar
    have hcomp : HasDerivAt (fun u : ℝ ↦ x (φ N) (Tstar + u))
        ((1 : ℝ) • f (x (φ N) (Tstar + s))) s := by
      simpa [Function.comp_def] using (hx_deriv (φ N) (Tstar + s) (by linarith)).scomp s h1
    simpa [xshift] using hcomp
  have h_small := hlyap₂ xshift hxshift_cont hxshift_deriv (by simpa [xshift] using h_init_shift)
    ((φ N : ℝ) + 1 - Tstar) (by linarith)
  have h_eq_t : Tstar + ((φ N : ℝ) + 1 - Tstar) = (φ N : ℝ) + 1 := by ring
  dsimp [xshift] at h_small
  rw [h_eq_t] at h_small
  linarith [hx_far (φ N)]

/-- **Bhat--Bernstein homogeneous finite-time stability theorem**:
if `f : E → E` is continuous and homogeneous of degree `q < 0` with respect to the standard
dilation on a finite-dimensional real normed space `E`, and the autonomous system `x'(t) = f (x t)`
is Lyapunov-stable and globally attractive at `0`, then there exists `C > 0` such that every
solution `x` on `[0, ∞)` satisfies `x t = 0` for all `t ≥ C * ‖x 0‖ ^ (-q)`. -/
theorem exists_finiteTime_zero_of_isHomogeneousVectorField_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : ℝ} {f : E → E}
    (hf_hom : IsHomogeneousVectorField q f) (hf_cont : Continuous f) (hq : q < 0)
    (hlyap : ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε)
    (hattr : ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → Tendsto x atTop (𝓝 0)) :
    ∃ C > 0, ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → ∀ t ≥ C * ‖x 0‖ ^ (-q), x t = 0 := by
  classical
  have hnq : 0 < -q := neg_pos.mpr hq
  obtain ⟨r₀, hr₀, T₀, hT₀, hstep⟩ :=
    exists_uniform_sphere_contraction_of_isHomogeneousVectorField hf_cont hlyap hattr
  let ρ : ℝ := (2 : ℝ) ^ q
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) q
  have hρ_lt_one : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hq
  let C : ℝ := T₀ * r₀ ^ q / (1 - ρ)
  have hC_pos : 0 < C := div_pos (mul_pos hT₀ (Real.rpow_pos_of_pos hr₀ q)) (sub_pos.mpr hρ_lt_one)
  refine ⟨C, hC_pos, fun x hx_cont hx_deriv t ht ↦ ?_⟩
  have h_zero_init : ∀ y : ℝ → E, ContinuousOn y (Ici 0) →
      (∀ s ≥ 0, HasDerivAt y (f (y s)) s) → y 0 = 0 → ∀ s ≥ 0, y s = 0 := by
    intro y hy_cont hy_deriv hy0 s hs
    by_contra hne
    obtain ⟨δ, hδ, hlyap_d⟩ := hlyap ‖y s‖ (norm_pos_iff.mpr hne)
    have hlt := hlyap_d y hy_cont hy_deriv (by simpa [hy0] using hδ) s hs
    exact lt_irrefl _ hlt
  by_cases hx₀ : x 0 = 0
  · have ht0 : 0 ≤ t := (mul_nonneg hC_pos.le (Real.rpow_nonneg (norm_nonneg _) _)).trans ht
    exact h_zero_init x hx_cont hx_deriv hx₀ t ht0
  · let stepTime : ℝ → ℝ := fun t_cur ↦
      if x t_cur = 0 then t_cur else t_cur + (r₀ / ‖x t_cur‖) ^ q * T₀
    let tseq : ℕ → ℝ := Nat.rec 0 (fun _ t_cur ↦ stepTime t_cur)
    have htseq_succ : ∀ k : ℕ, tseq (k + 1) = stepTime (tseq k) := fun _ ↦ rfl
    have htseq_nonneg : ∀ k : ℕ, 0 ≤ tseq k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        rw [htseq_succ]
        dsimp [stepTime]
        split_ifs
        · exact ih
        · exact add_nonneg ih
            (mul_nonneg (Real.rpow_nonneg (div_nonneg hr₀.le (norm_nonneg _)) q) hT₀.le)
    have htseq_mono : Monotone tseq := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      rw [htseq_succ]
      dsimp [stepTime]
      split_ifs
      · exact le_rfl
      · exact le_add_of_nonneg_right
          (mul_nonneg (Real.rpow_nonneg (div_nonneg hr₀.le (norm_nonneg _)) q) hT₀.le)
    have h_iter : ∀ k : ℕ, ‖x (tseq k)‖ ≤ (1 / 2) ^ k * ‖x 0‖ := by
      intro k
      induction k with
      | zero => simp [tseq]
      | succ k ih =>
        rw [htseq_succ]
        dsimp [stepTime]
        split_ifs with hxk
        · rw [hxk, norm_zero]
          positivity
        · let rk : ℝ := ‖x (tseq k)‖
          have hrk_pos : 0 < rk := norm_pos_iff.mpr hxk
          let ck : ℝ := r₀ / rk
          have hck_pos : 0 < ck := div_pos hr₀ hrk_pos
          let yk : ℝ → E := fun s ↦ ck • x (tseq k + ck ^ q * s)
          have hyk_cont : ContinuousOn yk (Ici 0) :=
            continuousOn_const.smul (hx_cont.comp (Continuous.continuousOn (by fun_prop))
              fun s hs ↦ by
                rw [mem_Ici] at hs
                change 0 ≤ tseq k + ck ^ q * s
                exact add_nonneg (htseq_nonneg k) (mul_nonneg (Real.rpow_nonneg hck_pos.le q) hs))
          have hyk_deriv : ∀ s ≥ 0, HasDerivAt yk (f (yk s)) s :=
            hf_hom.hasDerivAt_smul_comp (fun s hs ↦ hx_deriv s ((htseq_nonneg k).trans hs)) hck_pos
          have hyk_init : ‖yk 0‖ = r₀ := by
            dsimp [yk, ck]
            rw [mul_zero, add_zero, norm_smul, Real.norm_of_nonneg (div_nonneg hr₀.le hrk_pos.le),
              div_mul_cancel₀ _ hrk_pos.ne']
          have h_step_k := hstep yk hyk_cont hyk_deriv hyk_init
          dsimp [yk] at h_step_k
          rw [norm_smul, Real.norm_of_nonneg hck_pos.le] at h_step_k
          have h_tau_norm : ‖x (tseq k + ck ^ q * T₀)‖ ≤ (1 / 2) * rk := by
            have h1 : (r₀ / rk) * ‖x (tseq k + ck ^ q * T₀)‖ ≤ r₀ / 2 := h_step_k
            have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hrk_pos.le hr₀.le)
            have hcancel1 : (rk / r₀) * ((r₀ / rk) * ‖x (tseq k + ck ^ q * T₀)‖) =
                ‖x (tseq k + ck ^ q * T₀)‖ := by field_simp [hr₀.ne', hrk_pos.ne']
            have hcancel2 : (rk / r₀) * (r₀ / 2) = (1 / 2) * rk := by field_simp [hr₀.ne']
            rwa [hcancel1, hcancel2] at h2
          calc ‖x (tseq k + (r₀ / ‖x (tseq k)‖) ^ q * T₀)‖
              = ‖x (tseq k + ck ^ q * T₀)‖ := rfl
            _ ≤ (1 / 2) * rk := h_tau_norm
            _ ≤ (1 / 2) * ((1 / 2) ^ k * ‖x 0‖) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = (1 / 2) ^ (k + 1) * ‖x 0‖ := by rw [pow_succ]; ring
    have htseq_diff : ∀ k : ℕ, tseq (k + 1) - tseq k ≤ T₀ * (‖x 0‖ / r₀) ^ (-q) * ρ ^ k := by
      intro k
      rw [htseq_succ]
      dsimp [stepTime]
      split_ifs with hxk
      · rw [sub_self]
        positivity
      · let rk : ℝ := ‖x (tseq k)‖
        have hrk_pos : 0 < rk := norm_pos_iff.mpr hxk
        have hck_eq : (r₀ / rk) ^ q = (rk / r₀) ^ (-q) := by
          rw [Real.rpow_neg (div_nonneg hrk_pos.le hr₀.le),
            ← Real.inv_rpow (div_nonneg hrk_pos.le hr₀.le), inv_div]
        have hrk_pow : rk ^ (-q) ≤ ((1 / 2) ^ k * ‖x 0‖) ^ (-q) :=
          Real.rpow_le_rpow hrk_pos.le (h_iter k) hnq.le
        have hhalf_pow : ((1 / 2 : ℝ) ^ k) ^ (-q) = ρ ^ k := by
          rw [← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ρ k]
          dsimp [ρ]
          rw [← Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num)]
          congr 1
          ring
        calc tseq k + (r₀ / ‖x (tseq k)‖) ^ q * T₀ - tseq k
            = T₀ * ((rk / r₀) ^ (-q)) := by rw [add_sub_cancel_left, hck_eq, mul_comm]
          _ = T₀ * (rk ^ (-q) / r₀ ^ (-q)) := by rw [Real.div_rpow hrk_pos.le hr₀.le]
          _ ≤ T₀ * (((1 / 2) ^ k * ‖x 0‖) ^ (-q) / r₀ ^ (-q)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hrk_pow (Real.rpow_nonneg hr₀.le _)) hT₀.le
          _ = T₀ * ((((1 / 2) ^ k) ^ (-q) * ‖x 0‖ ^ (-q)) / r₀ ^ (-q)) := by
              rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
          _ = T₀ * (‖x 0‖ / r₀) ^ (-q) * ρ ^ k := by
              rw [hhalf_pow, Real.div_rpow (norm_nonneg _) hr₀.le]
              ring
    have htseq_geom : ∀ k : ℕ, tseq k ≤ T₀ * (‖x 0‖ / r₀) ^ (-q) * (1 - ρ ^ k) / (1 - ρ) := by
      intro k
      induction k with
      | zero => simp [tseq]
      | succ k ih =>
        have hstep_le := htseq_diff k
        have hne1 : 1 - ρ ≠ 0 := (sub_pos.mpr hρ_lt_one).ne'
        have halg : T₀ * (‖x 0‖ / r₀) ^ (-q) * (1 - ρ ^ k) / (1 - ρ) +
            T₀ * (‖x 0‖ / r₀) ^ (-q) * ρ ^ k =
            T₀ * (‖x 0‖ / r₀) ^ (-q) * (1 - ρ ^ (k + 1)) / (1 - ρ) := by
          field_simp [hne1]
          rw [pow_succ]
          ring
        linarith
    have htseq_lt : ∀ k : ℕ, tseq k < C * ‖x 0‖ ^ (-q) := by
      intro k
      have hpow_eq : (‖x 0‖ / r₀) ^ (-q) = r₀ ^ q * ‖x 0‖ ^ (-q) := by
        rw [Real.div_rpow (norm_nonneg _) hr₀.le, div_eq_mul_inv, ← Real.rpow_neg hr₀.le,
          neg_neg, mul_comm]
      have hfactor_pos : 0 < T₀ * (r₀ ^ q * ‖x 0‖ ^ (-q)) :=
        mul_pos hT₀ (mul_pos (Real.rpow_pos_of_pos hr₀ q)
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx₀) (-q)))
      have h1_sub : 1 - ρ ^ k < 1 := sub_lt_self 1 (pow_pos hρ_pos k)
      calc tseq k ≤ T₀ * (‖x 0‖ / r₀) ^ (-q) * (1 - ρ ^ k) / (1 - ρ) := htseq_geom k
        _ = T₀ * (r₀ ^ q * ‖x 0‖ ^ (-q)) * (1 - ρ ^ k) / (1 - ρ) := by rw [hpow_eq]
        _ < T₀ * (r₀ ^ q * ‖x 0‖ ^ (-q)) * 1 / (1 - ρ) :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1_sub hfactor_pos)
              (sub_pos.mpr hρ_lt_one)
        _ = C * ‖x 0‖ ^ (-q) := by dsimp [C]; ring
    let tlim : ℝ := sSup (range tseq)
    have htseq_bdd : BddAbove (range tseq) := ⟨C * ‖x 0‖ ^ (-q), by
      rintro _ ⟨k, rfl⟩
      exact (htseq_lt k).le⟩
    have htlim_nonneg : 0 ≤ tlim :=
      (htseq_nonneg 0).trans (le_csSup htseq_bdd ⟨0, rfl⟩)
    have htlim_le : tlim ≤ C * ‖x 0‖ ^ (-q) :=
      csSup_le (range_nonempty tseq) (by rintro _ ⟨k, rfl⟩; exact (htseq_lt k).le)
    have htseq_tendsto : Tendsto tseq atTop (𝓝 tlim) :=
      tendsto_atTop_isLUB htseq_mono (isLUB_csSup (range_nonempty tseq) htseq_bdd)
    have hx_tlim : x tlim = 0 := by
      have hx_tendsto : Tendsto (fun k ↦ x (tseq k)) atTop (𝓝 (x tlim)) :=
        (hx_cont tlim htlim_nonneg).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htseq_tendsto
            (Eventually.of_forall htseq_nonneg))
      have hnorm_tendsto : Tendsto (fun k ↦ ‖x (tseq k)‖) atTop (𝓝 ‖x tlim‖) :=
        hx_tendsto.norm
      have h_rhs_tendsto : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ‖x 0‖) atTop (𝓝 0) := by
        simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖x 0‖
      have hnorm_zero : ‖x tlim‖ = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto' hnorm_tendsto h_rhs_tendsto h_iter) (norm_nonneg _)
      exact norm_eq_zero.mp hnorm_zero
    let yrem : ℝ → E := fun s ↦ x (tlim + s)
    have hyrem_cont : ContinuousOn yrem (Ici 0) :=
      hx_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦ by
        rw [mem_Ici] at hs
        change 0 ≤ tlim + s
        linarith
    have hyrem_deriv : ∀ s ≥ 0, HasDerivAt yrem (f (yrem s)) s := fun s hs ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ tlim + u) 1 s := by
        simpa using (hasDerivAt_id s).const_add tlim
      have hcomp : HasDerivAt (fun u : ℝ ↦ x (tlim + u))
          ((1 : ℝ) • f (x (tlim + s))) s := by
        simpa [Function.comp_def] using (hx_deriv (tlim + s) (by linarith)).scomp s h1
      simpa [yrem] using hcomp
    have h_after := h_zero_init yrem hyrem_cont hyrem_deriv (by simpa [yrem] using hx_tlim)
      (t - tlim) (by linarith)
    dsimp [yrem] at h_after
    rwa [add_sub_cancel] at h_after

end BhatBernstein

/-! ### 5. Active and Sharpness Witnesses -/

section Witnesses

/-- Active finite-time witness: the scalar signed square-root vector field
`f(x) = -ODE.signedPow (1 / 2) x` is homogeneous of degree `-1 / 2 < 0` with respect to the
standard dilation, and its explicit solution `x(t) = Real.sign x₀ * max (√|x₀| - t / 2, 0) ^ 2`
settles to `0` at `t = 2 * √|x₀|`. -/
theorem signedPow_neg_sqrt_finiteTime_witness (x₀ : ℝ) :
    IsHomogeneousVectorField (-(1 : ℝ) / 2) (fun x : ℝ ↦ -signedPow ((1 : ℝ) / 2) x) ∧
      let x : ℝ → ℝ := fun t ↦ Real.sign x₀ * max (Real.sqrt |x₀| - t / 2) 0 ^ 2
      x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
        (∀ t ≥ 0, HasDerivAt x (-signedPow ((1 : ℝ) / 2) (x t)) t) ∧
        ∀ t ≥ 2 * Real.sqrt |x₀|, x t = 0 := by
  refine ⟨fun c hc y ↦ ?_, ?_⟩
  · simp only [smul_eq_mul, signedPow_mul, signedPow_of_pos hc]
    have hexp : -(1 : ℝ) / 2 + 1 = (1 : ℝ) / 2 := by ring
    rw [hexp]
    ring
  · dsimp only
    let a : ℝ := Real.sqrt |x₀|
    let g : ℝ → ℝ := fun t ↦ max (a - t / 2) 0 ^ 2
    have hg_cont : Continuous g :=
      ((continuous_const.sub (continuous_id.div_const 2)).max continuous_const).pow 2
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (-max (a - t / 2) 0) t := by
      intro t
      rcases lt_trichotomy t (2 * a) with hlt | rfl | hgt
      · have hpos : 0 < a - t / 2 := by linarith
        have hev : g =ᶠ[𝓝 t] fun s : ℝ ↦ (a - s / 2) ^ 2 :=
          Eventually.mono (Iio_mem_nhds hlt) fun s (hs : s < 2 * a) ↦ by
            dsimp [g]; rw [max_eq_left (by linarith)]
        have hd : HasDerivAt (fun s : ℝ ↦ (a - s / 2) ^ 2) (-max (a - t / 2) 0) t := by
          have hd0 := (((hasDerivAt_id t).div_const (2 : ℝ)).const_sub a).pow 2
          refine hd0.congr_deriv ?_
          rw [max_eq_left hpos.le]
          simp only [id]
          ring
        exact hd.congr_of_eventuallyEq hev
      · have heq0 : g (2 * a) = 0 := by
          dsimp [g]; rw [mul_div_cancel_left₀ _ two_ne_zero, sub_self, max_self]; norm_num
        have hzero : -max (a - (2 * a) / 2) 0 = 0 := by
          rw [mul_div_cancel_left₀ _ two_ne_zero, sub_self, max_self, neg_zero]
        rw [hzero, hasDerivAt_iff_tendsto_slope]
        have hlim : Tendsto (fun s : ℝ ↦ |s - 2 * a| / 4) (𝓝[≠] (2 * a)) (𝓝 0) := by
          have hc : ContinuousAt (fun s : ℝ ↦ |s - 2 * a| / 4) (2 * a) :=
            ((continuous_id.sub continuous_const).abs.div_const (4 : ℝ)).continuousAt
          rw [ContinuousAt, sub_self, abs_zero, zero_div] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
            (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
            (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
        have hsne : s - 2 * a ≠ 0 := sub_ne_zero.mpr hs
        rw [slope_def_field, heq0, sub_zero, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (sq_nonneg _)]
        have hle_max : max (a - s / 2) 0 ≤ |s - 2 * a| / 2 := by
          refine max_le ?_ (by positivity)
          have h1 : a - s / 2 = -(s - 2 * a) / 2 := by ring
          rw [h1]
          exact (le_abs_self _).trans_eq (by rw [abs_div, abs_neg, abs_two])
        have hsq : max (a - s / 2) 0 ^ 2 ≤ (|s - 2 * a| / 2) ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) hle_max 2
        refine (div_le_div_of_nonneg_right hsq (abs_nonneg _)).trans_eq ?_
        have hpos_abs : 0 < |s - 2 * a| := abs_pos.mpr hsne
        field_simp [hpos_abs.ne']
        ring
      · have hneg : a - t / 2 < 0 := by linarith
        have hev : g =ᶠ[𝓝 t] fun _ ↦ 0 :=
          Eventually.mono (Ioi_mem_nhds hgt) fun s (hs : 2 * a < s) ↦ by
            dsimp [g]; rw [max_eq_right (by linarith)]; norm_num
        rw [max_eq_right hneg.le, neg_zero]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    refine ⟨?_, ?_, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [zero_div, sub_zero, max_eq_left (Real.sqrt_nonneg |x₀|),
        Real.sq_sqrt (abs_nonneg x₀)]
      rcases lt_trichotomy x₀ 0 with hneg | rfl | hpos
      · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
      · simp
      · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]
    · exact (continuous_const.mul hg_cont).continuousOn
    · have hgt_deriv := (hg_deriv t).const_mul (Real.sign x₀)
      refine hgt_deriv.congr_deriv ?_
      have hm_nn : 0 ≤ max (a - t / 2) 0 := le_max_right _ _
      have hg_sqrt : Real.sqrt (g t) = max (a - t / 2) 0 := Real.sqrt_sq hm_nn
      have hg_sp : signedPow ((1 : ℝ) / 2) (g t) = max (a - t / 2) 0 := by
        rw [signedPow_of_nonneg (by norm_num) (sq_nonneg _), ← Real.sqrt_eq_rpow, hg_sqrt]
      rcases lt_trichotomy x₀ 0 with hneg | rfl | hpos
      · rw [Real.sign_of_neg hneg, neg_one_mul, neg_one_mul, signedPow_neg, hg_sp, neg_neg]
      · simp
      · rw [Real.sign_of_pos hpos, one_mul, one_mul, hg_sp]
    · have hle : Real.sqrt |x₀| - t / 2 ≤ 0 := by linarith
      rw [max_eq_right hle]; simp

/-- Sharpness witness at homogeneity degree `q = 0`: the linear vector field `f(x) = -x` is
homogeneous of degree `0` with respect to the standard dilation and asymptotically stable, yet
its solution `x(t) = Real.exp (-t)` from `x(0) = 1` never reaches `0` in finite time. -/
theorem linear_not_finiteTime_sharpness_witness :
    IsHomogeneousVectorField 0 (fun x : ℝ ↦ -x) ∧
      let x : ℝ → ℝ := fun t ↦ Real.exp (-t)
      x 0 = 1 ∧ (∀ t ≥ 0, HasDerivAt x (-x t) t) ∧ ∀ t ≥ 0, x t ≠ 0 := by
  refine ⟨fun c hc y ↦ ?_, ?_⟩
  · simp only [zero_add, Real.rpow_one, smul_eq_mul]; ring
  · refine ⟨by simp, fun t _ ↦ ?_, fun t _ ↦ Real.exp_ne_zero (-t)⟩
    exact ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)

end Witnesses

end ODE
