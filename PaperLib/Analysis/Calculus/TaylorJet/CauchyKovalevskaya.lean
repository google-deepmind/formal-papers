/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.Calculus.TaylorJet.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Mixed Planar Partial Commutation and Exact Cauchy--Kovalevskaya PDE Jet Iteration

Higher-order planar time/space derivatives and the algebraic Cauchy--Kovalevskaya (Lie-derivative)
Taylor jet solver inside `TruncatedPolynomial ℝ K` for $\partial_t Y = F(Y, Y_x, Y_{xx}, t, x)$
with initial condition $Y(0, x) = g(x)$:

1. **Mixed time--space derivative commutation**: `TaylorJet.partialTimeDeriv`,
   `TaylorJet.partialSpaceDeriv`, `ContDiffOn` preservation, and Schwarz commutation
   (`TaylorJet.partialTimeDeriv_partialSnd_eq`,
   `TaylorJet.partialTimeDeriv_partialSnd_partialSnd_eq`,
   `TaylorJet.partialTimeDeriv_partialSpaceDeriv_eq`).
2. **Recursive Cauchy--Kovalevskaya jet algorithm**: `TaylorJet.packJet`, `TaylorJet.jetEvalRHS`,
   `TaylorJet.ckSpatialDeriv`, `TaylorJet.ckJetIter`, `TaylorJet.ckTimeDeriv`, exactness
   `TaylorJet.ckJetIter_eq_taylorJet`, and error bound `TaylorJet.abs_sub_eval_ckJetIter_le`.
3. **Second-order-in-time PDE equivalence**: `TaylorJet.secondOrderPDESystem_iff`,
   `TaylorJet.secondOrderToFirstOrderRHS`, and `TaylorJet.secondOrder_solves_firstOrder_iff`.
4. **Witnesses (under standard Lean axioms)**: linear ODE (`u_t = c * u`), transport (`u_t = u_x`),
   and heat
   (`u_t = u_{xx}`) witnesses.

## Main declarations

* `TaylorJet.partialTimeDeriv`, `TaylorJet.partialSpaceDeriv`, `TaylorJet.partialTimeDeriv_succ`,
  `TaylorJet.partialSpaceDeriv_succ`, `TaylorJet.ContDiffOn.partialTimeDeriv`,
  `TaylorJet.ContDiffOn.partialSpaceDeriv`, `TaylorJet.partialTimeDeriv_partialSnd_eq`,
  `TaylorJet.partialTimeDeriv_partialSnd_partialSnd_eq`,
  `TaylorJet.partialTimeDeriv_partialSpaceDeriv_eq`.
* `TaylorJet.packJet`, `TaylorJet.unpackJetV`, `TaylorJet.unpackJetVx`,
  `TaylorJet.unpackJetVxx`, `TaylorJet.unpackJetT`, `TaylorJet.packedRHS`,
  `TaylorJet.jetEvalRHS`, `TaylorJet.ckSpatialDeriv`, `TaylorJet.ckJetIter`,
  `TaylorJet.ckTimeDeriv`, `TaylorJet.ckJetIter_eq_taylorJet`,
  `TaylorJet.ckJetIter_self_eq_taylorJet`, `TaylorJet.ckTimeDeriv_eq_iteratedDeriv`,
  `TaylorJet.abs_sub_eval_ckJetIter_le`.
* `TaylorJet.secondOrderPDESystem_iff`, `TaylorJet.joinPair`, `TaylorJet.splitPairFst`,
  `TaylorJet.splitPairSnd`, `TaylorJet.secondOrderToFirstOrderRHS`,
  `TaylorJet.secondOrder_solves_firstOrder_iff`.
* `TaylorJet.ckTimeDeriv_linear_ode_witness`, `TaylorJet.ckTimeDeriv_linear_ode_unit_witness`,
  `TaylorJet.ckJetIter_transport_quad_witness`, `TaylorJet.ckTimeDeriv_heat_sin_witness`,
  `TaylorJet.abs_sub_eval_ckJetIter_heat_sin_witness`.

## References

* Marat S. Mukhametzhanov, *High Precision Differentiation Techniques for Data-Driven Solution
  of Nonlinear PDEs by Physics-Informed Neural Networks*, arXiv:2210.00518 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter PaperLib Set
open scoped ContDiff Nat Topology

namespace TaylorJet

/-! ### 1. Higher-Order Planar Derivatives and Time--Space Commutation -/

section MixedPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `k`-th partial derivative of `U : ℝ × ℝ → E` in the first (time) coordinate at `p`. -/
noncomputable def partialTimeDeriv (k : ℕ) (U : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  iteratedDeriv k (fun s ↦ U (s, p.2)) p.1

/-- The `r`-th partial derivative of `U : ℝ × ℝ → E` in the second (space) coordinate at `p`. -/
noncomputable def partialSpaceDeriv (r : ℕ) (U : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  iteratedDeriv r (fun ξ ↦ U (p.1, ξ)) p.2

/-- Definitional characterization of `TaylorJet.partialTimeDeriv`. -/
theorem partialTimeDeriv_def (k : ℕ) (U : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialTimeDeriv k U p = iteratedDeriv k (fun s ↦ U (s, p.2)) p.1 := rfl

/-- Definitional characterization of `TaylorJet.partialSpaceDeriv`. -/
theorem partialSpaceDeriv_def (r : ℕ) (U : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialSpaceDeriv r U p = iteratedDeriv r (fun ξ ↦ U (p.1, ξ)) p.2 := rfl

@[simp, grind =] theorem partialTimeDeriv_zero (U : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialTimeDeriv 0 U p = U p := by simp [partialTimeDeriv_def]

@[simp, grind =] theorem partialSpaceDeriv_zero (U : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialSpaceDeriv 0 U p = U p := by simp [partialSpaceDeriv_def]

@[simp, grind =] theorem partialTimeDeriv_one (U : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialTimeDeriv 1 U p = partialFst U p := by simp [partialTimeDeriv_def, partialFst_def]

@[simp, grind =] theorem partialSpaceDeriv_one (U : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialSpaceDeriv 1 U p = partialSnd U p := by simp [partialSpaceDeriv_def, partialSnd_def]

/-- `(k + 1)`-th time derivative equals `partialFst` of the `k`-th time derivative. -/
theorem partialTimeDeriv_succ (k : ℕ) (U : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialTimeDeriv (k + 1) U p = partialFst (partialTimeDeriv k U) p := by
  rw [partialTimeDeriv_def, iteratedDeriv_succ, partialFst_def]; rfl

/-- `(r + 1)`-th spatial derivative equals `partialSnd` of the `r`-th spatial derivative. -/
theorem partialSpaceDeriv_succ (r : ℕ) (U : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialSpaceDeriv (r + 1) U p = partialSnd (partialSpaceDeriv r U) p := by
  rw [partialSpaceDeriv_def, iteratedDeriv_succ, partialSnd_def]; rfl

/-- Congruence of `partialTimeDeriv` on an open planar set `Ω`. -/
theorem partialTimeDeriv_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {U V : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn U V Ω) (k : ℕ) :
    partialTimeDeriv k U p = partialTimeDeriv k V p := by
  refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
  filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    (hΩ.mem_nhds hp)] with s hs using h hs

/-- Congruence of `partialSpaceDeriv` on an open planar set `Ω`. -/
theorem partialSpaceDeriv_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {U V : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn U V Ω) (r : ℕ) :
    partialSpaceDeriv r U p = partialSpaceDeriv r V p := by
  refine Filter.EventuallyEq.iteratedDeriv_eq r ?_
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (hΩ.mem_nhds hp)] with ξ hξ using h hξ

/-- Componentwise `partialSnd` of a `C^1` map `Y : ℝ × ℝ → Fin m → ℝ`. -/
theorem partialSnd_pi_apply {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {m : ℕ}
    {Y : ℝ × ℝ → Fin m → ℝ} (hY : ContDiffOn ℝ 1 Y Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (j : Fin m) :
    partialSnd Y p j = partialSnd (fun q ↦ Y q j) p := by
  have hcd : ContDiffAt ℝ 1 (fun ξ ↦ Y (p.1, ξ)) p.2 :=
    (hY.contDiffAt (hΩ.mem_nhds hp)).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  simpa only [partialSnd_def, ← iteratedDeriv_one] using iteratedDeriv_pi_apply hcd le_rfl j

/-- Componentwise `partialFst` of a `C^1` map `Y : ℝ × ℝ → Fin m → ℝ`. -/
theorem partialFst_pi_apply {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {m : ℕ}
    {Y : ℝ × ℝ → Fin m → ℝ} (hY : ContDiffOn ℝ 1 Y Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (j : Fin m) :
    partialFst Y p j = partialFst (fun q ↦ Y q j) p := by
  have hcd : ContDiffAt ℝ 1 (fun s ↦ Y (s, p.2)) p.1 :=
    (hY.contDiffAt (hΩ.mem_nhds hp)).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  simpa only [partialFst_def, ← iteratedDeriv_one] using iteratedDeriv_pi_apply hcd le_rfl j

/-- Componentwise `partialTimeDeriv` of a `C^k` map `Y : ℝ × ℝ → Fin m → ℝ`. -/
theorem partialTimeDeriv_pi_apply {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {k m : ℕ}
    {Y : ℝ × ℝ → Fin m → ℝ} (hY : ContDiffOn ℝ (k : ℕ) Y Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
    (j : Fin m) :
    partialTimeDeriv k Y p j = partialTimeDeriv k (fun q ↦ Y q j) p := by
  have hcd : ContDiffAt ℝ (k : ℕ) (fun s ↦ Y (s, p.2)) p.1 :=
    (hY.contDiffAt (hΩ.mem_nhds hp)).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  exact iteratedDeriv_pi_apply hcd le_rfl j

/-- Taking `k` time derivatives on an open planar domain `Ω` maps `C^(n+k)` into `C^n`. -/
theorem ContDiffOn.partialTimeDeriv {n : WithTop ℕ∞} {k : ℕ} {Ω : Set (ℝ × ℝ)}
    {U : ℝ × ℝ → E} (hU : ContDiffOn ℝ (n + k) U Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (TaylorJet.partialTimeDeriv k U) Ω := by
  induction k generalizing n with
  | zero =>
    rw [show TaylorJet.partialTimeDeriv 0 U = U from funext fun p ↦ partialTimeDeriv_zero U p]
    simpa using hU
  | succ k ih =>
    rw [show TaylorJet.partialTimeDeriv (k + 1) U = partialFst (TaylorJet.partialTimeDeriv k U)
      from funext fun p ↦ partialTimeDeriv_succ k U p]
    have hcast : (n + 1) + (k : WithTop ℕ∞) = n + ((k + 1 : ℕ) : WithTop ℕ∞) := by push_cast; ring
    exact (ih (hcast ▸ hU)).partialFst hΩ

/-- Taking `r` spatial derivatives on an open planar domain `Ω` maps `C^(n+r)` into `C^n`. -/
theorem ContDiffOn.partialSpaceDeriv {n : WithTop ℕ∞} {r : ℕ} {Ω : Set (ℝ × ℝ)}
    {U : ℝ × ℝ → E} (hU : ContDiffOn ℝ (n + r) U Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (TaylorJet.partialSpaceDeriv r U) Ω := by
  induction r generalizing n with
  | zero =>
    rw [show TaylorJet.partialSpaceDeriv 0 U = U from funext fun p ↦ partialSpaceDeriv_zero U p]
    simpa using hU
  | succ r ih =>
    rw [show TaylorJet.partialSpaceDeriv (r + 1) U = partialSnd (TaylorJet.partialSpaceDeriv r U)
      from funext fun p ↦ partialSpaceDeriv_succ r U p]
    have hcast : (n + 1) + (r : WithTop ℕ∞) = n + ((r + 1 : ℕ) : WithTop ℕ∞) := by push_cast; ring
    exact (ih (hcast ▸ hU)).partialSnd hΩ

private lemma contDiffOn_partialSnd_nat {k : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {U : ℝ × ℝ → E} (hU : ContDiffOn ℝ (k + 1 : ℕ) U Ω) :
    ContDiffOn ℝ (k : ℕ) (partialSnd U) Ω :=
  ((by push_cast; ring : ((k : ℕ) : WithTop ℕ∞) + 1 = ((k + 1 : ℕ) : WithTop ℕ∞)) ▸ hU).partialSnd
    hΩ

/-- **Mixed derivative commutation (`∂_t^k ∂_x = ∂_x ∂_t^k`)** on open `Ω` for `C^(k+1)` `U`. -/
theorem partialTimeDeriv_partialSnd_eq {k : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {U : ℝ × ℝ → E} (hU : ContDiffOn ℝ (k + 1 : ℕ) U Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialTimeDeriv k (partialSnd U) p = partialSnd (partialTimeDeriv k U) p := by
  induction k generalizing p with
  | zero =>
    rw [partialTimeDeriv_zero, show partialTimeDeriv 0 U = U from
      funext fun q ↦ partialTimeDeriv_zero U q]
  | succ k ih =>
    have hUk : ContDiffOn ℝ (k + 1 : ℕ) U Ω := hU.of_le (by exact_mod_cast Nat.le_succ (k + 1))
    rw [partialTimeDeriv_succ, partialFst_congrOn hΩ hp fun q hq ↦ ih hUk hq]
    have hcast : (2 : WithTop ℕ∞) + (k : WithTop ℕ∞) = ((k + 1 + 1 : ℕ) : WithTop ℕ∞) := by
      push_cast; ring
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ
        (ContDiffOn.partialTimeDeriv (hcast ▸ hU) hΩ) hp,
      show partialFst (partialTimeDeriv k U) = partialTimeDeriv (k + 1) U from
        funext fun q ↦ (partialTimeDeriv_succ k U q).symm]

/-- **Second-order spatial commutation (`∂_t^k ∂_x^2 = ∂_x^2 ∂_t^k`)** on open `Ω` for
`C^(k+2)` `U`. -/
theorem partialTimeDeriv_partialSnd_partialSnd_eq {k : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {U : ℝ × ℝ → E} (hU : ContDiffOn ℝ (k + 2 : ℕ) U Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialTimeDeriv k (partialSnd (partialSnd U)) p =
      partialSnd (partialSnd (partialTimeDeriv k U)) p := by
  rw [partialTimeDeriv_partialSnd_eq hΩ (contDiffOn_partialSnd_nat hΩ hU) hp]
  exact partialSnd_congrOn hΩ hp fun q hq ↦
    partialTimeDeriv_partialSnd_eq hΩ (hU.of_le (by exact_mod_cast Nat.le_succ (k + 1))) hq

/-- General mixed commutation `∂_t^k ∂_x^r U = ∂_x^r ∂_t^k U` for `C^(k + r)` maps on open `Ω`. -/
theorem partialTimeDeriv_partialSpaceDeriv_eq {k r : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {U : ℝ × ℝ → E} (hU : ContDiffOn ℝ (k + r : ℕ) U Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialTimeDeriv k (partialSpaceDeriv r U) p =
      partialSpaceDeriv r (partialTimeDeriv k U) p := by
  induction r generalizing p with
  | zero =>
    rw [show partialSpaceDeriv 0 U = U from funext fun q ↦ partialSpaceDeriv_zero U q,
      partialSpaceDeriv_zero]
  | succ r ih =>
    rw [show partialSpaceDeriv (r + 1) U = partialSnd (partialSpaceDeriv r U) from
      funext fun q ↦ partialSpaceDeriv_succ r U q]
    have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) + (r : WithTop ℕ∞) =
        ((k + (r + 1) : ℕ) : WithTop ℕ∞) := by push_cast; ring
    rw [partialTimeDeriv_partialSnd_eq hΩ (ContDiffOn.partialSpaceDeriv (hcast ▸ hU) hΩ) hp,
      partialSnd_congrOn hΩ hp fun q hq ↦
        ih (hU.of_le (by exact_mod_cast Nat.add_le_add_left (Nat.le_succ r) k)) hq,
      ← partialSpaceDeriv_succ]

end MixedPartials

/-! ### 2. Recursive Cauchy--Kovalevskaya / Lie-Derivative PDE Jet Algorithm -/

section CauchyKovalevskayaAlgo

/-- Pack `(v, vx, vxx, t)` into a single `Fin (3 * m + 1) → α` vector. -/
def packJet {α : Type*} {m : ℕ} (v vx vxx : Fin m → α) (t : α) : Fin (3 * m + 1) → α :=
  fun idx ↦
    if h1 : (idx : ℕ) < m then v ⟨idx, h1⟩
    else if h2 : (idx : ℕ) < 2 * m then vx ⟨(idx : ℕ) - m, by omega⟩
    else if h3 : (idx : ℕ) < 3 * m then vxx ⟨(idx : ℕ) - 2 * m, by omega⟩
    else t

/-- Definitional characterization of `TaylorJet.packJet`. -/
theorem packJet_def {α : Type*} {m : ℕ} (v vx vxx : Fin m → α) (t : α) :
    packJet v vx vxx t = fun idx : Fin (3 * m + 1) ↦
      if h1 : (idx : ℕ) < m then v ⟨idx, h1⟩
      else if h2 : (idx : ℕ) < 2 * m then vx ⟨(idx : ℕ) - m, by omega⟩
      else if h3 : (idx : ℕ) < 3 * m then vxx ⟨(idx : ℕ) - 2 * m, by omega⟩
      else t := rfl

/-- Extract state `v`, `vx`, `vxx`, and time `t` from `Fin (3 * m + 1) → α`. -/
def unpackJetV {α : Type*} {m : ℕ} (w : Fin (3 * m + 1) → α) (j : Fin m) : α := w ⟨j, by omega⟩

/-- Extract the first spatial derivative component `vx` from `Fin (3 * m + 1) → α`. -/
def unpackJetVx {α : Type*} {m : ℕ} (w : Fin (3 * m + 1) → α) (j : Fin m) : α :=
  w ⟨m + j, by omega⟩

/-- Extract the second spatial derivative component `vxx` from `Fin (3 * m + 1) → α`. -/
def unpackJetVxx {α : Type*} {m : ℕ} (w : Fin (3 * m + 1) → α) (j : Fin m) : α :=
  w ⟨2 * m + j, by omega⟩

/-- Extract the time coordinate `t` from `Fin (3 * m + 1) → α`. -/
def unpackJetT {α : Type*} {m : ℕ} (w : Fin (3 * m + 1) → α) : α := w ⟨3 * m, by omega⟩

@[simp, grind =] theorem unpackJetV_packJet {α : Type*} {m : ℕ} (v vx vxx : Fin m → α) (t : α) :
    unpackJetV (packJet v vx vxx t) = v := by ext j; simp [unpackJetV, packJet, j.isLt]

@[simp, grind =] theorem unpackJetVx_packJet {α : Type*} {m : ℕ} (v vx vxx : Fin m → α) (t : α) :
    unpackJetVx (packJet v vx vxx t) = vx := by
  ext j; simp [unpackJetVx, packJet, show ¬ (m + (j : ℕ) < m) by omega,
    show m + (j : ℕ) < 2 * m by omega]

@[simp, grind =] theorem unpackJetVxx_packJet {α : Type*} {m : ℕ} (v vx vxx : Fin m → α) (t : α) :
    unpackJetVxx (packJet v vx vxx t) = vxx := by
  ext j; simp [unpackJetVxx, packJet, show ¬ (2 * m + (j : ℕ) < m) by omega,
    show ¬ (2 * m + (j : ℕ) < 2 * m) by omega, show 2 * m + (j : ℕ) < 3 * m by omega]

@[simp, grind =] theorem unpackJetT_packJet {α : Type*} {m : ℕ} (v vx vxx : Fin m → α) (t : α) :
    unpackJetT (packJet v vx vxx t) = t := by
  simp [unpackJetT, packJet, show ¬ (3 * m < m) by omega, show ¬ (3 * m < 2 * m) by omega]

/-- Pack the arguments of the PDE RHS `F` at fixed `x` as a map on `Fin (3 * m + 1) → ℝ`. -/
def packedRHS {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (x : ℝ) (w : Fin (3 * m + 1) → ℝ) : Fin m → ℝ :=
  F (unpackJetV w) (unpackJetVx w) (unpackJetVxx w) (unpackJetT w) x

/-- Definitional characterization of `TaylorJet.packedRHS`. -/
theorem packedRHS_def {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (x : ℝ) (w : Fin (3 * m + 1) → ℝ) :
    packedRHS F x w = F (unpackJetV w) (unpackJetVx w) (unpackJetVxx w) (unpackJetT w) x := rfl

@[simp, grind =] theorem packedRHS_packJet {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (v vx vxx : Fin m → ℝ) (t x : ℝ) :
    packedRHS F x (packJet v vx vxx t) = F v vx vxx t x := by simp [packedRHS_def]

private lemma contDiffAt_packJet {k m : ℕ} {v vx vxx : ℝ → Fin m → ℝ} {τ : ℝ → ℝ} {t₀ : ℝ}
    (hv : ContDiffAt ℝ k v t₀) (hvx : ContDiffAt ℝ k vx t₀)
    (hvxx : ContDiffAt ℝ k vxx t₀) (hτ : ContDiffAt ℝ k τ t₀) :
    ContDiffAt ℝ k (fun t ↦ packJet (v t) (vx t) (vxx t) (τ t)) t₀ := by
  refine contDiffAt_pi.mpr fun idx ↦ ?_
  by_cases h1 : (idx : ℕ) < m
  · simpa only [packJet_def, dite_eq_left h1] using (contDiffAt_pi.mp hv) ⟨idx, h1⟩
  · by_cases h2 : (idx : ℕ) < 2 * m
    · simpa only [packJet_def, dite_eq_right h1, dite_eq_left h2] using
        (contDiffAt_pi.mp hvx) ⟨(idx : ℕ) - m, by omega⟩
    · by_cases h3 : (idx : ℕ) < 3 * m
      · simpa only [packJet_def, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3] using
          (contDiffAt_pi.mp hvxx) ⟨(idx : ℕ) - 2 * m, by omega⟩
      · simpa only [packJet_def, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3] using hτ

private lemma contDiffAt_packedRHS {k m : ℕ}
    {F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ)}
    {v vx vxx : Fin m → ℝ} {t x : ℝ}
    (hF : ContDiffAt ℝ k (fun q : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2 x) (v, vx, vxx, t)) :
    ContDiffAt ℝ k (packedRHS F x) (packJet v vx vxx t) := by
  let U : (Fin (3 * m + 1) → ℝ) → (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × ℝ :=
    fun w ↦ (unpackJetV w, unpackJetVx w, unpackJetVxx w, unpackJetT w)
  have hU : ContDiff ℝ k U := (contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ (fun _ ↦ ℝ) _).prodMk
    ((contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ (fun _ ↦ ℝ) _).prodMk
    ((contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ (fun _ ↦ ℝ) _).prodMk
    (contDiff_apply ℝ (fun _ ↦ ℝ) _)))
  have hU0 : U (packJet v vx vxx t) = (v, vx, vxx, t) := by simp [U]
  exact (hU0 ▸ hF).comp (packJet v vx vxx t) hU.contDiffAt

/-- Lift the PDE RHS `F` to `TruncatedPolynomial ℝ K` on `(u, ux, uxx, ε)` at spatial point `x`. -/
noncomputable def jetEvalRHS (K : ℕ) {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (u ux uxx : Fin m → TruncatedPolynomial ℝ K) (x : ℝ) : Fin m → TruncatedPolynomial ℝ K :=
  vecSmoothJetLift K (packedRHS F x) (packJet u ux uxx (TruncatedPolynomial.eps ℝ K))

/-- Definitional characterization of `TaylorJet.jetEvalRHS`. -/
theorem jetEvalRHS_def (K : ℕ) {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (u ux uxx : Fin m → TruncatedPolynomial ℝ K) (x : ℝ) : jetEvalRHS K F u ux uxx x =
      vecSmoothJetLift K (packedRHS F x) (packJet u ux uxx (TruncatedPolynomial.eps ℝ K)) := rfl

/-- Coefficientwise spatial differentiation of `u : ℝ → Fin m → TruncatedPolynomial ℝ K`. -/
noncomputable def ckSpatialDeriv (K : ℕ) {m : ℕ}
    (u : ℝ → Fin m → TruncatedPolynomial ℝ K) (x : ℝ) (j : Fin m) : TruncatedPolynomial ℝ K :=
  TruncatedPolynomial.ofCoeff
    (fun i ↦ deriv (fun ξ ↦ TruncatedPolynomial.coeff (i : ℕ) (u ξ j)) x)

/-- Definitional characterization of `TaylorJet.ckSpatialDeriv`. -/
theorem ckSpatialDeriv_def (K : ℕ) {m : ℕ}
    (u : ℝ → Fin m → TruncatedPolynomial ℝ K) (x : ℝ) (j : Fin m) : ckSpatialDeriv K u x j =
      TruncatedPolynomial.ofCoeff
        (fun i ↦ deriv (fun ξ ↦ TruncatedPolynomial.coeff (i : ℕ) (u ξ j)) x) := rfl

@[simp, grind =]
theorem coeff_ckSpatialDeriv (k K : ℕ) {m : ℕ}
    (u : ℝ → Fin m → TruncatedPolynomial ℝ K) (x : ℝ) (j : Fin m) :
    TruncatedPolynomial.coeff k (ckSpatialDeriv K u x j) =
      if k ≤ K then deriv (fun ξ ↦ TruncatedPolynomial.coeff k (u ξ j)) x else 0 := by
  rw [ckSpatialDeriv_def, TruncatedPolynomial.coeff_ofCoeff]; split_ifs with hk <;> rfl

/-- Recursive Cauchy--Kovalevskaya PDE jet iteration: computes the stage-`i` truncated time Taylor
jet at `x` for RHS `F`, initial profile `g`, and truncation order `K`. -/
noncomputable def ckJetIter {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (g : ℝ → Fin m → ℝ) (K : ℕ) : ℕ → ℝ → Fin m → TruncatedPolynomial ℝ K
  | 0, x, j => algebraMap ℝ (TruncatedPolynomial ℝ K) (g x j)
  | i + 1, x, j =>
    let uPrev := ckJetIter F g K i
    let rhs := jetEvalRHS K F (uPrev x) (ckSpatialDeriv K uPrev x)
      (ckSpatialDeriv K (ckSpatialDeriv K uPrev) x) x
    uPrev x j + ((1 / ((i + 1 : ℕ) : ℝ)) • TruncatedPolynomial.coeff i (rhs j)) •
      (TruncatedPolynomial.eps ℝ K ^ (i + 1))

@[simp, grind =]
theorem ckJetIter_zero {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (g : ℝ → Fin m → ℝ) (K : ℕ) (x : ℝ) (j : Fin m) :
    ckJetIter F g K 0 x j = algebraMap ℝ (TruncatedPolynomial ℝ K) (g x j) := rfl

/-- Recursive step equation for `TaylorJet.ckJetIter`. -/
theorem ckJetIter_succ {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (g : ℝ → Fin m → ℝ) (K i : ℕ) (x : ℝ) (j : Fin m) :
    ckJetIter F g K (i + 1) x j = ckJetIter F g K i x j +
      ((1 / ((i + 1 : ℕ) : ℝ)) • TruncatedPolynomial.coeff i (jetEvalRHS K F (ckJetIter F g K i x)
        (ckSpatialDeriv K (ckJetIter F g K i) x)
        (ckSpatialDeriv K (ckSpatialDeriv K (ckJetIter F g K i)) x) x j)) •
        (TruncatedPolynomial.eps ℝ K ^ (i + 1)) := rfl

/-- Reconstructed `i`-th time derivative `∂_t^i Y(0, x)` from the Cauchy--Kovalevskaya recursion. -/
noncomputable def ckTimeDeriv {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (g : ℝ → Fin m → ℝ) (K : ℕ) : ℕ → ℝ → Fin m → ℝ
  | 0, x, j => g x j
  | i + 1, x, j =>
    let uPrev := ckJetIter F g K i
    let rhs := jetEvalRHS K F (uPrev x) (ckSpatialDeriv K uPrev x)
      (ckSpatialDeriv K (ckSpatialDeriv K uPrev) x) x
    (i ! : ℝ) * TruncatedPolynomial.coeff i (rhs j)

@[simp, grind =]
theorem ckTimeDeriv_zero {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (g : ℝ → Fin m → ℝ) (K : ℕ) (x : ℝ) (j : Fin m) :
    ckTimeDeriv F g K 0 x j = g x j := rfl

/-- Recursive step equation for `TaylorJet.ckTimeDeriv`. -/
theorem ckTimeDeriv_succ {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (g : ℝ → Fin m → ℝ) (K i : ℕ) (x : ℝ) (j : Fin m) :
    ckTimeDeriv F g K (i + 1) x j = (i ! : ℝ) * TruncatedPolynomial.coeff i (jetEvalRHS K F
      (ckJetIter F g K i x) (ckSpatialDeriv K (ckJetIter F g K i) x)
      (ckSpatialDeriv K (ckSpatialDeriv K (ckJetIter F g K i)) x) x j) := rfl

private lemma ckSpatialDeriv_step_of_eqOn_ball {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K i m : ℕ}
    (hik : i ≤ K) (Z : ℝ × ℝ → Fin m → ℝ) (hZ : ContDiffOn ℝ (i + 1 : ℕ) Z Ω)
    {x₀ δ : ℝ} (hball : ∀ ξ ∈ Metric.ball x₀ δ, (0, ξ) ∈ Ω)
    (u : ℝ → Fin m → TruncatedPolynomial ℝ K)
    (hu_le : ∀ ξ ∈ Metric.ball x₀ δ, ∀ j : Fin m, ∀ r ≤ i,
      TruncatedPolynomial.coeff r (u ξ j) =
        iteratedDeriv r (fun t ↦ Z (t, ξ) j) 0 / (r ! : ℝ))
    (hu_gt : ∀ ξ ∈ Metric.ball x₀ δ, ∀ j : Fin m, ∀ r, i < r →
      TruncatedPolynomial.coeff r (u ξ j) = 0) :
    (∀ ξ ∈ Metric.ball x₀ δ, ∀ j : Fin m, ∀ r ≤ i,
      TruncatedPolynomial.coeff r (ckSpatialDeriv K u ξ j) =
        iteratedDeriv r (fun t ↦ partialSnd Z (t, ξ) j) 0 / (r ! : ℝ)) ∧
    (∀ ξ ∈ Metric.ball x₀ δ, ∀ j : Fin m, ∀ r, i < r →
      TruncatedPolynomial.coeff r (ckSpatialDeriv K u ξ j) = 0) := by
  refine ⟨fun ξ hξ j r hri ↦ ?_, fun ξ hξ j r hir ↦ ?_⟩
  · have hball_nhds : Metric.ball x₀ δ ∈ 𝓝 ξ := Metric.isOpen_ball.mem_nhds hξ
    rw [coeff_ckSpatialDeriv, ite_eq_left (hri.trans hik)]
    have hev : (fun η ↦ TruncatedPolynomial.coeff r (u η j)) =ᶠ[𝓝 ξ]
        fun η ↦ partialTimeDeriv r Z (0, η) j / (r ! : ℝ) := by
      filter_upwards [hball_nhds] with η hη
      rw [hu_le η hη j r hri, partialTimeDeriv_pi_apply hΩ
        (hZ.of_le (by exact_mod_cast (by omega : r ≤ i + 1))) (hball η hη) j, partialTimeDeriv_def]
    rw [hev.deriv_eq]
    have hZr1 : ContDiffOn ℝ (r + 1 : ℕ) Z Ω :=
      hZ.of_le (by exact_mod_cast (by omega : r + 1 ≤ i + 1))
    have hcast1 : (1 : WithTop ℕ∞) + (r : WithTop ℕ∞) = ((r + 1 : ℕ) : WithTop ℕ∞) := by
      push_cast; ring
    have hTr_cd : ContDiffOn ℝ 1 (partialTimeDeriv r Z) Ω :=
      ContDiffOn.partialTimeDeriv (hcast1 ▸ hZr1) hΩ
    have hdiv : (fun η ↦ partialTimeDeriv r Z (0, η) j / (r ! : ℝ)) =
        fun η ↦ (r ! : ℝ)⁻¹ * partialTimeDeriv r Z (0, η) j := funext fun η ↦ div_eq_inv_mul _ _
    rw [hdiv, deriv_const_mul_field, ← partialSnd_def (fun q ↦ partialTimeDeriv r Z q j) (0, ξ),
      ← partialSnd_pi_apply hΩ hTr_cd (hball ξ hξ) j,
      ← partialTimeDeriv_partialSnd_eq hΩ hZr1 (hball ξ hξ),
      partialTimeDeriv_pi_apply hΩ (contDiffOn_partialSnd_nat hΩ hZr1) (hball ξ hξ) j,
      partialTimeDeriv_def]
    ring
  · have hball_nhds : Metric.ball x₀ δ ∈ 𝓝 ξ := Metric.isOpen_ball.mem_nhds hξ
    rw [coeff_ckSpatialDeriv]
    split_ifs with hrK
    · have hev : (fun η ↦ TruncatedPolynomial.coeff r (u η j)) =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hball_nhds] with η hη using hu_gt η hη j r hir
      rw [hev.deriv_eq, deriv_const]
    · rfl

private lemma ckJetIter_eqOn_ball_ind {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (g : ℝ → Fin m → ℝ) (Y : ℝ × ℝ → Fin m → ℝ) {x₀ δ : ℝ}
    (hball_Ω : ∀ ξ ∈ Metric.ball x₀ δ, (0, ξ) ∈ Ω)
    (hY : ContDiffOn ℝ (K + 2 : ℕ) Y Ω)
    (hg : ∀ x, (0, x) ∈ Ω → Y (0, x) = g x)
    (hpde : ∀ p ∈ Ω,
      partialFst Y p = F (Y p) (partialSnd Y p) (partialSnd (partialSnd Y) p) p.1 p.2)
    (hball_F : ∀ ξ ∈ Metric.ball x₀ δ,
      ContDiffAt ℝ K
        (fun q : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2 ξ)
        (Y (0, ξ), partialSnd Y (0, ξ), partialSnd (partialSnd Y) (0, ξ), 0)) :
    ∀ (i : ℕ) (_ : i ≤ K) (ξ : ℝ) (_ : ξ ∈ Metric.ball x₀ δ) (j : Fin m),
      (∀ r ≤ i, TruncatedPolynomial.coeff r (ckJetIter F g K i ξ j) =
        iteratedDeriv r (fun t ↦ Y (t, ξ) j) 0 / (r ! : ℝ)) ∧
      (∀ r, i < r → TruncatedPolynomial.coeff r (ckJetIter F g K i ξ j) = 0) ∧
      ckTimeDeriv F g K i ξ j = iteratedDeriv i (fun t ↦ Y (t, ξ) j) 0 := by
  intro i
  induction i with
  | zero =>
    intro _ ξ hξ j
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, ?_⟩
    · obtain rfl := Nat.le_zero.mp hr
      rw [ckJetIter_zero, TruncatedPolynomial.coeff_algebraMap, ite_eq_left rfl, iteratedDeriv_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, ← congrFun (hg ξ (hball_Ω ξ hξ)) j]
    · rw [ckJetIter_zero, TruncatedPolynomial.coeff_algebraMap, ite_eq_right (by omega)]
    · rw [ckTimeDeriv_zero, iteratedDeriv_zero, ← congrFun (hg ξ (hball_Ω ξ hξ)) j]
  | succ i ih =>
    intro hiK ξ hξ j
    have hik : i < K := Nat.lt_of_succ_le hiK
    have hih := ih hik.le
    have hu_le : ∀ η ∈ Metric.ball x₀ δ, ∀ j' : Fin m, ∀ r ≤ i,
        TruncatedPolynomial.coeff r (ckJetIter F g K i η j') =
          iteratedDeriv r (fun t ↦ Y (t, η) j') 0 / (r ! : ℝ) := fun η hη j' ↦ (hih η hη j').1
    have hu_gt : ∀ η ∈ Metric.ball x₀ δ, ∀ j' : Fin m, ∀ r, i < r →
        TruncatedPolynomial.coeff r (ckJetIter F g K i η j') = 0 := fun η hη j' ↦ (hih η hη j').2.1
    have hstep1 := ckSpatialDeriv_step_of_eqOn_ball hΩ hik.le Y
      (hY.of_le (by exact_mod_cast (by omega : i + 1 ≤ K + 2))) hball_Ω
      (ckJetIter F g K i) hu_le hu_gt
    have hstep2 := ckSpatialDeriv_step_of_eqOn_ball hΩ hik.le (partialSnd Y)
      (contDiffOn_partialSnd_nat hΩ (hY.of_le (by exact_mod_cast (by omega : i + 2 ≤ K + 2))))
      hball_Ω (ckSpatialDeriv K (ckJetIter F g K i)) hstep1.1 hstep1.2
    have hYsnd_K := contDiffOn_partialSnd_nat hΩ hY
    have hYsnd2_K := contDiffOn_partialSnd_nat hΩ hYsnd_K
    let yξ : ℝ → Fin (3 * m + 1) → ℝ :=
      fun t ↦ packJet (Y (t, ξ)) (partialSnd Y (t, ξ)) (partialSnd (partialSnd Y) (t, ξ)) t
    have hyξ_cd : ContDiffAt ℝ i yξ 0 := by
      have hslice : ∀ {Z : ℝ × ℝ → Fin m → ℝ}, ContDiffOn ℝ (i : ℕ) Z Ω →
          ContDiffAt ℝ i (fun t ↦ Z (t, ξ)) 0 := fun hZ ↦
        (hZ.contDiffAt (hΩ.mem_nhds (hball_Ω ξ hξ))).comp 0 (contDiffAt_id.prodMk contDiffAt_const)
      exact contDiffAt_packJet
        (hslice (hY.of_le (by exact_mod_cast (by omega : i ≤ K + 2))))
        (hslice (hYsnd_K.of_le (by exact_mod_cast (by omega : i ≤ K + 1))))
        (hslice (hYsnd2_K.of_le (by exact_mod_cast hik.le))) contDiffAt_id
    let wJet := packJet (ckJetIter F g K i ξ) (ckSpatialDeriv K (ckJetIter F g K i) ξ)
      (ckSpatialDeriv K (ckSpatialDeriv K (ckJetIter F g K i)) ξ) (TruncatedPolynomial.eps ℝ K)
    have hwJet0 : (fun idx ↦ TruncatedPolynomial.coeff 0 (wJet idx)) =
        packJet (Y (0, ξ)) (partialSnd Y (0, ξ)) (partialSnd (partialSnd Y) (0, ξ)) 0 := by
      ext idx; simp only [wJet, packJet_def]; split_ifs with h1 h2 h3
      · simpa using hu_le ξ hξ ⟨idx, h1⟩ 0 (Nat.zero_le i)
      · simpa using hstep1.1 ξ hξ ⟨(idx : ℕ) - m, by omega⟩ 0 (Nat.zero_le i)
      · simpa using hstep2.1 ξ hξ ⟨(idx : ℕ) - 2 * m, by omega⟩ 0 (Nat.zero_le i)
      · simp
    have hpacked_cd : ContDiffAt ℝ i (packedRHS F ξ)
        (fun idx ↦ TruncatedPolynomial.coeff 0 (wJet idx)) :=
      hwJet0 ▸ contDiffAt_packedRHS ((hball_F ξ hξ).of_le (by exact_mod_cast hik.le))
    have htrunc_w : ∀ idx : Fin (3 * m + 1), TruncatedPolynomial.truncMap hik.le (wJet idx) =
        TruncatedPolynomial.truncMap hik.le (vecTaylorJet K yξ 0 idx) := by
      intro idx; apply TruncatedPolynomial.ext; intro r hri
      rw [TruncatedPolynomial.coeff_truncMap_of_le hik.le hri,
        TruncatedPolynomial.coeff_truncMap_of_le hik.le hri,
        coeff_vecTaylorJet_of_le (hri.trans hik.le)]
      simp only [wJet, yξ, packJet_def]; split_ifs with h1 h2 h3
      · exact hu_le ξ hξ ⟨idx, h1⟩ r hri
      · exact hstep1.1 ξ hξ ⟨(idx : ℕ) - m, by omega⟩ r hri
      · exact hstep2.1 ξ hξ ⟨(idx : ℕ) - 2 * m, by omega⟩ r hri
      · rw [← taylorJet_id_at_zero K, coeff_taylorJet_of_le (hri.trans hik.le)]; rfl
    have hcongr := vecSmoothJetLift_congr_truncMap hik.le (packedRHS F ξ) wJet yξ
      hpacked_cd hyξ_cd htrunc_w j
    have hrhs_coeff : TruncatedPolynomial.coeff i
        (jetEvalRHS K F (ckJetIter F g K i ξ) (ckSpatialDeriv K (ckJetIter F g K i) ξ)
          (ckSpatialDeriv K (ckSpatialDeriv K (ckJetIter F g K i)) ξ) ξ j) =
        iteratedDeriv (i + 1) (fun t ↦ Y (t, ξ) j) 0 / (i ! : ℝ) := by
      have hc_i := congrArg (TruncatedPolynomial.coeff i) hcongr
      rw [TruncatedPolynomial.coeff_truncMap_of_le hik.le (le_refl i),
        TruncatedPolynomial.coeff_truncMap_of_le hik.le (le_refl i),
        coeff_vecTaylorJet_of_le hik.le] at hc_i
      change TruncatedPolynomial.coeff i
        (jetEvalRHS K F (ckJetIter F g K i ξ) (ckSpatialDeriv K (ckJetIter F g K i) ξ)
          (ckSpatialDeriv K (ckSpatialDeriv K (ckJetIter F g K i)) ξ) ξ j) =
        iteratedDeriv i (fun t ↦ packedRHS F ξ (yξ t) j) 0 / (i ! : ℝ) at hc_i
      rw [hc_i]; congr 1
      have hev_t : (fun t ↦ packedRHS F ξ (yξ t) j) =ᶠ[𝓝 0]
          fun t ↦ deriv (fun s ↦ Y (s, ξ) j) t := by
        filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (hΩ.mem_nhds (hball_Ω ξ hξ))] with t ht
        have ht' : (t, ξ) ∈ Ω := ht
        rw [show packedRHS F ξ (yξ t) j =
            F (Y (t, ξ)) (partialSnd Y (t, ξ)) (partialSnd (partialSnd Y) (t, ξ)) t ξ j from
              congrFun (packedRHS_packJet F _ _ _ t ξ) j,
          ← hpde (t, ξ) ht',
          partialFst_pi_apply hΩ (hY.of_le (by exact_mod_cast (by omega : 1 ≤ K + 2))) ht' j,
          partialFst_def]
      rw [hev_t.iteratedDeriv_eq i, ← iteratedDeriv_succ']
    refine ⟨fun r hr ↦ ?_, fun r hir ↦ ?_, ?_⟩
    · rw [ckJetIter_succ, TruncatedPolynomial.coeff_add, TruncatedPolynomial.coeff_smul,
        TruncatedPolynomial.coeff_eps_pow]
      rcases Nat.lt_or_eq_of_le hr with hri | rfl
      · have hri' : r ≤ i := Nat.lt_succ_iff.mp hri
        simp only [Nat.ne_of_lt hri, false_and, ↓reduceIte, mul_zero, add_zero]
        exact hu_le ξ hξ j r hri'
      · rw [ite_eq_left ⟨rfl, hiK⟩, mul_one, hu_gt ξ hξ j (i + 1) (Nat.lt_succ_self i), zero_add,
          hrhs_coeff, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
        have hfi : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        field_simp
    · rw [ckJetIter_succ, TruncatedPolynomial.coeff_add, TruncatedPolynomial.coeff_smul,
        TruncatedPolynomial.coeff_eps_pow, hu_gt ξ hξ j r (by omega), zero_add,
        ite_eq_right (fun h ↦ by omega), mul_zero]
    · rw [ckTimeDeriv_succ, hrhs_coeff]
      have hfi : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      field_simp

/-- **Exactness of recursive Cauchy--Kovalevskaya jet iteration**: for open `Ω ⊆ ℝ × ℝ` with
`(0, x₀) ∈ Ω`, if `Y ∈ C^(K+2)(Ω; Fin m → ℝ)` satisfies `Y (0, x) = g x` and solves
`∂_t Y = F (Y, Y_x, Y_{xx}, t, x)` on `Ω`, and `F` is jointly `C^K` near
`(Y (0, x₀), Y_x (0, x₀), Y_{xx} (0, x₀), 0, x₀)`, then for every `i ≤ K` and component `j`,
`ckJetIter F g K i x₀ j` agrees with `taylorJet K (fun t ↦ Y (t, x₀) j) 0` up to order `i`,
vanishes above `i`, and `ckTimeDeriv F g K i x₀ j = iteratedDeriv i (fun t ↦ Y (t, x₀) j) 0`. -/
theorem ckJetIter_eq_taylorJet {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (g : ℝ → Fin m → ℝ) (Y : ℝ × ℝ → Fin m → ℝ) (x₀ : ℝ) (hx₀ : (0, x₀) ∈ Ω)
    (hY : ContDiffOn ℝ (K + 2 : ℕ) Y Ω) (hg : ∀ x, (0, x) ∈ Ω → Y (0, x) = g x)
    (hpde : ∀ p ∈ Ω,
      partialFst Y p = F (Y p) (partialSnd Y p) (partialSnd (partialSnd Y) p) p.1 p.2)
    (hF : ContDiffAt ℝ K (fun q : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × ℝ × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, x₀), partialSnd Y (0, x₀), partialSnd (partialSnd Y) (0, x₀), 0, x₀)) :
    ∀ (i : ℕ) (hi : i ≤ K) (j : Fin m),
      TruncatedPolynomial.truncMap hi (ckJetIter F g K i x₀ j) =
        TruncatedPolynomial.truncMap hi (taylorJet K (fun t ↦ Y (t, x₀) j) 0) ∧
      (∀ r, i < r → TruncatedPolynomial.coeff r (ckJetIter F g K i x₀ j) = 0) ∧
      ckTimeDeriv F g K i x₀ j = iteratedDeriv i (fun t ↦ Y (t, x₀) j) 0 := by
  obtain ⟨U, hUo, hp₀U, hFU⟩ := hF.contDiffOn' le_rfl (by simp)
  simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hFU
  have hY2 : ContDiffOn ℝ 2 Y Ω := hY.of_le (by exact_mod_cast (by omega : 2 ≤ K + 2))
  have hYsnd_cd1 := contDiffOn_partialSnd_nat hΩ hY2
  have hYsnd2_cd0 := contDiffOn_partialSnd_nat hΩ hYsnd_cd1
  let basePt : ℝ → (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × ℝ × ℝ :=
    fun ξ ↦ (Y (0, ξ), partialSnd Y (0, ξ), partialSnd (partialSnd Y) (0, ξ), 0, ξ)
  have hslice_cont : ContinuousAt (fun ξ : ℝ ↦ ((0 : ℝ), ξ)) x₀ :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hbase_cont : ContinuousAt basePt x₀ :=
    (hY.continuousOn.continuousAt (hΩ.mem_nhds hx₀) |>.comp hslice_cont).prodMk
      ((hYsnd_cd1.continuousOn.continuousAt (hΩ.mem_nhds hx₀) |>.comp hslice_cont).prodMk
      ((hYsnd2_cd0.continuousOn.continuousAt (hΩ.mem_nhds hx₀) |>.comp hslice_cont).prodMk
      (continuousAt_const.prodMk continuousAt_id)))
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (hslice_cont.preimage_mem_nhds (hΩ.mem_nhds hx₀))
    (hbase_cont.preimage_mem_nhds (hUo.mem_nhds hp₀U)))
  have hball_F : ∀ ξ ∈ Metric.ball x₀ δ,
      ContDiffAt ℝ K
        (fun q : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2 ξ)
        (Y (0, ξ), partialSnd Y (0, ξ), partialSnd (partialSnd Y) (0, ξ), 0) := by
    intro ξ hξ
    have hemb : ContDiff ℝ K (fun q : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × ℝ ↦
        (q.1, q.2.1, q.2.2.1, q.2.2.2, ξ)) := by fun_prop
    exact (hFU.contDiffAt (hUo.mem_nhds (hball_sub hξ).2)).comp
      (Y (0, ξ), partialSnd Y (0, ξ), partialSnd (partialSnd Y) (0, ξ), 0) hemb.contDiffAt
  intro i hi j
  have hres := ckJetIter_eqOn_ball_ind hΩ F g Y (fun ξ hξ ↦ (hball_sub hξ).1) hY hg hpde
    hball_F i hi x₀ (Metric.mem_ball_self hδ) j
  refine ⟨?_, hres.2.1, hres.2.2⟩
  apply TruncatedPolynomial.ext; intro r hri
  rw [TruncatedPolynomial.coeff_truncMap_of_le hi hri,
    TruncatedPolynomial.coeff_truncMap_of_le hi hri, coeff_taylorJet_of_le (hri.trans hi)]
  exact hres.1 r hri

/-- At `i = K`, `ckJetIter F g K K x₀ j = taylorJet K (fun t ↦ Y (t, x₀) j) 0`. -/
theorem ckJetIter_self_eq_taylorJet {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (g : ℝ → Fin m → ℝ) (Y : ℝ × ℝ → Fin m → ℝ) (x₀ : ℝ) (hx₀ : (0, x₀) ∈ Ω)
    (hY : ContDiffOn ℝ (K + 2 : ℕ) Y Ω) (hg : ∀ x, (0, x) ∈ Ω → Y (0, x) = g x)
    (hpde : ∀ p ∈ Ω,
      partialFst Y p = F (Y p) (partialSnd Y p) (partialSnd (partialSnd Y) p) p.1 p.2)
    (hF : ContDiffAt ℝ K (fun q : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × ℝ × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, x₀), partialSnd Y (0, x₀), partialSnd (partialSnd Y) (0, x₀), 0, x₀)) (j : Fin m) :
    ckJetIter F g K K x₀ j = taylorJet K (fun t ↦ Y (t, x₀) j) 0 := by
  simpa only [TruncatedPolynomial.truncMap_refl, AlgHom.id_apply] using
    (ckJetIter_eq_taylorJet hΩ F g Y x₀ hx₀ hY hg hpde hF K (le_refl K) j).1

/-- For `i ≤ K`, `ckTimeDeriv F g K i x₀ j` equals `iteratedDeriv i (fun t ↦ Y (t, x₀) j) 0`. -/
theorem ckTimeDeriv_eq_iteratedDeriv {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (g : ℝ → Fin m → ℝ) (Y : ℝ × ℝ → Fin m → ℝ) (x₀ : ℝ) (hx₀ : (0, x₀) ∈ Ω)
    (hY : ContDiffOn ℝ (K + 2 : ℕ) Y Ω) (hg : ∀ x, (0, x) ∈ Ω → Y (0, x) = g x)
    (hpde : ∀ p ∈ Ω,
      partialFst Y p = F (Y p) (partialSnd Y p) (partialSnd (partialSnd Y) p) p.1 p.2)
    (hF : ContDiffAt ℝ K (fun q : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × ℝ × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, x₀), partialSnd Y (0, x₀), partialSnd (partialSnd Y) (0, x₀), 0, x₀))
    {i : ℕ} (hi : i ≤ K) (j : Fin m) :
    ckTimeDeriv F g K i x₀ j = iteratedDeriv i (fun t ↦ Y (t, x₀) j) 0 :=
  (ckJetIter_eq_taylorJet hΩ F g Y x₀ hx₀ hY hg hpde hF i hi j).2.2

/-- **Quantitative Taylor error bound for Cauchy--Kovalevskaya jet iteration**: along a vertical
segment `uIcc 0 t ×ˢ {x₀} ⊆ Ω` on which `|∂_t^(K+1) Y(s, x₀)_j| ≤ M`, evaluating `ckJetIter` at
`t` approximates `Y (t, x₀) j` with error at most `M * |t|^(K+1) / (K+1)!`. -/
theorem abs_sub_eval_ckJetIter_le {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → (Fin m → ℝ))
    (g : ℝ → Fin m → ℝ) (Y : ℝ × ℝ → Fin m → ℝ) (x₀ t M : ℝ) (j : Fin m)
    (hseg : ∀ s ∈ uIcc 0 t, (s, x₀) ∈ Ω)
    (hY : ContDiffOn ℝ (K + 2 : ℕ) Y Ω) (hg : ∀ x, (0, x) ∈ Ω → Y (0, x) = g x)
    (hpde : ∀ p ∈ Ω,
      partialFst Y p = F (Y p) (partialSnd Y p) (partialSnd (partialSnd Y) p) p.1 p.2)
    (hF : ContDiffAt ℝ K (fun q : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × ℝ × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, x₀), partialSnd Y (0, x₀), partialSnd (partialSnd Y) (0, x₀), 0, x₀))
    (hM : ∀ s ∈ uIoo 0 t, |iteratedDeriv (K + 1) (fun τ ↦ Y (τ, x₀) j) s| ≤ M) :
    |Y (t, x₀) j - (ckJetIter F g K K x₀ j).eval t| ≤ M * |t| ^ (K + 1) / (K + 1)! := by
  rw [ckJetIter_self_eq_taylorJet hΩ F g Y x₀ (hseg 0 left_mem_uIcc) hY hg hpde hF j]
  have hY_slice : ∀ s ∈ uIcc 0 t, ContDiffAt ℝ (K + 1) (fun τ ↦ Y (τ, x₀) j) s := fun s hs ↦
    ((ContinuousLinearMap.proj (R := ℝ) j).contDiff.contDiffAt.comp (s, x₀)
      ((hY.of_le (by exact_mod_cast Nat.le_succ (K + 1))).contDiffAt
        (hΩ.mem_nhds (hseg s hs)))).comp s (contDiffAt_id.prodMk contDiffAt_const)
  simpa only [sub_zero] using abs_sub_eval_taylorJet_le hY_slice hM

end CauchyKovalevskayaAlgo

/-! ### 3. Second-Order-in-Time PDE System Equivalence -/

section SecondOrderPDE

/-- **Second-order-in-time PDE equivalence**: on open `Ω`, a `C^2` function `U` solves
$U_{tt} = G(U, U_t, U_x, U_{tx}, U_{xx}, t, x)$ iff there exists `V ∈ C^1(Ω)` solving
`U_t = V` and `V_t = G(U, V, U_x, V_x, U_{xx}, t, x)`. -/
theorem secondOrderPDESystem_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (G : E → E → E → E → E → ℝ → ℝ → E)
    {U : ℝ × ℝ → E} (hU : ContDiffOn ℝ 2 U Ω) :
    (∀ p ∈ Ω, partialFst (partialFst U) p =
      G (U p) (partialFst U p) (partialSnd U p) (partialFst (partialSnd U) p)
        (partialSnd (partialSnd U) p) p.1 p.2) ↔
    ∃ V : ℝ × ℝ → E, ContDiffOn ℝ 1 V Ω ∧
      (∀ p ∈ Ω, partialFst U p = V p) ∧
      (∀ p ∈ Ω, partialFst V p =
        G (U p) (V p) (partialSnd U p) (partialSnd V p)
          (partialSnd (partialSnd U) p) p.1 p.2) := by
  constructor
  · intro hpde
    refine ⟨partialFst U, hU.partialFst hΩ, fun _ _ ↦ rfl, fun p hp ↦ ?_⟩
    rw [hpde p hp, partialFst_partialSnd_eq_partialSnd_partialFst hΩ hU hp]
  · rintro ⟨V, _, hUV, hV⟩ p hp
    rw [partialFst_congrOn hΩ hp hUV, hV p hp, ← hUV p hp,
      ← partialSnd_congrOn hΩ hp hUV, partialFst_partialSnd_eq_partialSnd_partialFst hΩ hU hp]

/-- Join two `m`-vectors `(u, v)` into a `2 * m`-vector in `Fin (2 * m) → α`. -/
def joinPair {α : Type*} {m : ℕ} (u v : Fin m → α) : Fin (2 * m) → α :=
  fun idx ↦ if h : (idx : ℕ) < m then u ⟨idx, h⟩ else v ⟨(idx : ℕ) - m, by omega⟩

/-- Extract the first `m` coordinates from a `2 * m`-vector. -/
def splitPairFst {α : Type*} {m : ℕ} (w : Fin (2 * m) → α) (j : Fin m) : α := w ⟨j, by omega⟩

/-- Extract the second `m` coordinates from a `2 * m`-vector. -/
def splitPairSnd {α : Type*} {m : ℕ} (w : Fin (2 * m) → α) (j : Fin m) : α :=
  w ⟨m + j, by omega⟩

@[simp, grind =] theorem splitPairFst_joinPair {α : Type*} {m : ℕ} (u v : Fin m → α) :
    splitPairFst (joinPair u v) = u := by ext j; simp [splitPairFst, joinPair, j.isLt]

@[simp, grind =] theorem splitPairSnd_joinPair {α : Type*} {m : ℕ} (u v : Fin m → α) :
    splitPairSnd (joinPair u v) = v := by
  ext j; simp [splitPairSnd, joinPair, show ¬ (m + (j : ℕ) < m) by omega]

/-- Convert the RHS `G(U, U_t, U_x, U_{tx}, U_{xx}, t, x)` of a second-order-in-time `m`-component
PDE into the `2 * m`-component first-order RHS for `(U, V)`. -/
def secondOrderToFirstOrderRHS {m : ℕ}
    (G : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ →
      (Fin m → ℝ)) :
    (Fin (2 * m) → ℝ) → (Fin (2 * m) → ℝ) → (Fin (2 * m) → ℝ) → ℝ → ℝ → (Fin (2 * m) → ℝ) :=
  fun y yx yxx t x ↦
    joinPair (splitPairSnd y)
      (G (splitPairFst y) (splitPairSnd y) (splitPairFst yx) (splitPairSnd yx)
        (splitPairFst yxx) t x)

private lemma contDiffOn_joinPair {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} {m : ℕ}
    {u v : ℝ × ℝ → Fin m → ℝ} (hu : ContDiffOn ℝ n u Ω) (hv : ContDiffOn ℝ n v Ω) :
    ContDiffOn ℝ n (fun q ↦ joinPair (u q) (v q)) Ω := by
  refine contDiffOn_pi.mpr fun idx ↦ ?_
  by_cases h1 : (idx : ℕ) < m
  · rw [show (fun q ↦ joinPair (u q) (v q) idx) = fun q ↦ u q ⟨idx, h1⟩ from
      funext fun q ↦ by simp [joinPair, h1]]; exact (contDiffOn_pi.mp hu) ⟨idx, h1⟩
  · rw [show (fun q ↦ joinPair (u q) (v q) idx) = fun q ↦ v q ⟨(idx : ℕ) - m, by omega⟩ from
      funext fun q ↦ by simp [joinPair, h1]]; exact (contDiffOn_pi.mp hv) ⟨(idx : ℕ) - m, by omega⟩

/-- `Y p := joinPair (U p) (partialFst U p)` solves the first-order system
`partialFst Y = secondOrderToFirstOrderRHS G (...)` on open `Ω` iff `U` solves
`U_{tt} = G(U, U_t, U_x, U_{tx}, U_{xx}, t, x)` on `Ω`. -/
theorem secondOrder_solves_firstOrder_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {m : ℕ}
    (G : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ →
      (Fin m → ℝ))
    {U : ℝ × ℝ → Fin m → ℝ} (hU : ContDiffOn ℝ 3 U Ω) :
    (∀ p ∈ Ω, partialFst (fun q ↦ joinPair (U q) (partialFst U q)) p =
      secondOrderToFirstOrderRHS G (joinPair (U p) (partialFst U p))
        (partialSnd (fun q ↦ joinPair (U q) (partialFst U q)) p)
        (partialSnd (partialSnd (fun q ↦ joinPair (U q) (partialFst U q))) p) p.1 p.2) ↔
    (∀ p ∈ Ω, partialFst (partialFst U) p =
      G (U p) (partialFst U p) (partialSnd U p) (partialFst (partialSnd U) p)
        (partialSnd (partialSnd U) p) p.1 p.2) := by
  let Y : ℝ × ℝ → Fin (2 * m) → ℝ := fun q ↦ joinPair (U q) (partialFst U q)
  have hU2 : ContDiffOn ℝ 2 U Ω := hU.of_le (by norm_num)
  have hUt2 : ContDiffOn ℝ 2 (partialFst U) Ω :=
    ((by norm_num : (2 : WithTop ℕ∞) + 1 = 3) ▸ hU).partialFst hΩ
  have hY_cd2 : ContDiffOn ℝ 2 Y Ω := contDiffOn_joinPair hU2 hUt2
  have hY_cd1 : ContDiffOn ℝ 1 Y Ω := hY_cd2.of_le (by norm_num)
  have hYsnd_cd1 := contDiffOn_partialSnd_nat hΩ hY_cd2
  have hU1 : ContDiffOn ℝ 1 U Ω := hU.of_le (by norm_num)
  have hUt1 : ContDiffOn ℝ 1 (partialFst U) Ω := hUt2.of_le (by norm_num)
  have hFst_join : ∀ p ∈ Ω,
      partialFst Y p = joinPair (partialFst U p) (partialFst (partialFst U) p) := by
    intro p hp; ext idx; rw [partialFst_pi_apply hΩ hY_cd1 hp idx]
    by_cases h1 : (idx : ℕ) < m
    · rw [partialFst_congrOn hΩ hp (G := fun q ↦ U q ⟨idx, h1⟩)
        (fun q _ ↦ by simp [Y, joinPair, h1]), ← partialFst_pi_apply hΩ hU1 hp ⟨idx, h1⟩]
      simp [joinPair, h1]
    · rw [partialFst_congrOn hΩ hp (G := fun q ↦ partialFst U q ⟨(idx : ℕ) - m, by omega⟩)
        (fun q _ ↦ by simp [Y, joinPair, h1]),
        ← partialFst_pi_apply hΩ hUt1 hp ⟨(idx : ℕ) - m, by omega⟩]; simp [joinPair, h1]
  have hSnd_join : ∀ p ∈ Ω,
      partialSnd Y p = joinPair (partialSnd U p) (partialSnd (partialFst U) p) := by
    intro p hp; ext idx; rw [partialSnd_pi_apply hΩ hY_cd1 hp idx]
    by_cases h1 : (idx : ℕ) < m
    · rw [partialSnd_congrOn hΩ hp (G := fun q ↦ U q ⟨idx, h1⟩)
        (fun q _ ↦ by simp [Y, joinPair, h1]), ← partialSnd_pi_apply hΩ hU1 hp ⟨idx, h1⟩]
      simp [joinPair, h1]
    · rw [partialSnd_congrOn hΩ hp (G := fun q ↦ partialFst U q ⟨(idx : ℕ) - m, by omega⟩)
        (fun q _ ↦ by simp [Y, joinPair, h1]),
        ← partialSnd_pi_apply hΩ hUt1 hp ⟨(idx : ℕ) - m, by omega⟩]; simp [joinPair, h1]
  have hSnd2_fst : ∀ p ∈ Ω,
      splitPairFst (partialSnd (partialSnd Y) p) = partialSnd (partialSnd U) p := fun p hp ↦ by
    ext j
    rw [splitPairFst, partialSnd_pi_apply hΩ hYsnd_cd1 hp ⟨j, by omega⟩,
      partialSnd_congrOn hΩ hp (G := fun q ↦ partialSnd U q j) (fun q hq ↦ by
        dsimp only; rw [hSnd_join q hq]; simp [joinPair, j.isLt]),
      ← partialSnd_pi_apply hΩ (contDiffOn_partialSnd_nat hΩ hU2) hp j]
  have hRhs : ∀ p ∈ Ω,
      secondOrderToFirstOrderRHS G (Y p) (partialSnd Y p) (partialSnd (partialSnd Y) p) p.1 p.2 =
        joinPair (partialFst U p) (G (U p) (partialFst U p) (partialSnd U p)
          (partialFst (partialSnd U) p) (partialSnd (partialSnd U) p) p.1 p.2) := fun p hp ↦ by
    rw [secondOrderToFirstOrderRHS, splitPairFst_joinPair, splitPairSnd_joinPair,
      hSnd_join p hp, splitPairFst_joinPair, splitPairSnd_joinPair, hSnd2_fst p hp,
      partialFst_partialSnd_eq_partialSnd_partialFst hΩ hU2 hp]
  constructor
  · intro h p hp
    have hp1 : partialFst Y p = secondOrderToFirstOrderRHS G (Y p) (partialSnd Y p)
        (partialSnd (partialSnd Y) p) p.1 p.2 := h p hp
    rw [hFst_join p hp, hRhs p hp] at hp1
    simpa only [splitPairSnd_joinPair] using congrArg splitPairSnd hp1
  · intro h p hp
    change partialFst Y p = secondOrderToFirstOrderRHS G (Y p) (partialSnd Y p)
      (partialSnd (partialSnd Y) p) p.1 p.2
    rw [hFst_join p hp, hRhs p hp, h p hp]

end SecondOrderPDE

/-! ### 4. Under standard Lean axioms Non-Vacuity and Exact PDE Witnesses -/

section Witnesses

private lemma iteratedDeriv_exp_const_mul (c : ℝ) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ Real.exp (c * t)) = fun t ↦ c ^ m * Real.exp (c * t) := by
  induction m with
  | zero => ext t; simp
  | succ m ih =>
    ext t; rw [iteratedDeriv_succ, ih]
    exact (by simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      (((hasDerivAt_id t).const_mul c).exp).const_mul (c ^ m) :
        HasDerivAt (fun s : ℝ ↦ c ^ m * Real.exp (c * s))
          (c ^ (m + 1) * Real.exp (c * t)) t).deriv

private lemma iteratedDeriv_three_add_sq (x₀ s : ℝ) :
    iteratedDeriv 3 (fun τ : ℝ ↦ (τ + x₀) ^ 2) s = 0 := by
  have heq : (fun τ : ℝ ↦ (τ + x₀) ^ 2) = fun τ ↦ τ ^ 2 + (2 * x₀) * τ + x₀ ^ 2 := by
    ext τ; ring
  have h12 : ContDiffAt ℝ 3 (fun τ : ℝ ↦ τ ^ 2 + (2 * x₀) * τ) s :=
    ((contDiff_id.pow 2).add (contDiff_const.mul contDiff_id)).contDiffAt
  rw [heq, iteratedDeriv_fun_add h12 contDiffAt_const, iteratedDeriv_const,
    ite_eq_right (by norm_num), add_zero, iteratedDeriv_fun_add
      (contDiff_id.pow 2).contDiffAt (contDiff_const.mul contDiff_id).contDiffAt,
    show iteratedDeriv 3 (fun τ : ℝ ↦ τ ^ 2) s = 0 by rw [iteratedDeriv_pow]; simp,
    show iteratedDeriv 3 (fun τ : ℝ ↦ 2 * x₀ * τ) s = 0 by
      rw [iteratedDeriv_const_mul_field]; simp [iteratedDeriv_fun_id], add_zero]

private noncomputable def heatSinY (p : ℝ × ℝ) (_ : Fin 1) : ℝ := Real.exp (-p.1) * Real.sin p.2

private lemma heatSin_solves_pde (K : ℕ) (x₀ : ℝ) :
    ContDiffOn ℝ (K + 2 : ℕ) heatSinY univ ∧
    (∀ p ∈ (univ : Set (ℝ × ℝ)), partialFst heatSinY p =
      (fun (_ _ : Fin 1 → ℝ) (uxx : Fin 1 → ℝ) (_ _ : ℝ) ↦ uxx)
        (heatSinY p) (partialSnd heatSinY p) (partialSnd (partialSnd heatSinY) p) p.1 p.2) ∧
    ContDiffAt ℝ K (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ × ℝ ↦ q.2.2.1)
      (heatSinY (0, x₀), partialSnd heatSinY (0, x₀),
        partialSnd (partialSnd heatSinY) (0, x₀), 0, x₀) := by
  have hY : ContDiffOn ℝ (K + 2 : ℕ) heatSinY univ := contDiffOn_pi.mpr fun _ ↦
    (contDiff_fst.neg.exp.mul (Real.contDiff_sin.comp contDiff_snd)).contDiffOn
  refine ⟨hY, fun p _ ↦ ?_, (contDiff_pi.mpr fun j ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) j).comp
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).contDiffAt⟩
  ext j
  have hY2 : ContDiffOn ℝ 2 heatSinY univ := hY.of_le (by exact_mod_cast (by omega : 2 ≤ K + 2))
  have hY1 : ContDiffOn ℝ 1 heatSinY univ := hY.of_le (by exact_mod_cast (by omega : 1 ≤ K + 2))
  change partialFst heatSinY p j = partialSnd (partialSnd heatSinY) p j
  rw [partialFst_pi_apply isOpen_univ hY1 (mem_univ p) j, partialFst_def,
    partialSnd_pi_apply isOpen_univ (contDiffOn_partialSnd_nat isOpen_univ hY2) (mem_univ p) j,
    partialSnd_def, show (fun ξ : ℝ ↦ partialSnd heatSinY (p.1, ξ) j) =
        fun ξ ↦ Real.exp (-p.1) * Real.cos ξ from funext fun ξ ↦ by
      rw [partialSnd_pi_apply isOpen_univ hY1 (mem_univ (p.1, ξ)) j, partialSnd_def]
      exact ((Real.hasDerivAt_sin ξ).const_mul (Real.exp (-p.1))).deriv,
    (by simpa [heatSinY, mul_comm, mul_neg] using
      ((hasDerivAt_id p.1).neg.exp).mul_const (Real.sin p.2) :
        HasDerivAt (fun s : ℝ ↦ heatSinY (s, p.2) j)
          (-(Real.exp (-p.1) * Real.sin p.2)) p.1).deriv,
    (by simpa [mul_neg] using (Real.hasDerivAt_cos p.2).const_mul (Real.exp (-p.1)) :
        HasDerivAt (fun ξ : ℝ ↦ Real.exp (-p.1) * Real.cos ξ)
          (-(Real.exp (-p.1) * Real.sin p.2)) p.2).deriv]

/-- Linear ODE witness (`u_t = c * u` with `C^(K+2)` initial profile `g₀`): `ckTimeDeriv`
recovers `g₀ x₀ * c^i` for all `i ≤ K`. -/
theorem ckTimeDeriv_linear_ode_witness {K : ℕ} (c x₀ : ℝ) {g₀ : ℝ → ℝ}
    (hg₀ : ContDiff ℝ (K + 2 : ℕ) g₀) :
    ∀ i ≤ K, ckTimeDeriv (fun (u : Fin 1 → ℝ) _ _ _ _ j ↦ c * u j)
        (fun x _ ↦ g₀ x) K i x₀ 0 = g₀ x₀ * c ^ i := by
  let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ → (Fin 1 → ℝ) :=
    fun u _ _ _ _ j ↦ c * u j
  let Y : ℝ × ℝ → Fin 1 → ℝ := fun p _ ↦ g₀ p.2 * Real.exp (c * p.1)
  have hY : ContDiffOn ℝ (K + 2 : ℕ) Y univ := contDiffOn_pi.mpr fun _ ↦
    ((hg₀.comp contDiff_snd).mul ((contDiff_const.mul contDiff_fst).exp)).contDiffOn
  have hpde : ∀ p ∈ (univ : Set (ℝ × ℝ)),
      partialFst Y p = F (Y p) (partialSnd Y p) (partialSnd (partialSnd Y) p) p.1 p.2 := by
    intro p _; ext j
    rw [partialFst_pi_apply isOpen_univ (hY.of_le (by exact_mod_cast (by omega : 1 ≤ K + 2)))
      (mem_univ p) j, partialFst_def]
    simpa [Y, F] using (by simpa [mul_assoc, mul_comm, mul_left_comm] using
      (((hasDerivAt_id p.1).const_mul c).exp).const_mul (g₀ p.2) :
        HasDerivAt (fun s : ℝ ↦ g₀ p.2 * Real.exp (c * s))
          (c * (g₀ p.2 * Real.exp (c * p.1))) p.1).deriv
  have hF : ContDiffAt ℝ K (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, x₀), partialSnd Y (0, x₀), partialSnd (partialSnd Y) (0, x₀), 0, x₀) :=
    (contDiff_pi.mpr fun j ↦
      contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp contDiff_fst)).contDiffAt
  intro i hi
  rw [ckTimeDeriv_eq_iteratedDeriv isOpen_univ F (fun x _ ↦ g₀ x) Y x₀ (mem_univ _) hY
    (fun x _ ↦ by simp [Y]) hpde hF hi 0]
  change iteratedDeriv i (fun t : ℝ ↦ g₀ x₀ * Real.exp (c * t)) 0 = g₀ x₀ * c ^ i
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul c i]; simp

/-- Unit exponential ODE witness (`u_t = u`, `u(0, x) = 1`): `ckTimeDeriv` equals `1` at order
`3`. -/
theorem ckTimeDeriv_linear_ode_unit_witness (x₀ : ℝ) :
    ckTimeDeriv (fun (u : Fin 1 → ℝ) _ _ _ _ j ↦ u j) (fun _ _ ↦ (1 : ℝ)) 3 3 x₀ 0 = 1 := by
  simpa using ckTimeDeriv_linear_ode_witness (K := 3) 1 x₀ (g₀ := fun _ ↦ 1) contDiff_const 3
    (le_refl 3)

/-- Transport PDE witness (`u_t = u_x`, `u(0, x) = x^2`): at `K = 2`, `ckJetIter` reproduces
`Y(t, x₀) = (t + x₀)^2` identically, and at `K = 3`, `ckTimeDeriv 3 = 0`. -/
theorem ckJetIter_transport_quad_witness (x₀ t : ℝ) :
    (ckJetIter (fun _ (ux : Fin 1 → ℝ) _ _ _ ↦ ux) (fun x _ ↦ x ^ 2) 2 2 x₀ 0).eval t =
      (t + x₀) ^ 2 ∧
    ckTimeDeriv (fun _ (ux : Fin 1 → ℝ) _ _ _ ↦ ux) (fun x _ ↦ x ^ 2) 3 3 x₀ 0 = 0 := by
  let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ → (Fin 1 → ℝ) := fun _ ux _ _ _ ↦ ux
  let Y : ℝ × ℝ → Fin 1 → ℝ := fun p _ ↦ (p.1 + p.2) ^ 2
  have hY_cd : ∀ K : ℕ, ContDiffOn ℝ (K + 2 : ℕ) Y univ := fun _ ↦
    (contDiffOn_pi.mpr fun _ ↦ ((contDiff_fst.add contDiff_snd).pow 2).contDiffOn)
  have hpde : ∀ p ∈ (univ : Set (ℝ × ℝ)),
      partialFst Y p = F (Y p) (partialSnd Y p) (partialSnd (partialSnd Y) p) p.1 p.2 := by
    intro p _; ext j; change partialFst Y p j = partialSnd Y p j
    rw [partialFst_pi_apply isOpen_univ ((hY_cd 0).of_le (by norm_num)) (mem_univ p) j,
      partialSnd_pi_apply isOpen_univ ((hY_cd 0).of_le (by norm_num)) (mem_univ p) j,
      partialFst_def, partialSnd_def]
    have ha := (hasDerivAt_id p.1).add_const p.2; have hb := (hasDerivAt_id p.2).const_add p.1
    rw [(by simpa [sq, two_mul] using ha.fun_mul ha :
        HasDerivAt (fun s : ℝ ↦ (s + p.2) ^ 2) (2 * (p.1 + p.2)) p.1).deriv,
      (by simpa [sq, two_mul] using hb.fun_mul hb :
        HasDerivAt (fun ξ : ℝ ↦ (p.1 + ξ) ^ 2) (2 * (p.1 + p.2)) p.2).deriv]
  have hF_cd : ∀ K : ℕ, ContDiffAt ℝ K (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, x₀), partialSnd Y (0, x₀), partialSnd (partialSnd Y) (0, x₀), 0, x₀) := fun _ ↦
    (contDiff_pi.mpr fun j ↦
      (contDiff_apply ℝ (fun _ ↦ ℝ) j).comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  refine ⟨?_, ?_⟩
  · have hbound := abs_sub_eval_ckJetIter_le isOpen_univ F (fun x _ ↦ x ^ 2) Y x₀ t 0 0
      (fun _ _ ↦ mem_univ _) (hY_cd 2) (fun x _ ↦ by ext j; simp [Y]) hpde (hF_cd 2)
      (fun s _ ↦ by simp [Y, iteratedDeriv_three_add_sq])
    simp only [zero_mul, zero_div, abs_nonpos_iff, sub_eq_zero] at hbound
    simpa [Y] using hbound.symm
  · rw [ckTimeDeriv_eq_iteratedDeriv isOpen_univ F (fun x _ ↦ x ^ 2) Y x₀ (mem_univ _)
      (hY_cd 3) (fun x _ ↦ by ext j; simp [Y]) hpde (hF_cd 3) (le_refl 3) 0]
    exact iteratedDeriv_three_add_sq x₀ 0

/-- Heat equation witness (`u_t = u_{xx}`, `u(0, x) = sin x`): `ckTimeDeriv` recovers
`(-1)^i * sin x₀` for all `i ≤ K`. -/
theorem ckTimeDeriv_heat_sin_witness {K : ℕ} (x₀ : ℝ) :
    ∀ i ≤ K,
      ckTimeDeriv (fun _ _ (uxx : Fin 1 → ℝ) _ _ ↦ uxx) (fun x _ ↦ Real.sin x) K i x₀ 0 =
        (-1) ^ i * Real.sin x₀ := by
  obtain ⟨hY, hpde, hF⟩ := heatSin_solves_pde K x₀
  intro i hi
  rw [ckTimeDeriv_eq_iteratedDeriv isOpen_univ (fun _ _ uxx _ _ ↦ uxx)
      (fun x _ ↦ Real.sin x) heatSinY x₀ (mem_univ _) hY
      (fun x _ ↦ by ext j; simp [heatSinY]) hpde hF hi 0,
    show (fun t : ℝ ↦ heatSinY (t, x₀) 0) = fun t ↦ Real.sin x₀ * Real.exp (-1 * t) from
      funext fun t ↦ by simp [heatSinY, mul_comm],
    iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul (-1) i]; simp [mul_comm]

/-- Quantitative Taylor error bound on the heat equation witness (`u_t = u_{xx}`,
`u(0, x) = sin x`) for `t ≥ 0`. -/
theorem abs_sub_eval_ckJetIter_heat_sin_witness {K : ℕ} (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |Real.exp (-t) * Real.sin x₀ -
        (ckJetIter (fun _ _ (uxx : Fin 1 → ℝ) _ _ ↦ uxx)
          (fun x _ ↦ Real.sin x) K K x₀ 0).eval t| ≤
      t ^ (K + 1) / (K + 1)! := by
  obtain ⟨hY, hpde, hF⟩ := heatSin_solves_pde K x₀
  have hM : ∀ s ∈ uIoo 0 t, |iteratedDeriv (K + 1) (fun τ ↦ heatSinY (τ, x₀) 0) s| ≤ 1 := by
    intro s hs; rw [uIoo_of_le ht] at hs
    rw [show (fun τ : ℝ ↦ heatSinY (τ, x₀) 0) = fun τ ↦ Real.sin x₀ * Real.exp (-1 * τ) from
        funext fun τ ↦ by simp [heatSinY, mul_comm],
      iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul (-1) (K + 1),
      abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, neg_one_mul,
      abs_of_pos (Real.exp_pos (-s))]
    calc |Real.sin x₀| * Real.exp (-s) ≤ 1 * Real.exp (-s) :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one x₀) (Real.exp_pos _).le
      _ = Real.exp (-s) := one_mul _
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
  have hbound := abs_sub_eval_ckJetIter_le isOpen_univ (fun _ _ uxx _ _ ↦ uxx)
    (fun x _ ↦ Real.sin x) heatSinY x₀ t 1 0 (fun _ _ ↦ mem_univ _) hY
    (fun x _ ↦ by ext j; simp [heatSinY]) hpde hF hM
  simpa [heatSinY, abs_of_nonneg ht] using hbound

end Witnesses

end TaylorJet
