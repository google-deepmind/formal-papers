module

public import PaperLib.Analysis.SpecialFunctions.Airy

import Mathlib.Analysis.Convex.Deriv

/-!
# Dyson Log-Gas Equilibrium Drift and Soft-Edge Airy Kernel Calculus

This module develops the deterministic drift, repulsive log-gas energy, center-of-mass and Virial
moment identities, barrier monotonicity, and $L^2$ trajectory contraction of Dyson Brownian motion
inside the strictly increasing open Weyl chamber $\mathcal{W}_N \subseteq \mathbb{R}^N$, together
with the Airy Wronskian calculus and the complex and real Christoffel--Darboux Airy kernel
$K_{\mathrm{Ai}}$ governing soft-edge eigenvalue universality.

Entire holomorphy, Airy's differential equation $w''(z) = z w(z)$, $\mathbb{C}$-linear independence
of $(\mathrm{Ai}, \mathrm{Bi})$, and real-axis Schwarz reflection of `TauCeti.airyAi` and
`TauCeti.airyBi` are reused from `TauCeti.Analysis.SpecialFunctions.Airy.Basic` and
`PaperLib.Analysis.SpecialFunctions.Airy`.

## Main declarations

- `ProbabilityTheory.dysonWeylChamber`: the open Weyl chamber `{x : Fin N → ℝ | StrictMono x}`,
  with `isOpen_dysonWeylChamber`, `convex_dysonWeylChamber`, `natCast_mem_dysonWeylChamber`,
  `dysonWeylChamber_nonempty`, `zero_notMem_dysonWeylChamber`, and `dysonWeylChamber_ssubset_univ`.
- `ProbabilityTheory.dysonDrift`, `ProbabilityTheory.dysonLogGasEnergy`: Dyson drift vector field
  and log-gas Hamiltonian, linked by `hasDerivAt_dysonLogGasEnergy_update`.
- `ProbabilityTheory.sum_dysonDrift`, `ProbabilityTheory.sum_mul_dysonDrift`,
  `ProbabilityTheory.sum_sub_mul_dysonDrift_sub_le`,
  `ProbabilityTheory.sum_sq_sub_le_exp_mul_of_hasDerivAt_dysonDrift`,
  `ProbabilityTheory.sum_sq_sub_le_exp_mul_of_hasDerivWithinAt_dysonDrift`: center-of-mass, Virial,
  dissipativity, and exponential $e^{-γ t}$ contraction laws.
- `ProbabilityTheory.airyWronskian`, `ProbabilityTheory.hasDerivAt_airyWronskian_zero`,
  `ProbabilityTheory.airyWronskian_eq_at_zero`, `ProbabilityTheory.airyWronskian_airyAi_airyBi`,
  `ProbabilityTheory.airyAi_prod_deriv_ne_zero`,
  `ProbabilityTheory.mem_span_airyAi_airyBi_complex_iff`: complex Airy Wronskian constancy,
  evaluation $\pi^{-1}$, simultaneous nonvanishing, and complex solution-space span equivalence.
- `ProbabilityTheory.airyKernel`, `ProbabilityTheory.airyKernel_symm`,
  `ProbabilityTheory.sub_mul_airyKernel`, `ProbabilityTheory.continuous_uncurry_airyKernel`,
  `ProbabilityTheory.hasDerivAt_airyKernel_shift_complex`,
  `ProbabilityTheory.hasDerivAt_airyKernel_shift`,
  `ProbabilityTheory.airyKernel_sub_shift_eq_intervalIntegral`,
  `ProbabilityTheory.im_airyKernel_ofReal`, `ProbabilityTheory.re_airyKernel_diag_pos_of_nonpos`:
  complex and real Airy Christoffel--Darboux kernel, joint continuity across the diagonal, shift
  derivative, integral representation, reality, and soft-edge diagonal positivity on `(-∞, 0]`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace ProbabilityTheory

/-! ### Open Weyl chamber in `ℝ^N` -/

/-- The strictly increasing open Weyl chamber
`𝒲_N = {x : Fin N → ℝ | ∀ p < q, x p < x q}` for `N`-particle Dyson eigenvalue configurations. -/
def dysonWeylChamber (N : ℕ) : Set (Fin N → ℝ) := {x | StrictMono x}

/-- Definitional unfolding of `dysonWeylChamber`. -/
theorem dysonWeylChamber_def (N : ℕ) : dysonWeylChamber N = {x | StrictMono x} := (rfl)

/-- Membership in `ProbabilityTheory.dysonWeylChamber N` is strict monotonicity. -/
@[simp, grind =]
theorem mem_dysonWeylChamber_iff {N : ℕ} {x : Fin N → ℝ} :
    x ∈ dysonWeylChamber N ↔ StrictMono x := Iff.rfl

/-- Coordinates of any configuration in `dysonWeylChamber N` strictly preserve index order. -/
theorem lt_of_mem_dysonWeylChamber {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ dysonWeylChamber N)
    {p q : Fin N} (hpq : p < q) : x p < x q := hx hpq

/-- Every configuration in `dysonWeylChamber N` has pairwise distinct coordinates (`Injective`). -/
theorem injective_of_mem_dysonWeylChamber {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ dysonWeylChamber N) :
    Function.Injective x := StrictMono.injective hx

/-- Distinct particle indices have nonzero gap on `dysonWeylChamber N`. -/
theorem sub_ne_zero_of_mem_dysonWeylChamber {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ dysonWeylChamber N)
    {p q : Fin N} (hpq : p ≠ q) : x p - x q ≠ 0 :=
  sub_ne_zero.mpr (hx.injective.ne hpq)

/-- Intersection-of-open-halfspaces representation of `dysonWeylChamber N`. -/
theorem dysonWeylChamber_eq_iInter (N : ℕ) :
    dysonWeylChamber N = ⋂ p : Fin N, ⋂ q : {q : Fin N // p < q}, {x | x p < x q.val} := by
  ext x; simp only [mem_dysonWeylChamber_iff, StrictMono, mem_iInter, Subtype.forall]; rfl

/-- The Weyl chamber `dysonWeylChamber N` is an open subset of `Fin N → ℝ`. -/
theorem isOpen_dysonWeylChamber (N : ℕ) : IsOpen (dysonWeylChamber N) := by
  rw [dysonWeylChamber_eq_iInter]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun q ↦
    isOpen_lt (continuous_apply p) (continuous_apply q.val)

/-- The Weyl chamber `dysonWeylChamber N` is a convex subset of `Fin N → ℝ`. -/
theorem convex_dysonWeylChamber (N : ℕ) : Convex ℝ (dysonWeylChamber N) := by
  intro x hx y hy a b ha hb hab p q hpq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hy hpq
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab; subst hab; simpa using hx hpq
    · exact add_lt_add (mul_lt_mul_of_pos_left (hx hpq) ha_pos)
        (mul_lt_mul_of_pos_left (hy hpq) hb_pos)

/-- Uniform translation `x ↦ x + c` preserves membership in `dysonWeylChamber N`. -/
theorem add_const_mem_dysonWeylChamber_iff {N : ℕ} (x : Fin N → ℝ) (c : ℝ) :
    (fun p ↦ x p + c) ∈ dysonWeylChamber N ↔ x ∈ dysonWeylChamber N := by
  simp only [mem_dysonWeylChamber_iff, StrictMono, add_lt_add_iff_right]

/-- Positive scalar dilation preserves membership in `dysonWeylChamber N`. -/
theorem smul_mem_dysonWeylChamber_iff_of_pos {N : ℕ} (x : Fin N → ℝ) {c : ℝ} (hc : 0 < c) :
    c • x ∈ dysonWeylChamber N ↔ x ∈ dysonWeylChamber N := by
  simp only [mem_dysonWeylChamber_iff, StrictMono, Pi.smul_apply, smul_eq_mul,
    mul_lt_mul_iff_right₀ hc]

/-- Canonical strictly increasing integer-grid configuration `(0, 1, ..., N - 1)` in
`dysonWeylChamber N`. -/
theorem natCast_mem_dysonWeylChamber (N : ℕ) :
    (fun i : Fin N ↦ (i.val : ℝ)) ∈ dysonWeylChamber N := fun _ _ hpq ↦ Nat.cast_lt.mpr hpq

/-- The open Weyl chamber `dysonWeylChamber N` is nonempty for every `N : ℕ`. -/
theorem dysonWeylChamber_nonempty (N : ℕ) : (dysonWeylChamber N).Nonempty :=
  ⟨fun i : Fin N ↦ (i.val : ℝ), natCast_mem_dysonWeylChamber N⟩

/-- For `N + 2` particles, the zero configuration lies outside `dysonWeylChamber (N + 2)`. -/
theorem zero_notMem_dysonWeylChamber (N : ℕ) :
    (0 : Fin (N + 2) → ℝ) ∉ dysonWeylChamber (N + 2) := by
  intro h; have hlt := h (show (0 : Fin (N + 2)) < 1 by simp); simp at hlt

/-- Any constant configuration on `N ≥ 2` particles lies outside `dysonWeylChamber N`. -/
theorem const_notMem_dysonWeylChamber {N : ℕ} (hN : 2 ≤ N) (c : ℝ) :
    Function.const (Fin N) c ∉ dysonWeylChamber N := by
  intro h
  have hlt := h (show (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ by simp [Fin.lt_def])
  simp [Function.const_apply] at hlt

/-- Whenever `N ≥ 2`, `dysonWeylChamber N` is a strict subset of `Fin N → ℝ`. -/
theorem dysonWeylChamber_ssubset_univ {N : ℕ} (hN : 2 ≤ N) : dysonWeylChamber N ⊂ Set.univ :=
  ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq ↦
    const_notMem_dysonWeylChamber hN 0 (heq ▸ mem_univ _)⟩

/-! ### Dyson drift vector field, repulsive log-gas energy, and coordinate gradient -/

/-- The Dyson drift vector field `b_{β,γ} : (Fin N → ℝ) → (Fin N → ℝ)` combining harmonic
confinement `-(γ / 2) x_p` with pairwise inverse-gap repulsion `(β / 2) ∑_{q ≠ p} (x_p - x_q)⁻¹`. -/
def dysonDrift (β γ : ℝ) {N : ℕ} (x : Fin N → ℝ) (p : Fin N) : ℝ :=
  -(γ / 2) * x p + (β / 2) * ∑ q ∈ Finset.univ.erase p, (x p - x q)⁻¹

/-- Definitional unfolding of `dysonDrift`. -/
theorem dysonDrift_def (β γ : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    dysonDrift β γ x =
      fun p ↦ -(γ / 2) * x p + (β / 2) * ∑ q ∈ Finset.univ.erase p, (x p - x q)⁻¹ := (rfl)

/-- Coordinate evaluation of `ProbabilityTheory.dysonDrift`. -/
@[simp, grind =]
theorem dysonDrift_apply (β γ : ℝ) {N : ℕ} (x : Fin N → ℝ) (p : Fin N) :
    dysonDrift β γ x p =
      -(γ / 2) * x p + (β / 2) * ∑ q ∈ Finset.univ.erase p, (x p - x q)⁻¹ := (rfl)

/-- Odd equivariance of `dysonDrift` under simultaneous sign reversal `x ↦ -x`. -/
theorem dysonDrift_neg (β γ : ℝ) {N : ℕ} (x : Fin N → ℝ) (p : Fin N) :
    dysonDrift β γ (-x) p = -dysonDrift β γ x p := by
  simp only [dysonDrift_apply, Pi.neg_apply]
  have hsum : (∑ q ∈ Finset.univ.erase p, (-x p - -x q)⁻¹) =
      -∑ q ∈ Finset.univ.erase p, (x p - x q)⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [show -x p - -x q = -(x p - x q) by ring, inv_neg]
  rw [hsum]; ring

/-- The repulsive Dyson log-gas Hamiltonian
`ℋ_{β,γ}(x) = (γ / 4) ∑_p x_p² - (β / 4) ∑_p ∑_{q ≠ p} log |x_p - x_q|`. -/
def dysonLogGasEnergy (β γ : ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (γ / 4) * ∑ p : Fin N, x p ^ 2 -
    (β / 4) * ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, Real.log |x p - x q|

/-- Definitional unfolding of `dysonLogGasEnergy`. -/
theorem dysonLogGasEnergy_def (β γ : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    dysonLogGasEnergy β γ x =
      (γ / 4) * ∑ p : Fin N, x p ^ 2 -
        (β / 4) * ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, Real.log |x p - x q| := (rfl)

/-- At zero repulsion `β = 0`, `dysonLogGasEnergy 0 γ x` reduces to the quadratic potential. -/
@[simp, grind =]
theorem dysonLogGasEnergy_zero_left (γ : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    dysonLogGasEnergy 0 γ x = (γ / 4) * ∑ p : Fin N, x p ^ 2 := by simp [dysonLogGasEnergy_def]

/-- At the zero configuration `x = 0`, `dysonLogGasEnergy β γ 0` vanishes. -/
@[simp, grind =]
theorem dysonLogGasEnergy_zero_config (β γ : ℝ) (N : ℕ) :
    dysonLogGasEnergy β γ (0 : Fin N → ℝ) = 0 := by simp [dysonLogGasEnergy_def]

/-- Even invariance of `dysonLogGasEnergy` under simultaneous sign reversal `x ↦ -x`. -/
@[simp, grind =]
theorem dysonLogGasEnergy_neg (β γ : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    dysonLogGasEnergy β γ (-x) = dysonLogGasEnergy β γ x := by
  simp only [dysonLogGasEnergy_def, Pi.neg_apply, even_two.neg_pow]
  congr 2; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    rw [show -x p - -x q = -(x p - x q) by ring, abs_neg]

/-- Permutation invariance of `dysonLogGasEnergy` under arbitrary relabelings of `Fin N`. -/
theorem dysonLogGasEnergy_comp_perm (β γ : ℝ) {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    dysonLogGasEnergy β γ (x ∘ σ) = dysonLogGasEnergy β γ x := by
  rw [dysonLogGasEnergy_def, dysonLogGasEnergy_def]; simp only [Function.comp_apply]; congr 1
  · exact congrArg ((γ / 4) * ·) (Equiv.sum_comp σ fun p ↦ x p ^ 2)
  · congr 1
    have houter : (∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, Real.log |x (σ p) - x (σ q)|) =
        ∑ p : Fin N, ∑ q ∈ Finset.univ.erase (σ p), Real.log |x (σ p) - x q| :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_bij (fun q _ ↦ σ q)
        (fun q hq ↦ Finset.mem_erase.mpr
          ⟨σ.injective.ne (Finset.ne_of_mem_erase hq), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun q hq ↦ ⟨σ.symm q, Finset.mem_erase.mpr
          ⟨fun h ↦ Finset.ne_of_mem_erase hq (by rw [← h, σ.apply_symm_apply]),
            Finset.mem_univ _⟩, σ.apply_symm_apply q⟩)
        (fun _ _ ↦ rfl)
    rw [houter]; exact Equiv.sum_comp σ fun p ↦ ∑ q ∈ Finset.univ.erase p, Real.log |x p - x q|

private lemma dysonLogGasEnergy_update_eq (β γ : ℝ) {N : ℕ} (x : Fin N → ℝ) (p : Fin N) (s : ℝ) :
    dysonLogGasEnergy β γ (Function.update x p s) =
      (γ / 4) * (s ^ 2 + ∑ r ∈ Finset.univ.erase p, x r ^ 2) -
        (β / 4) * (2 * ∑ q ∈ Finset.univ.erase p, Real.log |s - x q| +
          ∑ r ∈ Finset.univ.erase p,
            ∑ q ∈ (Finset.univ.erase r).erase p, Real.log |x r - x q|) := by
  rw [dysonLogGasEnergy_def]
  have hsq : (∑ r : Fin N, Function.update x p s r ^ 2) =
      s ^ 2 + ∑ r ∈ Finset.univ.erase p, x r ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
    exact congrArg (s ^ 2 + ·) (Finset.sum_congr rfl fun r hr ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)])
  have hlog : (∑ r : Fin N, ∑ q ∈ Finset.univ.erase r,
        Real.log |Function.update x p s r - Function.update x p s q|) =
      2 * ∑ q ∈ Finset.univ.erase p, Real.log |s - x q| +
        ∑ r ∈ Finset.univ.erase p,
          ∑ q ∈ (Finset.univ.erase r).erase p, Real.log |x r - x q| := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    have hp_row : (∑ q ∈ Finset.univ.erase p,
          Real.log |Function.update x p s p - Function.update x p s q|) =
        ∑ q ∈ Finset.univ.erase p, Real.log |s - x q| :=
      Finset.sum_congr rfl fun q hq ↦ by
        rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    have hrest : (∑ r ∈ Finset.univ.erase p, ∑ q ∈ Finset.univ.erase r,
          Real.log |Function.update x p s r - Function.update x p s q|) =
        (∑ r ∈ Finset.univ.erase p, Real.log |s - x r|) +
          ∑ r ∈ Finset.univ.erase p,
            ∑ q ∈ (Finset.univ.erase r).erase p, Real.log |x r - x q| := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrp : r ≠ p := Finset.ne_of_mem_erase hr
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrp.symm, Finset.mem_univ p⟩),
        Function.update_of_ne hrp, Function.update_self, abs_sub_comm]
      exact congrArg (Real.log |s - x r| + ·) (Finset.sum_congr rfl fun q hq ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hq).1])
    rw [hp_row, hrest]; ring
  rw [hsq, hlog]

private lemma hasDerivAt_log_abs_sub_const {a c : ℝ} (h : a - c ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log |s - c|) (a - c)⁻¹ a := by
  rw [funext fun s ↦ Real.log_abs (s - c)]
  exact ((Real.hasDerivAt_log h).comp a ((hasDerivAt_id a).sub_const c)).congr_deriv (mul_one _)

/-- **Coordinate gradient identity on injective configurations**: for any `x : Fin N → ℝ` with
pairwise distinct coordinates and any particle index `p : Fin N`, the partial derivative of
`dysonLogGasEnergy β γ` along coordinate `p` at `x p` equals `-dysonDrift β γ x p`. -/
theorem hasDerivAt_dysonLogGasEnergy_update_of_injective (β γ : ℝ) {N : ℕ} {x : Fin N → ℝ}
    (hx : Function.Injective x) (p : Fin N) :
    HasDerivAt (fun s : ℝ ↦ dysonLogGasEnergy β γ (Function.update x p s))
      (-dysonDrift β γ x p) (x p) := by
  rw [funext (dysonLogGasEnergy_update_eq β γ x p)]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ∑ r ∈ Finset.univ.erase p, x r ^ 2)
      (2 * x p) (x p) := ((hasDerivAt_pow 2 (x p)).add_const _).congr_deriv (by ring)
  have hsum_log : HasDerivAt (fun s : ℝ ↦ ∑ q ∈ Finset.univ.erase p, Real.log |s - x q|)
      (∑ q ∈ Finset.univ.erase p, (x p - x q)⁻¹) (x p) :=
    HasDerivAt.fun_sum fun q hq ↦
      hasDerivAt_log_abs_sub_const (sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hq)).symm)
  have hlog_full := (hsum_log.const_mul 2).add_const
    (∑ r ∈ Finset.univ.erase p, ∑ q ∈ (Finset.univ.erase r).erase p, Real.log |x r - x q|)
  refine ((hsq.const_mul (γ / 4)).sub (hlog_full.const_mul (β / 4))).congr_deriv ?_
  rw [dysonDrift_apply]; ring

/-- **Coordinate gradient representation on `dysonWeylChamber N`**: at every configuration
`x ∈ dysonWeylChamber N` and every index `p : Fin N`, `-∂_{x_p} ℋ_{β,γ}(x) = (b_{β,γ}(x))_p`. -/
theorem hasDerivAt_dysonLogGasEnergy_update (β γ : ℝ) {N : ℕ} {x : Fin N → ℝ}
    (hx : x ∈ dysonWeylChamber N) (p : Fin N) :
    HasDerivAt (fun s : ℝ ↦ dysonLogGasEnergy β γ (Function.update x p s))
      (-dysonDrift β γ x p) (x p) :=
  hasDerivAt_dysonLogGasEnergy_update_of_injective β γ hx.injective p

/-- Pointwise `deriv` form of the coordinate gradient identity on `dysonWeylChamber N`. -/
theorem deriv_dysonLogGasEnergy_update (β γ : ℝ) {N : ℕ} {x : Fin N → ℝ}
    (hx : x ∈ dysonWeylChamber N) (p : Fin N) :
    deriv (fun s : ℝ ↦ dysonLogGasEnergy β γ (Function.update x p s)) (x p) =
      -dysonDrift β γ x p :=
  (hasDerivAt_dysonLogGasEnergy_update β γ hx p).deriv

/-! ### Center-of-mass, Virial second-moment, barrier monotonicity, and contraction -/

private lemma sum_erase_eq_sum_ite {N : ℕ} (p : Fin N) (f : Fin N → ℝ) :
    (∑ q ∈ Finset.univ.erase p, f q) = ∑ q : Fin N, if q ≠ p then f q else 0 := by
  rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext q; simp

private lemma two_mul_sum_sum_erase {N : ℕ} (g : Fin N → Fin N → ℝ) :
    2 * (∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, g p q) =
      ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, (g p q + g q p) := by
  have hexp (h : Fin N → Fin N → ℝ) :
      (∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, h p q) =
        ∑ p : Fin N, ∑ q : Fin N, if q ≠ p then h p q else 0 :=
    Finset.sum_congr rfl fun p _ ↦ sum_erase_eq_sum_ite p (h p)
  rw [hexp g, hexp (fun p q ↦ g p q + g q p)]
  have hcomm : (∑ p : Fin N, ∑ q : Fin N, if q ≠ p then g p q else 0) =
      ∑ p : Fin N, ∑ q : Fin N, if q ≠ p then g q p else 0 := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hpq : p = q <;> simp [hpq, Ne.symm]
  calc
    2 * ∑ p : Fin N, ∑ q : Fin N, (if q ≠ p then g p q else 0)
      = (∑ p : Fin N, ∑ q : Fin N, if q ≠ p then g p q else 0) +
          ∑ p : Fin N, ∑ q : Fin N, if q ≠ p then g q p else 0 := by rw [← hcomm]; ring
    _ = ∑ p : Fin N, ∑ q : Fin N, (if q ≠ p then g p q + g q p else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring

/-- **Center-of-mass conservation identity**: for every configuration `x : Fin N → ℝ`, the pairwise
repulsive inverse-gap forces cancel identically and `∑_p b_{β,γ}(x)_p = -(γ / 2) ∑_p x_p`. -/
theorem sum_dysonDrift (β γ : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    (∑ p : Fin N, dysonDrift β γ x p) = -(γ / 2) * ∑ p : Fin N, x p := by
  simp only [dysonDrift_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htwo := two_mul_sum_sum_erase (fun p q : Fin N ↦ (x p - x q)⁻¹)
  have hzero : (∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, ((x p - x q)⁻¹ + (x q - x p)⁻¹)) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [show x q - x p = -(x p - x q) by ring, inv_neg, add_neg_cancel]
  have hsum : (∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, (x p - x q)⁻¹) = 0 := by linarith
  rw [hsum, mul_zero, add_zero]

/-- **Virial second-moment identity on injective configurations**: whenever `x : Fin N → ℝ` has
pairwise distinct coordinates, `∑_p x_p b_{β,γ}(x)_p = -(γ / 2) ∑_p x_p² + (β / 4) N (N - 1)`. -/
theorem sum_mul_dysonDrift_of_injective (β γ : ℝ) {N : ℕ} {x : Fin N → ℝ}
    (hx : Function.Injective x) :
    (∑ p : Fin N, x p * dysonDrift β γ x p) =
      -(γ / 2) * (∑ p : Fin N, x p ^ 2) + (β / 4) * (N : ℝ) * ((N : ℝ) - 1) := by
  have hsplit : (∑ p : Fin N, x p * dysonDrift β γ x p) =
      -(γ / 2) * (∑ p : Fin N, x p ^ 2) +
        (β / 2) * ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, x p * (x p - x q)⁻¹ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [dysonDrift_apply, mul_add, mul_left_comm (x p) (β / 2), Finset.mul_sum]; ring
  have htwo : 2 * (∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, x p * (x p - x q)⁻¹) =
      (N : ℝ) * ((N : ℝ) - 1) := by
    rw [two_mul_sum_sum_erase (fun p q ↦ x p * (x p - x q)⁻¹)]
    have hones : (∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
          (x p * (x p - x q)⁻¹ + x q * (x q - x p)⁻¹)) =
        ∑ p : Fin N, ∑ _q ∈ Finset.univ.erase p, (1 : ℝ) :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ by
        have hne : x p - x q ≠ 0 := sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hq)).symm
        rw [show x q - x p = -(x p - x q) by ring, inv_neg]; field_simp [hne]; ring
    rw [hones]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hN]; simp
  rw [hsplit]; linear_combination (β / 4) * htwo

/-- **Virial second-moment identity on `dysonWeylChamber N`**: for every `x ∈ dysonWeylChamber N`,
`∑_p x_p b_{β,γ}(x)_p = -(γ / 2) ∑_p x_p² + (β / 4) N (N - 1)`. -/
theorem sum_mul_dysonDrift (β γ : ℝ) {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ dysonWeylChamber N) :
    (∑ p : Fin N, x p * dysonDrift β γ x p) =
      -(γ / 2) * (∑ p : Fin N, x p ^ 2) + (β / 4) * (N : ℝ) * ((N : ℝ) - 1) :=
  sum_mul_dysonDrift_of_injective β γ hx.injective

/-- Exact sum-of-squares identity for the repulsive inverse-gap inner product on injective
configurations `x, y : Fin N → ℝ`. -/
theorem sum_sub_mul_inv_sub_eq_of_injective {N : ℕ} {x y : Fin N → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    (∑ p : Fin N, (x p - y p) * ∑ q ∈ Finset.univ.erase p, ((x p - x q)⁻¹ - (y p - y q)⁻¹)) =
      -(1 / 2 : ℝ) * ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
        ((x p - x q) - (y p - y q)) ^ 2 / ((x p - x q) * (y p - y q)) := by
  rw [Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _]
  have hsymm := two_mul_sum_sum_erase
    (fun p q : Fin N ↦ (x p - y p) * ((x p - x q)⁻¹ - (y p - y q)⁻¹))
  have hterm : (∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
        ((x p - y p) * ((x p - x q)⁻¹ - (y p - y q)⁻¹) +
          (x q - y q) * ((x q - x p)⁻¹ - (y q - y p)⁻¹))) =
      -∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
        ((x p - x q) - (y p - y q)) ^ 2 / ((x p - x q) * (y p - y q)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq
    have hxa : x p - x q ≠ 0 := sub_ne_zero.mpr (hx.ne hqp.symm)
    have hya : y p - y q ≠ 0 := sub_ne_zero.mpr (hy.ne hqp.symm)
    rw [show x q - x p = -(x p - x q) by ring, show y q - y p = -(y p - y q) by ring,
      inv_neg, inv_neg]
    field_simp [hxa, hya]; ring
  linarith

/-- Nonpositivity of the inverse-gap difference pairing on `dysonWeylChamber N`. -/
theorem sum_sub_mul_inv_sub_nonpos {N : ℕ} {x y : Fin N → ℝ}
    (hx : x ∈ dysonWeylChamber N) (hy : y ∈ dysonWeylChamber N) :
    (∑ p : Fin N, (x p - y p) *
        ∑ q ∈ Finset.univ.erase p, ((x p - x q)⁻¹ - (y p - y q)⁻¹)) ≤ 0 := by
  rw [sum_sub_mul_inv_sub_eq_of_injective hx.injective hy.injective]
  have hsum_nonneg : 0 ≤ ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
      ((x p - x q) - (y p - y q)) ^ 2 / ((x p - x q) * (y p - y q)) :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q hq ↦ by
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hq) with hlt | hgt
      · exact div_nonneg (sq_nonneg _)
          (mul_pos (sub_pos.mpr (hx hlt)) (sub_pos.mpr (hy hlt))).le
      · exact div_nonneg (sq_nonneg _)
          (mul_pos_of_neg_of_neg (sub_neg.mpr (hx hgt)) (sub_neg.mpr (hy hgt))).le
  linarith

/-- **Monotonicity (dissipativity) of the Dyson drift on `dysonWeylChamber N`**: for `β ≥ 0`,
every `γ : ℝ`, and all `x, y ∈ dysonWeylChamber N`,
`∑_p (x_p - y_p) (b_{β,γ}(x)_p - b_{β,γ}(y)_p) ≤ -(γ / 2) ∑_p (x_p - y_p)²`. -/
theorem sum_sub_mul_dysonDrift_sub_le {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) {N : ℕ} {x y : Fin N → ℝ}
    (hx : x ∈ dysonWeylChamber N) (hy : y ∈ dysonWeylChamber N) :
    (∑ p : Fin N, (x p - y p) * (dysonDrift β γ x p - dysonDrift β γ y p)) ≤
      -(γ / 2) * ∑ p : Fin N, (x p - y p) ^ 2 := by
  have hsplit : (∑ p : Fin N, (x p - y p) * (dysonDrift β γ x p - dysonDrift β γ y p)) =
      -(γ / 2) * (∑ p : Fin N, (x p - y p) ^ 2) +
        (β / 2) * ∑ p : Fin N, (x p - y p) *
          ∑ q ∈ Finset.univ.erase p, ((x p - x q)⁻¹ - (y p - y q)⁻¹) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsub := (Finset.sum_sub_distrib (s := Finset.univ.erase p)
      (f := fun q ↦ (x p - x q)⁻¹) (g := fun q ↦ (y p - y q)⁻¹)).symm
    rw [dysonDrift_apply, dysonDrift_apply]
    linear_combination (β / 2) * (x p - y p) * hsub
  rw [hsplit]
  have hint := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ β / 2)
    (sum_sub_mul_inv_sub_nonpos hx hy)
  linarith

/-- Nonpositivity of the Dyson drift inner product on `dysonWeylChamber N` when `β ≥ 0` and
`γ ≥ 0`. -/
theorem sum_sub_mul_dysonDrift_sub_nonpos {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {N : ℕ}
    {x y : Fin N → ℝ} (hx : x ∈ dysonWeylChamber N) (hy : y ∈ dysonWeylChamber N) :
    (∑ p : Fin N, (x p - y p) * (dysonDrift β γ x p - dysonDrift β γ y p)) ≤ 0 := by
  refine (sum_sub_mul_dysonDrift_sub_le hβ γ hx hy).trans ?_
  have hsq : 0 ≤ ∑ p : Fin N, (x p - y p) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

private lemma continuousOn_sum_fin {N : ℕ} {D : Set ℝ} {f : Fin N → ℝ → ℝ}
    (hf : ∀ p : Fin N, ContinuousOn (f p) D) :
    ContinuousOn (fun s ↦ ∑ p : Fin N, f p s) D := by
  classical
  suffices ∀ s : Finset (Fin N), ContinuousOn (fun r ↦ ∑ p ∈ s, f p r) D from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => rw [funext fun _ ↦ Finset.sum_empty]; exact continuousOn_const
  | insert p s hp ih => rw [funext fun r ↦ Finset.sum_insert hp]; exact ContinuousOn.add (hf p) ih

/-- **Exponential $L^2$ contraction of deterministic Dyson flow trajectories** (interior
`HasDerivAt` formulation): if `β ≥ 0` and `u, v : ℝ → Fin N → ℝ` are coordinatewise continuous on
`[0, T]` and satisfy `u(t), v(t) ∈ dysonWeylChamber N` with `u'(t) = b_{β,γ}(u(t))` and
`v'(t) = b_{β,γ}(v(t))` on `(0, T)`, then for every `t ∈ [0, T]`,
`∑_p (u_p(t) - v_p(t))² ≤ e^{-γ t} ∑_p (u_p(0) - v_p(0))²`. -/
theorem sum_sq_sub_le_exp_mul_of_hasDerivAt_dysonDrift {β : ℝ} (hβ : 0 ≤ β) (γ T : ℝ) {N : ℕ}
    {u v : ℝ → Fin N → ℝ}
    (hu_cont : ∀ p : Fin N, ContinuousOn (fun s ↦ u s p) (Set.Icc 0 T))
    (hv_cont : ∀ p : Fin N, ContinuousOn (fun s ↦ v s p) (Set.Icc 0 T))
    (hu_mem : ∀ s ∈ Set.Ioo 0 T, u s ∈ dysonWeylChamber N)
    (hv_mem : ∀ s ∈ Set.Ioo 0 T, v s ∈ dysonWeylChamber N)
    (hu_deriv : ∀ s ∈ Set.Ioo 0 T, ∀ p : Fin N,
      HasDerivAt (fun r ↦ u r p) (dysonDrift β γ (u s) p) s)
    (hv_deriv : ∀ s ∈ Set.Ioo 0 T, ∀ p : Fin N,
      HasDerivAt (fun r ↦ v r p) (dysonDrift β γ (v s) p) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∑ p : Fin N, (u t p - v t p) ^ 2) ≤ Real.exp (-γ * t) * ∑ p : Fin N, (u 0 p - v 0 p) ^ 2 := by
  let E : ℝ → ℝ := fun s ↦ ∑ p : Fin N, (u s p - v s p) ^ 2
  let F : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * E s
  have hE_cont : ContinuousOn E (Set.Icc 0 T) :=
    continuousOn_sum_fin fun p ↦ ((hu_cont p).sub (hv_cont p)).pow 2
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE_cont
  have hF_deriv (s : ℝ) (hs : s ∈ Set.Ioo 0 T) : HasDerivAt F
      (Real.exp (γ * s) * (2 * (∑ p : Fin N, (u s p - v s p) *
        (dysonDrift β γ (u s) p - dysonDrift β γ (v s) p)) + γ * E s)) s := by
    have hraw := HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
      (hasDerivAt_pow 2 (u s p - v s p)).comp s ((hu_deriv s hs p).sub (hv_deriv s hs p))
    have hE_d : HasDerivAt E (2 * ∑ p : Fin N, (u s p - v s p) *
        (dysonDrift β γ (u s) p - dysonDrift β γ (v s) p)) s :=
      hraw.congr_deriv (by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by norm_num; ring)
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (γ * r)) (Real.exp (γ * s) * γ) s :=
      ((Real.hasDerivAt_exp (γ * s)).comp s ((hasDerivAt_id s).const_mul γ)).congr_deriv (by ring)
    exact (hexp_d.mul hE_d).congr_deriv (by ring)
  have hanti : AntitoneOn F (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_cont ?_ ?_
    · rw [interior_Icc]; exact fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro s hs; rw [(hF_deriv s hs).deriv]
      have hdiss := sum_sub_mul_dysonDrift_sub_le hβ γ (hu_mem s hs) (hv_mem s hs)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by dsimp only [E]; linarith)
  have hFt : F t ≤ F 0 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp only [F, E] at hFt; rw [mul_zero, Real.exp_zero, one_mul] at hFt
  calc
    (∑ p : Fin N, (u t p - v t p) ^ 2)
      = Real.exp (-γ * t) * (Real.exp (γ * t) * ∑ p : Fin N, (u t p - v t p) ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add, show -γ * t + γ * t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-γ * t) * ∑ p : Fin N, (u 0 p - v 0 p) ^ 2 :=
        mul_le_mul_of_nonneg_left hFt (Real.exp_pos _).le

/-- Endpoint `[0, T]` specialization of `sum_sq_sub_le_exp_mul_of_hasDerivAt_dysonDrift` for
`0 ≤ T`. -/
theorem sum_sq_sub_end_le_exp_mul_of_hasDerivAt_dysonDrift {β T : ℝ} (hβ : 0 ≤ β) (γ : ℝ)
    (hT : 0 ≤ T) {N : ℕ} {u v : ℝ → Fin N → ℝ}
    (hu_cont : ∀ p : Fin N, ContinuousOn (fun s ↦ u s p) (Set.Icc 0 T))
    (hv_cont : ∀ p : Fin N, ContinuousOn (fun s ↦ v s p) (Set.Icc 0 T))
    (hu_mem : ∀ s ∈ Set.Ioo 0 T, u s ∈ dysonWeylChamber N)
    (hv_mem : ∀ s ∈ Set.Ioo 0 T, v s ∈ dysonWeylChamber N)
    (hu_deriv : ∀ s ∈ Set.Ioo 0 T, ∀ p : Fin N,
      HasDerivAt (fun r ↦ u r p) (dysonDrift β γ (u s) p) s)
    (hv_deriv : ∀ s ∈ Set.Ioo 0 T, ∀ p : Fin N,
      HasDerivAt (fun r ↦ v r p) (dysonDrift β γ (v s) p) s) :
    (∑ p : Fin N, (u T p - v T p) ^ 2) ≤ Real.exp (-γ * T) * ∑ p : Fin N, (u 0 p - v 0 p) ^ 2 :=
  sum_sq_sub_le_exp_mul_of_hasDerivAt_dysonDrift hβ γ T hu_cont hv_cont hu_mem hv_mem
    hu_deriv hv_deriv ⟨hT, le_rfl⟩

/-- **Exponential $L^2$ contraction of deterministic Dyson flow trajectories** (`HasDerivWithinAt`
formulation on `[0, T]`): any two `[0, T]`-differentiable trajectories valued in
`dysonWeylChamber N` solving `u'(s) = b_{β,γ}(u(s))` and `v'(s) = b_{β,γ}(v(s))` on `[0, T]`
satisfy `∑_p (u_p(t) - v_p(t))² ≤ e^{-γ t} ∑_p (u_p(0) - v_p(0))²` for all `t ∈ [0, T]`. -/
theorem sum_sq_sub_le_exp_mul_of_hasDerivWithinAt_dysonDrift {β : ℝ} (hβ : 0 ≤ β) (γ T : ℝ)
    {N : ℕ} {u v : ℝ → Fin N → ℝ}
    (hu_mem : ∀ s ∈ Set.Icc 0 T, u s ∈ dysonWeylChamber N)
    (hv_mem : ∀ s ∈ Set.Icc 0 T, v s ∈ dysonWeylChamber N)
    (hu_deriv : ∀ s ∈ Set.Icc 0 T, ∀ p : Fin N,
      HasDerivWithinAt (fun r ↦ u r p) (dysonDrift β γ (u s) p) (Set.Icc 0 T) s)
    (hv_deriv : ∀ s ∈ Set.Icc 0 T, ∀ p : Fin N,
      HasDerivWithinAt (fun r ↦ v r p) (dysonDrift β γ (v s) p) (Set.Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∑ p : Fin N, (u t p - v t p) ^ 2) ≤ Real.exp (-γ * t) * ∑ p : Fin N, (u 0 p - v 0 p) ^ 2 :=
  sum_sq_sub_le_exp_mul_of_hasDerivAt_dysonDrift hβ γ T
    (fun p s hs ↦ (hu_deriv s hs p).continuousWithinAt)
    (fun p s hs ↦ (hv_deriv s hs p).continuousWithinAt)
    (fun s hs ↦ hu_mem s (Set.Ioo_subset_Icc_self hs))
    (fun s hs ↦ hv_mem s (Set.Ioo_subset_Icc_self hs))
    (fun s hs p ↦ (hu_deriv s (Set.Ioo_subset_Icc_self hs) p).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (fun s hs p ↦ (hv_deriv s (Set.Ioo_subset_Icc_self hs) p).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    ht

/-! ### Airy Wronskian, constancy on Airy solutions, and complex basis decomposition -/

/-- The complex Wronskian `W(u, v)(z) = u(z) v'(z) - u'(z) v(z)` of two functions `u, v : ℂ → ℂ`. -/
def airyWronskian (u v : ℂ → ℂ) (z : ℂ) : ℂ := u z * deriv v z - deriv u z * v z

/-- Definitional unfolding of `airyWronskian`. -/
theorem airyWronskian_def (u v : ℂ → ℂ) (z : ℂ) :
    airyWronskian u v z = u z * deriv v z - deriv u z * v z := (rfl)

/-- The Wronskian of any function with itself vanishes identically. -/
@[simp, grind =]
theorem airyWronskian_self (u : ℂ → ℂ) (z : ℂ) : airyWronskian u u z = 0 := by
  rw [airyWronskian_def]; ring

/-- Antisymmetry of the Wronskian `airyWronskian u v z = -airyWronskian v u z`. -/
theorem airyWronskian_comm (u v : ℂ → ℂ) (z : ℂ) : airyWronskian u v z = -airyWronskian v u z := by
  rw [airyWronskian_def, airyWronskian_def]; ring

/-- The Wronskian with the zero function on the left vanishes identically. -/
@[simp, grind =]
theorem airyWronskian_zero_left (v : ℂ → ℂ) (z : ℂ) : airyWronskian 0 v z = 0 := by
  simp [airyWronskian_def]

/-- The Wronskian with the zero function on the right vanishes identically. -/
@[simp, grind =]
theorem airyWronskian_zero_right (u : ℂ → ℂ) (z : ℂ) : airyWronskian u 0 z = 0 := by
  simp [airyWronskian_def]

private lemma differentiable_hypergeom_cubic (b : ℂ) :
    Differentiable ℂ fun z : ℂ ↦ Complex.regularizedHGFun 0 {b} (z ^ 3 / 9) := fun z ↦
  (Complex.analyticAt_regularizedHGFun_zero (b := {b}) (z ^ 3 / 9)).differentiableAt.comp z
    ((differentiableAt_id.pow 3).div_const 9)

/-- The first complex derivative `deriv TauCeti.airyAi` is entire (`Differentiable ℂ`). -/
@[fun_prop]
theorem differentiable_deriv_airyAi : Differentiable ℂ (deriv TauCeti.airyAi) := by
  rw [funext TauCeti.deriv_airyAi]
  exact (((differentiable_id.pow 2).const_mul _).mul
    (differentiable_hypergeom_cubic (5 / 3))).sub
    ((differentiable_hypergeom_cubic (1 / 3)).const_mul _)

/-- The first complex derivative `deriv TauCeti.airyBi` is entire (`Differentiable ℂ`). -/
@[fun_prop]
theorem differentiable_deriv_airyBi : Differentiable ℂ (deriv TauCeti.airyBi) := by
  rw [funext TauCeti.deriv_airyBi]
  exact (((differentiable_id.pow 2).const_mul _).mul
    (differentiable_hypergeom_cubic (5 / 3))).add
    ((differentiable_hypergeom_cubic (1 / 3)).const_mul _)

/-- **Abel--Liouville derivative identity for Airy's equation**: for any two twice-differentiable
solutions `u, v : ℂ → ℂ` of `w''(z) = z w(z)`, `airyWronskian u v` has complex derivative `0`
everywhere on `ℂ`. -/
theorem hasDerivAt_airyWronskian_zero {u v : ℂ → ℂ}
    (hu : Differentiable ℂ u) (hu' : Differentiable ℂ (deriv u))
    (hv : Differentiable ℂ v) (hv' : Differentiable ℂ (deriv v))
    (hode_u : ∀ w : ℂ, deriv (deriv u) w = w * u w)
    (hode_v : ∀ w : ℂ, deriv (deriv v) w = w * v w) (z : ℂ) :
    HasDerivAt (airyWronskian u v) 0 z := by
  rw [funext (airyWronskian_def u v)]
  refine (((hu z).hasDerivAt.mul (hv' z).hasDerivAt).sub
    ((hu' z).hasDerivAt.mul (hv z).hasDerivAt)).congr_deriv ?_
  rw [hode_u z, hode_v z]; ring

/-- **Wronskian constancy on `ℂ`**: for any two twice-differentiable solutions `u, v : ℂ → ℂ` of
`w''(z) = z w(z)`, `airyWronskian u v z = airyWronskian u v 0` for every `z : ℂ`. -/
theorem airyWronskian_eq_at_zero {u v : ℂ → ℂ}
    (hu : Differentiable ℂ u) (hu' : Differentiable ℂ (deriv u))
    (hv : Differentiable ℂ v) (hv' : Differentiable ℂ (deriv v))
    (hode_u : ∀ w : ℂ, deriv (deriv u) w = w * u w)
    (hode_v : ∀ w : ℂ, deriv (deriv v) w = w * v w) (z : ℂ) :
    airyWronskian u v z = airyWronskian u v 0 := by
  have hd (w : ℂ) := hasDerivAt_airyWronskian_zero hu hu' hv hv' hode_u hode_v w
  exact is_const_of_deriv_eq_zero (fun w ↦ (hd w).differentiableAt) (fun w ↦ (hd w).deriv) z 0

/-- **Airy Wronskian identity**: `W(Ai, Bi)(z) = π⁻¹` for every `z : ℂ`. -/
@[simp, grind =]
theorem airyWronskian_airyAi_airyBi (z : ℂ) :
    airyWronskian TauCeti.airyAi TauCeti.airyBi z = (Real.pi : ℂ)⁻¹ := by
  rw [airyWronskian_def]; exact TauCeti.wronskian_airyAi_airyBi z

/-- At no point `z : ℂ` do `TauCeti.airyAi z` and `deriv TauCeti.airyAi z` both vanish. -/
theorem airyAi_prod_deriv_ne_zero (z : ℂ) :
    (TauCeti.airyAi z, deriv TauCeti.airyAi z) ≠ (0, 0) := by
  intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hW := airyWronskian_airyAi_airyBi z
  rw [airyWronskian_def, h1, h2, zero_mul, zero_mul, sub_self] at hW
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hW.symm

/-- Disjunctive form of simultaneous nonvanishing of `TauCeti.airyAi` and its derivative. -/
theorem airyAi_ne_zero_or_deriv_airyAi_ne_zero (z : ℂ) :
    TauCeti.airyAi z ≠ 0 ∨ deriv TauCeti.airyAi z ≠ 0 := by
  by_contra! h; exact airyAi_prod_deriv_ne_zero z (Prod.ext h.1 h.2)

/-- At no point `z : ℂ` do `TauCeti.airyBi z` and `deriv TauCeti.airyBi z` both vanish. -/
theorem airyBi_prod_deriv_ne_zero (z : ℂ) :
    (TauCeti.airyBi z, deriv TauCeti.airyBi z) ≠ (0, 0) := by
  intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hW := airyWronskian_airyAi_airyBi z
  rw [airyWronskian_def, h1, h2, mul_zero, mul_zero, sub_self] at hW
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hW.symm

/-- **Complex Airy ODE solution representation**: every twice-differentiable complex function
`w : ℂ → ℂ` solving `w''(z) = z w(z)` decomposes explicitly in the `{Ai, Bi}` basis via Wronskians
at the origin. -/
theorem eq_mul_airyAi_add_mul_airyBi_complex_of_deriv_deriv_eq {w : ℂ → ℂ}
    (hw : Differentiable ℂ w) (hw' : Differentiable ℂ (deriv w))
    (hode : ∀ z : ℂ, deriv (deriv w) z = z * w z) (z : ℂ) :
    w z = (Real.pi : ℂ) * airyWronskian w TauCeti.airyBi 0 * TauCeti.airyAi z +
      (Real.pi : ℂ) * airyWronskian TauCeti.airyAi w 0 * TauCeti.airyBi z := by
  have hW_wBi := airyWronskian_eq_at_zero hw hw' TauCeti.differentiable_airyBi
    differentiable_deriv_airyBi hode TauCeti.deriv_deriv_airyBi z
  have hW_Aiw := airyWronskian_eq_at_zero TauCeti.differentiable_airyAi
    differentiable_deriv_airyAi hw hw' TauCeti.deriv_deriv_airyAi hode z
  have hW := airyWronskian_airyAi_airyBi z
  rw [airyWronskian_def] at hW_wBi hW_Aiw hW
  have hpi : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  linear_combination (Real.pi : ℂ) * TauCeti.airyAi z * hW_wBi +
    (Real.pi : ℂ) * TauCeti.airyBi z * hW_Aiw - (Real.pi : ℂ) * w z * hW - w z * hpi

/-- **Span characterization of entire Airy solutions over `ℂ`**: `w : ℂ → ℂ` belongs to the
`ℂ`-submodule spanned by `{TauCeti.airyAi, TauCeti.airyBi}` if and only if `w` and `deriv w` are
entire and `w''(z) = z w(z)` for every `z : ℂ`. -/
theorem mem_span_airyAi_airyBi_complex_iff (w : ℂ → ℂ) :
    w ∈ Submodule.span ℂ ({TauCeti.airyAi, TauCeti.airyBi} : Set (ℂ → ℂ)) ↔
      Differentiable ℂ w ∧ Differentiable ℂ (deriv w) ∧ ∀ z : ℂ, deriv (deriv w) z = z * w z := by
  rw [Submodule.mem_span_pair]; constructor
  · rintro ⟨c₁, c₂, rfl⟩
    have hw : Differentiable ℂ (c₁ • TauCeti.airyAi + c₂ • TauCeti.airyBi) :=
      (TauCeti.differentiable_airyAi.const_smul c₁).add
        (TauCeti.differentiable_airyBi.const_smul c₂)
    have hderiv_eq : deriv (c₁ • TauCeti.airyAi + c₂ • TauCeti.airyBi) =
        c₁ • deriv TauCeti.airyAi + c₂ • deriv TauCeti.airyBi :=
      funext fun z ↦ (((TauCeti.differentiable_airyAi z).hasDerivAt.const_smul c₁).add
        ((TauCeti.differentiable_airyBi z).hasDerivAt.const_smul c₂)).deriv
    refine ⟨hw, ?_, fun z ↦ ?_⟩
    · rw [hderiv_eq]; exact (differentiable_deriv_airyAi.const_smul c₁).add
        (differentiable_deriv_airyBi.const_smul c₂)
    · rw [hderiv_eq]
      have hd2 := (((differentiable_deriv_airyAi z).hasDerivAt.const_smul c₁).add
        ((differentiable_deriv_airyBi z).hasDerivAt.const_smul c₂)).deriv
      rw [hd2, TauCeti.deriv_deriv_airyAi, TauCeti.deriv_deriv_airyBi]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rintro ⟨hw, hw', hode⟩
    refine ⟨(Real.pi : ℂ) * airyWronskian w TauCeti.airyBi 0,
      (Real.pi : ℂ) * airyWronskian TauCeti.airyAi w 0, ?_⟩
    ext z; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      eq_mul_airyAi_add_mul_airyBi_complex_of_deriv_deriv_eq hw hw' hode z]

/-! ### Complex Airy Christoffel--Darboux kernel, integral representation, and edge positivity -/

/-- The complex Airy Christoffel--Darboux kernel `K_{Ai} : ℂ → ℂ → ℂ`, defined off the diagonal
by `(Ai(x) Ai'(y) - Ai'(x) Ai(y)) / (x - y)` and extended across `x = y` by `Ai'(x)² - x Ai(x)²`. -/
def airyKernel (x y : ℂ) : ℂ :=
  if x = y then deriv TauCeti.airyAi x ^ 2 - x * TauCeti.airyAi x ^ 2
  else (TauCeti.airyAi x * deriv TauCeti.airyAi y - deriv TauCeti.airyAi x * TauCeti.airyAi y) /
    (x - y)

/-- Definitional unfolding of `airyKernel`. -/
theorem airyKernel_def (x y : ℂ) :
    airyKernel x y =
      if x = y then deriv TauCeti.airyAi x ^ 2 - x * TauCeti.airyAi x ^ 2
      else (TauCeti.airyAi x * deriv TauCeti.airyAi y -
        deriv TauCeti.airyAi x * TauCeti.airyAi y) / (x - y) := (rfl)

/-- Diagonal evaluation `K_{Ai}(x, x) = Ai'(x)^2 - x Ai(x)^2` of `ProbabilityTheory.airyKernel`. -/
@[simp, grind =]
theorem airyKernel_diag (x : ℂ) :
    airyKernel x x = deriv TauCeti.airyAi x ^ 2 - x * TauCeti.airyAi x ^ 2 := by
  simp [airyKernel_def]

/-- Off-diagonal evaluation of `ProbabilityTheory.airyKernel` for `x ≠ y`. -/
@[simp, grind =]
theorem airyKernel_of_ne {x y : ℂ} (hxy : x ≠ y) :
    airyKernel x y =
      (TauCeti.airyAi x * deriv TauCeti.airyAi y -
        deriv TauCeti.airyAi x * TauCeti.airyAi y) / (x - y) := by simp [airyKernel_def, hxy]

/-- Symmetry of the Airy kernel: `K_{Ai}(x, y) = K_{Ai}(y, x)` for all `x, y : ℂ`. -/
theorem airyKernel_symm (x y : ℂ) : airyKernel x y = airyKernel y x := by
  by_cases hxy : x = y
  · rw [hxy]
  · have hyx : y ≠ x := Ne.symm hxy
    rw [airyKernel_of_ne hxy, airyKernel_of_ne hyx]
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hsub' : y - x ≠ 0 := sub_ne_zero.mpr hyx
    field_simp [hsub, hsub']; ring

/-- Polynomial clearing identity `(x - y) K_{Ai}(x, y) = Ai(x) Ai'(y) - Ai'(x) Ai(y)` valid for
all `x, y : ℂ` (both on and off the diagonal). -/
theorem sub_mul_airyKernel (x y : ℂ) :
    (x - y) * airyKernel x y =
      TauCeti.airyAi x * deriv TauCeti.airyAi y - deriv TauCeti.airyAi x * TauCeti.airyAi y := by
  by_cases hxy : x = y
  · subst hxy; simp; ring
  · rw [airyKernel_of_ne hxy, mul_div_cancel₀ _ (sub_ne_zero.mpr hxy)]

/-- Global segment-integral representation of `airyKernel x y` valid simultaneously for `x ≠ y`
and `x = y`, exhibiting the removable singularity across the diagonal. -/
theorem airyKernel_eq_intervalIntegral_segment (x y : ℂ) :
    airyKernel x y = ∫ t in (0 : ℝ)..1,
      (deriv TauCeti.airyAi (y + (t : ℂ) * (x - y)) * deriv TauCeti.airyAi y -
        (y + (t : ℂ) * (x - y)) * TauCeti.airyAi (y + (t : ℂ) * (x - y)) * TauCeti.airyAi y) := by
  by_cases hxy : x = y
  · subst hxy; simp [intervalIntegral.integral_const]; ring
  · let g : ℝ → ℂ := fun t ↦ TauCeti.airyAi (y + (t : ℂ) * (x - y)) * deriv TauCeti.airyAi y -
      deriv TauCeti.airyAi (y + (t : ℂ) * (x - y)) * TauCeti.airyAi y
    let φ : ℝ → ℂ := fun t ↦ deriv TauCeti.airyAi (y + (t : ℂ) * (x - y)) * deriv TauCeti.airyAi y -
      (y + (t : ℂ) * (x - y)) * TauCeti.airyAi (y + (t : ℂ) * (x - y)) * TauCeti.airyAi y
    have hpath (t : ℝ) : HasDerivAt (fun s : ℝ ↦ y + (s : ℂ) * (x - y)) (x - y) t :=
      ((((hasDerivAt_id t).ofReal_comp).mul_const (x - y)).const_add y).congr_deriv (one_mul _)
    have hg_deriv (t : ℝ) : HasDerivAt g ((x - y) * φ t) t := by
      have hAi := ((TauCeti.differentiable_airyAi _).hasDerivAt.comp t (hpath t)).mul_const
        (deriv TauCeti.airyAi y)
      have hdAi := ((differentiable_deriv_airyAi _).hasDerivAt.comp t (hpath t)).mul_const
        (TauCeti.airyAi y)
      refine (hAi.sub hdAi).congr_deriv ?_; rw [TauCeti.deriv_deriv_airyAi]; dsimp only [φ]; ring
    have hlin : Continuous fun t : ℝ ↦ y + (t : ℂ) * (x - y) := by fun_prop
    have hφ_cont : Continuous φ :=
      ((differentiable_deriv_airyAi.continuous.comp hlin).mul continuous_const).sub
        ((hlin.mul (TauCeti.differentiable_airyAi.continuous.comp hlin)).mul continuous_const)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hg_deriv t) ((hφ_cont.const_mul (x - y)).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hint
    have hg0 : g 0 = 0 := by simp [g]; ring
    have hg1 : g 1 = TauCeti.airyAi x * deriv TauCeti.airyAi y -
        deriv TauCeti.airyAi x * TauCeti.airyAi y := by simp [g]
    rw [hg0, hg1, sub_zero] at hint
    rw [airyKernel_of_ne hxy, ← hint, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hxy)]

/-- **Joint continuity of `airyKernel` on `ℂ × ℂ`** across the diagonal `x = y`. -/
theorem continuous_uncurry_airyKernel : Continuous (Function.uncurry airyKernel) := by
  have heq : Function.uncurry airyKernel = fun p : ℂ × ℂ ↦ ∫ t in (0 : ℝ)..1,
      (deriv TauCeti.airyAi (p.2 + (t : ℂ) * (p.1 - p.2)) * deriv TauCeti.airyAi p.2 -
        (p.2 + (t : ℂ) * (p.1 - p.2)) * TauCeti.airyAi (p.2 + (t : ℂ) * (p.1 - p.2)) *
          TauCeti.airyAi p.2) :=
    funext fun ⟨x, y⟩ ↦ airyKernel_eq_intervalIntegral_segment x y
  rw [heq]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) ?_ 0 1
  have hseg : Continuous fun q : (ℂ × ℂ) × ℝ ↦ q.1.2 + (q.2 : ℂ) * (q.1.1 - q.1.2) :=
    continuous_fst.snd.add ((Complex.continuous_ofReal.comp continuous_snd).mul
      (continuous_fst.fst.sub continuous_fst.snd))
  exact ((differentiable_deriv_airyAi.continuous.comp hseg).mul
      (differentiable_deriv_airyAi.continuous.comp continuous_fst.snd)).sub
    ((hseg.mul (TauCeti.differentiable_airyAi.continuous.comp hseg)).mul
      (TauCeti.differentiable_airyAi.continuous.comp continuous_fst.snd))

/-- Continuity of `x ↦ airyKernel x y` for each fixed `y : ℂ`. -/
@[fun_prop]
theorem continuous_airyKernel_left (y : ℂ) : Continuous fun x ↦ airyKernel x y :=
  continuous_uncurry_airyKernel.comp (Continuous.prodMk_left y)

/-- Continuity of `y ↦ airyKernel x y` for each fixed `x : ℂ`. -/
@[fun_prop]
theorem continuous_airyKernel_right (x : ℂ) : Continuous (airyKernel x) :=
  continuous_uncurry_airyKernel.comp (Continuous.prodMk_right x)

private lemma hasDerivAt_airyAi_add (x t : ℂ) :
    HasDerivAt (fun s : ℂ ↦ TauCeti.airyAi (x + s)) (deriv TauCeti.airyAi (x + t)) t :=
  ((TauCeti.differentiable_airyAi (x + t)).hasDerivAt.comp t
    ((hasDerivAt_id t).const_add x)).congr_deriv (mul_one _)

private lemma hasDerivAt_deriv_airyAi_add (x t : ℂ) :
    HasDerivAt (fun s : ℂ ↦ deriv TauCeti.airyAi (x + s)) ((x + t) * TauCeti.airyAi (x + t)) t := by
  refine ((differentiable_deriv_airyAi (x + t)).hasDerivAt.comp t
    ((hasDerivAt_id t).const_add x)).congr_deriv ?_
  rw [TauCeti.deriv_deriv_airyAi, mul_one]

/-- **Complex diagonal-shift derivative of the Airy kernel**: for all `x, y, t : ℂ`,
`(d/ds)|_{s=t} K_{Ai}(x + s, y + s) = -Ai(x + t) Ai(y + t)`. -/
theorem hasDerivAt_airyKernel_shift_complex (x y t : ℂ) :
    HasDerivAt (fun s : ℂ ↦ airyKernel (x + s) (y + s))
      (-(TauCeti.airyAi (x + t) * TauCeti.airyAi (y + t))) t := by
  by_cases hxy : x = y
  · subst hxy; rw [funext fun s ↦ airyKernel_diag (x + s)]
    have h1 := (hasDerivAt_pow 2 (deriv TauCeti.airyAi (x + t))).comp t
      (hasDerivAt_deriv_airyAi_add x t)
    have h2 := ((hasDerivAt_id t).const_add x).mul
      ((hasDerivAt_pow 2 (TauCeti.airyAi (x + t))).comp t (hasDerivAt_airyAi_add x t))
    refine (h1.sub h2).congr_deriv ?_; dsimp only [Function.comp_apply, id_eq]; ring
  · have heq : (fun s : ℂ ↦ airyKernel (x + s) (y + s)) = fun s : ℂ ↦
        (TauCeti.airyAi (x + s) * deriv TauCeti.airyAi (y + s) -
          deriv TauCeti.airyAi (x + s) * TauCeti.airyAi (y + s)) / (x - y) :=
      funext fun s ↦ by
        rw [airyKernel_of_ne (fun h ↦ hxy (add_right_cancel h)), add_sub_add_right_eq_sub]
    rw [heq]
    refine ((((hasDerivAt_airyAi_add x t).mul (hasDerivAt_deriv_airyAi_add y t)).sub
      ((hasDerivAt_deriv_airyAi_add x t).mul (hasDerivAt_airyAi_add y t))).div_const
        (x - y)).congr_deriv ?_
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    field_simp [hsub]; ring

/-- Pointwise `deriv` form of `hasDerivAt_airyKernel_shift_complex`. -/
theorem deriv_airyKernel_shift_complex (x y t : ℂ) :
    deriv (fun s : ℂ ↦ airyKernel (x + s) (y + s)) t =
      -(TauCeti.airyAi (x + t) * TauCeti.airyAi (y + t)) :=
  (hasDerivAt_airyKernel_shift_complex x y t).deriv

/-- **Real diagonal-shift derivative of the Airy kernel**: for all `x, y : ℂ` and `t : ℝ`,
`(d/ds)|_{s=t} K_{Ai}(x + s, y + s) = -Ai(x + t) Ai(y + t)`. -/
theorem hasDerivAt_airyKernel_shift (x y : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ airyKernel (x + s) (y + s))
      (-(TauCeti.airyAi (x + t) * TauCeti.airyAi (y + t))) t :=
  ((hasDerivAt_airyKernel_shift_complex x y (t : ℂ)).comp_ofReal).congr_deriv (by ring)

/-- **Integral Christoffel--Darboux identity for the Airy kernel**: for all `x, y : ℂ` and every
real cutoff `L : ℝ`, `K_{Ai}(x, y) - K_{Ai}(x + L, y + L) = ∫ t in 0..L, Ai(x + t) Ai(y + t)`. -/
theorem airyKernel_sub_shift_eq_intervalIntegral (x y : ℂ) (L : ℝ) :
    airyKernel x y - airyKernel (x + L) (y + L) =
      ∫ t in (0 : ℝ)..L, TauCeti.airyAi (x + t) * TauCeti.airyAi (y + t) := by
  have hcont : Continuous fun t : ℝ ↦ TauCeti.airyAi (x + t) * TauCeti.airyAi (y + t) :=
    (TauCeti.differentiable_airyAi.continuous.comp
      (continuous_const.add Complex.continuous_ofReal)).mul
    (TauCeti.differentiable_airyAi.continuous.comp
      (continuous_const.add Complex.continuous_ofReal))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ -airyKernel (x + s) (y + s))
    (f' := fun s : ℝ ↦ TauCeti.airyAi (x + s) * TauCeti.airyAi (y + s))
    (fun t _ ↦ ((hasDerivAt_airyKernel_shift x y t).fun_neg).congr_deriv (neg_neg _))
    (hcont.intervalIntegrable 0 L)
  rw [hint]; simp; ring

/-- Schwarz conjugation symmetry of `airyKernel`. -/
theorem airyKernel_conj (x y : ℂ) :
    airyKernel (starRingEnd ℂ x) (starRingEnd ℂ y) = starRingEnd ℂ (airyKernel x y) := by
  have hdAi_conj (z : ℂ) :
      deriv TauCeti.airyAi (starRingEnd ℂ z) = starRingEnd ℂ (deriv TauCeti.airyAi z) := by
    have hconj_arg : (starRingEnd ℂ z) ^ 3 / 9 = starRingEnd ℂ (z ^ 3 / 9) := by
      simp [map_div₀, map_pow, map_ofNat]
    have hc3 (a : ℝ) : starRingEnd ℂ ((3 : ℂ) ^ (a : ℂ)) = (3 : ℂ) ^ (a : ℂ) := by
      have h3 : (3 : ℂ) ^ (a : ℂ) = (((3 : ℝ) ^ a : ℝ) : ℂ) := by
        simpa using (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3) a).symm
      rw [h3, Complex.conj_ofReal]
    rw [TauCeti.deriv_airyAi, TauCeti.deriv_airyAi, hconj_arg,
      show (5 / 3 : ℂ) = ((5 / 3 : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.regularizedHGFun_zero_singleton_ofReal_conj,
      Complex.regularizedHGFun_zero_singleton_ofReal_conj,
      map_sub, map_mul, map_mul, map_mul, map_pow,
      show (-5 / 3 : ℂ) = ((-5 / 3 : ℝ) : ℂ) by push_cast; rfl,
      show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by push_cast; rfl, hc3, hc3]
  by_cases hxy : x = y
  · subst hxy; simp [airyKernel_diag, TauCeti.airyAi_conj, hdAi_conj]
  · rw [airyKernel_of_ne ((RingHom.injective (starRingEnd ℂ)).ne hxy), airyKernel_of_ne hxy]
    simp [TauCeti.airyAi_conj, hdAi_conj, map_div₀]

/-- Along the real axis, `deriv TauCeti.airyAi` has zero imaginary part. -/
@[grind =]
theorem im_deriv_airyAi_ofReal (x : ℝ) : (deriv TauCeti.airyAi (x : ℂ)).im = 0 := by
  rw [TauCeti.deriv_airyAi_ofReal, Complex.ofReal_im]

/-- Diagonal real-axis formula for `airyKernel` in terms of `Real.airyAi`. -/
theorem airyKernel_ofReal_diag (x : ℝ) :
    airyKernel (x : ℂ) (x : ℂ) = ((deriv Real.airyAi x ^ 2 - x * Real.airyAi x ^ 2 : ℝ) : ℂ) := by
  rw [airyKernel_diag, TauCeti.airyAi_ofReal, TauCeti.deriv_airyAi_ofReal]; push_cast; rfl

/-- Off-diagonal real-axis formula for `airyKernel` in terms of `Real.airyAi`. -/
theorem airyKernel_ofReal_of_ne {x y : ℝ} (hxy : x ≠ y) :
    airyKernel (x : ℂ) (y : ℂ) =
      (((Real.airyAi x * deriv Real.airyAi y -
        deriv Real.airyAi x * Real.airyAi y) / (x - y) : ℝ) : ℂ) := by
  rw [airyKernel_of_ne (fun h ↦ hxy (Complex.ofReal_injective h)), TauCeti.airyAi_ofReal,
    TauCeti.airyAi_ofReal, TauCeti.deriv_airyAi_ofReal, TauCeti.deriv_airyAi_ofReal]
  push_cast; rfl

/-- At real arguments `x, y : ℝ`, the complex Airy kernel `airyKernel x y` is real-valued. -/
@[simp, grind =]
theorem im_airyKernel_ofReal (x y : ℝ) : (airyKernel (x : ℂ) (y : ℂ)).im = 0 := by
  by_cases hxy : x = y
  · subst hxy; rw [airyKernel_ofReal_diag, Complex.ofReal_im]
  · rw [airyKernel_ofReal_of_ne hxy, Complex.ofReal_im]

/-- Real-valued integral Christoffel--Darboux identity for `airyKernel` at real arguments
`x, y, L : ℝ`. -/
theorem re_airyKernel_ofReal_sub_shift_eq_intervalIntegral (x y L : ℝ) :
    (airyKernel (x : ℂ) (y : ℂ)).re - (airyKernel ((x + L : ℝ) : ℂ) ((y + L : ℝ) : ℂ)).re =
      ∫ t in (0 : ℝ)..L, Real.airyAi (x + t) * Real.airyAi (y + t) := by
  have hc := congrArg Complex.re (airyKernel_sub_shift_eq_intervalIntegral (x : ℂ) (y : ℂ) L)
  have hcont : Continuous fun t : ℝ ↦ TauCeti.airyAi ((x : ℂ) + t) * TauCeti.airyAi ((y : ℂ) + t) :=
    (TauCeti.differentiable_airyAi.continuous.comp
      (continuous_const.add Complex.continuous_ofReal)).mul
    (TauCeti.differentiable_airyAi.continuous.comp
      (continuous_const.add Complex.continuous_ofReal))
  rw [Complex.sub_re, ← Complex.ofReal_add, ← Complex.ofReal_add] at hc
  rw [hc, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM (hcont.intervalIntegrable 0 L)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_; simp only [Complex.reCLM_apply]
  rw [← Complex.ofReal_add, ← Complex.ofReal_add, TauCeti.airyAi_ofReal, TauCeti.airyAi_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Strict positivity of the diagonal Airy density on `(-∞, 0]`**: for every `x ≤ 0`,
`0 < (airyKernel x x).re = (Ai'(x))² - x (Ai(x))²`. -/
theorem re_airyKernel_diag_pos_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    0 < (airyKernel (x : ℂ) (x : ℂ)).re := by
  rw [airyKernel_ofReal_diag, Complex.ofReal_re]
  have hsq1 : 0 ≤ deriv Real.airyAi x ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ -x * Real.airyAi x ^ 2 := mul_nonneg (neg_nonneg.mpr hx) (sq_nonneg _)
  refine lt_of_le_of_ne (by linarith) fun hzero ↦ ?_
  have hd0 : deriv Real.airyAi x = 0 := sq_eq_zero_iff.mp (by linarith)
  rcases mul_eq_zero.mp (show -x * Real.airyAi x ^ 2 = 0 by linarith) with hnx | hAi_sq
  · rw [neg_eq_zero.mp hnx, Real.deriv_airyAi_zero] at hd0
    exact div_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne')
      (Real.Gamma_pos_of_pos (by norm_num)).ne' hd0
  · refine airyAi_prod_deriv_ne_zero (x : ℂ) (Prod.ext ?_ ?_)
    · rw [TauCeti.airyAi_ofReal, sq_eq_zero_iff.mp hAi_sq, Complex.ofReal_zero]
    · rw [TauCeti.deriv_airyAi_ofReal, hd0, Complex.ofReal_zero]

end ProbabilityTheory
