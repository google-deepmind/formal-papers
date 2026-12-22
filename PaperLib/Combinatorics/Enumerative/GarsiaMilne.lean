module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sign-Reversing Involutions and the Garsia–Milne Involution Principle

This module develops reusable finite cancellation principles for single sign-reversing involutions
and the two-involution **Garsia–Milne involution principle** (Garsia–Milne 1981), in namespace
`Combinatorics`.

## Main declarations

- **Single sign-reversing involution cancellation**:
  - `Combinatorics.sum_zsmul_eq_zero_of_involutive`: general `ℤ`-module cancellation over any
    `AddCommGroup`.
  - `Combinatorics.sum_sign_eq_zero_of_involutive`,
    `Combinatorics.sum_sign_mul_eq_zero_of_involutive`,
    `Combinatorics.sum_univ_sign_eq_zero_of_involutive`,
    `Combinatorics.sum_univ_sign_mul_eq_zero_of_involutive`: sign-reversing cancellation over any
    `Ring`.
  - `Combinatorics.sum_sign_mul_eq_sum_fixed_of_involutive`,
    `Combinatorics.sum_sign_eq_sum_fixed_of_involutive`: cancellation with fixed points separated.
  - `Combinatorics.even_card_of_involutive`: a finite set with a fixed-point-free involution has
    even cardinality.
- **Two-involution Garsia–Milne involution principle**:
  - `Combinatorics.garsiaMilneThetaPerm`, `Combinatorics.garsiaMilneStep`: the extended
    complement involution `θ̃ : Equiv.Perm E` and dihedral product `θ̃ * hψ_inv.toPerm ψ`.
  - `Combinatorics.exists_mem_iterate_garsiaMilneStep`: every `x ∈ D` reaches `D` under `ψ`
    along the dihedral orbit.
  - `Combinatorics.garsiaMilneSteps`, `Combinatorics.garsiaMilneAux`,
    `Combinatorics.garsiaMilneInvolution`: step count, auxiliary alternating-path map, and induced
    Garsia–Milne involution on `E`, with 1-step recurrence lemmas
    `Combinatorics.garsiaMilneAux_of_mem_right`, `Combinatorics.garsiaMilneAux_of_notMem_right`,
    `Combinatorics.garsiaMilneInvolution_eq_aux`.
  - `Combinatorics.garsiaMilneStep_iterate_apply_of_le`: path-reversal invariant along the
    dihedral trajectory.
  - `Combinatorics.garsiaMilneInvolution_mem`, `Combinatorics.garsiaMilneInvolution_involutive`,
    `Combinatorics.garsiaMilneInvolution_sgn_neg`,
    `Combinatorics.garsiaMilneInvolution_ne_self_of_sgn`,
    `Combinatorics.garsiaMilneInvolution_ne_self`,
    `Combinatorics.garsiaMilneInvolution_map_eq`: core involution, sign-reversal, fixed-point-free,
    and invariant-preservation properties.
  - `Combinatorics.sum_sign_eq_zero_of_garsiaMilne`,
    `Combinatorics.sum_sign_mul_eq_zero_of_garsiaMilne`,
    `Combinatorics.sum_subtype_sign_eq_zero_of_garsiaMilne`,
    `Combinatorics.sum_subtype_sign_mul_eq_zero_of_garsiaMilne`,
    `Combinatorics.even_card_filter_of_garsiaMilne`,
    `Combinatorics.garsiaMilnePosNegEquiv`: cancellation, parity, and positive/negative bijection
    corollaries.
- **`Finset` wrapper**: `Combinatorics.garsiaMilneFinsetAux`,
  `Combinatorics.garsiaMilneFinsetInvolution`,
  `Combinatorics.sum_sign_eq_zero_of_garsiaMilne_finset`,
  `Combinatorics.sum_sign_mul_eq_zero_of_garsiaMilne_finset`, and fixed-point-free variants.
- **Concrete witnesses and sharpness checks**: `Combinatorics.garsiaMilne_fin6_path_cycle_witness`,
  `Combinatorics.garsiaMilne_fin8_path_fourCycle_witness`,
  `Combinatorics.garsiaMilne_infinite_counterexample`,
  `Combinatorics.garsiaMilne_fixedPoint_counterexample`.

## References

* Edward E. Allen, Kyle Celano, Sarah K. Mason, *A new proof of an Eğecioğlu--Remmel inverse
  Kostka matrix problem via a Garsia--Milne involution involving Sym and NSym*, arXiv:2511.18156
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### 1. Single Sign-Reversing Involution Cancellation -/

section SingleInvolution

private lemma units_int_ne_neg (u : ℤˣ) : u ≠ -u := by
  intro h
  have hv : (u : ℤ) = -(u : ℤ) := by
    have := congrArg (fun x : ℤˣ ↦ (x : ℤ)) h
    simpa using this
  have hzero : (u : ℤ) = 0 := by omega
  exact Units.ne_zero u hzero

private lemma units_int_zsmul_add_neg {M : Type*} [AddCommGroup M] (u : ℤˣ) (m : M) :
    (u : ℤ) • m + ((-u : ℤˣ) : ℤ) • m = 0 := by
  rw [Units.val_neg, neg_zsmul, add_neg_cancel]

/-- Cancellation of a weighted signed sum over a `Finset` via a sign-reversing involution,
stated over any `AddCommGroup M` via integer scalar multiplication. -/
theorem sum_zsmul_eq_zero_of_involutive {α M : Type*} [AddCommGroup M]
    {s : Finset α} {sgn : α → ℤˣ} {w : α → M} (φ : α → α)
    (hφ_mem : ∀ x ∈ s, φ x ∈ s) (hφ_inv : ∀ x ∈ s, φ (φ x) = x)
    (hφ_sgn : ∀ x ∈ s, sgn (φ x) = -sgn x) (hφ_w : ∀ x ∈ s, w (φ x) = w x) :
    ∑ x ∈ s, (sgn x : ℤ) • w x = 0 := by
  refine Finset.sum_involution (fun x _ ↦ φ x) ?_ ?_ hφ_mem hφ_inv
  · intro x hx
    rw [hφ_sgn x hx, hφ_w x hx]
    exact units_int_zsmul_add_neg (sgn x) (w x)
  · intro x hx _ heq
    have hsgn := hφ_sgn x hx
    rw [heq] at hsgn
    exact units_int_ne_neg (sgn x) hsgn

/-- Cancellation of a signed sum over a `Finset` via a sign-reversing involution over any
`Ring R`. -/
theorem sum_sign_eq_zero_of_involutive {α R : Type*} [Ring R]
    {s : Finset α} {sgn : α → ℤˣ} (φ : α → α)
    (hφ_mem : ∀ x ∈ s, φ x ∈ s) (hφ_inv : ∀ x ∈ s, φ (φ x) = x)
    (hφ_sgn : ∀ x ∈ s, sgn (φ x) = -sgn x) :
    ∑ x ∈ s, ((sgn x : ℤ) : R) = 0 := by
  simpa [zsmul_one] using
    sum_zsmul_eq_zero_of_involutive (w := fun _ ↦ (1 : R)) φ hφ_mem hφ_inv hφ_sgn
      (fun _ _ ↦ rfl)

/-- Cancellation of a weighted signed sum `∑ x ∈ s, ((sgn x : ℤ) : R) * w x` over a `Finset`
via a sign-reversing involution preserving `w`, over any `Ring R`. -/
theorem sum_sign_mul_eq_zero_of_involutive {α R : Type*} [Ring R]
    {s : Finset α} {sgn : α → ℤˣ} {w : α → R} (φ : α → α)
    (hφ_mem : ∀ x ∈ s, φ x ∈ s) (hφ_inv : ∀ x ∈ s, φ (φ x) = x)
    (hφ_sgn : ∀ x ∈ s, sgn (φ x) = -sgn x) (hφ_w : ∀ x ∈ s, w (φ x) = w x) :
    ∑ x ∈ s, ((sgn x : ℤ) : R) * w x = 0 := by
  simpa [zsmul_eq_mul] using sum_zsmul_eq_zero_of_involutive φ hφ_mem hφ_inv hφ_sgn hφ_w

/-- Cancellation of a signed sum over `Finset.univ` on a `Fintype` via a global sign-reversing
involution, over any `Ring R`. -/
theorem sum_univ_sign_eq_zero_of_involutive {α R : Type*} [Fintype α] [Ring R]
    {sgn : α → ℤˣ} (φ : α → α)
    (hφ_inv : Function.Involutive φ) (hφ_sgn : ∀ x, sgn (φ x) = -sgn x) :
    ∑ x : α, ((sgn x : ℤ) : R) = 0 :=
  sum_sign_eq_zero_of_involutive φ (fun _ _ ↦ Finset.mem_univ _)
    (fun x _ ↦ hφ_inv x) (fun x _ ↦ hφ_sgn x)

/-- Cancellation of a weighted signed sum over `Finset.univ` on a `Fintype` via a global
sign-reversing involution preserving `w`, over any `Ring R`. -/
theorem sum_univ_sign_mul_eq_zero_of_involutive {α R : Type*} [Fintype α] [Ring R]
    {sgn : α → ℤˣ} {w : α → R} (φ : α → α)
    (hφ_inv : Function.Involutive φ) (hφ_sgn : ∀ x, sgn (φ x) = -sgn x)
    (hφ_w : ∀ x, w (φ x) = w x) :
    ∑ x : α, ((sgn x : ℤ) : R) * w x = 0 :=
  sum_sign_mul_eq_zero_of_involutive φ (fun _ _ ↦ Finset.mem_univ _)
    (fun x _ ↦ hφ_inv x) (fun x _ ↦ hφ_sgn x) (fun x _ ↦ hφ_w x)

/-- Weighted signed sum reduction to fixed points for an involution that is sign-reversing off its
fixed-point set. -/
theorem sum_sign_mul_eq_sum_fixed_of_involutive {α R : Type*} [Ring R] [DecidableEq α]
    {s : Finset α} {sgn : α → ℤˣ} {w : α → R} (φ : α → α)
    (hφ_mem : ∀ x ∈ s, φ x ∈ s) (hφ_inv : ∀ x ∈ s, φ (φ x) = x)
    (hφ_sgn : ∀ x ∈ s, φ x ≠ x → sgn (φ x) = -sgn x)
    (hφ_w : ∀ x ∈ s, φ x ≠ x → w (φ x) = w x) :
    ∑ x ∈ s, ((sgn x : ℤ) : R) * w x =
      ∑ x ∈ s.filter (fun x ↦ φ x = x), ((sgn x : ℤ) : R) * w x := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun x ↦ φ x = x)]
  have hzero :
      ∑ x ∈ s.filter (fun x ↦ ¬ φ x = x), ((sgn x : ℤ) : R) * w x = 0 := by
    refine sum_sign_mul_eq_zero_of_involutive φ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hφ_mem x hx.1, fun hfix ↦ hx.2 ?_⟩
      simpa [hφ_inv x hx.1] using hfix.symm
    · intro x hx
      exact hφ_inv x (Finset.mem_filter.mp hx).1
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxs, hne⟩
      exact hφ_sgn x hxs hne
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxs, hne⟩
      exact hφ_w x hxs hne
  rw [hzero, add_zero]

/-- Signed sum reduction to fixed points for an involution that is sign-reversing off its
fixed-point set. -/
theorem sum_sign_eq_sum_fixed_of_involutive {α R : Type*} [Ring R] [DecidableEq α]
    {s : Finset α} {sgn : α → ℤˣ} (φ : α → α)
    (hφ_mem : ∀ x ∈ s, φ x ∈ s) (hφ_inv : ∀ x ∈ s, φ (φ x) = x)
    (hφ_sgn : ∀ x ∈ s, φ x ≠ x → sgn (φ x) = -sgn x) :
    ∑ x ∈ s, ((sgn x : ℤ) : R) =
      ∑ x ∈ s.filter (fun x ↦ φ x = x), ((sgn x : ℤ) : R) := by
  simpa using sum_sign_mul_eq_sum_fixed_of_involutive (w := fun _ ↦ (1 : R)) φ
    hφ_mem hφ_inv hφ_sgn (fun _ _ _ ↦ rfl)

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involutive {α : Type*} {s : Finset α} (φ : α → α)
    (hφ_mem : ∀ x ∈ s, φ x ∈ s) (hφ_inv : ∀ x ∈ s, φ (φ x) = x)
    (hφ_ne : ∀ x ∈ s, φ x ≠ x) : Even s.card := by
  classical
  induction s using Finset.strongInduction with | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hsub : {x, φ x} ⊆ s := by
    simp [Finset.insert_subset_iff, hx, hφ_mem x hx]
  have hne : φ x ≠ x := hφ_ne x hx
  have hpair : ({x, φ x} : Finset α).card = 2 := Finset.card_pair hne.symm
  have hsdiff : s \ {x, φ x} ⊂ s :=
    Finset.sdiff_ssubset hsub (Finset.insert_nonempty x {φ x})
  have heven : Even (s \ {x, φ x}).card := by
    refine ih _ hsdiff ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      refine ⟨hφ_mem a ha.1, ?_⟩
      rintro (h1 | h2)
      · exact ha.2 (Or.inr (by rw [← h1, hφ_inv a ha.1]))
      · exact ha.2 (Or.inl (by rw [← hφ_inv x hx, ← h2, hφ_inv a ha.1]))
    · intro a ha
      exact hφ_inv a (Finset.sdiff_subset ha)
    · intro a ha
      exact hφ_ne a (Finset.sdiff_subset ha)
  have hcard : s.card = (s \ {x, φ x}).card + 2 := by
    rw [← hpair, ← Finset.card_sdiff_add_card_eq_card hsub]
  rw [hcard]
  exact heven.add (by decide)

end SingleInvolution

/-! ### 2. Two-Involution Garsia–Milne Principle -/

section GarsiaMilne

variable {E : Type*}

/-- Piecewise involution on `E` equal to the identity on `D` and `θ` on `Dᶜ`. -/
private lemma garsiaMilneThetaFun_involutive (D : Set E) (θ : E → E)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) :
    Function.Involutive (fun x ↦ @ite E (x ∈ D) (Classical.propDecidable _) x (θ x)) := by
  intro x
  by_cases hx : x ∈ D
  · simp [hx]
  · simp [hx, hθ_mem x hx, hθ_inv x hx]

/-- Extended permutation `θ̃ : Equiv.Perm E` equal to the identity on `D` and `θ` on `Dᶜ`. -/
noncomputable def garsiaMilneThetaPerm (D : Set E) (θ : E → E)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) :
    Equiv.Perm E :=
  (garsiaMilneThetaFun_involutive D θ hθ_mem hθ_inv).toPerm _

/-- Definitional unfolding of `Combinatorics.garsiaMilneThetaPerm`. -/
private theorem garsiaMilneThetaPerm_def (D : Set E) (θ : E → E)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) :
    garsiaMilneThetaPerm D θ hθ_mem hθ_inv =
      (garsiaMilneThetaFun_involutive D θ hθ_mem hθ_inv).toPerm _ := by
  rfl

@[simp]
theorem garsiaMilneThetaPerm_apply_of_mem {D : Set E} {θ : E → E}
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x)
    {x : E} (hx : x ∈ D) :
    garsiaMilneThetaPerm D θ hθ_mem hθ_inv x = x := by
  rw [garsiaMilneThetaPerm_def, Function.Involutive.coe_toPerm]
  exact ite_eq_left hx

@[simp]
theorem garsiaMilneThetaPerm_apply_of_notMem {D : Set E} {θ : E → E}
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x)
    {x : E} (hx : x ∉ D) :
    garsiaMilneThetaPerm D θ hθ_mem hθ_inv x = θ x := by
  rw [garsiaMilneThetaPerm_def, Function.Involutive.coe_toPerm]
  exact ite_eq_right hx

@[simp]
theorem garsiaMilneThetaPerm_apply_apply {D : Set E} {θ : E → E}
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) (x : E) :
    garsiaMilneThetaPerm D θ hθ_mem hθ_inv (garsiaMilneThetaPerm D θ hθ_mem hθ_inv x) = x := by
  rw [garsiaMilneThetaPerm_def, Function.Involutive.coe_toPerm]
  exact garsiaMilneThetaFun_involutive D θ hθ_mem hθ_inv x

/-- Involutivity of `Combinatorics.garsiaMilneThetaPerm`. -/
theorem garsiaMilneThetaPerm_involutive {D : Set E} {θ : E → E}
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) :
    Function.Involutive (garsiaMilneThetaPerm D θ hθ_mem hθ_inv) :=
  garsiaMilneThetaPerm_apply_apply hθ_mem hθ_inv

@[simp]
theorem garsiaMilneThetaPerm_symm {D : Set E} {θ : E → E}
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) :
    (garsiaMilneThetaPerm D θ hθ_mem hθ_inv).symm =
      garsiaMilneThetaPerm D θ hθ_mem hθ_inv := by
  rw [garsiaMilneThetaPerm_def, Function.Involutive.toPerm_symm]

@[simp]
theorem garsiaMilneThetaPerm_mem_iff {D : Set E} {θ : E → E}
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) (x : E) :
    garsiaMilneThetaPerm D θ hθ_mem hθ_inv x ∈ D ↔ x ∈ D := by
  by_cases hx : x ∈ D
  · simp [hx]
  · simp [hx, hθ_mem x hx]

/-- Dihedral step permutation `θ̃ * hψ_inv.toPerm ψ` for the Garsia–Milne alternating walk. -/
noncomputable def garsiaMilneStep (D : Set E) (ψ θ : E → E) (hψ_inv : Function.Involutive ψ)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) : Equiv.Perm E :=
  garsiaMilneThetaPerm D θ hθ_mem hθ_inv * hψ_inv.toPerm ψ

/-- Definitional unfolding of `Combinatorics.garsiaMilneStep`. -/
theorem garsiaMilneStep_def (D : Set E) (ψ θ : E → E) (hψ_inv : Function.Involutive ψ)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) :
    garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv =
      garsiaMilneThetaPerm D θ hθ_mem hθ_inv * hψ_inv.toPerm ψ := by
  rfl

@[simp]
theorem garsiaMilneStep_apply {D : Set E} {ψ θ : E → E} (hψ_inv : Function.Involutive ψ)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) (x : E) :
    garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv x =
      garsiaMilneThetaPerm D θ hθ_mem hθ_inv (ψ x) := by
  rfl

/-- One step of `garsiaMilneStep` at `x` returns `ψ x` when `ψ x ∈ D`. -/
theorem garsiaMilneStep_apply_of_mem_right {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} (hx : ψ x ∈ D) :
    garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv x = ψ x := by
  simp [hx]

/-- One step of `garsiaMilneStep` at `x` returns `θ (ψ x)` when `ψ x ∉ D`. -/
theorem garsiaMilneStep_apply_of_notMem_right {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} (hx : ψ x ∉ D) :
    garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv x = θ (ψ x) := by
  simp [hx]

/-- On a finite carrier `E`, every `x ∈ D` reaches `D` under `ψ` after finitely many steps of
`garsiaMilneStep`. -/
theorem exists_mem_iterate_garsiaMilneStep [Finite E] {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} (hx : x ∈ D) :
    ∃ k : ℕ, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] x) ∈ D := by
  let g := garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv
  have hper : x ∈ Function.periodicPts g := g.injective.mem_periodicPts x
  obtain ⟨m, hm_pos, hm_eq⟩ := Function.mem_periodicPts.mp hper
  refine ⟨m - 1, ?_⟩
  have hsucc : g (g^[m - 1] x) = x := by
    have hm1 : (m - 1).succ = m := Nat.sub_add_cancel hm_pos
    rw [← Function.iterate_succ_apply' g (m - 1) x, hm1]
    exact hm_eq.eq
  have hmem : garsiaMilneThetaPerm D θ hθ_mem hθ_inv (ψ (g^[m - 1] x)) ∈ D := by
    have hgx : g (g^[m - 1] x) = garsiaMilneThetaPerm D θ hθ_mem hθ_inv (ψ (g^[m - 1] x)) := rfl
    rw [← hgx, hsucc]
    exact hx
  exact (garsiaMilneThetaPerm_mem_iff hθ_mem hθ_inv (ψ (g^[m - 1] x))).mp hmem

section FiniteConstruction

/-- Number of `garsiaMilneStep` iterations before `ψ` first lands in `D` (or `0` if no iterate
lands in `D`). -/
noncomputable def garsiaMilneSteps {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) (x : E) : ℕ :=
  @dite ℕ (∃ k : ℕ, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] x) ∈ D)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h)
    (fun _ ↦ 0)

/-- Definitional unfolding of `Combinatorics.garsiaMilneSteps` when an iterate reaches `D`
under `ψ`. -/
theorem garsiaMilneSteps_eq_find {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E}
    (hx : ∃ k : ℕ, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] x) ∈ D)
    [DecidablePred (fun k ↦ ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] x) ∈ D)] :
    garsiaMilneSteps hψ_inv hθ_mem hθ_inv x = Nat.find hx := by
  rw [garsiaMilneSteps, dite_eq_left hx]
  congr 1

/-- Specification of `garsiaMilneSteps` for any `x` whose dihedral trajectory hits `D` under `ψ`. -/
theorem garsiaMilneSteps_spec {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E}
    (hx : ∃ k : ℕ, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] x) ∈ D) :
    ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[
      garsiaMilneSteps hψ_inv hθ_mem hθ_inv x] x) ∈ D := by
  classical
  rw [garsiaMilneSteps_eq_find hψ_inv hθ_mem hθ_inv hx]
  exact Nat.find_spec hx

/-- Minimality of `garsiaMilneSteps`: no earlier iterate hits `D` under `ψ`. -/
theorem notMem_iterate_of_lt_garsiaMilneSteps {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} {j : ℕ}
    (hj : j < garsiaMilneSteps hψ_inv hθ_mem hθ_inv x) :
    ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[j] x) ∉ D := by
  classical
  by_cases hx : ∃ k : ℕ, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] x) ∈ D
  · rw [garsiaMilneSteps_eq_find hψ_inv hθ_mem hθ_inv hx] at hj
    exact Nat.find_min hx hj
  · have hzero : garsiaMilneSteps hψ_inv hθ_mem hθ_inv x = 0 := by
      rw [garsiaMilneSteps, dite_eq_right hx]
    omega

/-- Uniqueness characterization of `garsiaMilneSteps` by hitting `D` at `k` and missing `D` for
all `j < k`. -/
theorem garsiaMilneSteps_eq_of_spec {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} {k : ℕ}
    (hk : ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] x) ∈ D)
    (hmin : ∀ j < k, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[j] x) ∉ D) :
    garsiaMilneSteps hψ_inv hθ_mem hθ_inv x = k := by
  classical
  have hx : ∃ m : ℕ, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[m] x) ∈ D := ⟨k, hk⟩
  rw [garsiaMilneSteps_eq_find hψ_inv hθ_mem hθ_inv hx]
  exact le_antisymm (Nat.find_le hk) (le_of_not_gt fun hlt ↦ hmin _ hlt (Nat.find_spec hx))

@[simp]
theorem garsiaMilneSteps_eq_zero_of_mem_right {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} (hx : ψ x ∈ D) :
    garsiaMilneSteps hψ_inv hθ_mem hθ_inv x = 0 :=
  garsiaMilneSteps_eq_of_spec hψ_inv hθ_mem hθ_inv (by simpa using hx) (fun _ h ↦ by omega)

/-- One-step recurrence for `garsiaMilneSteps` when `ψ x ∉ D` and an iterate of `garsiaMilneStep`
eventually maps `x` into `D` under `ψ`. -/
theorem garsiaMilneSteps_of_notMem_right {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} (hψx : ψ x ∉ D)
    (hx : ∃ k : ℕ, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] x) ∈ D) :
    garsiaMilneSteps hψ_inv hθ_mem hθ_inv x =
      garsiaMilneSteps hψ_inv hθ_mem hθ_inv (θ (ψ x)) + 1 := by
  let g := garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv
  have hstep : g x = θ (ψ x) := garsiaMilneStep_apply_of_notMem_right hψ_inv hθ_mem hθ_inv hψx
  obtain ⟨k, hk⟩ := hx
  cases k with
  | zero => exact absurd (by simpa using hk) hψx
  | succ k =>
    have hy : ∃ m : ℕ, ψ (g^[m] (θ (ψ x))) ∈ D :=
      ⟨k, by
        rw [Function.iterate_succ_apply, hstep] at hk
        exact hk⟩
    refine garsiaMilneSteps_eq_of_spec hψ_inv hθ_mem hθ_inv ?_ ?_
    · rw [Function.iterate_succ_apply, hstep]
      exact garsiaMilneSteps_spec hψ_inv hθ_mem hθ_inv hy
    · intro j hj
      cases j with
      | zero => simpa using hψx
      | succ j =>
        rw [Function.iterate_succ_apply, hstep]
        exact notMem_iterate_of_lt_garsiaMilneSteps hψ_inv hθ_mem hθ_inv (by omega)

/-- Auxiliary alternating-path endpoint `ψ (g^[garsiaMilneSteps x] x)` when the trajectory hits
`D` under `ψ`, and a canonical constant fallback element of `E` otherwise. -/
noncomputable def garsiaMilneAux {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) (x : E) : E :=
  @dite E (∃ k : ℕ, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] x) ∈ D)
    (Classical.propDecidable _)
    (fun _ ↦ ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[
      garsiaMilneSteps hψ_inv hθ_mem hθ_inv x] x))
    (fun _ ↦ Classical.choice ⟨x⟩)

/-- Evaluation of `garsiaMilneAux` whenever `x` has an iterate reaching `D` under `ψ`. -/
theorem garsiaMilneAux_eq_iterate_steps {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E}
    (hx : ∃ k : ℕ, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] x) ∈ D) :
    garsiaMilneAux hψ_inv hθ_mem hθ_inv x =
      ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[
        garsiaMilneSteps hψ_inv hθ_mem hθ_inv x] x) := by
  rw [garsiaMilneAux, dite_eq_left hx]

/-- Base step of the Garsia–Milne alternating-path recurrence: if `ψ x ∈ D`, then
`garsiaMilneAux` stops immediately and returns `ψ x`. -/
theorem garsiaMilneAux_of_mem_right {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} (hx : ψ x ∈ D) :
    garsiaMilneAux hψ_inv hθ_mem hθ_inv x = ψ x := by
  have hex : ∃ k : ℕ, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] x) ∈ D :=
    ⟨0, by simpa using hx⟩
  rw [garsiaMilneAux_eq_iterate_steps hψ_inv hθ_mem hθ_inv hex,
    garsiaMilneSteps_eq_zero_of_mem_right hψ_inv hθ_mem hθ_inv hx]
  simp

/-- Recursive step of the Garsia–Milne alternating-path recurrence: if `ψ x ∉ D`, then
`garsiaMilneAux` steps to `θ (ψ x)`. -/
theorem garsiaMilneAux_of_notMem_right {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} (hx : ψ x ∉ D) :
    garsiaMilneAux hψ_inv hθ_mem hθ_inv x =
      garsiaMilneAux hψ_inv hθ_mem hθ_inv (θ (ψ x)) := by
  let g := garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv
  have hstep : g x = θ (ψ x) := garsiaMilneStep_apply_of_notMem_right hψ_inv hθ_mem hθ_inv hx
  have hiff :
      (∃ k : ℕ, ψ (g^[k] x) ∈ D) ↔ ∃ k : ℕ, ψ (g^[k] (θ (ψ x))) ∈ D := by
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact absurd (by simpa using hk) hx
      | succ k =>
        rw [Function.iterate_succ_apply, hstep] at hk
        exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by
        rw [Function.iterate_succ_apply, hstep]
        exact hk⟩
  classical
  by_cases hex : ∃ k : ℕ, ψ (g^[k] x) ∈ D
  · have hex' : ∃ k : ℕ, ψ (g^[k] (θ (ψ x))) ∈ D := hiff.mp hex
    rw [garsiaMilneAux_eq_iterate_steps hψ_inv hθ_mem hθ_inv hex,
      garsiaMilneAux_eq_iterate_steps hψ_inv hθ_mem hθ_inv hex',
      garsiaMilneSteps_of_notMem_right hψ_inv hθ_mem hθ_inv hx hex,
      Function.iterate_succ_apply, hstep]
  · have hex' : ¬ ∃ k : ℕ, ψ (g^[k] (θ (ψ x))) ∈ D := mt hiff.mpr hex
    rw [garsiaMilneAux, dite_eq_right hex, garsiaMilneAux, dite_eq_right hex']

/-- **Garsia–Milne involution** on `E`: sends `x ∈ D` along the alternating `(ψ, θ)`-walk until
`ψ` re-enters `D`, and fixes `E \ D` pointwise. -/
noncomputable def garsiaMilneInvolution (D : Set E) (ψ θ : E → E)
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) (x : E) : E :=
  @ite E (x ∈ D) (Classical.propDecidable _) (garsiaMilneAux hψ_inv hθ_mem hθ_inv x) x

/-- Definitional unfolding of `Combinatorics.garsiaMilneInvolution`. -/
theorem garsiaMilneInvolution_def (D : Set E) (ψ θ : E → E)
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) (x : E) :
    garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x =
      @ite E (x ∈ D) (Classical.propDecidable _) (garsiaMilneAux hψ_inv hθ_mem hθ_inv x) x := by
  rfl

/-- On `x ∈ D`, `garsiaMilneInvolution` agrees with `garsiaMilneAux`. -/
theorem garsiaMilneInvolution_eq_aux {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} (hx : x ∈ D) :
    garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x =
      garsiaMilneAux hψ_inv hθ_mem hθ_inv x := by
  rw [garsiaMilneInvolution_def, ite_eq_left hx]

/-- On `x ∉ D`, `garsiaMilneInvolution` fixes `x`. -/
@[simp]
theorem garsiaMilneInvolution_of_notMem {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} (hx : x ∉ D) :
    garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x = x := by
  rw [garsiaMilneInvolution_def, ite_eq_right hx]

/-- On `x ∈ D`, `garsiaMilneInvolution` equals
`ψ ((garsiaMilneStep ...)^[garsiaMilneSteps x] x)`. -/
theorem garsiaMilneInvolution_eq_iterate_steps [Finite E] {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} (hx : x ∈ D) :
    garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x =
      ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[
        garsiaMilneSteps hψ_inv hθ_mem hθ_inv x] x) := by
  rw [garsiaMilneInvolution_eq_aux hψ_inv hθ_mem hθ_inv hx]
  exact garsiaMilneAux_eq_iterate_steps hψ_inv hθ_mem hθ_inv
    (exists_mem_iterate_garsiaMilneStep hψ_inv hθ_mem hθ_inv hx)

/-- `garsiaMilneInvolution` maps `D` into `D`. -/
theorem garsiaMilneInvolution_mem [Finite E] {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} (hx : x ∈ D) :
    garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x ∈ D := by
  rw [garsiaMilneInvolution_eq_iterate_steps hψ_inv hθ_mem hθ_inv hx]
  exact garsiaMilneSteps_spec hψ_inv hθ_mem hθ_inv
    (exists_mem_iterate_garsiaMilneStep hψ_inv hθ_mem hθ_inv hx)

@[simp]
theorem garsiaMilneInvolution_mem_iff [Finite E] {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) (x : E) :
    garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x ∈ D ↔ x ∈ D := by
  by_cases hx : x ∈ D
  · exact ⟨fun _ ↦ hx, fun _ ↦ garsiaMilneInvolution_mem hψ_inv hθ_mem hθ_inv hx⟩
  · simp [hx]

end FiniteConstruction

/-- **Dihedral path-reversal invariant**: for any `x : E`, `k : ℕ`, and `j ≤ k`, if
`y = ψ ((garsiaMilneStep ...)^[k] x)` and `ψ ((garsiaMilneStep ...)^[m] x) ∉ D` for every
`0 < m ≤ k` (or more specifically `j < k` uses `θ̃` on `Dᶜ`), then
`(garsiaMilneStep ...)^[j] y = ψ ((garsiaMilneStep ...)^[k - j] x)`. -/
theorem garsiaMilneStep_iterate_apply_of_le {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) (x : E) (k : ℕ) :
    ∀ j ≤ k,
      (garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[j]
          (ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] x)) =
        ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k - j] x) := by
  let θtilde := garsiaMilneThetaPerm D θ hθ_mem hθ_inv
  let g := garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv
  have hstep_rev (z : E) : g (ψ (g z)) = ψ z := by
    change θtilde (ψ (ψ (θtilde (ψ z)))) = ψ z
    rw [hψ_inv, garsiaMilneThetaPerm_apply_apply]
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    rw [Function.iterate_succ_apply', ih hj']
    have hsplit : k - j = (k - (j + 1)) + 1 := by omega
    rw [hsplit, Function.iterate_succ_apply']
    exact hstep_rev (g^[k - (j + 1)] x)

/-- Along the alternating walk from `x ∈ D`, the returned element `y = ρ x` hits `D` under `ψ`
at the exact same step count `garsiaMilneSteps x`. -/
theorem garsiaMilneSteps_garsiaMilneInvolution [Finite E] {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) {x : E} (hx : x ∈ D) :
    garsiaMilneSteps hψ_inv hθ_mem hθ_inv
        (garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x) =
      garsiaMilneSteps hψ_inv hθ_mem hθ_inv x := by
  let g := garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv
  let k := garsiaMilneSteps hψ_inv hθ_mem hθ_inv x
  let y := garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x
  have hy_eq : y = ψ (g^[k] x) :=
    garsiaMilneInvolution_eq_iterate_steps hψ_inv hθ_mem hθ_inv hx
  refine garsiaMilneSteps_eq_of_spec hψ_inv hθ_mem hθ_inv ?_ ?_
  · change ψ (g^[k] y) ∈ D
    rw [hy_eq, garsiaMilneStep_iterate_apply_of_le hψ_inv hθ_mem hθ_inv x k k le_rfl]
    simpa [Nat.sub_self, hψ_inv x] using hx
  · intro j hj
    change ψ (g^[j] y) ∉ D
    rw [hy_eq, garsiaMilneStep_iterate_apply_of_le hψ_inv hθ_mem hθ_inv x k j hj.le]
    have hsub : k - j ≠ 0 := by omega
    have hlt : k - j - 1 < k := by omega
    have hnot : ψ (g^[k - j - 1] x) ∉ D :=
      notMem_iterate_of_lt_garsiaMilneSteps hψ_inv hθ_mem hθ_inv hlt
    have hstep : g^[k - j] x = θ (ψ (g^[k - j - 1] x)) := by
      have hsucc : k - j = (k - j - 1) + 1 := by omega
      rw [hsucc, Function.iterate_succ_apply']
      exact garsiaMilneStep_apply_of_notMem_right hψ_inv hθ_mem hθ_inv hnot
    rw [hstep, hψ_inv]
    exact hθ_mem _ hnot

/-- **Main theorem of the Garsia–Milne principle**: `garsiaMilneInvolution` is an involution on
all of `E`. -/
theorem garsiaMilneInvolution_involutive [Finite E] {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) :
    Function.Involutive (garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv) := by
  intro x
  by_cases hx : x ∈ D
  · have hy : garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x ∈ D :=
      garsiaMilneInvolution_mem hψ_inv hθ_mem hθ_inv hx
    rw [garsiaMilneInvolution_eq_iterate_steps hψ_inv hθ_mem hθ_inv hy,
      garsiaMilneSteps_garsiaMilneInvolution hψ_inv hθ_mem hθ_inv hx,
      garsiaMilneInvolution_eq_iterate_steps hψ_inv hθ_mem hθ_inv hx,
      garsiaMilneStep_iterate_apply_of_le hψ_inv hθ_mem hθ_inv x _ _ le_rfl]
    simp [hψ_inv x]
  · simp [hx]

/-- On `x ∈ D`, `garsiaMilneInvolution` reverses the sign `sgn`. -/
theorem garsiaMilneInvolution_sgn_neg [Finite E] {D : Set E} {ψ θ : E → E} {sgn : E → ℤˣ}
    (hψ_inv : Function.Involutive ψ) (hψ_sgn : ∀ x, sgn (ψ x) = -sgn x)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x)
    (hθ_sgn : ∀ x, x ∉ D → sgn (θ x) = -sgn x) {x : E} (hx : x ∈ D) :
    sgn (garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x) = -sgn x := by
  let g := garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv
  have hstep_sgn (z : E) (hz : ψ z ∉ D) : sgn (g z) = sgn z := by
    rw [garsiaMilneStep_apply_of_notMem_right hψ_inv hθ_mem hθ_inv hz,
      hθ_sgn _ hz, hψ_sgn z, neg_neg]
  have hiter_sgn (k : ℕ) (hk : ∀ j < k, ψ (g^[j] x) ∉ D) :
      sgn (g^[k] x) = sgn x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rw [hstep_sgn _ (hk k (Nat.lt_succ_self k))]
      exact ih (fun j hj ↦ hk j (Nat.lt_succ_of_lt hj))
  rw [garsiaMilneInvolution_eq_iterate_steps hψ_inv hθ_mem hθ_inv hx, hψ_sgn,
    hiter_sgn _ (fun j hj ↦ notMem_iterate_of_lt_garsiaMilneSteps hψ_inv hθ_mem hθ_inv hj)]

/-- On `x ∈ D`, `garsiaMilneInvolution` is fixed-point-free whenever `(ψ, θ)` reverse a sign
`sgn`. -/
theorem garsiaMilneInvolution_ne_self_of_sgn [Finite E] {D : Set E} {ψ θ : E → E}
    {sgn : E → ℤˣ} (hψ_inv : Function.Involutive ψ) (hψ_sgn : ∀ x, sgn (ψ x) = -sgn x)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x)
    (hθ_sgn : ∀ x, x ∉ D → sgn (θ x) = -sgn x) {x : E} (hx : x ∈ D) :
    garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x ≠ x := by
  intro heq
  have hsgn := garsiaMilneInvolution_sgn_neg hψ_inv hψ_sgn hθ_mem hθ_inv hθ_sgn hx
  rw [heq] at hsgn
  exact units_int_ne_neg (sgn x) hsgn

/-- **Fixed-point-free Garsia–Milne involution without signs**: on `x ∈ D`, if `ψ` has no fixed
points and `θ` has no fixed points on `Dᶜ`, then `garsiaMilneInvolution` has no fixed point at `x`
(proved via the dihedral parity midpoint argument). -/
theorem garsiaMilneInvolution_ne_self [Finite E] {D : Set E} {ψ θ : E → E}
    (hψ_inv : Function.Involutive ψ) (hψ_ne : ∀ x, ψ x ≠ x)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x)
    (hθ_ne : ∀ x, x ∉ D → θ x ≠ x) {x : E} (hx : x ∈ D) :
    garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x ≠ x := by
  intro heq
  let g := garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv
  let k := garsiaMilneSteps hψ_inv hθ_mem hθ_inv x
  have hρ : ψ (g^[k] x) = x := by
    simpa [g, k] using (garsiaMilneInvolution_eq_iterate_steps hψ_inv hθ_mem hθ_inv hx).symm.trans
      heq
  have hrev (j : ℕ) (hj : j ≤ k) : g^[j] x = ψ (g^[k - j] x) := by
    have h0 := garsiaMilneStep_iterate_apply_of_le hψ_inv hθ_mem hθ_inv x k j hj
    change g^[j] (ψ (g^[k] x)) = ψ (g^[k - j] x) at h0
    rwa [hρ] at h0
  rcases Nat.even_or_odd k with ⟨m, hk⟩ | ⟨m, hk⟩
  · have hm : m ≤ k := by omega
    have hmid := hrev m hm
    have hsub : k - m = m := by omega
    rw [hsub] at hmid
    exact hψ_ne (g^[m] x) hmid.symm
  · have hm : m + 1 ≤ k := by omega
    have hmid := hrev (m + 1) hm
    have hsub : k - (m + 1) = m := by omega
    rw [hsub, Function.iterate_succ_apply'] at hmid
    have hnot : ψ (g^[m] x) ∉ D :=
      notMem_iterate_of_lt_garsiaMilneSteps hψ_inv hθ_mem hθ_inv (by omega)
    rw [garsiaMilneStep_apply_of_notMem_right hψ_inv hθ_mem hθ_inv hnot] at hmid
    exact hθ_ne (ψ (g^[m] x)) hnot hmid

/-- Any map `w : E → β` preserved by `ψ` everywhere and by `θ` on `Dᶜ` is preserved by
`garsiaMilneInvolution`. -/
theorem garsiaMilneInvolution_map_eq [Finite E] {β : Type*} {D : Set E} {ψ θ : E → E}
    (w : E → β) (hψ_inv : Function.Involutive ψ) (hψ_w : ∀ x, w (ψ x) = w x)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x)
    (hθ_w : ∀ x, x ∉ D → w (θ x) = w x) (x : E) :
    w (garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x) = w x := by
  by_cases hx : x ∈ D
  · let g := garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv
    have hstep_w (z : E) (hz : ψ z ∉ D) : w (g z) = w z := by
      rw [garsiaMilneStep_apply_of_notMem_right hψ_inv hθ_mem hθ_inv hz, hθ_w _ hz, hψ_w z]
    have hiter_w (k : ℕ) (hk : ∀ j < k, ψ (g^[j] x) ∉ D) : w (g^[k] x) = w x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rw [hstep_w _ (hk k (Nat.lt_succ_self k))]
        exact ih (fun j hj ↦ hk j (Nat.lt_succ_of_lt hj))
    rw [garsiaMilneInvolution_eq_iterate_steps hψ_inv hθ_mem hθ_inv hx, hψ_w,
      hiter_w _ (fun j hj ↦ notMem_iterate_of_lt_garsiaMilneSteps hψ_inv hθ_mem hθ_inv hj)]
  · simp [hx]

section CancellationCorollaries

/-- **Garsia–Milne weighted sign-cancellation** on `Finset.univ.filter (· ∈ D)` over any
`Ring R`. -/
theorem sum_sign_mul_eq_zero_of_garsiaMilne {E R : Type*} [Fintype E] [Ring R]
    {D : Set E} [DecidablePred (· ∈ D)] {sgn : E → ℤˣ} {w : E → R}
    (ψ θ : E → E) (hψ_inv : Function.Involutive ψ) (hψ_sgn : ∀ x, sgn (ψ x) = -sgn x)
    (hψ_w : ∀ x, w (ψ x) = w x) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) (hθ_sgn : ∀ x, x ∉ D → sgn (θ x) = -sgn x)
    (hθ_w : ∀ x, x ∉ D → w (θ x) = w x) :
    ∑ x ∈ Finset.univ.filter (· ∈ D), ((sgn x : ℤ) : R) * w x = 0 := by
  refine sum_sign_mul_eq_zero_of_involutive
    (garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, garsiaMilneInvolution_mem hψ_inv hθ_mem hθ_inv hx.2⟩
  · intro x _
    exact garsiaMilneInvolution_involutive hψ_inv hθ_mem hθ_inv x
  · intro x hx
    exact garsiaMilneInvolution_sgn_neg hψ_inv hψ_sgn hθ_mem hθ_inv hθ_sgn
      (Finset.mem_filter.mp hx).2
  · intro x _
    exact garsiaMilneInvolution_map_eq w hψ_inv hψ_w hθ_mem hθ_inv hθ_w x

/-- **Garsia–Milne sign-cancellation** on `Finset.univ.filter (· ∈ D)` over any `Ring R`. -/
theorem sum_sign_eq_zero_of_garsiaMilne {E R : Type*} [Fintype E] [Ring R]
    {D : Set E} [DecidablePred (· ∈ D)] {sgn : E → ℤˣ}
    (ψ θ : E → E) (hψ_inv : Function.Involutive ψ) (hψ_sgn : ∀ x, sgn (ψ x) = -sgn x)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x)
    (hθ_sgn : ∀ x, x ∉ D → sgn (θ x) = -sgn x) :
    ∑ x ∈ Finset.univ.filter (· ∈ D), ((sgn x : ℤ) : R) = 0 := by
  simpa using sum_sign_mul_eq_zero_of_garsiaMilne (w := fun _ ↦ (1 : R))
    ψ θ hψ_inv hψ_sgn (fun _ ↦ rfl) hθ_mem hθ_inv hθ_sgn (fun _ _ ↦ rfl)

/-- **Garsia–Milne weighted sign-cancellation** on the subtype `D` over any `Ring R`. -/
theorem sum_subtype_sign_mul_eq_zero_of_garsiaMilne {E R : Type*} [Finite E] [Ring R]
    {D : Set E} [Fintype D] {sgn : E → ℤˣ} {w : E → R}
    (ψ θ : E → E) (hψ_inv : Function.Involutive ψ) (hψ_sgn : ∀ x, sgn (ψ x) = -sgn x)
    (hψ_w : ∀ x, w (ψ x) = w x) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
    (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x) (hθ_sgn : ∀ x, x ∉ D → sgn (θ x) = -sgn x)
    (hθ_w : ∀ x, x ∉ D → w (θ x) = w x) :
    ∑ x : D, ((sgn x.val : ℤ) : R) * w x.val = 0 := by
  refine sum_univ_sign_mul_eq_zero_of_involutive
    (fun x : D ↦
      ⟨garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x.val,
        garsiaMilneInvolution_mem hψ_inv hθ_mem hθ_inv x.property⟩)
    ?_ ?_ ?_
  · intro x
    ext
    exact garsiaMilneInvolution_involutive hψ_inv hθ_mem hθ_inv x.val
  · intro x
    exact garsiaMilneInvolution_sgn_neg hψ_inv hψ_sgn hθ_mem hθ_inv hθ_sgn x.property
  · intro x
    exact garsiaMilneInvolution_map_eq w hψ_inv hψ_w hθ_mem hθ_inv hθ_w x.val

/-- **Garsia–Milne sign-cancellation** on the subtype `D` over any `Ring R`. -/
theorem sum_subtype_sign_eq_zero_of_garsiaMilne {E R : Type*} [Finite E] [Ring R]
    {D : Set E} [Fintype D] {sgn : E → ℤˣ}
    (ψ θ : E → E) (hψ_inv : Function.Involutive ψ) (hψ_sgn : ∀ x, sgn (ψ x) = -sgn x)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x)
    (hθ_sgn : ∀ x, x ∉ D → sgn (θ x) = -sgn x) :
    ∑ x : D, ((sgn x.val : ℤ) : R) = 0 := by
  simpa using sum_subtype_sign_mul_eq_zero_of_garsiaMilne (w := fun _ ↦ (1 : R))
    ψ θ hψ_inv hψ_sgn (fun _ ↦ rfl) hθ_mem hθ_inv hθ_sgn (fun _ _ ↦ rfl)

/-- Under fixed-point-free `ψ` on `E` and `θ` on `Dᶜ`, the subset `D` has even cardinality. -/
theorem even_card_filter_of_garsiaMilne {E : Type*} [Fintype E]
    {D : Set E} [DecidablePred (· ∈ D)] (ψ θ : E → E)
    (hψ_inv : Function.Involutive ψ) (hψ_ne : ∀ x, ψ x ≠ x)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x)
    (hθ_ne : ∀ x, x ∉ D → θ x ≠ x) :
    Even (Finset.univ.filter (· ∈ D)).card := by
  refine even_card_of_involutive (garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, garsiaMilneInvolution_mem hψ_inv hθ_mem hθ_inv hx.2⟩
  · intro x _
    exact garsiaMilneInvolution_involutive hψ_inv hθ_mem hθ_inv x
  · intro x hx
    exact garsiaMilneInvolution_ne_self hψ_inv hψ_ne hθ_mem hθ_inv hθ_ne
      (Finset.mem_filter.mp hx).2

/-- Explicit bijection between the positive-sign and negative-sign parts of `D` induced by
`garsiaMilneInvolution`. -/
noncomputable def garsiaMilnePosNegEquiv [Finite E] (D : Set E) (ψ θ : E → E) (sgn : E → ℤˣ)
    (hψ_inv : Function.Involutive ψ) (hψ_sgn : ∀ x, sgn (ψ x) = -sgn x)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x)
    (hθ_sgn : ∀ x, x ∉ D → sgn (θ x) = -sgn x) :
    {x : E // x ∈ D ∧ sgn x = 1} ≃ {x : E // x ∈ D ∧ sgn x = -1} where
  toFun x :=
    ⟨garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x.val,
      garsiaMilneInvolution_mem hψ_inv hθ_mem hθ_inv x.property.1,
      by rw [garsiaMilneInvolution_sgn_neg hψ_inv hψ_sgn hθ_mem hθ_inv hθ_sgn x.property.1,
        x.property.2]⟩
  invFun y :=
    ⟨garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv y.val,
      garsiaMilneInvolution_mem hψ_inv hθ_mem hθ_inv y.property.1,
      by rw [garsiaMilneInvolution_sgn_neg hψ_inv hψ_sgn hθ_mem hθ_inv hθ_sgn y.property.1,
        y.property.2,
        neg_neg]⟩
  left_inv x := by
    ext
    exact garsiaMilneInvolution_involutive hψ_inv hθ_mem hθ_inv x.val
  right_inv y := by
    ext
    exact garsiaMilneInvolution_involutive hψ_inv hθ_mem hθ_inv y.val

@[simp]
theorem garsiaMilnePosNegEquiv_apply_val [Finite E] {D : Set E} {ψ θ : E → E} {sgn : E → ℤˣ}
    (hψ_inv : Function.Involutive ψ) (hψ_sgn : ∀ x, sgn (ψ x) = -sgn x)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x)
    (hθ_sgn : ∀ x, x ∉ D → sgn (θ x) = -sgn x)
    (x : {x : E // x ∈ D ∧ sgn x = 1}) :
    (garsiaMilnePosNegEquiv D ψ θ sgn hψ_inv hψ_sgn hθ_mem hθ_inv hθ_sgn x).val =
      garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv x.val := by
  rfl

@[simp]
theorem garsiaMilnePosNegEquiv_symm_apply_val [Finite E] {D : Set E} {ψ θ : E → E}
    {sgn : E → ℤˣ} (hψ_inv : Function.Involutive ψ) (hψ_sgn : ∀ x, sgn (ψ x) = -sgn x)
    (hθ_mem : ∀ x, x ∉ D → θ x ∉ D) (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x)
    (hθ_sgn : ∀ x, x ∉ D → sgn (θ x) = -sgn x)
    (y : {x : E // x ∈ D ∧ sgn x = -1}) :
    ((garsiaMilnePosNegEquiv D ψ θ sgn hψ_inv hψ_sgn hθ_mem hθ_inv hθ_sgn).symm y).val =
      garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv y.val := by
  rfl

end CancellationCorollaries

end GarsiaMilne

/-! ### 3. Finset Wrapper for Ambient Types -/

section FinsetWrapper

variable {α : Type*}

/-- Restriction of an `E₀`-invariant map `f : α → α` to the subtype `E₀`. -/
private def finsetSubInvolutive {E₀ : Finset α} (f : α → α)
    (hf_mem : ∀ x ∈ E₀, f x ∈ E₀) : E₀ → E₀ :=
  fun x ↦ ⟨f x.val, hf_mem x.val x.property⟩

/-- Involutivity of `finsetSubInvolutive` when `f` is an involution on `E₀`. -/
private lemma finsetSubInvolutive_involutive {E₀ : Finset α} {f : α → α}
    (hf_mem : ∀ x ∈ E₀, f x ∈ E₀) (hf_inv : ∀ x ∈ E₀, f (f x) = x) :
    Function.Involutive (finsetSubInvolutive f hf_mem) := by
  intro x
  ext
  exact hf_inv x.val x.property

/-- Piecewise extension of `θ : α → α` on `E₀` equal to the identity on `D₀` and `θ` on
`E₀ \ D₀`. -/
private noncomputable def finsetSubThetaFun {E₀ D₀ : Finset α} (θ : α → α)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀) : E₀ → E₀ :=
  fun y ↦ @dite E₀ (y.val ∈ D₀) (Classical.propDecidable _) (fun _ ↦ y)
    (fun hy ↦ ⟨θ y.val, hθ_mem_E y.val y.property hy⟩)

/-- `finsetSubThetaFun` preserves the complement `{y : E₀ | y.1 ∈ D₀}ᶜ`. -/
private lemma finsetSubTheta_mem {E₀ D₀ : Finset α} {θ : α → α}
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀) :
    ∀ x : E₀, x ∉ ({y : E₀ | y.val ∈ D₀} : Set E₀) →
      finsetSubThetaFun θ hθ_mem_E x ∉ ({y : E₀ | y.val ∈ D₀} : Set E₀) := by
  rintro ⟨x, hxE⟩ hxD
  simp only [Set.mem_ofPred_eq] at hxD ⊢
  rw [finsetSubThetaFun, dite_eq_right hxD]
  exact hθ_notMem_D x hxE hxD

/-- `finsetSubThetaFun` is involutive on `{y : E₀ | y.1 ∈ D₀}ᶜ`. -/
private lemma finsetSubTheta_inv {E₀ D₀ : Finset α} {θ : α → α}
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x) :
    ∀ x : E₀, x ∉ ({y : E₀ | y.val ∈ D₀} : Set E₀) →
      finsetSubThetaFun θ hθ_mem_E (finsetSubThetaFun θ hθ_mem_E x) = x := by
  rintro ⟨x, hxE⟩ hxD
  simp only [Set.mem_ofPred_eq] at hxD
  have h1 : finsetSubThetaFun θ hθ_mem_E ⟨x, hxE⟩ =
      ⟨θ x, hθ_mem_E x hxE hxD⟩ := by
    rw [finsetSubThetaFun, dite_eq_right hxD]
  have h2 : finsetSubThetaFun θ hθ_mem_E ⟨θ x, hθ_mem_E x hxE hxD⟩ =
      ⟨θ (θ x), hθ_mem_E (θ x) (hθ_mem_E x hxE hxD) (hθ_notMem_D x hxE hxD)⟩ := by
    rw [finsetSubThetaFun, dite_eq_right (hθ_notMem_D x hxE hxD)]
  rw [h1, h2]
  ext
  exact hθ_inv x hxE hxD

/-- Auxiliary `Finset` Garsia–Milne map on `α`: restricts `ψ` and `θ` to the finite subtype `E₀`
and returns the endpoint in `α` for `x ∈ E₀` (or `x` when `x ∉ E₀`). -/
noncomputable def garsiaMilneFinsetAux (E₀ D₀ : Finset α) (ψ θ : α → α)
    (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x) (x : α) : α :=
  @dite α (x ∈ E₀) (Classical.propDecidable _)
    (fun hx ↦ (garsiaMilneAux
      (D := ({y : E₀ | y.val ∈ D₀} : Set E₀))
      (ψ := finsetSubInvolutive ψ hψ_mem)
      (θ := finsetSubThetaFun θ hθ_mem_E)
      (finsetSubInvolutive_involutive hψ_mem hψ_inv)
      (finsetSubTheta_mem hθ_mem_E hθ_notMem_D)
      (finsetSubTheta_inv hθ_mem_E hθ_notMem_D hθ_inv)
      ⟨x, hx⟩).val)
    (fun _ ↦ x)

/-- **Finset Garsia–Milne involution** on an ambient type `α`: applies the Garsia–Milne
alternating-path involution on `E₀` relative to `D₀ ⊆ E₀`, and fixes `α \ D₀` pointwise. -/
noncomputable def garsiaMilneFinsetInvolution (E₀ D₀ : Finset α) (ψ θ : α → α)
    (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x) (x : α) : α :=
  @dite α (x ∈ E₀) (Classical.propDecidable _)
    (fun hx ↦ (garsiaMilneInvolution
      ({y : E₀ | y.val ∈ D₀} : Set E₀)
      (finsetSubInvolutive ψ hψ_mem)
      (finsetSubThetaFun θ hθ_mem_E)
      (finsetSubInvolutive_involutive hψ_mem hψ_inv)
      (finsetSubTheta_mem hθ_mem_E hθ_notMem_D)
      (finsetSubTheta_inv hθ_mem_E hθ_notMem_D hθ_inv)
      ⟨x, hx⟩).val)
    (fun _ ↦ x)

/-- Definitional unfolding of `Combinatorics.garsiaMilneFinsetInvolution` on `x ∈ E₀`. -/
theorem garsiaMilneFinsetInvolution_eq_aux {E₀ D₀ : Finset α} {ψ θ : α → α}
    (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x) {x : α} (hx : x ∈ D₀) (hsub : D₀ ⊆ E₀) :
    garsiaMilneFinsetInvolution E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x =
      garsiaMilneFinsetAux E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x := by
  have hxE : x ∈ E₀ := hsub hx
  rw [garsiaMilneFinsetInvolution, dite_eq_left hxE,
    garsiaMilneFinsetAux, dite_eq_left hxE]
  congr 1
  exact garsiaMilneInvolution_eq_aux _ _ _ hx

@[simp]
theorem garsiaMilneFinsetInvolution_of_notMem {E₀ D₀ : Finset α} {ψ θ : α → α}
    (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x) {x : α} (hx : x ∉ D₀) :
    garsiaMilneFinsetInvolution E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x = x := by
  by_cases hxE : x ∈ E₀
  · rw [garsiaMilneFinsetInvolution, dite_eq_left hxE]
    have hx' : (⟨x, hxE⟩ : E₀) ∉ ({y : E₀ | y.val ∈ D₀} : Set E₀) := hx
    rw [garsiaMilneInvolution_of_notMem _ _ _ hx']
  · rw [garsiaMilneFinsetInvolution, dite_eq_right hxE]

/-- Base step of the `Finset` Garsia–Milne recurrence: if `x ∈ E₀` and `ψ x ∈ D₀`, then
`garsiaMilneFinsetAux` returns `ψ x`. -/
theorem garsiaMilneFinsetAux_of_mem_right {E₀ D₀ : Finset α} {ψ θ : α → α}
    (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x)
    {x : α} (hxE : x ∈ E₀) (hψx : ψ x ∈ D₀) :
    garsiaMilneFinsetAux E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x = ψ x := by
  rw [garsiaMilneFinsetAux, dite_eq_left hxE]
  have hmem : finsetSubInvolutive ψ hψ_mem ⟨x, hxE⟩ ∈ ({y : E₀ | y.val ∈ D₀} : Set E₀) :=
    hψx
  have heq := garsiaMilneAux_of_mem_right
    (finsetSubInvolutive_involutive hψ_mem hψ_inv)
    (finsetSubTheta_mem hθ_mem_E hθ_notMem_D)
    (finsetSubTheta_inv hθ_mem_E hθ_notMem_D hθ_inv) hmem
  simpa [finsetSubInvolutive] using congrArg Subtype.val heq

/-- Recursive step of the `Finset` Garsia–Milne recurrence: if `x ∈ E₀` and `ψ x ∉ D₀`, then
`garsiaMilneFinsetAux` steps to `θ (ψ x)`. -/
theorem garsiaMilneFinsetAux_of_notMem_right {E₀ D₀ : Finset α} {ψ θ : α → α}
    (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x)
    {x : α} (hxE : x ∈ E₀) (hψx : ψ x ∉ D₀) :
    garsiaMilneFinsetAux E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x =
      garsiaMilneFinsetAux E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv (θ (ψ x)) := by
  have hθE : θ (ψ x) ∈ E₀ := hθ_mem_E (ψ x) (hψ_mem x hxE) hψx
  rw [garsiaMilneFinsetAux, dite_eq_left hxE,
    garsiaMilneFinsetAux, dite_eq_left hθE]
  have hnot : finsetSubInvolutive ψ hψ_mem ⟨x, hxE⟩ ∉ ({y : E₀ | y.val ∈ D₀} : Set E₀) :=
    hψx
  have heq := garsiaMilneAux_of_notMem_right
    (finsetSubInvolutive_involutive hψ_mem hψ_inv)
    (finsetSubTheta_mem hθ_mem_E hθ_notMem_D)
    (finsetSubTheta_inv hθ_mem_E hθ_notMem_D hθ_inv) hnot
  have harg :
      finsetSubThetaFun θ hθ_mem_E (finsetSubInvolutive ψ hψ_mem ⟨x, hxE⟩) = ⟨θ (ψ x), hθE⟩ := by
    have hnot' : (finsetSubInvolutive ψ hψ_mem ⟨x, hxE⟩).val ∉ D₀ := hψx
    rw [finsetSubThetaFun, dite_eq_right hnot']
    rfl
  rw [harg] at heq
  exact congrArg Subtype.val heq

/-- `garsiaMilneFinsetInvolution` maps `D₀` into `D₀` (assuming `D₀ ⊆ E₀`). -/
theorem garsiaMilneFinsetInvolution_mem {E₀ D₀ : Finset α} {ψ θ : α → α}
    (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x)
    (hsub : D₀ ⊆ E₀) {x : α} (hx : x ∈ D₀) :
    garsiaMilneFinsetInvolution E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x ∈ D₀ := by
  have hxE : x ∈ E₀ := hsub hx
  rw [garsiaMilneFinsetInvolution, dite_eq_left hxE]
  exact garsiaMilneInvolution_mem _ _ _ (show (⟨x,
    hxE⟩ : E₀) ∈ ({y : E₀ | y.val ∈ D₀} : Set E₀) from
    hx)

/-- `garsiaMilneFinsetInvolution` is an involution on all of `α`. -/
theorem garsiaMilneFinsetInvolution_involutive {E₀ D₀ : Finset α} {ψ θ : α → α}
    (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x) :
    Function.Involutive
      (garsiaMilneFinsetInvolution E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv) := by
  intro x
  by_cases hxE : x ∈ E₀
  · have h1 :
        garsiaMilneFinsetInvolution E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x =
          (garsiaMilneInvolution
            ({y : E₀ | y.val ∈ D₀} : Set E₀)
            (finsetSubInvolutive ψ hψ_mem)
            (finsetSubThetaFun θ hθ_mem_E)
            (finsetSubInvolutive_involutive hψ_mem hψ_inv)
            (finsetSubTheta_mem hθ_mem_E hθ_notMem_D)
            (finsetSubTheta_inv hθ_mem_E hθ_notMem_D hθ_inv)
            ⟨x, hxE⟩).val := by
      rw [garsiaMilneFinsetInvolution, dite_eq_left hxE]
    have hmem1 :
        (garsiaMilneInvolution
          ({y : E₀ | y.val ∈ D₀} : Set E₀)
          (finsetSubInvolutive ψ hψ_mem)
          (finsetSubThetaFun θ hθ_mem_E)
          (finsetSubInvolutive_involutive hψ_mem hψ_inv)
          (finsetSubTheta_mem hθ_mem_E hθ_notMem_D)
          (finsetSubTheta_inv hθ_mem_E hθ_notMem_D hθ_inv)
          ⟨x, hxE⟩).val ∈ E₀ := Subtype.coe_prop _
    rw [h1, garsiaMilneFinsetInvolution, dite_eq_left hmem1]
    simp only [Subtype.coe_eta]
    exact congrArg Subtype.val
      (garsiaMilneInvolution_involutive
        (finsetSubInvolutive_involutive hψ_mem hψ_inv)
        (finsetSubTheta_mem hθ_mem_E hθ_notMem_D)
        (finsetSubTheta_inv hθ_mem_E hθ_notMem_D hθ_inv) ⟨x, hxE⟩)
  · have h1 :
        garsiaMilneFinsetInvolution E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x = x := by
      rw [garsiaMilneFinsetInvolution, dite_eq_right hxE]
    rw [h1, h1]

/-- `garsiaMilneFinsetInvolution` reverses the sign `sgn` on `D₀` (assuming `D₀ ⊆ E₀`). -/
theorem garsiaMilneFinsetInvolution_sgn_neg {E₀ D₀ : Finset α} {ψ θ : α → α} {sgn : α → ℤˣ}
    (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hψ_sgn : ∀ x ∈ E₀, sgn (ψ x) = -sgn x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x)
    (hθ_sgn : ∀ x ∈ E₀, x ∉ D₀ → sgn (θ x) = -sgn x)
    (hsub : D₀ ⊆ E₀) {x : α} (hx : x ∈ D₀) :
    sgn (garsiaMilneFinsetInvolution E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x) =
      -sgn x := by
  have hxE : x ∈ E₀ := hsub hx
  rw [garsiaMilneFinsetInvolution, dite_eq_left hxE]
  refine garsiaMilneInvolution_sgn_neg (sgn := fun y : E₀ ↦ sgn y.val)
    (finsetSubInvolutive_involutive hψ_mem hψ_inv)
    (fun y ↦ hψ_sgn y.val y.property)
    (finsetSubTheta_mem hθ_mem_E hθ_notMem_D)
    (finsetSubTheta_inv hθ_mem_E hθ_notMem_D hθ_inv)
    ?_
    (show (⟨x, hxE⟩ : E₀) ∈ ({y : E₀ | y.val ∈ D₀} : Set E₀) from hx)
  rintro ⟨y, hyE⟩ hyD
  simp only [Set.mem_ofPred_eq] at hyD
  rw [finsetSubThetaFun, dite_eq_right hyD]
  exact hθ_sgn y hyE hyD

/-- Fixed-point-freeness of `garsiaMilneFinsetInvolution` on `D₀` without signs. -/
theorem garsiaMilneFinsetInvolution_ne_self {E₀ D₀ : Finset α} {ψ θ : α → α}
    (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hψ_ne : ∀ x ∈ E₀, ψ x ≠ x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x)
    (hθ_ne : ∀ x ∈ E₀, x ∉ D₀ → θ x ≠ x)
    (hsub : D₀ ⊆ E₀) {x : α} (hx : x ∈ D₀) :
    garsiaMilneFinsetInvolution E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x ≠ x := by
  have hxE : x ∈ E₀ := hsub hx
  rw [garsiaMilneFinsetInvolution, dite_eq_left hxE]
  intro heq
  apply garsiaMilneInvolution_ne_self
    (finsetSubInvolutive_involutive hψ_mem hψ_inv)
    (fun y h ↦ hψ_ne y.val y.property (congrArg Subtype.val h))
    (finsetSubTheta_mem hθ_mem_E hθ_notMem_D)
    (finsetSubTheta_inv hθ_mem_E hθ_notMem_D hθ_inv)
    ?_
    (show (⟨x, hxE⟩ : E₀) ∈ ({y : E₀ | y.val ∈ D₀} : Set E₀) from hx)
    (Subtype.ext heq)
  rintro ⟨y, hyE⟩ hyD hfix
  simp only [Set.mem_ofPred_eq] at hyD
  rw [finsetSubThetaFun, dite_eq_right hyD] at hfix
  exact hθ_ne y hyE hyD (congrArg Subtype.val hfix)

/-- Preservation of any `ψ`- and `θ`-invariant weight `w` by `garsiaMilneFinsetInvolution`. -/
theorem garsiaMilneFinsetInvolution_map_eq {E₀ D₀ : Finset α} {β : Type*} {ψ θ : α → α}
    (w : α → β) (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hψ_w : ∀ x ∈ E₀, w (ψ x) = w x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x)
    (hθ_w : ∀ x ∈ E₀, x ∉ D₀ → w (θ x) = w x) (x : α) :
    w (garsiaMilneFinsetInvolution E₀ D₀ ψ θ
      hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x) = w x := by
  by_cases hxE : x ∈ E₀
  · rw [garsiaMilneFinsetInvolution, dite_eq_left hxE]
    refine garsiaMilneInvolution_map_eq (fun y : E₀ ↦ w y.val)
      (finsetSubInvolutive_involutive hψ_mem hψ_inv)
      (fun y ↦ hψ_w y.val y.property)
      (finsetSubTheta_mem hθ_mem_E hθ_notMem_D)
      (finsetSubTheta_inv hθ_mem_E hθ_notMem_D hθ_inv)
      ?_
      ⟨x, hxE⟩
    rintro ⟨y, hyE⟩ hyD
    simp only [Set.mem_ofPred_eq] at hyD
    rw [finsetSubThetaFun, dite_eq_right hyD]
    exact hθ_w y hyE hyD
  · simp [garsiaMilneFinsetInvolution, dite_eq_right hxE]

/-- **Finset Garsia–Milne weighted sign-cancellation** over any `Ring R`. -/
theorem sum_sign_mul_eq_zero_of_garsiaMilne_finset {R : Type*} [Ring R]
    {E₀ D₀ : Finset α} (hsub : D₀ ⊆ E₀) {sgn : α → ℤˣ} {w : α → R}
    (ψ θ : α → α) (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hψ_sgn : ∀ x ∈ E₀, sgn (ψ x) = -sgn x) (hψ_w : ∀ x ∈ E₀, w (ψ x) = w x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x)
    (hθ_sgn : ∀ x ∈ E₀, x ∉ D₀ → sgn (θ x) = -sgn x)
    (hθ_w : ∀ x ∈ E₀, x ∉ D₀ → w (θ x) = w x) :
    ∑ x ∈ D₀, ((sgn x : ℤ) : R) * w x = 0 := by
  refine sum_sign_mul_eq_zero_of_involutive
    (garsiaMilneFinsetInvolution E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv)
    ?_ ?_ ?_ ?_
  · intro x hx
    exact garsiaMilneFinsetInvolution_mem hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv hsub hx
  · intro x _
    exact garsiaMilneFinsetInvolution_involutive hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x
  · intro x hx
    exact garsiaMilneFinsetInvolution_sgn_neg hψ_mem hψ_inv hψ_sgn hθ_mem_E hθ_notMem_D hθ_inv
      hθ_sgn hsub hx
  · intro x _
    exact garsiaMilneFinsetInvolution_map_eq w hψ_mem hψ_inv hψ_w hθ_mem_E hθ_notMem_D hθ_inv
      hθ_w x

/-- **Finset Garsia–Milne sign-cancellation** over any `Ring R`. -/
theorem sum_sign_eq_zero_of_garsiaMilne_finset {R : Type*} [Ring R]
    {E₀ D₀ : Finset α} (hsub : D₀ ⊆ E₀) {sgn : α → ℤˣ}
    (ψ θ : α → α) (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hψ_sgn : ∀ x ∈ E₀, sgn (ψ x) = -sgn x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x)
    (hθ_sgn : ∀ x ∈ E₀, x ∉ D₀ → sgn (θ x) = -sgn x) :
    ∑ x ∈ D₀, ((sgn x : ℤ) : R) = 0 := by
  simpa using sum_sign_mul_eq_zero_of_garsiaMilne_finset (w := fun _ ↦ (1 : R))
    hsub ψ θ hψ_mem hψ_inv hψ_sgn (fun _ _ ↦ rfl) hθ_mem_E hθ_notMem_D hθ_inv hθ_sgn
    (fun _ _ _ ↦ rfl)

/-- **Finset fixed-point-free parity corollary**: `D₀` has even cardinality when `ψ` has no fixed
points on `E₀` and `θ` has no fixed points on `E₀ \ D₀`. -/
theorem even_card_of_garsiaMilne_finset {E₀ D₀ : Finset α} (hsub : D₀ ⊆ E₀) (ψ θ : α → α)
    (hψ_mem : ∀ x ∈ E₀, ψ x ∈ E₀) (hψ_inv : ∀ x ∈ E₀, ψ (ψ x) = x)
    (hψ_ne : ∀ x ∈ E₀, ψ x ≠ x)
    (hθ_mem_E : ∀ x ∈ E₀, x ∉ D₀ → θ x ∈ E₀)
    (hθ_notMem_D : ∀ x ∈ E₀, x ∉ D₀ → θ x ∉ D₀)
    (hθ_inv : ∀ x ∈ E₀, x ∉ D₀ → θ (θ x) = x)
    (hθ_ne : ∀ x ∈ E₀, x ∉ D₀ → θ x ≠ x) :
    Even D₀.card := by
  refine even_card_of_involutive
    (garsiaMilneFinsetInvolution E₀ D₀ ψ θ hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv)
    ?_ ?_ ?_
  · intro x hx
    exact garsiaMilneFinsetInvolution_mem hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv hsub hx
  · intro x _
    exact garsiaMilneFinsetInvolution_involutive hψ_mem hψ_inv hθ_mem_E hθ_notMem_D hθ_inv x
  · intro x hx
    exact garsiaMilneFinsetInvolution_ne_self hψ_mem hψ_inv hψ_ne hθ_mem_E hθ_notMem_D hθ_inv
      hθ_ne hsub hx

end FinsetWrapper

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

private def gmFin6Psi : Fin 6 → Fin 6
  | 0 => 2 | 2 => 0 | 3 => 1 | 1 => 3 | 4 => 5 | 5 => 4

private def gmFin6Theta : Fin 6 → Fin 6
  | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | x => x

private def gmFin6Sgn (x : Fin 6) : ℤˣ :=
  if x = 0 ∨ x = 3 ∨ x = 5 then 1 else -1

/-- **Concrete `Fin 6` witness** exhibiting a 3-edge alternating path (`0 - 2 - 3 - 1`, endpoints
in `D = {0, 1}`) together with a disjoint 2-cycle (`4 - 5 - 4`) outside `D`, verifying the
1-step recurrence, non-termination on the inner cycle, and `ℤ`-cancellation. -/
theorem garsiaMilne_fin6_path_cycle_witness :
    ∃ (D : Set (Fin 6)) (ψ θ : Fin 6 → Fin 6) (sgn : Fin 6 → ℤˣ)
      (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
      (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x),
      (0 : Fin 6) ∈ D ∧ (1 : Fin 6) ∈ D ∧ (4 : Fin 6) ∉ D ∧
      garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv 0 = 1 ∧
      garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv 1 = 0 ∧
      garsiaMilneSteps hψ_inv hθ_mem hθ_inv 0 = 1 ∧
      (∀ k : ℕ, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] 4) ∉ D) ∧
      (∀ x, sgn (ψ x) = -sgn x) ∧
      (∀ x, x ∉ D → sgn (θ x) = -sgn x) := by
  let D : Set (Fin 6) := {x | x = 0 ∨ x = 1}
  have hψ_inv : Function.Involutive gmFin6Psi := by
    intro x
    fin_cases x <;> rfl
  have hθ_mem : ∀ x, x ∉ D → gmFin6Theta x ∉ D := by
    intro x hx
    fin_cases x <;> simp_all [D, gmFin6Theta]
  have hθ_inv : ∀ x, x ∉ D → gmFin6Theta (gmFin6Theta x) = x := by
    intro x hx
    fin_cases x <;> simp_all [D, gmFin6Theta]
  refine ⟨D, gmFin6Psi, gmFin6Theta, gmFin6Sgn, hψ_inv, hθ_mem, hθ_inv,
    Or.inl rfl, Or.inr rfl, by simp [D], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : (0 : Fin 6) ∈ D := Or.inl rfl
    have hψ0 : gmFin6Psi 0 ∉ D := by simp [D, gmFin6Psi]
    have hθψ0 : gmFin6Psi (gmFin6Theta (gmFin6Psi 0)) ∈ D := by
      simp [D, gmFin6Psi, gmFin6Theta]
    rw [garsiaMilneInvolution_eq_aux hψ_inv hθ_mem hθ_inv h0,
      garsiaMilneAux_of_notMem_right hψ_inv hθ_mem hθ_inv hψ0,
      garsiaMilneAux_of_mem_right hψ_inv hθ_mem hθ_inv hθψ0]
    rfl
  · have h1 : (1 : Fin 6) ∈ D := Or.inr rfl
    have hψ1 : gmFin6Psi 1 ∉ D := by simp [D, gmFin6Psi]
    have hθψ1 : gmFin6Psi (gmFin6Theta (gmFin6Psi 1)) ∈ D := by
      simp [D, gmFin6Psi, gmFin6Theta]
    rw [garsiaMilneInvolution_eq_aux hψ_inv hθ_mem hθ_inv h1,
      garsiaMilneAux_of_notMem_right hψ_inv hθ_mem hθ_inv hψ1,
      garsiaMilneAux_of_mem_right hψ_inv hθ_mem hθ_inv hθψ1]
    rfl
  · refine garsiaMilneSteps_eq_of_spec hψ_inv hθ_mem hθ_inv ?_ ?_
    · change gmFin6Psi (garsiaMilneThetaPerm D gmFin6Theta hθ_mem hθ_inv (gmFin6Psi 0)) ∈ D
      rw [show gmFin6Psi 0 = 2 from rfl, garsiaMilneThetaPerm_apply_of_notMem hθ_mem hθ_inv
        (by simp [D])]
      exact Or.inr rfl
    · intro j hj
      obtain rfl : j = 0 := by omega
      simp [D, gmFin6Psi]
  · intro k
    have h4 : (garsiaMilneStep D gmFin6Psi gmFin6Theta hψ_inv hθ_mem hθ_inv)^[k] 4 = 4 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        change garsiaMilneThetaPerm D gmFin6Theta hθ_mem hθ_inv (gmFin6Psi 4) = 4
        rw [show gmFin6Psi 4 = 5 from rfl,
          garsiaMilneThetaPerm_apply_of_notMem hθ_mem hθ_inv (by simp [D])]
        rfl
    rw [h4]
    simp [D, gmFin6Psi]
  · intro x
    fin_cases x <;> decide
  · intro x hx
    fin_cases x <;> simp_all [D, gmFin6Theta, gmFin6Sgn]

private def gmFin8Psi : Fin 8 → Fin 8
  | 0 => 2 | 2 => 0 | 3 => 1 | 1 => 3 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6

private def gmFin8Theta : Fin 8 → Fin 8
  | 2 => 3 | 3 => 2 | 5 => 6 | 6 => 5 | 7 => 4 | 4 => 7 | x => x

private def gmFin8Sgn (x : Fin 8) : ℤˣ :=
  if x = 0 ∨ x = 3 ∨ x = 5 ∨ x = 7 then 1 else -1

/-- **Concrete `Fin 8` witness** exhibiting a 3-edge alternating path (`0 - 2 - 3 - 1`, endpoints
in `D = {0, 1}`) together with a disjoint 4-cycle (`4 - 5 - 6 - 7 - 4`) outside `D`, and
exact `0` signed sum over `D`. -/
theorem garsiaMilne_fin8_path_fourCycle_witness :
    ∃ (D : Set (Fin 8)) (_ : DecidablePred (· ∈ D))
      (ψ θ : Fin 8 → Fin 8) (sgn : Fin 8 → ℤˣ)
      (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
      (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x),
      (∀ x, sgn (ψ x) = -sgn x) ∧
      (∀ x, x ∉ D → sgn (θ x) = -sgn x) ∧
      garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv 0 = 1 ∧
      (garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[2] 4 = 4 ∧
      garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv 4 ≠ 4 ∧
      ∑ x ∈ Finset.univ.filter (· ∈ D), (sgn x : ℤ) = 0 := by
  let D : Set (Fin 8) := {x | x = 0 ∨ x = 1}
  let hDec : DecidablePred (· ∈ D) := fun x ↦ inferInstanceAs (Decidable (x = 0 ∨ x = 1))
  have hψ_inv : Function.Involutive gmFin8Psi := by
    intro x
    fin_cases x <;> rfl
  have hθ_mem : ∀ x, x ∉ D → gmFin8Theta x ∉ D := by
    intro x hx
    fin_cases x <;> simp_all [D, gmFin8Theta]
  have hθ_inv : ∀ x, x ∉ D → gmFin8Theta (gmFin8Theta x) = x := by
    intro x hx
    fin_cases x <;> simp_all [D, gmFin8Theta]
  have hψ_sgn : ∀ x, gmFin8Sgn (gmFin8Psi x) = -gmFin8Sgn x := by
    intro x
    fin_cases x <;> decide
  have hθ_sgn : ∀ x, x ∉ D → gmFin8Sgn (gmFin8Theta x) = -gmFin8Sgn x := by
    intro x hx
    fin_cases x <;> simp_all [D, gmFin8Theta, gmFin8Sgn]
  refine ⟨D, hDec, gmFin8Psi, gmFin8Theta, gmFin8Sgn, hψ_inv, hθ_mem, hθ_inv,
    hψ_sgn, hθ_sgn, ?_, ?_, ?_, ?_⟩
  · have h0 : (0 : Fin 8) ∈ D := Or.inl rfl
    have hψ0 : gmFin8Psi 0 ∉ D := by simp [D, gmFin8Psi]
    have hθψ0 : gmFin8Psi (gmFin8Theta (gmFin8Psi 0)) ∈ D := by
      simp [D, gmFin8Psi, gmFin8Theta]
    rw [garsiaMilneInvolution_eq_aux hψ_inv hθ_mem hθ_inv h0,
      garsiaMilneAux_of_notMem_right hψ_inv hθ_mem hθ_inv hψ0,
      garsiaMilneAux_of_mem_right hψ_inv hθ_mem hθ_inv hθψ0]
    rfl
  · have h4 : garsiaMilneStep D gmFin8Psi gmFin8Theta hψ_inv hθ_mem hθ_inv 4 = 6 := by
      rw [garsiaMilneStep_apply_of_notMem_right hψ_inv hθ_mem hθ_inv (by simp [D, gmFin8Psi])]
      rfl
    change garsiaMilneStep D gmFin8Psi gmFin8Theta hψ_inv hθ_mem hθ_inv
      (garsiaMilneStep D gmFin8Psi gmFin8Theta hψ_inv hθ_mem hθ_inv 4) = 4
    rw [h4, garsiaMilneStep_apply_of_notMem_right hψ_inv hθ_mem hθ_inv (by simp [D, gmFin8Psi])]
    rfl
  · rw [garsiaMilneStep_apply_of_notMem_right hψ_inv hθ_mem hθ_inv (by simp [D, gmFin8Psi])]
    decide
  · exact sum_sign_eq_zero_of_garsiaMilne gmFin8Psi gmFin8Theta
      hψ_inv hψ_sgn hθ_mem hθ_inv hθ_sgn

/-- **Finiteness-sharpness counterexample**: without `[Finite E]`, an infinite alternating ray
on `ℕ` starting at `D = {0}` satisfies all involution and sign-reversal axioms while `ψ (g^[k] 0)`
never re-enters `D` (and `D` has odd cardinality `1`). -/
theorem garsiaMilne_infinite_counterexample :
    ∃ (D : Set ℕ) (ψ θ : ℕ → ℕ) (sgn : ℕ → ℤˣ)
      (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
      (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x),
      (0 : ℕ) ∈ D ∧
      (∀ x, sgn (ψ x) = -sgn x) ∧
      (∀ x, x ∉ D → sgn (θ x) = -sgn x) ∧
      (∀ k : ℕ, ψ ((garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] 0) ∉ D) := by
  let D : Set ℕ := {0}
  let ψ : ℕ → ℕ := fun n ↦ if n % 2 = 0 then n + 1 else n - 1
  let θ : ℕ → ℕ := fun n ↦ if n = 0 then 0 else if n % 2 = 1 then n + 1 else n - 1
  let sgn : ℕ → ℤˣ := fun n ↦ if n % 2 = 0 then 1 else -1
  have hψ_inv : Function.Involutive ψ := by
    intro n
    dsimp [ψ]
    split_ifs with h <;> omega
  have hθ_mem : ∀ x, x ∉ D → θ x ∉ D := by
    intro n hn
    change n ≠ 0 at hn
    dsimp [θ, D]
    by_cases h1 : n % 2 = 1
    · simp [hn, h1]
    · simp [hn, h1]
      omega
  have hθ_inv : ∀ x, x ∉ D → θ (θ x) = x := by
    intro n hn
    change n ≠ 0 at hn
    dsimp [θ]
    by_cases h1 : n % 2 = 1
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : (n + 1) % 2 ≠ 1 := by omega
      simp [hn, h1, h3]
    · have h2 : n - 1 ≠ 0 := by omega
      have h3 : (n - 1) % 2 = 1 := by omega
      simp [hn, h1, h2, h3]
      omega
  refine ⟨D, ψ, θ, sgn, hψ_inv, hθ_mem, hθ_inv, rfl, ?_, ?_, ?_⟩
  · intro n
    dsimp [ψ, sgn]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n - 1) % 2 = 0 := by omega
      simp [h, h1]
  · intro n hn
    change n ≠ 0 at hn
    dsimp [θ, sgn]
    by_cases h1 : n % 2 = 1
    · have h2 : (n + 1) % 2 = 0 := by omega
      simp [hn, h1, h2]
    · have h2 : n % 2 = 0 := by omega
      have h3 : (n - 1) % 2 ≠ 0 := by omega
      simp [hn, h2, h3]
  · intro k
    have hwalk : (garsiaMilneStep D ψ θ hψ_inv hθ_mem hθ_inv)^[k] 0 = 2 * k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        have hψk : ψ (2 * k) ∉ D := by
          change (if (2 * k) % 2 = 0 then 2 * k + 1 else 2 * k - 1) ≠ 0
          split_ifs <;> omega
        rw [garsiaMilneStep_apply_of_notMem_right hψ_inv hθ_mem hθ_inv hψk]
        dsimp [ψ, θ]
        split_ifs <;> omega
    rw [hwalk]
    change (if (2 * k) % 2 = 0 then 2 * k + 1 else 2 * k - 1) ≠ 0
    split_ifs <;> omega

/-- **Fixed-point-freeness sharpness counterexample**: on `Fin 2` with `D = {0}`, if `ψ` swaps
`0` and `1` without fixed points, while `θ` fixes `1 ∉ D`, then the alternating walk returns to
`0`, so `garsiaMilneInvolution` fixes `0` and `D` has odd cardinality `1`. -/
theorem garsiaMilne_fixedPoint_counterexample :
    ∃ (D : Set (Fin 2)) (ψ θ : Fin 2 → Fin 2)
      (hψ_inv : Function.Involutive ψ) (hθ_mem : ∀ x, x ∉ D → θ x ∉ D)
      (hθ_inv : ∀ x, x ∉ D → θ (θ x) = x),
      (0 : Fin 2) ∈ D ∧ (∀ x, ψ x ≠ x) ∧
      garsiaMilneInvolution D ψ θ hψ_inv hθ_mem hθ_inv 0 = 0 := by
  let D : Set (Fin 2) := {0}
  let ψ : Fin 2 → Fin 2 := fun x ↦ if x = 0 then 1 else 0
  let θ : Fin 2 → Fin 2 := fun x ↦ x
  have hψ_inv : Function.Involutive ψ := by
    intro x
    fin_cases x <;> rfl
  have hθ_mem : ∀ x, x ∉ D → θ x ∉ D := fun _ hx ↦ hx
  have hθ_inv : ∀ x, x ∉ D → θ (θ x) = x := fun _ _ ↦ rfl
  refine ⟨D, ψ, θ, hψ_inv, hθ_mem, hθ_inv, rfl, ?_, ?_⟩
  · intro x
    fin_cases x <;> decide
  · have h0 : (0 : Fin 2) ∈ D := rfl
    have hψ0 : ψ 0 ∉ D := by decide
    have hθψ0 : ψ (θ (ψ 0)) ∈ D := rfl
    rw [garsiaMilneInvolution_eq_aux hψ_inv hθ_mem hθ_inv h0,
      garsiaMilneAux_of_notMem_right hψ_inv hθ_mem hθ_inv hψ0,
      garsiaMilneAux_of_mem_right hψ_inv hθ_mem hθ_inv hθψ0]
    rfl

end Witnesses

end Combinatorics

