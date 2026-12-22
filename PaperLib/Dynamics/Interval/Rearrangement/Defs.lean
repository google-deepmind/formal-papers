module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.Perm.Basic

/-!
# Interval Rearrangement Ensembles: Schemes, Positivity, Cycle Balance, and Duality

This module develops the foundational combinatorics, linear endpoint constraints, cycle-balance
positivity criterion, and duality involution for interval rearrangement ensembles (IREs). An
interval rearrangement scheme on an alphabet $\mathcal{A}$ is a permutation $\sigma$ of the doubled
alphabet $\bar{\mathcal{A}} = \mathcal{A} \times \{\mathrm{b}, \mathrm{e}\}$ of interval beginnings
and endings. An endpoint vector $x \colon \bar{\mathcal{A}} \to \mathbb{R}$ is allowed by $\sigma$
when every interval has equal beginning width $x_{\sigma(\alpha\mathrm{b})} - x_{\alpha\mathrm{b}}$
and ending width $x_{\alpha\mathrm{e}} - x_{\sigma(\alpha\mathrm{e})}$, and positive when all such
widths are strictly positive. Two-arc cycle structure and disjoint-union phase spaces are developed
in `PaperLib.Dynamics.Interval.Rearrangement.TwoArc` and
`PaperLib.Dynamics.Interval.Rearrangement.PhaseSpace`.

## Main declarations

- `Dynamics.IRSide`, `Dynamics.IRSide.flip`, `Dynamics.IRSide.flip_flip`,
  `Dynamics.instFintypeIRSide`, `Dynamics.card_irSide`: the two endpoint sides (beginning `b` and
  ending `e`), their involution, and cardinality $2$.
- `Dynamics.IRLabel`, `Dynamics.IRScheme`, `Dynamics.flipLabelPerm`,
  `Dynamics.instDecidableEqQuotientSameCycle`, `Dynamics.instFintypeQuotientSameCycle`: the doubled
  alphabet $\bar{\mathcal{A}} = \mathcal{A} \times \{\mathrm{b}, \mathrm{e}\}$, IRE schemes as
  permutations of $\bar{\mathcal{A}}$, the side-flipping involution permutation, and finite cycle
  quotient instances.
- `Dynamics.ireLength`, `Dynamics.IsAllowedIREndpoints`, `Dynamics.IsPositiveIRE`,
  `Dynamics.IsPositiveIRScheme`, `Dynamics.IREEndpointPositive`,
  `Dynamics.IsPositiveIRE.endpointPositive`,
  `Dynamics.isPositiveIRScheme_iff_exists_pos_cycle_balance`: interval lengths, allowed and
  positive endpoint vectors, affine cone invariances, and the linear cycle-balance criterion over
  finite alphabets.
- `Dynamics.dualIRScheme`, `Dynamics.dualIRScheme_apply_b`, `Dynamics.dualIRScheme_apply_e`,
  `Dynamics.dualIRScheme_dualIRScheme`, `Dynamics.dualIRScheme_involutive`,
  `Dynamics.symm_dualIRScheme_apply`: the scheme duality involution
  $\sigma^* = \sigma \circ \tau_{\mathrm{flip}}$ and its action on inverse steps.
- `Dynamics.unitSwapScheme`, `Dynamics.unitSwapEndpoints`, `Dynamics.isPositiveIRE_unitSwapScheme`,
  `Dynamics.isPositiveIRScheme_unitSwapScheme`, `Dynamics.not_isPositiveIRScheme_one`: concrete
  positive and non-positive IRE witnesses demonstrating that scheme positivity is not preserved by
  duality alone.

Classical interval exchange and interval rearrangement theory following M. Keane, *Math. Z.* 141
(1975), 25--31; G. Rauzy, *Acta Arith.* 34 (1979), 315--328; W. A. Veech, *Ann. of Math.* 115
(1982), 201--242; A. Teplinsky, *Ukrainian Math. J.* 75 (2023), 282--304; and A. Teplinsky,
*Ukrainian Math. J.* 76 (2024), 501--521. Matches:
- interval rearrangement schemes, positivity, and duality.
- `Dynamics.IRSide`, `Dynamics.IRSide.flip`, `Dynamics.IRLabel`,
  `Dynamics.IRScheme`, `Dynamics.flipLabelPerm`.
- `Dynamics.ireLength`, `Dynamics.IsAllowedIREndpoints`,
  `Dynamics.IsPositiveIRE`, `Dynamics.IsPositiveIRScheme`, `Dynamics.IREEndpointPositive`.
- `Dynamics.IsAllowedIREndpoints.add_const`,
  `Dynamics.IsAllowedIREndpoints.smul`, `Dynamics.IsAllowedIREndpoints.add`,
  `Dynamics.IsPositiveIRE.endpointPositive`, `Dynamics.IsPositiveIRE.add_const`,
  `Dynamics.IsPositiveIRE.smul_pos`, `Dynamics.IsPositiveIRE.add`,
  `Dynamics.not_isPositiveIRScheme_of_fixed_b`, `Dynamics.not_isPositiveIRScheme_of_fixed_e`.
- `Dynamics.isPositiveIRScheme_iff_exists_pos_cycle_balance`,
  `Dynamics.IsAllowedIREndpoints.sum_signed_ireLength_sameCycle_eq_zero`.
- `Dynamics.dualIRScheme`.
- `Dynamics.dualIRScheme_dualIRScheme`,
  `Dynamics.dualIRScheme_involutive`, `Dynamics.symm_dualIRScheme_apply`.
- `Dynamics.unitSwapScheme`, `Dynamics.unitSwapEndpoints`,
  `Dynamics.isPositiveIRE_unitSwapScheme`, `Dynamics.isPositiveIRScheme_unitSwapScheme`,
  `Dynamics.dualIRScheme_unitSwapScheme`, `Dynamics.not_isPositiveIRScheme_one`.

## References

* Alexey Teplinsky, *Linear-fractional rotational interval exchange transformations*,
  arXiv:2609.40261 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped BigOperators

/-! ### 1. Doubled alphabet, schemes, side-flip permutation, and cycle quotients -/

/-- The two endpoint roles of an interval in an interval rearrangement ensemble: beginning (`b`)
and ending (`e`). -/
inductive IRSide : Type
  | b
  | e
  deriving DecidableEq, Repr

namespace IRSide

/-- Swap the two interval sides: beginning `b` and ending `e`. -/
@[expose] def flip : IRSide → IRSide
  | b => e
  | e => b

theorem flip_def (s : IRSide) : s.flip = match s with | b => e | e => b := rfl

@[simp] theorem flip_b : flip b = e := rfl

@[simp] theorem flip_e : flip e = b := rfl

/-- Applying `IRSide.flip` twice returns the original side. -/
@[simp] theorem flip_flip (s : IRSide) : s.flip.flip = s := by cases s <;> rfl

/-- `IRSide.flip` is an involution. -/
theorem flip_involutive : Function.Involutive flip := flip_flip

/-- `IRSide.flip` is injective. -/
theorem flip_injective : Function.Injective flip := flip_involutive.injective

/-- `IRSide.flip` is bijective. -/
theorem flip_bijective : Function.Bijective flip := flip_involutive.bijective

@[simp] theorem flip_ne_self (s : IRSide) : s.flip ≠ s := by cases s <;> simp

@[simp] theorem self_ne_flip (s : IRSide) : s ≠ s.flip := by cases s <;> simp

@[simp] theorem flip_eq_b_iff (s : IRSide) : s.flip = b ↔ s = e := by cases s <;> simp

@[simp] theorem flip_eq_e_iff (s : IRSide) : s.flip = e ↔ s = b := by cases s <;> simp

@[simp] theorem flip_eq_iff {s t : IRSide} : s.flip = t.flip ↔ s = t := flip_injective.eq_iff

/-- Every `IRSide` is either `b` or `e`. -/
theorem eq_b_or_eq_e (s : IRSide) : s = b ∨ s = e := by cases s <;> simp

end IRSide

/-- `Fintype` instance on `IRSide`. -/
instance instFintypeIRSide : Fintype IRSide where
  elems := {.b, .e}
  complete s := by cases s <;> simp

/-- `IRSide` has exactly two elements. -/
@[simp] theorem card_irSide : Fintype.card IRSide = 2 := rfl

/-- The doubled alphabet $\bar{\mathcal{A}} = \mathcal{A} \times \{\mathrm{b}, \mathrm{e}\}$ of
interval beginnings and endings. -/
abbrev IRLabel (𝒜 : Type*) := 𝒜 × IRSide

/-- An interval rearrangement scheme on alphabet `𝒜` is a permutation of `IRLabel 𝒜`. -/
abbrev IRScheme (𝒜 : Type*) := Equiv.Perm (IRLabel 𝒜)

/-- The involutive permutation of `IRLabel 𝒜` swapping beginning (`b`) and ending (`e`) sides on
each letter while fixing the underlying alphabet element. -/
@[expose] def flipLabelPerm {𝒜 : Type*} : Equiv.Perm (IRLabel 𝒜) where
  toFun l := (l.1, l.2.flip)
  invFun l := (l.1, l.2.flip)
  left_inv l := Prod.ext rfl l.2.flip_flip
  right_inv l := Prod.ext rfl l.2.flip_flip

theorem flipLabelPerm_def {𝒜 : Type*} (l : IRLabel 𝒜) : flipLabelPerm l = (l.1, l.2.flip) := rfl

@[simp] theorem flipLabelPerm_apply {𝒜 : Type*} (l : IRLabel 𝒜) :
    flipLabelPerm l = (l.1, l.2.flip) := rfl

@[simp] theorem flipLabelPerm_symm {𝒜 : Type*} : (flipLabelPerm (𝒜 := 𝒜))⁻¹ = flipLabelPerm := rfl

/-- Squaring `flipLabelPerm` in the permutation group yields the identity permutation. -/
@[simp] theorem flipLabelPerm_mul_self {𝒜 : Type*} :
    (flipLabelPerm (𝒜 := 𝒜)) * flipLabelPerm = 1 := by
  ext l <;> simp

/-- `flipLabelPerm` is involutive on `IRLabel 𝒜`. -/
theorem flipLabelPerm_involutive {𝒜 : Type*} :
    Function.Involutive (flipLabelPerm (𝒜 := 𝒜)) := fun l ↦ Prod.ext rfl l.2.flip_flip

/-- Decidable equality on the cycle quotient of an IRE scheme over a finite alphabet. -/
instance instDecidableEqQuotientSameCycle {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    (σ : IRScheme 𝒜) : DecidableEq (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
  Quotient.decidableEq (d := fun a b ↦ decidable_of_iff (σ.SameCycle a b) Iff.rfl)

/-- `Fintype` instance on the cycle quotient of an IRE scheme over a finite alphabet. -/
instance instFintypeQuotientSameCycle {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    (σ : IRScheme 𝒜) : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
  @Quotient.fintype _ _ (Equiv.Perm.SameCycle.setoid σ)
    (fun a b ↦ decidable_of_iff (σ.SameCycle a b) Iff.rfl)

/-! ### 2. Allowed endpoints, positive IREs, affine cone properties, and cycle balance -/

section Endpoints

variable {𝒜 : Type*}

/-- Beginning-interval length $v_\alpha = x_{\sigma(\alpha\mathrm{b})} - x_{\alpha\mathrm{b}}$
associated to letter `α` under scheme `σ` and endpoint vector `x`. -/
@[expose] def ireLength (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (α : 𝒜) : ℝ :=
  x (σ (α, .b)) - x (α, .b)

theorem ireLength_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (α : 𝒜) :
    ireLength σ x α = x (σ (α, .b)) - x (α, .b) := rfl

@[simp] theorem ireLength_add_const (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (c : ℝ) (α : 𝒜) :
    ireLength σ (fun l ↦ x l + c) α = ireLength σ x α := by
  simp [ireLength]

@[simp] theorem ireLength_const_mul (σ : IRScheme 𝒜) (r : ℝ) (x : IRLabel 𝒜 → ℝ) (α : 𝒜) :
    ireLength σ (fun l ↦ r * x l) α = r * ireLength σ x α := by
  rw [ireLength_def, ireLength_def, mul_sub]

/-- An endpoint vector `x` is *allowed* by `σ` if every letter `α` has equal beginning and ending
interval widths: $x_{\sigma(\alpha\mathrm{b})} - x_{\alpha\mathrm{b}} = x_{\alpha\mathrm{e}} -
x_{\sigma(\alpha\mathrm{e})}$. -/
@[expose] def IsAllowedIREndpoints (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) : Prop :=
  ∀ α : 𝒜, x (σ (α, .b)) - x (α, .b) = x (α, .e) - x (σ (α, .e))

theorem isAllowedIREndpoints_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) :
    IsAllowedIREndpoints σ x =
      (∀ α : 𝒜, x (σ (α, .b)) - x (α, .b) = x (α, .e) - x (σ (α, .e))) := rfl

theorem isAllowedIREndpoints_iff (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) :
    IsAllowedIREndpoints σ x ↔
      ∀ α : 𝒜, x (σ (α, .b)) - x (α, .b) = x (α, .e) - x (σ (α, .e)) := Iff.rfl

/-- For an allowed endpoint vector, `ireLength σ x α` also equals the ending width
$x_{\alpha\mathrm{e}} - x_{\sigma(\alpha\mathrm{e})}$. -/
theorem IsAllowedIREndpoints.ireLength_eq_sub_e {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hx : IsAllowedIREndpoints σ x) (α : 𝒜) :
    ireLength σ x α = x (α, .e) - x (σ (α, .e)) :=
  hx α

/-- Every constant endpoint vector is allowed by `σ`. -/
theorem isAllowedIREndpoints_const (σ : IRScheme 𝒜) (c : ℝ) :
    IsAllowedIREndpoints σ (fun _ ↦ c) := fun _ ↦ by simp

/-- Allowed endpoint vectors are invariant under uniform spatial translation. -/
theorem IsAllowedIREndpoints.add_const {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hx : IsAllowedIREndpoints σ x) (c : ℝ) :
    IsAllowedIREndpoints σ (fun l ↦ x l + c) := fun α ↦ by
  have h := hx α; linarith

/-- Allowed endpoint vectors are closed under scalar multiplication. -/
theorem IsAllowedIREndpoints.smul {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hx : IsAllowedIREndpoints σ x) (r : ℝ) :
    IsAllowedIREndpoints σ (fun l ↦ r * x l) := fun α ↦ by
  dsimp; rw [← mul_sub, ← mul_sub, hx α]

/-- Allowed endpoint vectors are closed under pointwise addition. -/
theorem IsAllowedIREndpoints.add {σ : IRScheme 𝒜} {x y : IRLabel 𝒜 → ℝ}
    (hx : IsAllowedIREndpoints σ x) (hy : IsAllowedIREndpoints σ y) :
    IsAllowedIREndpoints σ (fun l ↦ x l + y l) := fun α ↦ by
  have h1 := hx α; have h2 := hy α; linarith

/-- An interval rearrangement ensemble `(σ, x)` is *positive* if `x` is allowed by `σ` and every
interval length `ireLength σ x α` is strictly positive. -/
@[expose] def IsPositiveIRE (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) : Prop :=
  IsAllowedIREndpoints σ x ∧ ∀ α : 𝒜, 0 < ireLength σ x α

theorem isPositiveIRE_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) :
    IsPositiveIRE σ x = (IsAllowedIREndpoints σ x ∧ ∀ α : 𝒜, 0 < ireLength σ x α) := rfl

theorem isPositiveIRE_iff (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) :
    IsPositiveIRE σ x ↔ IsAllowedIREndpoints σ x ∧ ∀ α : 𝒜, 0 < ireLength σ x α := Iff.rfl

/-- Extract `IsAllowedIREndpoints` from `IsPositiveIRE`. -/
theorem IsPositiveIRE.allowed {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ} (hx : IsPositiveIRE σ x) :
    IsAllowedIREndpoints σ x := hx.1

/-- Extract positivity of `ireLength σ x α` from `IsPositiveIRE`. -/
theorem IsPositiveIRE.ireLength_pos {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hx : IsPositiveIRE σ x) (α : 𝒜) : 0 < ireLength σ x α := hx.2 α

/-- Positive endpoint vectors are preserved under uniform spatial translation. -/
theorem IsPositiveIRE.add_const {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hx : IsPositiveIRE σ x) (c : ℝ) : IsPositiveIRE σ (fun l ↦ x l + c) :=
  ⟨hx.1.add_const c, fun α ↦ by simpa using hx.2 α⟩

/-- Positive endpoint vectors are preserved under positive scalar dilation. -/
theorem IsPositiveIRE.smul_pos {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hx : IsPositiveIRE σ x) {r : ℝ} (hr : 0 < r) :
    IsPositiveIRE σ (fun l ↦ r * x l) :=
  ⟨hx.1.smul r, fun α ↦ by rw [ireLength_const_mul]; exact mul_pos hr (hx.2 α)⟩

/-- Positive endpoint vectors form a convex cone under pointwise addition. -/
theorem IsPositiveIRE.add {σ : IRScheme 𝒜} {x y : IRLabel 𝒜 → ℝ}
    (hx : IsPositiveIRE σ x) (hy : IsPositiveIRE σ y) :
    IsPositiveIRE σ (fun l ↦ x l + y l) :=
  ⟨hx.1.add hy.1, fun α ↦ by
    have h1 := hx.2 α; have h2 := hy.2 α
    rw [ireLength_def] at h1 h2 ⊢; linarith⟩

/-- An IRE scheme `σ` is *positive* if it admits at least one positive endpoint vector. -/
@[expose] def IsPositiveIRScheme (σ : IRScheme 𝒜) : Prop :=
  ∃ x : IRLabel 𝒜 → ℝ, IsPositiveIRE σ x

theorem isPositiveIRScheme_def (σ : IRScheme 𝒜) :
    IsPositiveIRScheme σ = ∃ x : IRLabel 𝒜 → ℝ, IsPositiveIRE σ x := rfl

theorem isPositiveIRScheme_iff (σ : IRScheme 𝒜) :
    IsPositiveIRScheme σ ↔ ∃ x : IRLabel 𝒜 → ℝ, IsPositiveIRE σ x := Iff.rfl

/-- Nonlinear endpoint positivity: every beginning and ending interval has strictly ordered
endpoints $x_{\alpha\mathrm{b}} < x_{\sigma(\alpha\mathrm{b})}$ and
$x_{\sigma(\alpha\mathrm{e})} < x_{\alpha\mathrm{e}}$ without requiring equality of their widths. -/
@[expose] def IREEndpointPositive (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) : Prop :=
  ∀ α : 𝒜, x (α, .b) < x (σ (α, .b)) ∧ x (σ (α, .e)) < x (α, .e)

theorem ireEndpointPositive_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) :
    IREEndpointPositive σ x =
      (∀ α : 𝒜, x (α, .b) < x (σ (α, .b)) ∧ x (σ (α, .e)) < x (α, .e)) := rfl

theorem ireEndpointPositive_iff (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) :
    IREEndpointPositive σ x ↔
      ∀ α : 𝒜, x (α, .b) < x (σ (α, .b)) ∧ x (σ (α, .e)) < x (α, .e) := Iff.rfl

/-- Every positive IRE satisfies `IREEndpointPositive`. -/
theorem IsPositiveIRE.endpointPositive {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hx : IsPositiveIRE σ x) : IREEndpointPositive σ x := fun α ↦ by
  have hlen := hx.2 α; rw [ireLength_def] at hlen
  have hall := hx.1 α; exact ⟨by linarith, by linarith⟩

/-- No IRE scheme fixing a beginning label `(α, .b)` can be positive. -/
theorem not_isPositiveIRScheme_of_fixed_b {σ : IRScheme 𝒜} {α : 𝒜}
    (hfix : σ (α, .b) = (α, .b)) : ¬ IsPositiveIRScheme σ := by
  rintro ⟨x, -, hpos⟩
  have h := hpos α; rw [ireLength_def, hfix, sub_self] at h; exact lt_irrefl 0 h

/-- No IRE scheme fixing an ending label `(α, .e)` can be positive. -/
theorem not_isPositiveIRScheme_of_fixed_e {σ : IRScheme 𝒜} {α : 𝒜}
    (hfix : σ (α, .e) = (α, .e)) : ¬ IsPositiveIRScheme σ := by
  rintro ⟨x, hall, hpos⟩
  have h := hpos α; rw [ireLength_def, hall α, hfix, sub_self] at h; exact lt_irrefl 0 h

/-- For any allowed endpoint vector on a finite alphabet, the signed sum of interval lengths
`ireLength σ x` along each cycle of `σ` vanishes by telescoping. -/
theorem IsAllowedIREndpoints.sum_signed_ireLength_sameCycle_eq_zero [Fintype 𝒜] [DecidableEq 𝒜]
    {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ} (hx : IsAllowedIREndpoints σ x)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    (∑ l : IRLabel 𝒜 with Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l = c,
      if l.2 = .b then ireLength σ x l.1 else -ireLength σ x l.1) = 0 := by
  induction c using Quotient.inductionOn with
  | _ l₀ =>
    have hterm (l : IRLabel 𝒜) :
        (if l.2 = .b then ireLength σ x l.1 else -ireLength σ x l.1) = x (σ l) - x l := by
      rcases l with ⟨α, s⟩; cases s <;> simp [ireLength, hx α]
    have hfilt : (Finset.univ.filter fun l : IRLabel 𝒜 ↦
          Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l =
            Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l₀) =
        Finset.univ.filter fun l : IRLabel 𝒜 ↦ σ.SameCycle l l₀ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Quotient.eq
    rw [hfilt]
    calc (∑ l : IRLabel 𝒜 with σ.SameCycle l l₀,
            if l.2 = .b then ireLength σ x l.1 else -ireLength σ x l.1)
        = ∑ l : IRLabel 𝒜 with σ.SameCycle l l₀, (x (σ l) - x l) :=
          Finset.sum_congr rfl fun l _ ↦ hterm l
      _ = (∑ l : IRLabel 𝒜 with σ.SameCycle l l₀, x (σ l)) -
            (∑ l : IRLabel 𝒜 with σ.SameCycle l l₀, x l) := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [Equiv.Perm.sum_filter_sameCycle_comp σ l₀ x, sub_self]

/-- **Linear cycle-balance characterization of positive IRE schemes.** On a finite alphabet, `σ`
is positive if and only if there exists a strictly positive length vector `v : 𝒜 → ℝ` whose signed
sum (+`v α` on beginnings, `-v α` on endings) vanishes on every cycle of `σ`. -/
theorem isPositiveIRScheme_iff_exists_pos_cycle_balance [Fintype 𝒜] [DecidableEq 𝒜]
    (σ : IRScheme 𝒜) :
    IsPositiveIRScheme σ ↔
      ∃ v : 𝒜 → ℝ, (∀ α : 𝒜, 0 < v α) ∧
        ∀ c : Quotient (Equiv.Perm.SameCycle.setoid σ),
          (∑ l : IRLabel 𝒜 with Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l = c,
            if l.2 = .b then v l.1 else -v l.1) = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨ireLength σ x, hx.2, hx.1.sum_signed_ireLength_sameCycle_eq_zero⟩
  · rintro ⟨v, hvpos, hbal⟩
    let g : IRLabel 𝒜 → ℝ := fun l ↦ if l.2 = .b then v l.1 else -v l.1
    let u : IRLabel 𝒜 → IRLabel 𝒜 := fun l ↦
      (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l).out
    have hsame (l : IRLabel 𝒜) : (σ⁻¹).SameCycle (u l) l := by
      rw [Equiv.Perm.sameCycle_inv]
      exact Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l))
    obtain ⟨x, hx⟩ := Equiv.Perm.exists_comp_symm_sub_eq_sum hsame g
    have hdiff (z : IRLabel 𝒜) : x (σ z) - x z = g z := by
      have hz := congrFun hx z
      simp only [Equiv.Perm.inv_def, Equiv.symm_symm, Pi.sub_apply, Finset.sum_apply,
        Pi.single_apply] at hz
      have hfirst : (∑ l : IRLabel 𝒜, if z = l then g l else 0) = g z := by simp
      have hsecond : (∑ l : IRLabel 𝒜, if z = u l then g l else 0) = 0 := by
        by_cases hrep : (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) z).out = z
        · have heq (l : IRLabel 𝒜) : z = u l ↔ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l =
              Quotient.mk (Equiv.Perm.SameCycle.setoid σ) z := by
            refine ⟨fun hl ↦ ?_, fun hl ↦ by simp only [u, hl, hrep]⟩
            have hq := congrArg (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) hl.symm
            simpa [u, Quotient.out_eq] using hq
          calc (∑ l : IRLabel 𝒜, if z = u l then g l else 0)
              = ∑ l : IRLabel 𝒜, if Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l =
                    Quotient.mk (Equiv.Perm.SameCycle.setoid σ) z then g l else 0 :=
                  Finset.sum_congr rfl fun l _ ↦ if_congr (heq l) rfl rfl
            _ = ∑ l : IRLabel 𝒜 with Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l =
                  Quotient.mk (Equiv.Perm.SameCycle.setoid σ) z, g l := (Finset.sum_filter _ _).symm
            _ = 0 := hbal _
        · refine Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun hl ↦ False.elim (hrep ?_)
          have hq := congrArg (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) hl.symm
          have hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l =
              Quotient.mk (Equiv.Perm.SameCycle.setoid σ) z := by
            simpa [u, Quotient.out_eq] using hq
          rw [← hmk]; exact hl.symm
      rw [hz, hfirst, hsecond, sub_zero]
    refine ⟨x, fun α ↦ ?_, fun α ↦ ?_⟩
    · have hb := hdiff (α, .b); have he := hdiff (α, .e)
      simp [g] at hb he; linarith
    · rw [ireLength_def, hdiff (α, .b)]; simpa [g] using hvpos α

end Endpoints

/-! ### 3. Duality involution on IRE schemes -/

section Duality

variable {𝒜 : Type*}

/-- The dual IRE scheme $\sigma^* = \sigma \circ \tau_{\mathrm{flip}}$ defined by
$\sigma^*(\alpha, \mathrm{b}) = \sigma(\alpha, \mathrm{e})$ and
$\sigma^*(\alpha, \mathrm{e}) = \sigma(\alpha, \mathrm{b})$. -/
@[expose] def dualIRScheme (σ : IRScheme 𝒜) : IRScheme 𝒜 := σ * flipLabelPerm

theorem dualIRScheme_def (σ : IRScheme 𝒜) : dualIRScheme σ = σ * flipLabelPerm := rfl

theorem dualIRScheme_apply (σ : IRScheme 𝒜) (l : IRLabel 𝒜) :
    dualIRScheme σ l = σ (l.1, l.2.flip) := rfl

@[simp] theorem dualIRScheme_apply_b (σ : IRScheme 𝒜) (α : 𝒜) :
    dualIRScheme σ (α, .b) = σ (α, .e) := rfl

@[simp] theorem dualIRScheme_apply_e (σ : IRScheme 𝒜) (α : 𝒜) :
    dualIRScheme σ (α, .e) = σ (α, .b) := rfl

/-- Duality is an involution on IRE schemes: `dualIRScheme (dualIRScheme σ) = σ`. -/
@[simp] theorem dualIRScheme_dualIRScheme (σ : IRScheme 𝒜) :
    dualIRScheme (dualIRScheme σ) = σ := by
  rw [dualIRScheme_def, dualIRScheme_def, mul_assoc, flipLabelPerm_mul_self, mul_one]

/-- Duality is involutive on `IRScheme 𝒜`. -/
theorem dualIRScheme_involutive : Function.Involutive (dualIRScheme (𝒜 := 𝒜)) :=
  dualIRScheme_dualIRScheme

/-- Duality is injective on `IRScheme 𝒜`. -/
theorem dualIRScheme_injective : Function.Injective (dualIRScheme (𝒜 := 𝒜)) :=
  dualIRScheme_involutive.injective

/-- Duality is bijective on `IRScheme 𝒜`. -/
theorem dualIRScheme_bijective : Function.Bijective (dualIRScheme (𝒜 := 𝒜)) :=
  dualIRScheme_involutive.bijective

@[simp] theorem dualIRScheme_eq_iff {σ τ : IRScheme 𝒜} :
    dualIRScheme σ = dualIRScheme τ ↔ σ = τ :=
  dualIRScheme_injective.eq_iff

/-- Inverse of the dual scheme `dualIRScheme σ` flips the side of `σ⁻¹ l`. -/
theorem symm_dualIRScheme_apply (σ : IRScheme 𝒜) (l : IRLabel 𝒜) :
    (dualIRScheme σ)⁻¹ l = ((σ⁻¹ l).1, (σ⁻¹ l).2.flip) := by
  rw [Equiv.Perm.inv_eq_iff_eq, dualIRScheme_apply]
  dsimp; rw [IRSide.flip_flip, Prod.mk.eta]; exact (σ.apply_symm_apply l).symm

end Duality

/-! ### 4. Concrete positive and non-positive witnesses -/

section Witnesses

/-- The single-letter swap scheme on `Unit` exchanging `((), .b)` and `((), .e)`. -/
@[expose] def unitSwapScheme : IRScheme Unit := flipLabelPerm

/-- Standard unit-interval endpoints `((), .b) ↦ 0` and `((), .e) ↦ 1` on `Unit`. -/
@[expose] def unitSwapEndpoints : IRLabel Unit → ℝ
  | ((), .b) => 0
  | ((), .e) => 1

/-- `(unitSwapScheme, unitSwapEndpoints)` is a positive 1-interval rearrangement ensemble of length
$1$. -/
theorem isPositiveIRE_unitSwapScheme : IsPositiveIRE unitSwapScheme unitSwapEndpoints := by
  rw [isPositiveIRE_iff, isAllowedIREndpoints_iff]
  exact ⟨fun _ ↦ by norm_num [unitSwapScheme, unitSwapEndpoints],
    fun _ ↦ by norm_num [ireLength_def, unitSwapScheme, unitSwapEndpoints]⟩

/-- `unitSwapScheme` is a positive IRE scheme. -/
theorem isPositiveIRScheme_unitSwapScheme : IsPositiveIRScheme unitSwapScheme :=
  ⟨unitSwapEndpoints, isPositiveIRE_unitSwapScheme⟩

/-- The dual of `unitSwapScheme` is the identity permutation on `IRLabel Unit`. -/
@[simp] theorem dualIRScheme_unitSwapScheme : dualIRScheme unitSwapScheme = 1 :=
  flipLabelPerm_mul_self

/-- The identity permutation on `IRLabel Unit` is not a positive IRE scheme, showing in particular
that `IsPositiveIRScheme` is not invariant under `dualIRScheme`. -/
theorem not_isPositiveIRScheme_one : ¬ IsPositiveIRScheme (1 : IRScheme Unit) :=
  not_isPositiveIRScheme_of_fixed_b (α := ()) rfl

end Witnesses

end Dynamics
