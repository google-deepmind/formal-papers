/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.NumberTheory.Padics.VanDerPut.Basic

import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.MahlerBasis.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Ultrametric Difference Quotients, Strict Differentiability, and Mahler Derivative Criteria

Over $\mathbb{Z}_p$, total disconnectedness destroys archimedean calculus rigidity: locally constant
indicators have vanishing derivative while being nonconstant, and pointwise differentiability with
continuous derivative fails to yield uniform two-point Taylor remainders. Following Schikhof, this
module develops strict continuous differentiability $C^1(\mathbb{Z}_p, E)$ via continuous extension
of the two-variable difference quotient to $\mathbb{Z}_p \times \mathbb{Z}_p$, proves its
equivalence with pointwise strict differentiability, establishes uniform Lipschitz and Taylor bounds
with algebraic and translation closure, proves Schikhof's Mahler series criterion and derivative
formula at $0$, and constructs canonical non-archimedean separating witnesses.

## Main declarations

* `PadicInt.HasPadicDerivAt`, `PadicInt.PadicDifferentiableAt`, `PadicInt.padicDeriv`: pointwise
  $p$-adic differentiability and totalized derivative on $\mathbb{Z}_p$.
* `PadicInt.HasStrictPadicDerivAt`, `PadicInt.diffQuotient`, `PadicInt.ContDiffOne`,
  `PadicInt.ContDiffOne.quotient`: strict $p$-adic differentiability, totalized difference quotient,
  $C^1(\mathbb{Z}_p, E)$, and its unique continuous two-variable difference-quotient extension.
* `PadicInt.contDiffOne_iff_forall_hasStrictPadicDerivAt`: equivalence between
  $C^1(\mathbb{Z}_p, E)$ and pointwise strict differentiability at every $a \in \mathbb{Z}_p$.
* `PadicInt.contDiffOneSubmodule`, `PadicInt.contDiffOneSubalgebra`: $\mathbb{Q}_p$-submodule and
  $\mathbb{Q}_p$-subalgebra structures on $C^1(\mathbb{Z}_p, E)$ and $C^1(\mathbb{Z}_p, A)$.
* `PadicInt.padicDifferentiableAt_zero_iff_tendsto_fwdDiff`,
  `PadicInt.hasPadicDerivAt_zero_of_tendsto_fwdDiff_succ`: Schikhof's Mahler series criterion and
  alternating series formula for $f'(0)$.
* `PadicInt.nonDiffMahlerWitness`: continuous Mahler series
  $\sum_{k=1}^\infty p^k \binom{x}{p^{2k}} \in C(\mathbb{Z}_p, \mathbb{Q}_p)$ not differentiable at
  $0$.
-/

public section

open Filter Topology ZeroAtInftyContinuousMap
open scoped fwdDiff ZeroAtInfty

namespace PadicInt

/-! ### 1. Pointwise derivatives, strict derivatives, difference quotients, and $C^1$ -/

section Defs

variable {p : ℕ} [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

private theorem tendsto_pow_p_nhds_zero :
    Tendsto (fun n : ℕ ↦ (p : ℤ_[p]) ^ n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt_one

private theorem coe_sub_ne_zero {x y : ℤ_[p]} (hxy : x ≠ y) : ((x - y : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
  fun h ↦ hxy (sub_eq_zero.mp (PadicInt.coe_inj.mp (by simpa using h)))

private theorem smul_inv_smul_sub_eq {x y : ℤ_[p]} (hxy : x ≠ y) (u : E) :
    ((x - y : ℤ_[p]) : ℚ_[p]) • (((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • u) = u :=
  (fun (c : ℚ_[p]) (hc : c ≠ 0) ↦ smul_inv_smul₀ hc u) _ (coe_sub_ne_zero hxy)

private theorem norm_inv_smul_sub_sub_le {x y : ℤ_[p]} (hxy : x ≠ y) {u v L : E} {ε : ℝ}
    (h : ‖u - v - ((x - y : ℤ_[p]) : ℚ_[p]) • L‖ ≤ ε * ‖x - y‖) :
    ‖((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (u - v) - L‖ ≤ ε := by
  have hgen : ∀ (c : ℚ_[p]), c ≠ 0 → c⁻¹ • (u - v) - L = c⁻¹ • (u - v - c • L) := fun c hc ↦ by
    rw [smul_sub c⁻¹ (u - v) (c • L), inv_smul_smul₀ hc]
  have heq := hgen _ (coe_sub_ne_zero hxy)
  rw [heq, norm_smul, norm_inv, PadicInt.norm_coe,
    inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)), mul_comm]
  exact h

/-- A map `f : ℤ_[p] → E` into a normed `ℚ_[p]`-vector space has pointwise `p`-adic derivative `L`
at `a` if `(x - a)⁻¹ • (f x - f a) → L` along `𝓝[≠] a`. -/
def HasPadicDerivAt (f : ℤ_[p] → E) (L : E) (a : ℤ_[p]) : Prop :=
  Tendsto (fun x : ℤ_[p] ↦ ((x - a : ℤ_[p]) : ℚ_[p])⁻¹ • (f x - f a)) (𝓝[≠] a) (𝓝 L)

/-- Unfolding characterization of `PadicInt.HasPadicDerivAt`. -/
@[simp, grind =]
theorem hasPadicDerivAt_iff {f : ℤ_[p] → E} {L : E} {a : ℤ_[p]} :
    HasPadicDerivAt f L a ↔
      Tendsto (fun x : ℤ_[p] ↦ ((x - a : ℤ_[p]) : ℚ_[p])⁻¹ • (f x - f a)) (𝓝[≠] a) (𝓝 L) :=
  Iff.rfl

/-- Every point `a : ℤ_[p]` is a non-isolated limit point of `ℤ_[p] \ {a}` (`a + p ^ n → a`). -/
theorem nhdsWithin_compl_singleton_neBot (a : ℤ_[p]) : (𝓝[≠] a).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.mp ?_
  have hconv : Tendsto (fun n : ℕ ↦ a + (p : ℤ_[p]) ^ n) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add (tendsto_pow_p_nhds_zero (p := p))
  exact mem_closure_of_tendsto hconv (Eventually.of_forall fun n ↦ by
    simp [pow_ne_zero n (NeZero.ne (p : ℤ_[p]))])

/-- Pointwise `p`-adic derivatives on `ℤ_[p]` are unique. -/
theorem HasPadicDerivAt.unique {f : ℤ_[p] → E} {L₁ L₂ : E} {a : ℤ_[p]}
    (h₁ : HasPadicDerivAt f L₁ a) (h₂ : HasPadicDerivAt f L₂ a) : L₁ = L₂ :=
  have := nhdsWithin_compl_singleton_neBot a
  tendsto_nhds_unique h₁ h₂

/-- Pointwise `p`-adic differentiability at `a` implies continuity at `a`. -/
theorem HasPadicDerivAt.continuousAt {f : ℤ_[p] → E} {L : E} {a : ℤ_[p]}
    (hf : HasPadicDerivAt f L a) : ContinuousAt f a := by
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have h0 : Tendsto (fun x : ℤ_[p] ↦ f x - f a) (𝓝[≠] a) (𝓝 0) := by
    have hc : Continuous (fun x : ℤ_[p] ↦ ((x - a : ℤ_[p]) : ℚ_[p])) :=
      PadicInt.isEmbedding_coe_ringHom.continuous.comp (continuous_id.sub continuous_const)
    have hca : Tendsto (fun x : ℤ_[p] ↦ ((x - a : ℤ_[p]) : ℚ_[p])) (𝓝 a) (𝓝 0) := by
      simpa using (hc.continuousAt (x := a)).tendsto
    have hmul := (hca.mono_left nhdsWithin_le_nhds).smul (hasPadicDerivAt_iff.mp hf)
    rw [zero_smul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact smul_inv_smul_sub_eq hx (f x - f a)
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp h0 ε hε
  refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
  by_cases hxa : x = a
  · subst hxa; simpa using hε
  · simpa [dist_eq_norm] using h hxa hx

/-- Difference quotients along `p ^ N` converge to `L` when `HasPadicDerivAt f L 0`. -/
theorem HasPadicDerivAt.tendsto_pow_smul_sub {f : ℤ_[p] → E} {L : E} (hf : HasPadicDerivAt f L 0) :
    Tendsto (fun N : ℕ ↦ ((p : ℚ_[p]) ^ N)⁻¹ • (f ((p : ℤ_[p]) ^ N) - f 0)) atTop (𝓝 L) := by
  have hpow : Tendsto (fun N : ℕ ↦ (p : ℤ_[p]) ^ N) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_p_nhds_zero (p := p),
      Eventually.of_forall fun N ↦ pow_ne_zero N (NeZero.ne (p : ℤ_[p]))⟩
  exact ((hasPadicDerivAt_iff.mp hf).comp hpow).congr fun N ↦ by simp

/-- Existence of a pointwise `p`-adic derivative of `f : ℤ_[p] → E` at `a`. -/
def PadicDifferentiableAt (f : ℤ_[p] → E) (a : ℤ_[p]) : Prop := ∃ L : E, HasPadicDerivAt f L a

/-- Unfolding characterization of `PadicInt.PadicDifferentiableAt`. -/
@[simp, grind =]
theorem padicDifferentiableAt_iff {f : ℤ_[p] → E} {a : ℤ_[p]} :
    PadicDifferentiableAt f a ↔ ∃ L : E, HasPadicDerivAt f L a := Iff.rfl

/-- Having a pointwise `p`-adic derivative `L` at `a` implies `PadicDifferentiableAt f a`. -/
theorem HasPadicDerivAt.padicDifferentiableAt {f : ℤ_[p] → E} {L : E} {a : ℤ_[p]}
    (hf : HasPadicDerivAt f L a) : PadicDifferentiableAt f a := ⟨L, hf⟩

/-- Totalized pointwise `p`-adic derivative of `f : ℤ_[p] → E` at `a`, equal to the unique
derivative when `PadicDifferentiableAt f a` holds and `0` otherwise. -/
noncomputable def padicDeriv (f : ℤ_[p] → E) (a : ℤ_[p]) : E :=
  @dite E (PadicDifferentiableAt f a) (Classical.propDecidable _)
    (fun h ↦ Exists.choose (padicDifferentiableAt_iff.mp h)) (fun _ ↦ 0)

/-- Definitional unfolding of `PadicInt.padicDeriv`. -/
theorem padicDeriv_def (f : ℤ_[p] → E) (a : ℤ_[p]) :
    padicDeriv f a = @dite E (PadicDifferentiableAt f a) (Classical.propDecidable _)
      (fun h ↦ Exists.choose (padicDifferentiableAt_iff.mp h)) (fun _ ↦ 0) := by
  rw [padicDeriv]

/-- If `f` is `p`-adically differentiable at `a`, then `padicDeriv f a` is its derivative at `a`. -/
theorem PadicDifferentiableAt.hasPadicDerivAt {f : ℤ_[p] → E} {a : ℤ_[p]}
    (hf : PadicDifferentiableAt f a) : HasPadicDerivAt f (padicDeriv f a) a := by
  classical
  rw [padicDeriv_def, dite_eq_left_of_eq_true (eq_true hf)]
  exact Exists.choose_spec (padicDifferentiableAt_iff.mp hf)

/-- If `f` has `p`-adic derivative `L` at `a`, then `padicDeriv f a = L`. -/
theorem HasPadicDerivAt.padicDeriv {f : ℤ_[p] → E} {L : E} {a : ℤ_[p]}
    (hf : HasPadicDerivAt f L a) : padicDeriv f a = L :=
  hf.padicDifferentiableAt.hasPadicDerivAt.unique hf

/-- When `f` is not differentiable at `a`, `padicDeriv f a = 0`. -/
theorem padicDeriv_eq_zero_of_not_differentiableAt {f : ℤ_[p] → E} {a : ℤ_[p]}
    (hf : ¬ PadicDifferentiableAt f a) : padicDeriv f a = 0 := by
  classical
  rw [padicDeriv_def, dite_eq_right_of_eq_false (eq_false hf)]

/-- Bourbaki--Schikhof strict `p`-adic differentiability of `f : ℤ_[p] → E` at `a`. -/
def HasStrictPadicDerivAt (f : ℤ_[p] → E) (L : E) (a : ℤ_[p]) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℤ_[p], ‖x - a‖ < δ → ‖y - a‖ < δ →
    ‖f x - f y - ((x - y : ℤ_[p]) : ℚ_[p]) • L‖ ≤ ε * ‖x - y‖

/-- Unfolding characterization of `PadicInt.HasStrictPadicDerivAt`. -/
@[simp, grind =]
theorem hasStrictPadicDerivAt_iff {f : ℤ_[p] → E} {L : E} {a : ℤ_[p]} :
    HasStrictPadicDerivAt f L a ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℤ_[p], ‖x - a‖ < δ → ‖y - a‖ < δ →
        ‖f x - f y - ((x - y : ℤ_[p]) : ℚ_[p]) • L‖ ≤ ε * ‖x - y‖ := Iff.rfl

/-- Strict `p`-adic differentiability at `a` implies pointwise differentiability at `a`. -/
theorem HasStrictPadicDerivAt.hasPadicDerivAt {f : ℤ_[p] → E} {L : E} {a : ℤ_[p]}
    (hf : HasStrictPadicDerivAt f L a) : HasPadicDerivAt f L a := by
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {x} hx hxa ↦ ?_⟩
  rw [dist_eq_norm] at hxa ⊢
  exact (norm_inv_smul_sub_sub_le hx (h x a hxa (by simpa using hδ))).trans_lt (half_lt_self hε)

/-- If `f` has strict `p`-adic derivative `L` at `a`, then `padicDeriv f a = L`. -/
theorem HasStrictPadicDerivAt.padicDeriv {f : ℤ_[p] → E} {L : E} {a : ℤ_[p]}
    (hf : HasStrictPadicDerivAt f L a) : padicDeriv f a = L := hf.hasPadicDerivAt.padicDeriv

/-- Strict `p`-adic differentiability at `a` implies continuity at `a`. -/
theorem HasStrictPadicDerivAt.continuousAt {f : ℤ_[p] → E} {L : E} {a : ℤ_[p]}
    (hf : HasStrictPadicDerivAt f L a) : ContinuousAt f a := hf.hasPadicDerivAt.continuousAt

/-- Totalized two-variable difference quotient `Φ₁ f (x, y)` on `ℤ_[p] × ℤ_[p]`, equal to
`(x - y)⁻¹ • (f x - f y)` for `x ≠ y` and `0` on the diagonal `x = y`. -/
noncomputable def diffQuotient (f : ℤ_[p] → E) (x y : ℤ_[p]) : E :=
  @ite E (x = y) (Classical.propDecidable _) 0 (((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f x - f y))

/-- Definitional unfolding of `PadicInt.diffQuotient`. -/
theorem diffQuotient_def (f : ℤ_[p] → E) (x y : ℤ_[p]) :
    diffQuotient f x y = @ite E (x = y) (Classical.propDecidable _) 0
      (((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f x - f y)) := by rw [diffQuotient]

/-- On the diagonal `x = y`, the totalized difference quotient vanishes. -/
@[simp, grind =]
theorem diffQuotient_self (f : ℤ_[p] → E) (x : ℤ_[p]) : diffQuotient f x x = 0 := by
  rw [diffQuotient_def, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- Off the diagonal `x ≠ y`, the totalized difference quotient equals `(x - y)⁻¹ • (f x - f y)`. -/
theorem diffQuotient_of_ne (f : ℤ_[p] → E) {x y : ℤ_[p]} (hxy : x ≠ y) :
    diffQuotient f x y = ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f x - f y) := by
  rw [diffQuotient_def, ite_eq_right_of_eq_false _ _ (eq_false hxy)]

/-- Symmetry of the totalized two-variable difference quotient. -/
theorem diffQuotient_comm (f : ℤ_[p] → E) (x y : ℤ_[p]) :
    diffQuotient f x y = diffQuotient f y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [diffQuotient_of_ne f hxy, diffQuotient_of_ne f (Ne.symm hxy)]
    have hneg : ((y - x : ℤ_[p]) : ℚ_[p]) = -((x - y : ℤ_[p]) : ℚ_[p]) := by
      rw [← neg_sub, PadicInt.coe_neg]
    have hinv : ∀ (c : ℚ_[p]), c⁻¹ • (f x - f y) = (-c)⁻¹ • (f y - f x) := fun c ↦ by
      rw [inv_neg, neg_smul, ← smul_neg, neg_sub]
    rw [hneg]; exact hinv _

/-- Schikhof's class `C^1(ℤ_[p], E)` of strictly continuously differentiable functions: maps whose
off-diagonal difference quotient extends continuously to `ℤ_[p] × ℤ_[p]`. -/
def ContDiffOne (f : ℤ_[p] → E) : Prop :=
  ∃ Φ : C(ℤ_[p] × ℤ_[p], E), ∀ x y : ℤ_[p], x ≠ y →
    Φ (x, y) = ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f x - f y)

/-- Unfolding characterization of `PadicInt.ContDiffOne`. -/
@[simp, grind =]
theorem contDiffOne_iff {f : ℤ_[p] → E} :
    ContDiffOne f ↔ ∃ Φ : C(ℤ_[p] × ℤ_[p], E), ∀ x y : ℤ_[p], x ≠ y →
      Φ (x, y) = ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f x - f y) := Iff.rfl

end Defs

/-! ### 2. Equivalence with strict differentiability, uniform Taylor bounds, and closure -/

section EquivAndUniformity

variable {p : ℕ} [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

/-- The off-diagonal `{q : ℤ_[p] × ℤ_[p] | q.1 ≠ q.2}` is dense in `ℤ_[p] × ℤ_[p]`. -/
theorem dense_offDiag_padicInt : Dense {q : ℤ_[p] × ℤ_[p] | q.1 ≠ q.2} := by
  rintro ⟨x, y⟩
  by_cases hxy : x ≠ y
  · exact subset_closure hxy
  · push Not at hxy; subst hxy
    have hconv : Tendsto (fun n : ℕ ↦ (x + (p : ℤ_[p]) ^ n, x)) atTop (𝓝 (x, x)) :=
      Tendsto.prodMk_nhds
        (by simpa using tendsto_const_nhds.add (tendsto_pow_p_nhds_zero (p := p)))
        tendsto_const_nhds
    exact mem_closure_of_tendsto hconv (Eventually.of_forall fun n ↦ by
      simp [pow_ne_zero n (NeZero.ne (p : ℤ_[p]))])

/-- Two continuous maps from `ℤ_[p] × ℤ_[p]` into a Hausdorff space agreeing off the diagonal are
equal everywhere. -/
theorem eq_of_continuous_offDiag {α : Type*} [TopologicalSpace α] [T2Space α]
    {Φ Ψ : C(ℤ_[p] × ℤ_[p], α)} (h : ∀ x y : ℤ_[p], x ≠ y → Φ (x, y) = Ψ (x, y)) : Φ = Ψ := by
  have hcl : IsClosed {q : ℤ_[p] × ℤ_[p] | Φ q = Ψ q} := isClosed_eq Φ.continuous Ψ.continuous
  have hsub : closure {q : ℤ_[p] × ℤ_[p] | q.1 ≠ q.2} ⊆ {q : ℤ_[p] × ℤ_[p] | Φ q = Ψ q} :=
    hcl.closure_subset_iff.mpr fun ⟨x, y⟩ hxy ↦ h x y hxy
  ext ⟨x, y⟩; exact hsub (dense_offDiag_padicInt (x, y))

/-- Unique continuous extension `Φ : C(ℤ_[p] × ℤ_[p], E)` of the difference quotient of
`f ∈ C^1(ℤ_[p], E)`. -/
noncomputable def ContDiffOne.quotient {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    C(ℤ_[p] × ℤ_[p], E) := Exists.choose (contDiffOne_iff.mp hf)

/-- Off the diagonal `x ≠ y`, `hf.quotient (x, y)` equals `(x - y)⁻¹ • (f x - f y)`. -/
theorem ContDiffOne.quotient_of_ne {f : ℤ_[p] → E} (hf : ContDiffOne f) {x y : ℤ_[p]}
    (hxy : x ≠ y) : hf.quotient (x, y) = ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f x - f y) :=
  Exists.choose_spec (contDiffOne_iff.mp hf) x y hxy

/-- Any continuous extension of the off-diagonal difference quotient of `f` equals `hf.quotient`. -/
theorem ContDiffOne.quotient_eq_of_offDiag {f : ℤ_[p] → E} (hf : ContDiffOne f)
    {Φ : C(ℤ_[p] × ℤ_[p], E)}
    (hΦ : ∀ x y : ℤ_[p], x ≠ y → Φ (x, y) = ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f x - f y)) :
    Φ = hf.quotient :=
  eq_of_continuous_offDiag fun x y hxy ↦ (hΦ x y hxy).trans (hf.quotient_of_ne hxy).symm

/-- Symmetry `Φ(x, y) = Φ(y, x)` of the continuous difference-quotient extension on `ℤ_[p]^2`. -/
theorem ContDiffOne.quotient_symm {f : ℤ_[p] → E} (hf : ContDiffOne f) (x y : ℤ_[p]) :
    hf.quotient (x, y) = hf.quotient (y, x) := by
  let Ψ : C(ℤ_[p] × ℤ_[p], E) := hf.quotient.comp ⟨Prod.swap, continuous_swap⟩
  have hΨ : Ψ = hf.quotient := eq_of_continuous_offDiag fun u v huv ↦ by
    change hf.quotient (v, u) = hf.quotient (u, v)
    rw [hf.quotient_of_ne (Ne.symm huv), ← diffQuotient_of_ne f (Ne.symm huv),
      diffQuotient_comm, diffQuotient_of_ne f huv, hf.quotient_of_ne huv]
  exact (DFunLike.congr_fun hΨ (x, y)).symm

/-- Exact two-point factorization `f x - f y = (x - y) • Φ(x, y)` for all `x, y : ℤ_[p]`. -/
theorem ContDiffOne.sub_eq_smul_quotient {f : ℤ_[p] → E} (hf : ContDiffOne f) (x y : ℤ_[p]) :
    f x - f y = ((x - y : ℤ_[p]) : ℚ_[p]) • hf.quotient (x, y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [hf.quotient_of_ne hxy, smul_inv_smul_sub_eq hxy]

/-- Every `f ∈ C^1(ℤ_[p], E)` has strict `p`-adic derivative `Φ(a, a)` at every `a : ℤ_[p]`. -/
theorem ContDiffOne.hasStrictPadicDerivAt {f : ℤ_[p] → E} (hf : ContDiffOne f) (a : ℤ_[p]) :
    HasStrictPadicDerivAt f (hf.quotient (a, a)) a := by
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ :=
    Metric.continuousAt_iff.mp (hf.quotient.continuous.continuousAt (x := (a, a))) ε hε
  refine ⟨δ, hδ, fun x y hx hy ↦ ?_⟩
  have hdist : dist (x, y) (a, a) < δ := by
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨by rwa [dist_eq_norm], by rwa [dist_eq_norm]⟩
  rw [hf.sub_eq_smul_quotient x y, ← smul_sub, norm_smul, PadicInt.norm_coe, mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hc hdist).le) (norm_nonneg _)

/-- On the diagonal, the continuous difference-quotient extension agrees with `padicDeriv f`. -/
theorem ContDiffOne.quotient_diag {f : ℤ_[p] → E} (hf : ContDiffOne f) (a : ℤ_[p]) :
    hf.quotient (a, a) = padicDeriv f a := (hf.hasStrictPadicDerivAt a).padicDeriv.symm

/-- Every `f ∈ C^1(ℤ_[p], E)` has pointwise `p`-adic derivative `padicDeriv f a` at every `a`. -/
theorem ContDiffOne.hasPadicDerivAt {f : ℤ_[p] → E} (hf : ContDiffOne f) (a : ℤ_[p]) :
    HasPadicDerivAt f (padicDeriv f a) a :=
  hf.quotient_diag a ▸ (hf.hasStrictPadicDerivAt a).hasPadicDerivAt

/-- For `f ∈ C^1(ℤ_[p], E)`, the derivative `padicDeriv f : ℤ_[p] → E` is continuous. -/
theorem ContDiffOne.continuous_padicDeriv {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    Continuous (padicDeriv f) :=
  (funext fun a ↦ (hf.quotient_diag a).symm) ▸
    hf.quotient.continuous.comp (continuous_id.prodMk continuous_id)

/-- Every `f ∈ C^1(ℤ_[p], E)` is continuous on `ℤ_[p]`. -/
theorem ContDiffOne.continuous {f : ℤ_[p] → E} (hf : ContDiffOne f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun a ↦ (hf.hasPadicDerivAt a).continuousAt

/-- Bundled continuous map associated to `f ∈ C^1(ℤ_[p], E)`. -/
def ContDiffOne.toContinuousMap {f : ℤ_[p] → E} (hf : ContDiffOne f) : C(ℤ_[p], E) :=
  ⟨f, hf.continuous⟩

/-- Coercing `hf.toContinuousMap` back to a function recovers `f`. -/
@[simp, grind =]
theorem ContDiffOne.coe_toContinuousMap {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    ⇑hf.toContinuousMap = f := by rw [ContDiffOne.toContinuousMap]; rfl

/-- Equivalence between `ContDiffOne f` (`f ∈ C^1(ℤ_[p], E)`) and pointwise strict `p`-adic
differentiability at every point of `ℤ_[p]`. -/
theorem contDiffOne_iff_forall_hasStrictPadicDerivAt {f : ℤ_[p] → E} :
    ContDiffOne f ↔ ∀ a : ℤ_[p], ∃ L : E, HasStrictPadicDerivAt f L a := by
  refine ⟨fun hf a ↦ ⟨hf.quotient (a, a), hf.hasStrictPadicDerivAt a⟩, fun hall ↦ ?_⟩
  classical
  choose L hL using hall
  have hcont_f : Continuous f := continuous_iff_continuousAt.mpr fun a ↦ (hL a).continuousAt
  let Φfun : ℤ_[p] × ℤ_[p] → E := fun q ↦
    if q.1 = q.2 then L q.1 else ((q.1 - q.2 : ℤ_[p]) : ℚ_[p])⁻¹ • (f q.1 - f q.2)
  have hΦ_diag : ∀ a : ℤ_[p], Φfun (a, a) = L a := fun a ↦ ite_eq_left rfl
  have hΦ_ne : ∀ {x y : ℤ_[p]}, x ≠ y →
      Φfun (x, y) = ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f x - f y) := fun hxy ↦ ite_eq_right hxy
  refine ⟨⟨Φfun, continuous_iff_continuousAt.mpr ?_⟩, fun x y hxy ↦ hΦ_ne hxy⟩
  rintro ⟨x₀, y₀⟩
  by_cases hxy₀ : x₀ = y₀
  · subst hxy₀
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hstrict⟩ := hL x₀ (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩
    rcases q with ⟨x, y⟩
    rw [Prod.dist_eq, max_lt_iff] at hq
    have hx : ‖x - x₀‖ < δ := by simpa only [dist_eq_norm] using hq.1
    have hy : ‖y - x₀‖ < δ := by simpa only [dist_eq_norm] using hq.2
    rw [dist_eq_norm, hΦ_diag x₀]
    by_cases hxy : x = y
    · subst hxy; rw [hΦ_diag x]
      obtain ⟨δx, hδx, hstrict_x⟩ := hL x (ε / 3) (by positivity)
      obtain ⟨k, hk⟩ := exists_pow_neg_lt p (lt_min (sub_pos.mpr hx) hδx)
      let z : ℤ_[p] := x + (p : ℤ_[p]) ^ k
      have hzx : z ≠ x := by simp [z, pow_ne_zero k (NeZero.ne (p : ℤ_[p]))]
      have hnorm_zx_lt : ‖z - x‖ < min (δ - ‖x - x₀‖) δx := by
        have hsub_zx : z - x = (p : ℤ_[p]) ^ k := by simp [z]
        rw [hsub_zx, norm_pow, norm_p]; simpa only [zpow_neg, zpow_natCast, inv_pow] using hk
      have hzx_δx : ‖z - x‖ < δx := hnorm_zx_lt.trans_le (min_le_right _ _)
      have hzx₀ : ‖z - x₀‖ < δ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub z x x₀, hnorm_zx_lt.trans_le (min_le_left _ _)]
      let Qzx : E := ((z - x : ℤ_[p]) : ℚ_[p])⁻¹ • (f z - f x)
      have hb1 : ‖L x - Qzx‖ ≤ ε / 3 := by
        rw [norm_sub_rev]
        exact norm_inv_smul_sub_sub_le hzx (hstrict_x z x hzx_δx (by simpa using hδx))
      have hb2 : ‖Qzx - L x₀‖ ≤ ε / 3 := norm_inv_smul_sub_sub_le hzx (hstrict z x hzx₀ hx)
      linarith [norm_sub_le_norm_sub_add_norm_sub (L x) Qzx (L x₀)]
    · rw [hΦ_ne hxy]; linarith [norm_inv_smul_sub_sub_le hxy (hstrict x y hx hy)]
  · have hopen : IsOpen {q : ℤ_[p] × ℤ_[p] | q.1 ≠ q.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    have hcont_at : ContinuousAt (fun q : ℤ_[p] × ℤ_[p] ↦
        ((q.1 - q.2 : ℤ_[p]) : ℚ_[p])⁻¹ • (f q.1 - f q.2)) (x₀, y₀) :=
      ContinuousAt.smul
        (ContinuousAt.inv₀ ((PadicInt.isEmbedding_coe_ringHom.continuous.comp
          (continuous_fst.sub continuous_snd)).continuousAt) (coe_sub_ne_zero hxy₀))
        (((hcont_f.comp continuous_fst).continuousAt).sub
          (hcont_f.comp continuous_snd).continuousAt)
    refine hcont_at.congr ?_
    filter_upwards [hopen.mem_nhds hxy₀] with ⟨x, y⟩ hxy
    exact (hΦ_ne hxy).symm

/-- Global Lipschitz bound for `f ∈ C^1(ℤ_[p], E)` deduced from compactness of `ℤ_[p] × ℤ_[p]`. -/
theorem ContDiffOne.exists_lipschitz {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℤ_[p], ‖f x - f y‖ ≤ M * ‖x - y‖ := by
  refine ⟨‖hf.quotient‖, norm_nonneg _, fun x y ↦ ?_⟩
  rw [hf.sub_eq_smul_quotient x y, norm_smul, PadicInt.norm_coe, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf.quotient.norm_coe_le_norm (x, y)) (norm_nonneg _)

/-- Uniform two-point Taylor remainder bound for `f ∈ C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.exists_uniform_taylor {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x y : ℤ_[p], ‖x - y‖ ≤ (p : ℝ) ^ (-(N : ℤ)) →
      ‖f x - f y - ((x - y : ℤ_[p]) : ℚ_[p]) • padicDeriv f y‖ ≤ ε * ‖x - y‖ := by
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf.quotient.continuous) ε hε
  obtain ⟨N, hN⟩ := exists_pow_neg_lt p hδ
  refine ⟨N, fun x y hxy ↦ ?_⟩
  have hdist : dist (x, y) (y, y) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]; exact hxy.trans_lt hN
  rw [hf.sub_eq_smul_quotient x y, ← hf.quotient_diag y, ← smul_sub, norm_smul,
    PadicInt.norm_coe, mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hδ_uc hdist).le)
    (norm_nonneg _)

end EquivAndUniformity

/-! ### 3. Algebraic, locally constant, translation, reflection, polynomial, and Mahler closure -/

section Closure

variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

/-- Every constant map `x ↦ c` belongs to `C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.const (c : E) : ContDiffOne (fun _ : ℤ_[p] ↦ c) := ⟨0, fun _ _ _ ↦ by simp⟩

/-- The pointwise `p`-adic derivative of a constant map is `0`. -/
@[simp]
theorem padicDeriv_const (c : E) (a : ℤ_[p]) : padicDeriv (fun _ : ℤ_[p] ↦ c) a = 0 :=
  HasPadicDerivAt.padicDeriv (by simpa [HasPadicDerivAt] using
    (tendsto_const_nhds (x := (0 : E)) (f := 𝓝[≠] a)))

/-- Coordinate scalar-multiple map `x ↦ (x : ℚ_[p]) • v` belongs to `C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.coord_smul (v : E) : ContDiffOne (fun x : ℤ_[p] ↦ (x : ℚ_[p]) • v) := by
  refine ⟨ContinuousMap.const _ v, fun x y hxy ↦ ?_⟩
  rw [ContinuousMap.const_apply, ← sub_smul, ← PadicInt.coe_sub]
  exact (fun (c : ℚ_[p]) (hc : c ≠ 0) ↦ (inv_smul_smul₀ hc v).symm) _ (coe_sub_ne_zero hxy)

/-- The coordinate scalar-multiple map `x ↦ (x : ℚ_[p]) • v` has strict `p`-adic derivative `v`
at every point `a : ℤ_[p]`. -/
theorem hasStrictPadicDerivAt_coord_smul (v : E) (a : ℤ_[p]) :
    HasStrictPadicDerivAt (fun x : ℤ_[p] ↦ (x : ℚ_[p]) • v) v a := by
  refine fun ε hε ↦ ⟨1, zero_lt_one, fun x y _ _ ↦ ?_⟩
  rw [← sub_smul, ← PadicInt.coe_sub, sub_self, norm_zero]
  exact mul_nonneg hε.le (norm_nonneg _)

/-- The pointwise `p`-adic derivative of `x ↦ (x : ℚ_[p]) • v` at `a` equals `v`. -/
@[simp]
theorem padicDeriv_coord_smul (v : E) (a : ℤ_[p]) :
    padicDeriv (fun x : ℤ_[p] ↦ (x : ℚ_[p]) • v) a = v :=
  (hasStrictPadicDerivAt_coord_smul v a).padicDeriv

/-- The canonical isometric inclusion `x ↦ (x : ℚ_[p])` belongs to `C^1(ℤ_[p], ℚ_[p])`. -/
theorem ContDiffOne.coe_padic : ContDiffOne (fun x : ℤ_[p] ↦ (x : ℚ_[p])) := by
  simpa using ContDiffOne.coord_smul (p := p) (1 : ℚ_[p])

/-- The canonical inclusion `x ↦ (x : ℚ_[p])` has strict `p`-adic derivative `1` at every `a`
(nontrivial positive witness for `HasStrictPadicDerivAt`). -/
theorem hasStrictPadicDerivAt_coe_padic (a : ℤ_[p]) :
    HasStrictPadicDerivAt (fun x : ℤ_[p] ↦ (x : ℚ_[p])) 1 a := by
  simpa using hasStrictPadicDerivAt_coord_smul (p := p) (1 : ℚ_[p]) a

/-- The canonical inclusion `x ↦ (x : ℚ_[p])` has pointwise `p`-adic derivative `1` at every `a`
(nontrivial positive witness for `HasPadicDerivAt`). -/
theorem hasPadicDerivAt_coe_padic (a : ℤ_[p]) :
    HasPadicDerivAt (fun x : ℤ_[p] ↦ (x : ℚ_[p])) 1 a :=
  (hasStrictPadicDerivAt_coe_padic a).hasPadicDerivAt

/-- The pointwise `p`-adic derivative of the canonical inclusion `x ↦ (x : ℚ_[p])` at `a` is `1`. -/
@[simp]
theorem padicDeriv_coe_padic (a : ℤ_[p]) :
    padicDeriv (fun x : ℤ_[p] ↦ (x : ℚ_[p])) a = 1 :=
  (hasStrictPadicDerivAt_coe_padic a).padicDeriv

private theorem exists_uniform_eq_of_isLocallyConstant {α : Type*} {f : ℤ_[p] → α}
    (hf : IsLocallyConstant f) :
    ∃ N : ℕ, ∀ x y : ℤ_[p], ‖x - y‖ ≤ (p : ℝ) ^ (-(N : ℤ)) → f x = f y := by
  have hdiag : IsOpen {q : ℤ_[p] × ℤ_[p] | f q.1 = f q.2} := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨x, y⟩ (hxy : f x = f y)
    exact ⟨(f ⁻¹' {f x}) ×ˢ (f ⁻¹' {f y}), fun ⟨_, _⟩ ⟨hu, hv⟩ ↦ hu.trans (hxy.trans hv.symm),
      (hf {f x}).prod (hf {f y}), ⟨rfl, rfl⟩⟩
  by_contra! hbad
  choose x y hnorm hne using hbad
  obtain ⟨⟨x₀, y₀⟩, _, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (fun N : ℕ ↦ Set.mem_univ (x N, y N))
  have hdiff := (Tendsto.fst_nhds hlim).sub (Tendsto.snd_nhds hlim)
  have hpow0 : Tendsto (fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
    have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
    simpa only [zpow_neg, zpow_natCast, ← inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hnorm0 : Tendsto (fun k : ℕ ↦ ‖x (φ k) - y (φ k)‖) atTop (𝓝 0) :=
    squeeze_zero (g := fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ))) (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hnorm (φ k)).trans
        (zpow_le_zpow_right₀ (mod_cast hp.out.one_lt.le) (neg_le_neg (mod_cast hφ.id_le k)))) hpow0
  have hxy₀ : x₀ = y₀ := sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hdiff.norm hnorm0))
  obtain ⟨k, hk⟩ := (hlim.eventually (hdiag.mem_nhds (by simp [hxy₀]))).exists
  exact hne (φ k) hk

/-- Every locally constant map `f : ℤ_[p] → E` has strict `p`-adic derivative `0` everywhere. -/
theorem hasStrictPadicDerivAt_zero_of_isLocallyConstant {f : ℤ_[p] → E}
    (hf : IsLocallyConstant f) (a : ℤ_[p]) : HasStrictPadicDerivAt f 0 a := by
  obtain ⟨N, hN⟩ := exists_uniform_eq_of_isLocallyConstant hf
  refine fun ε hε ↦ ⟨(p : ℝ) ^ (-(N : ℤ)), zpow_pos (mod_cast hp.out.pos) _, fun x y hx hy ↦ ?_⟩
  have hxy : ‖x - y‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
    have heq : x - y = (x - a) + (a - y) := by abel
    exact heq ▸ (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hx.le (norm_sub_rev y a ▸ hy.le))
  rw [hN x y hxy, sub_self, smul_zero, sub_self, norm_zero]
  exact mul_nonneg hε.le (norm_nonneg _)

/-- Every locally constant map `f : ℤ_[p] → E` belongs to `C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.of_isLocallyConstant {f : ℤ_[p] → E} (hf : IsLocallyConstant f) :
    ContDiffOne f :=
  contDiffOne_iff_forall_hasStrictPadicDerivAt.mpr fun a ↦
    ⟨0, hasStrictPadicDerivAt_zero_of_isLocallyConstant hf a⟩

/-- Every locally constant map `f : ℤ_[p] → E` has vanishing `p`-adic derivative everywhere. -/
theorem padicDeriv_eq_zero_of_isLocallyConstant {f : ℤ_[p] → E} (hf : IsLocallyConstant f)
    (a : ℤ_[p]) : padicDeriv f a = 0 :=
  (hasStrictPadicDerivAt_zero_of_isLocallyConstant hf a).padicDeriv

/-- Sum rule for pointwise `p`-adic derivatives. -/
theorem HasPadicDerivAt.add {f g : ℤ_[p] → E} {Lf Lg : E} {a : ℤ_[p]}
    (hf : HasPadicDerivAt f Lf a) (hg : HasPadicDerivAt g Lg a) :
    HasPadicDerivAt (f + g) (Lf + Lg) a := by
  rw [hasPadicDerivAt_iff] at hf hg ⊢
  exact (hf.add hg).congr fun x ↦ by simp only [Pi.add_apply, add_sub_add_comm, smul_add]

/-- Negation rule for pointwise `p`-adic derivatives. -/
theorem HasPadicDerivAt.neg {f : ℤ_[p] → E} {L : E} {a : ℤ_[p]}
    (hf : HasPadicDerivAt f L a) : HasPadicDerivAt (-f) (-L) a := by
  rw [hasPadicDerivAt_iff] at hf ⊢
  exact hf.neg.congr fun x ↦ by rw [Pi.neg_apply, Pi.neg_apply, ← smul_neg]; congr 1; abel

/-- Difference rule for pointwise `p`-adic derivatives. -/
theorem HasPadicDerivAt.sub {f g : ℤ_[p] → E} {Lf Lg : E} {a : ℤ_[p]}
    (hf : HasPadicDerivAt f Lf a) (hg : HasPadicDerivAt g Lg a) :
    HasPadicDerivAt (f - g) (Lf - Lg) a := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar-multiplication rule for pointwise `p`-adic derivatives. -/
theorem HasPadicDerivAt.const_smul {f : ℤ_[p] → E} {L : E} {a : ℤ_[p]} (c : ℚ_[p])
    (hf : HasPadicDerivAt f L a) : HasPadicDerivAt (c • f) (c • L) a := by
  rw [hasPadicDerivAt_iff] at hf ⊢
  exact (hf.const_smul c).congr fun x ↦ by rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_comm]

/-- Closure of `C^1(ℤ_[p], E)` under addition. -/
theorem ContDiffOne.add {f g : ℤ_[p] → E} (hf : ContDiffOne f) (hg : ContDiffOne g) :
    ContDiffOne (f + g) :=
  ⟨hf.quotient + hg.quotient, fun x y hxy ↦ by
    simp only [_root_.add_apply, Pi.add_apply, hf.quotient_of_ne hxy,
      hg.quotient_of_ne hxy, ← smul_add, add_sub_add_comm]⟩

/-- Closure of `C^1(ℤ_[p], E)` under negation. -/
theorem ContDiffOne.neg {f : ℤ_[p] → E} (hf : ContDiffOne f) : ContDiffOne (-f) :=
  ⟨-hf.quotient, fun x y hxy ↦ by
    simp only [_root_.neg_apply, Pi.neg_apply, hf.quotient_of_ne hxy, ← smul_neg]
    congr 1; abel⟩

/-- Closure of `C^1(ℤ_[p], E)` under subtraction. -/
theorem ContDiffOne.sub {f g : ℤ_[p] → E} (hf : ContDiffOne f) (hg : ContDiffOne g) :
    ContDiffOne (f - g) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `C^1(ℤ_[p], E)` under `ℚ_[p]`-scalar multiplication. -/
theorem ContDiffOne.smul {f : ℤ_[p] → E} (c : ℚ_[p]) (hf : ContDiffOne f) : ContDiffOne (c • f) :=
  ⟨c • hf.quotient, fun x y hxy ↦ by
    rw [_root_.smul_apply, Pi.smul_apply, Pi.smul_apply, hf.quotient_of_ne hxy,
      ← smul_sub, smul_comm]⟩

/-- Additivity of `padicDeriv` at a point where both functions are differentiable. -/
theorem padicDeriv_add {f g : ℤ_[p] → E} {a : ℤ_[p]}
    (hf : PadicDifferentiableAt f a) (hg : PadicDifferentiableAt g a) :
    padicDeriv (f + g) a = padicDeriv f a + padicDeriv g a :=
  (hf.hasPadicDerivAt.add hg.hasPadicDerivAt).padicDeriv

/-- The totalized `p`-adic derivative commutes with negation unconditionally. -/
theorem padicDeriv_neg (f : ℤ_[p] → E) (a : ℤ_[p]) : padicDeriv (-f) a = -padicDeriv f a := by
  by_cases hf : PadicDifferentiableAt f a
  · exact hf.hasPadicDerivAt.neg.padicDeriv
  · have hnf : ¬ PadicDifferentiableAt (-f) a := fun ⟨L, hL⟩ ↦
      hf ⟨-L, by simpa only [neg_neg] using hL.neg⟩
    rw [padicDeriv_eq_zero_of_not_differentiableAt hf,
      padicDeriv_eq_zero_of_not_differentiableAt hnf, neg_zero]

/-- Subtraction rule for `padicDeriv` at a point where both functions are differentiable. -/
theorem padicDeriv_sub {f g : ℤ_[p] → E} {a : ℤ_[p]}
    (hf : PadicDifferentiableAt f a) (hg : PadicDifferentiableAt g a) :
    padicDeriv (f - g) a = padicDeriv f a - padicDeriv g a :=
  (hf.hasPadicDerivAt.sub hg.hasPadicDerivAt).padicDeriv

/-- Homogeneity of `padicDeriv` under `ℚ_[p]`-scalar multiplication at a differentiable point. -/
theorem padicDeriv_smul {f : ℤ_[p] → E} {a : ℤ_[p]} (c : ℚ_[p]) (hf : PadicDifferentiableAt f a) :
    padicDeriv (c • f) a = c • padicDeriv f a := (hf.hasPadicDerivAt.const_smul c).padicDeriv

variable (p E) in
/-- The `ℚ_[p]`-submodule of strictly continuously differentiable maps `ℤ_[p] → E`. -/
def contDiffOneSubmodule : Submodule ℚ_[p] (ℤ_[p] → E) where
  carrier := {f | ContDiffOne f}
  zero_mem' := ContDiffOne.const 0
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- Membership in `contDiffOneSubmodule p E` is equivalent to `ContDiffOne`. -/
@[simp, grind =]
theorem mem_contDiffOneSubmodule {f : ℤ_[p] → E} :
    f ∈ contDiffOneSubmodule p E ↔ ContDiffOne f := Iff.rfl

/-- Right-translation closure of `C^1(ℤ_[p], E)`: `x ↦ f (x + z)` belongs to `C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.comp_add_right {f : ℤ_[p] → E} (hf : ContDiffOne f) (z : ℤ_[p]) :
    ContDiffOne (fun x : ℤ_[p] ↦ f (x + z)) := by
  refine ⟨hf.quotient.comp ⟨fun q ↦ (q.1 + z, q.2 + z),
    (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)⟩,
    fun x y hxy ↦ ?_⟩
  change hf.quotient (x + z, y + z) = _
  rw [hf.quotient_of_ne (fun h ↦ hxy (add_right_cancel h)), add_sub_add_right_eq_sub]

/-- Difference-quotient extension of a right translate `x ↦ f (x + z)` on `ℤ_[p] × ℤ_[p]`. -/
theorem ContDiffOne.quotient_comp_add_right {f : ℤ_[p] → E} (hf : ContDiffOne f)
    (z x y : ℤ_[p]) : (hf.comp_add_right z).quotient (x, y) = hf.quotient (x + z, y + z) := by
  have heq : hf.quotient.comp ⟨fun q ↦ (q.1 + z, q.2 + z),
      (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)⟩ =
      (hf.comp_add_right z).quotient :=
    (hf.comp_add_right z).quotient_eq_of_offDiag fun u v huv ↦ by
      change hf.quotient (u + z, v + z) = _
      rw [hf.quotient_of_ne (fun h ↦ huv (add_right_cancel h)), add_sub_add_right_eq_sub]
  exact (DFunLike.congr_fun heq (x, y)).symm

/-- Chain rule for right translation on `C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.padicDeriv_comp_add_right {f : ℤ_[p] → E} (hf : ContDiffOne f)
    (z a : ℤ_[p]) : padicDeriv (fun x : ℤ_[p] ↦ f (x + z)) a = padicDeriv f (a + z) := by
  rw [← (hf.comp_add_right z).quotient_diag a, hf.quotient_comp_add_right, hf.quotient_diag]

private theorem neg_quotient_comp_neg {f : ℤ_[p] → E} (hf : ContDiffOne f) {x y : ℤ_[p]}
    (hxy : x ≠ y) :
    -hf.quotient (-x, -y) = ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f (-x) - f (-y)) := by
  rw [hf.quotient_of_ne (fun h ↦ hxy (neg_inj.mp h))]
  have hsub : ((-x - -y : ℤ_[p]) : ℚ_[p]) = -((x - y : ℤ_[p]) : ℚ_[p]) := by
    have : (-x - -y : ℤ_[p]) = -(x - y) := by abel
    rw [this, PadicInt.coe_neg]
  have hinv : ∀ (c : ℚ_[p]), -((-c)⁻¹ • (f (-x) - f (-y))) = c⁻¹ • (f (-x) - f (-y)) :=
    fun c ↦ by rw [inv_neg, neg_smul, neg_neg]
  rw [hsub]; exact hinv _

/-- Reflection closure of `C^1(ℤ_[p], E)`: `x ↦ f (-x)` belongs to `C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.comp_neg {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    ContDiffOne (fun x : ℤ_[p] ↦ f (-x)) :=
  ⟨-(hf.quotient.comp ⟨fun q ↦ (-q.1, -q.2), continuous_fst.neg.prodMk continuous_snd.neg⟩),
    fun x y hxy ↦ by change -hf.quotient (-x, -y) = _; exact neg_quotient_comp_neg hf hxy⟩

/-- Difference-quotient extension of the reflection `x ↦ f (-x)` on `ℤ_[p] × ℤ_[p]`. -/
theorem ContDiffOne.quotient_comp_neg {f : ℤ_[p] → E} (hf : ContDiffOne f) (x y : ℤ_[p]) :
    hf.comp_neg.quotient (x, y) = -hf.quotient (-x, -y) := by
  have heq : -(hf.quotient.comp
      ⟨fun q ↦ (-q.1, -q.2), continuous_fst.neg.prodMk continuous_snd.neg⟩) =
      hf.comp_neg.quotient :=
    hf.comp_neg.quotient_eq_of_offDiag fun _ _ huv ↦ neg_quotient_comp_neg hf huv
  exact (DFunLike.congr_fun heq (x, y)).symm

/-- Chain rule for negation on `C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.padicDeriv_comp_neg {f : ℤ_[p] → E} (hf : ContDiffOne f) (a : ℤ_[p]) :
    padicDeriv (fun x : ℤ_[p] ↦ f (-x)) a = -padicDeriv f (-a) := by
  rw [← hf.comp_neg.quotient_diag a, hf.quotient_comp_neg, hf.quotient_diag]

end Closure

section AlgebraClosure

variable {p : ℕ} [Fact p.Prime]

/-- Product rule for pointwise `p`-adic derivatives in a normed `ℚ_[p]`-algebra `A`. -/
theorem HasPadicDerivAt.mul {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    {f g : ℤ_[p] → A} {Lf Lg : A} {a : ℤ_[p]}
    (hf : HasPadicDerivAt f Lf a) (hg : HasPadicDerivAt g Lg a) :
    HasPadicDerivAt (f * g) (Lf * g a + f a * Lg) a := by
  have hg_cont : Tendsto g (𝓝[≠] a) (𝓝 (g a)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hasPadicDerivAt_iff] at hf hg ⊢
  refine ((hf.mul hg_cont).add (tendsto_const_nhds.mul hg)).congr fun x ↦ ?_
  dsimp only [Pi.mul_apply]
  have halg : f x * g x - f a * g a = (f x - f a) * g x + f a * (g x - g a) := by noncomm_ring
  rw [halg, smul_add, smul_mul_assoc, mul_smul_comm]

/-- Closure of `C^1(ℤ_[p], A)` under multiplication in a normed `ℚ_[p]`-algebra `A`. -/
theorem ContDiffOne.mul {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    {f g : ℤ_[p] → A} (hf : ContDiffOne f) (hg : ContDiffOne g) : ContDiffOne (f * g) := by
  let gx : C(ℤ_[p] × ℤ_[p], A) := hg.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩
  let fy : C(ℤ_[p] × ℤ_[p], A) := hf.toContinuousMap.comp ⟨Prod.snd, continuous_snd⟩
  refine ⟨hf.quotient * gx + fy * hg.quotient, fun x y hxy ↦ ?_⟩
  change hf.quotient (x, y) * g x + f y * hg.quotient (x, y) =
    ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f x * g x - f y * g y)
  rw [hf.quotient_of_ne hxy, hg.quotient_of_ne hxy]
  have halg : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by noncomm_ring
  rw [halg, smul_add, smul_mul_assoc, mul_smul_comm]

/-- Leibniz rule for `padicDeriv` in a normed `ℚ_[p]`-algebra `A`. -/
theorem padicDeriv_mul {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    {f g : ℤ_[p] → A} {a : ℤ_[p]}
    (hf : PadicDifferentiableAt f a) (hg : PadicDifferentiableAt g a) :
    padicDeriv (f * g) a = padicDeriv f a * g a + f a * padicDeriv g a :=
  (hf.hasPadicDerivAt.mul hg.hasPadicDerivAt).padicDeriv

variable (p) in
/-- The `ℚ_[p]`-subalgebra of strictly continuously differentiable maps `ℤ_[p] → A`. -/
def contDiffOneSubalgebra (A : Type*) [NormedRing A] [NormedAlgebra ℚ_[p] A] :
    Subalgebra ℚ_[p] (ℤ_[p] → A) where
  carrier := {f | ContDiffOne f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := ContDiffOne.const 1
  add_mem' hf hg := hf.add hg
  zero_mem' := ContDiffOne.const 0
  algebraMap_mem' c := ContDiffOne.const (algebraMap ℚ_[p] A c)

/-- Membership in `contDiffOneSubalgebra p A` is equivalent to `ContDiffOne`. -/
@[simp, grind =]
theorem mem_contDiffOneSubalgebra {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    {f : ℤ_[p] → A} : f ∈ contDiffOneSubalgebra p A ↔ ContDiffOne f := Iff.rfl

/-- Closure of `C^1(ℤ_[p], A)` under natural powers. -/
theorem ContDiffOne.pow {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    {f : ℤ_[p] → A} (hf : ContDiffOne f) (n : ℕ) : ContDiffOne (f ^ n) :=
  (contDiffOneSubalgebra p A).pow_mem hf n

private theorem aeval_polynomial_aux {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
    (P : Polynomial A) :
    ContDiffOne (fun x : ℤ_[p] ↦ Polynomial.aeval (algebraMap ℚ_[p] A (x : ℚ_[p])) P) ∧
      ∀ a : ℤ_[p],
        HasPadicDerivAt (fun x : ℤ_[p] ↦ Polynomial.aeval (algebraMap ℚ_[p] A (x : ℚ_[p])) P)
          (Polynomial.aeval (algebraMap ℚ_[p] A (a : ℚ_[p])) (Polynomial.derivative P)) a := by
  induction P using Polynomial.induction_on with
  | C c =>
    simp only [Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.derivative_C, map_zero]
    exact ⟨ContDiffOne.const c,
      fun a ↦ by simpa using (ContDiffOne.const (p := p) c).hasPadicDerivAt a⟩
  | add P Q ihP ihQ =>
    simp only [map_add]; exact ⟨ihP.1.add ihQ.1, fun a ↦ (ihP.2 a).add (ihQ.2 a)⟩
  | monomial n c ih =>
    have halg_eq : (fun x : ℤ_[p] ↦ algebraMap ℚ_[p] A (x : ℚ_[p])) =
        fun x : ℤ_[p] ↦ (x : ℚ_[p]) • (1 : A) :=
      funext fun x ↦ Algebra.algebraMap_eq_smul_one (A := A) (x : ℚ_[p])
    have hX_c1 : ContDiffOne (fun x : ℤ_[p] ↦ algebraMap ℚ_[p] A (x : ℚ_[p])) :=
      halg_eq ▸ ContDiffOne.coord_smul 1
    have hX_deriv : ∀ a : ℤ_[p],
        HasPadicDerivAt (fun x : ℤ_[p] ↦ algebraMap ℚ_[p] A (x : ℚ_[p])) 1 a := fun a ↦
      halg_eq ▸ (hasStrictPadicDerivAt_coord_smul (1 : A) a).hasPadicDerivAt
    have hfn : (fun x : ℤ_[p] ↦ Polynomial.aeval (algebraMap ℚ_[p] A (x : ℚ_[p]))
        (Polynomial.C c * Polynomial.X ^ (n + 1))) =
        (fun x : ℤ_[p] ↦ Polynomial.aeval (algebraMap ℚ_[p] A (x : ℚ_[p]))
          (Polynomial.C c * Polynomial.X ^ n)) *
        (fun x : ℤ_[p] ↦ algebraMap ℚ_[p] A (x : ℚ_[p])) := by funext x; simp [pow_succ, mul_assoc]
    rw [hfn]
    refine ⟨ih.1.mul hX_c1, fun a ↦ ?_⟩
    have hder : Polynomial.derivative (Polynomial.C c * Polynomial.X ^ (n + 1)) =
        Polynomial.derivative (Polynomial.C c * Polynomial.X ^ n) * Polynomial.X +
          Polynomial.C c * Polynomial.X ^ n := by
      rw [pow_succ, ← mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
    rw [hder, map_add, map_mul, Polynomial.aeval_X]
    simpa only [mul_one] using (ih.2 a).mul (hX_deriv a)

/-- Every polynomial function `x ↦ P(x)` over a commutative normed `ℚ_[p]`-algebra `A` belongs to
`C^1(ℤ_[p], A)`. -/
theorem ContDiffOne.aeval_polynomial {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
    (P : Polynomial A) :
    ContDiffOne (fun x : ℤ_[p] ↦ Polynomial.aeval (algebraMap ℚ_[p] A (x : ℚ_[p])) P) :=
  (aeval_polynomial_aux P).1

/-- Pointwise `p`-adic derivative of a polynomial function `x ↦ P(x)` over `A`. -/
theorem padicDeriv_aeval_polynomial {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
    (P : Polynomial A) (a : ℤ_[p]) :
    padicDeriv (fun x : ℤ_[p] ↦ Polynomial.aeval (algebraMap ℚ_[p] A (x : ℚ_[p])) P) a =
      Polynomial.aeval (algebraMap ℚ_[p] A (a : ℚ_[p])) (Polynomial.derivative P) :=
  ((aeval_polynomial_aux P).2 a).padicDeriv

/-- Every `ℚ_[p]`-valued Mahler binomial function `x ↦ (mahler n x : ℚ_[p])` belongs to
`C^1(ℤ_[p], ℚ_[p])`. -/
theorem ContDiffOne.coe_mahler (n : ℕ) :
    ContDiffOne (fun x : ℤ_[p] ↦ ((mahler n x : ℤ_[p]) : ℚ_[p])) := by
  have heq : (fun x : ℤ_[p] ↦ ((mahler n x : ℤ_[p]) : ℚ_[p])) =
      (n.factorial : ℚ_[p])⁻¹ • fun x : ℤ_[p] ↦
        Polynomial.aeval (algebraMap ℚ_[p] ℚ_[p] (x : ℚ_[p])) (descPochhammer ℚ_[p] n) := by
    funext x
    have hfac := DFunLike.congr_fun (TauCeti.factorial_smul_mahler (p := p) n) x
    change n.factorial • mahler n x = (descPochhammer ℤ_[p] n).eval x at hfac
    have hc := congrArg (Coe.ringHom (p := p)) hfac
    rw [nsmul_eq_mul, map_mul, map_natCast, ← Polynomial.eval_map_apply, descPochhammer_map] at hc
    simp only [Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id]
    have hinv : ∀ (q r : ℚ_[p]), (n.factorial : ℚ_[p]) * q = r →
        q = (n.factorial : ℚ_[p])⁻¹ * r := fun q r hqr ↦ by
      rw [← hqr, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
    exact hinv _ _ hc
  exact heq ▸ (ContDiffOne.aeval_polynomial (descPochhammer ℚ_[p] n)).smul _

/-- Every Mahler binomial function `x ↦ (mahler n x : ℚ_[p]) • 1_A` in a normed `ℚ_[p]`-algebra
`A` belongs to `C^1(ℤ_[p], A)`. -/
theorem ContDiffOne.mahler_smul_one {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A] (n : ℕ) :
    ContDiffOne (fun x : ℤ_[p] ↦ ((mahler n x : ℤ_[p]) : ℚ_[p]) • (1 : A)) := by
  let hq := ContDiffOne.coe_mahler (p := p) n
  refine ⟨ContinuousMap.comp ⟨fun q ↦ q • (1 : A), continuous_id.smul continuous_const⟩ hq.quotient,
    fun x y hxy ↦ ?_⟩
  change hq.quotient (x, y) • (1 : A) = _
  rw [hq.quotient_of_ne hxy, smul_eq_mul, mul_smul, ← sub_smul]

end AlgebraClosure

/-! ### 4. Schikhof's Mahler series criterion for differentiability at zero -/

section MahlerCriterion

variable {p : ℕ} [Fact p.Prime]

/-- Binomial absorption identity `(k + 1) * mahler (k + 1) x = x * mahler k (x - 1)` in `ℤ_[p]`. -/
theorem mul_mahler_succ (k : ℕ) (x : ℤ_[p]) :
    ((k + 1 : ℕ) : ℤ_[p]) * mahler (k + 1) x = x * mahler k (x - 1) := by
  simpa only [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel, Nat.cast_one,
    nsmul_eq_mul, mahler_apply] using Ring.choose_smul_choose x (show 1 ≤ k + 1 by omega)

/-- Evaluation of the Mahler binomial function at `-1 : ℤ_[p]`: `mahler k (-1) = (-1) ^ k`. -/
@[simp]
theorem mahler_neg_one (k : ℕ) : mahler k (-1 : ℤ_[p]) = (-1 : ℤ_[p]) ^ k := by
  rw [mahler_apply, Ring.choose_neg', Ring.multichoose_one, Units.smul_def, zsmul_one,
    Int.negOnePow_def]; simp

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- Bridge identifying `(fwdDiff 1)^[n] f 0` with `mahlerEquiv E f n`. -/
theorem fwdDiff_iter_zero_eq_mahlerEquiv (f : C(ℤ_[p], E)) (n : ℕ) :
    (fwdDiff 1)^[n] f 0 = mahlerEquiv E f n := (congrFun (mahlerEquiv_apply f) n).symm

end Bridge

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

@[instance_reducible]
private noncomputable def instModulePadicIntOfPadicSpace : Module ℤ_[p] E :=
  Module.compHom E (algebraMap ℤ_[p] ℚ_[p])

private theorem isBoundedSMul_of_padicSpace :
    let _ : Module ℤ_[p] E := instModulePadicIntOfPadicSpace (p := p) (E := E)
    IsBoundedSMul ℤ_[p] E := by
  let _ : Module ℤ_[p] E := instModulePadicIntOfPadicSpace (p := p) (E := E)
  refine IsBoundedSMul.of_norm_smul_le fun c v ↦ ?_
  change ‖(algebraMap ℤ_[p] ℚ_[p] c) • v‖ ≤ ‖c‖ * ‖v‖
  rw [norm_smul, PadicInt.algebraMap_apply, PadicInt.norm_coe]

private theorem padicInt_smul_eq_coe_smul (c : ℤ_[p]) (v : E) :
    (let _ : Module ℤ_[p] E := instModulePadicIntOfPadicSpace (p := p) (E := E); c • v) =
      (c : ℚ_[p]) • v := by
  change (algebraMap ℤ_[p] ℚ_[p] c) • v = (c : ℚ_[p]) • v; rw [PadicInt.algebraMap_apply]

private theorem mahler_succ_coe_smul (k : ℕ) (x : ℤ_[p]) (v : E) :
    ((mahler (k + 1) x : ℤ_[p]) : ℚ_[p]) • v =
      (x : ℚ_[p]) • (((mahler k (x - 1) : ℤ_[p]) : ℚ_[p]) • (((k + 1 : ℕ) : ℚ_[p])⁻¹ • v)) := by
  have hc := congrArg (Coe.ringHom (p := p)) (mul_mahler_succ k x)
  rw [map_mul, map_mul, map_natCast] at hc
  have hgen : ∀ (q₁ q₂ q₃ : ℚ_[p]), ((k + 1 : ℕ) : ℚ_[p]) * q₁ = q₂ * q₃ →
      q₁ • v = q₂ • (q₃ • (((k + 1 : ℕ) : ℚ_[p])⁻¹ • v)) := fun q₁ q₂ q₃ hq ↦ by
    have hk0 : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hq1 : q₁ = q₂ * (q₃ * ((k + 1 : ℕ) : ℚ_[p])⁻¹) := by
      rw [← mul_assoc, ← hq, mul_comm _ q₁, mul_inv_cancel_right₀ hk0]
    rw [hq1, mul_smul, mul_smul]
  exact hgen _ _ _ hc

variable [IsUltrametricDist E] [CompleteSpace E]

private theorem hasSum_and_tendsto_of_hasPadicDerivAt_zero {f : C(ℤ_[p], E)} {L : E}
    (hf : HasPadicDerivAt f L 0) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0) atTop (𝓝 0) ∧
      HasSum (fun k : ℕ ↦
        (-1 : ℚ_[p]) ^ k • (((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0)) L := by
  classical
  let _ : Module ℤ_[p] E := instModulePadicIntOfPadicSpace (p := p) (E := E)
  have _ : IsBoundedSMul ℤ_[p] E := isBoundedSMul_of_padicSpace (p := p) (E := E)
  let hfun : ℤ_[p] → E := fun y ↦
    if y = -1 then L else ((y + 1 : ℤ_[p]) : ℚ_[p])⁻¹ • (f (y + 1) - f 0)
  have hhfun_neg_one : hfun (-1) = L := ite_eq_left rfl
  have hhfun_ne : ∀ {y : ℤ_[p]}, y ≠ -1 →
      hfun y = ((y + 1 : ℤ_[p]) : ℚ_[p])⁻¹ • (f (y + 1) - f 0) := fun hy ↦ ite_eq_right hy
  have hh_cont : Continuous hfun := by
    refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
    by_cases hy₀ : y₀ = -1
    · subst hy₀
      refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf ε hε
      refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
      by_cases hy1 : y = -1
      · subst hy1; simpa [hhfun_neg_one] using hε
      · have hy1' : y + 1 ≠ 0 := fun h0 ↦ hy1 (eq_neg_of_add_eq_zero_left h0)
        have hdist : dist (y + 1) 0 < δ := by
          rw [dist_eq_norm, sub_zero]; rwa [dist_eq_norm, sub_neg_eq_add] at hy
        simpa only [hhfun_ne hy1, hhfun_neg_one, sub_zero] using hlim hy1' hdist
    · have hne : ((y₀ + 1 : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun hc ↦
        hy₀ (eq_neg_of_add_eq_zero_left (PadicInt.coe_inj.mp (by simpa using hc)))
      have hc1 : ContinuousAt (fun y : ℤ_[p] ↦
          ((y + 1 : ℤ_[p]) : ℚ_[p])⁻¹ • (f (y + 1) - f 0)) y₀ :=
        ContinuousAt.smul
          (ContinuousAt.inv₀ ((PadicInt.isEmbedding_coe_ringHom.continuous.comp
            (continuous_id.add continuous_const)).continuousAt) hne)
          (((f.continuous.comp (continuous_id.add continuous_const)).continuousAt).sub
            continuousAt_const)
      refine hc1.congr ?_
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hy₀] with y hy
      exact (hhfun_ne hy).symm
  let h : C(ℤ_[p], E) := ⟨hfun, hh_cont⟩
  have hrel : ∀ x : ℤ_[p], f x = f 0 + (x : ℚ_[p]) • h (x - 1) := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · have hx1 : x - 1 ≠ -1 := fun h0 ↦ hx (by linear_combination h0)
      have hc : (x : ℚ_[p]) ≠ 0 := fun hc0 ↦ hx (PadicInt.coe_inj.mp (by simpa using hc0))
      have hhx : h (x - 1) = (x : ℚ_[p])⁻¹ • (f x - f 0) := by
        change hfun (x - 1) = _; rw [hhfun_ne hx1, sub_add_cancel]
      rw [hhx, (fun (q : ℚ_[p]) (hq : q ≠ 0) ↦ smul_inv_smul₀ hq (f x - f 0)) _ hc,
        add_sub_cancel]
  have hb_null : Tendsto (fun k : ℕ ↦ (fwdDiff 1)^[k] h 0) atTop (𝓝 0) := fwdDiff_tendsto_zero h
  let c_tail : C₀(ℕ, E) := mkOfDiscrete (fun k ↦ ((k + 1 : ℕ) : ℤ_[p]) • (fwdDiff 1)^[k] h 0) <| by
    rw [Nat.cofinite_eq_atTop]
    refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    filter_upwards [NormedAddGroup.tendsto_nhds_zero.mp hb_null ε hε] with k hk
    exact (norm_smul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_le_one _)).trans_lt hk)
  let c : C₀(ℕ, E) := cons (f 0) c_tail
  have hc_succ : ∀ k : ℕ, c (k + 1) = ((k + 1 : ℕ) : ℤ_[p]) • (fwdDiff 1)^[k] h 0 := fun k ↦
    (cons_apply_succ _ _ _).trans (congrFun (coe_mkOfDiscrete _ _) k)
  have hc_sum : (mahlerEquiv (p := p) E).symm c = f := by
    ext x
    rw [mahlerEquiv_symm_apply, mahlerSeries_apply (Nat.cofinite_eq_atTop ▸ c.tendsto_cofinite)]
    have hsum_h : HasSum (fun k : ℕ ↦ mahler k (x - 1) • (fwdDiff 1)^[k] h 0) (h (x - 1)) := by
      simpa only [mahlerTerm_apply] using hasSum_apply (hasSum_mahler h) (x - 1)
    have hterm_eq : ∀ k : ℕ, mahler (k + 1) x • c (k + 1) =
        (x : ℚ_[p]) • (mahler k (x - 1) • (fwdDiff 1)^[k] h 0) := fun k ↦ by
      rw [hc_succ k, ← mul_smul, padicInt_smul_eq_coe_smul, padicInt_smul_eq_coe_smul, smul_smul]
      congr 1
      have hm : ((mahler (k + 1) x * ((k + 1 : ℕ) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
          ((x * mahler k (x - 1) : ℤ_[p]) : ℚ_[p]) := by
        rw [mul_comm (mahler (k + 1) x), mul_mahler_succ]
      simpa only [PadicInt.coe_mul] using hm
    have hsum_full : HasSum (fun n : ℕ ↦ mahler n x • c n)
        (mahler 0 x • c 0 + (x : ℚ_[p]) • h (x - 1)) :=
      (hasSum_nat_add_iff' 1).mp <| by
        simpa only [Finset.sum_range_one, add_sub_cancel_left, hterm_eq] using
          hsum_h.const_smul (x : ℚ_[p])
    rw [hsum_full.tsum_eq, hrel x, cons_apply_zero]; simp [mahler_apply]
  have hcoeff : mahlerEquiv (p := p) E f = c := by
    rw [← hc_sum, LinearIsometryEquiv.apply_symm_apply]
  have ha_eq : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0 = (fwdDiff 1)^[k] h 0 := fun k ↦ by
    have hk := DFunLike.congr_fun hcoeff (k + 1)
    rw [← fwdDiff_iter_zero_eq_mahlerEquiv, hc_succ k] at hk
    rw [hk, padicInt_smul_eq_coe_smul, PadicInt.coe_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
  refine ⟨hb_null.congr fun k ↦ (ha_eq k).symm, ?_⟩
  have h_eval : HasSum (fun k : ℕ ↦ mahler k (-1 : ℤ_[p]) • (fwdDiff 1)^[k] h 0) (h (-1)) := by
    simpa only [mahlerTerm_apply] using hasSum_apply (hasSum_mahler h) (-1 : ℤ_[p])
  have hh_neg_one : h (-1) = L := hhfun_neg_one
  have hterm_neg : (fun k : ℕ ↦ mahler k (-1 : ℤ_[p]) • (fwdDiff 1)^[k] h 0) =
      fun k : ℕ ↦ (-1 : ℚ_[p]) ^ k • (((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0) := by
    funext k; rw [mahler_neg_one, padicInt_smul_eq_coe_smul, ← ha_eq k]; push_cast; rfl
  rwa [← hh_neg_one, ← hterm_neg]

private theorem hasPadicDerivAt_zero_of_tendsto_aux {f : C(ℤ_[p], E)}
    (hb : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0) atTop (𝓝 0)) :
    ∃ L : E, HasSum (fun k : ℕ ↦
        (-1 : ℚ_[p]) ^ k • (((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0)) L ∧
      HasPadicDerivAt f L 0 := by
  let _ : Module ℤ_[p] E := instModulePadicIntOfPadicSpace (p := p) (E := E)
  have _ : IsBoundedSMul ℤ_[p] E := isBoundedSMul_of_padicSpace (p := p) (E := E)
  let bseq : C₀(ℕ, E) := mkOfDiscrete
    (fun k ↦ ((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0) (Nat.cofinite_eq_atTop.symm ▸ hb)
  have hb_apply : ∀ k : ℕ, bseq k = ((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0 :=
    fun k ↦ congrFun (coe_mkOfDiscrete _ _) k
  let h : C(ℤ_[p], E) := (mahlerEquiv (p := p) E).symm bseq
  let g : C(ℤ_[p], E) := ⟨fun x ↦ f 0 + (x : ℚ_[p]) • h (x - 1),
    continuous_const.add (PadicInt.isEmbedding_coe_ringHom.continuous.smul
      (h.continuous.comp (continuous_id.sub continuous_const)))⟩
  have hg_eq_f : g = f := by
    suffices (mahlerEquiv (p := p) E).symm (mahlerEquiv (p := p) E f) = g by
      rw [LinearIsometryEquiv.symm_apply_apply] at this; exact this.symm
    ext x
    rw [mahlerEquiv_symm_apply,
      mahlerSeries_apply (Nat.cofinite_eq_atTop ▸ (mahlerEquiv (p := p) E f).tendsto_cofinite)]
    have hb_null : Tendsto bseq atTop (𝓝 0) := Nat.cofinite_eq_atTop ▸ bseq.tendsto_cofinite
    have hsum_h : HasSum (fun k : ℕ ↦ mahler k (x - 1) • bseq k) (h (x - 1)) := by
      simpa only [mahlerTerm_apply, mahlerEquiv_symm_apply, h] using
        hasSum_apply (hasSum_mahlerSeries (p := p) hb_null) (x - 1)
    have hterm_eq : ∀ k : ℕ, mahler (k + 1) x • (mahlerEquiv (p := p) E f) (k + 1) =
        (x : ℚ_[p]) • (mahler k (x - 1) • bseq k) := fun k ↦ by
      rw [← fwdDiff_iter_zero_eq_mahlerEquiv, hb_apply k,
        padicInt_smul_eq_coe_smul, padicInt_smul_eq_coe_smul]
      exact mahler_succ_coe_smul k x ((fwdDiff 1)^[k + 1] f 0)
    have hsum_full : HasSum (fun n : ℕ ↦ mahler n x • (mahlerEquiv (p := p) E f) n)
        (mahler 0 x • (mahlerEquiv (p := p) E f) 0 + (x : ℚ_[p]) • h (x - 1)) :=
      (hasSum_nat_add_iff' 1).mp <| by
        simpa only [Finset.sum_range_one, add_sub_cancel_left, hterm_eq] using
          hsum_h.const_smul (x : ℚ_[p])
    rw [hsum_full.tsum_eq, ← fwdDiff_iter_zero_eq_mahlerEquiv]
    change _ = f 0 + (x : ℚ_[p]) • h (x - 1); simp [mahler_apply]
  refine ⟨h (-1), ?_, ?_⟩
  · have hb_null : Tendsto bseq atTop (𝓝 0) := Nat.cofinite_eq_atTop ▸ bseq.tendsto_cofinite
    have h_eval : HasSum (fun k : ℕ ↦ mahler k (-1 : ℤ_[p]) • bseq k) (h (-1)) := by
      simpa only [mahlerTerm_apply, mahlerEquiv_symm_apply, h] using
        hasSum_apply (hasSum_mahlerSeries (p := p) hb_null) (-1 : ℤ_[p])
    have hterm_neg : (fun k : ℕ ↦ mahler k (-1 : ℤ_[p]) • bseq k) =
        fun k : ℕ ↦ (-1 : ℚ_[p]) ^ k • (((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0) := by
      funext k; rw [mahler_neg_one, padicInt_smul_eq_coe_smul, hb_apply k]; push_cast; rfl
    rwa [← hterm_neg]
  · have hc_comp : Continuous (fun x : ℤ_[p] ↦ h (x - 1)) := by fun_prop
    have hcont_h : Tendsto (fun x : ℤ_[p] ↦ h (x - 1)) (𝓝 0) (𝓝 (h (-1))) := by
      simpa only [zero_sub] using (hc_comp.continuousAt (x := 0)).tendsto
    refine (hcont_h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hfx : f x = f 0 + (x : ℚ_[p]) • h (x - 1) := by
      simpa [g] using (DFunLike.congr_fun hg_eq_f x).symm
    have hsub : f x - f 0 = (x : ℚ_[p]) • h (x - 1) := by rw [hfx, add_sub_cancel_left]
    have hc : (x : ℚ_[p]) ≠ 0 := fun hc0 ↦ hx (PadicInt.coe_inj.mp (by simpa using hc0))
    rw [hsub, sub_zero]
    exact ((fun (q : ℚ_[p]) (hq : q ≠ 0) ↦ inv_smul_smul₀ hq (h (x - 1))) (x : ℚ_[p]) hc).symm

/-- **Schikhof's Mahler series criterion at `0` (shifted index form)**: `f : C(ℤ_[p], E)` is
`p`-adically differentiable at `0` iff `(k + 1)⁻¹ • Δ^[k + 1] f 0 → 0` as `k → ∞`. -/
theorem padicDifferentiableAt_zero_iff_tendsto_fwdDiff_succ (f : C(ℤ_[p], E)) :
    PadicDifferentiableAt f 0 ↔
      Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0) atTop (𝓝 0) :=
  ⟨fun ⟨_, hL⟩ ↦ (hasSum_and_tendsto_of_hasPadicDerivAt_zero hL).1,
    fun hb ↦ let ⟨L, _, hL⟩ := hasPadicDerivAt_zero_of_tendsto_aux hb; ⟨L, hL⟩⟩

/-- **Schikhof's Mahler series criterion at `0`**: `f : C(ℤ_[p], E)` is `p`-adically differentiable
at `0` iff `n⁻¹ • Δ^[n] f 0 → 0` as `n → ∞`. -/
theorem padicDifferentiableAt_zero_iff_tendsto_fwdDiff (f : C(ℤ_[p], E)) :
    PadicDifferentiableAt f 0 ↔
      Tendsto (fun n : ℕ ↦ (n : ℚ_[p])⁻¹ • (fwdDiff 1)^[n] f 0) atTop (𝓝 0) := by
  rw [padicDifferentiableAt_zero_iff_tendsto_fwdDiff_succ,
    ← tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (n : ℚ_[p])⁻¹ • (fwdDiff 1)^[n] f 0) 1]

/-- **Schikhof's Mahler derivative formula at `0`**: when `(k + 1)⁻¹ • Δ^[k + 1] f 0 → 0`, the
alternating series `∑ (-1)^k (k + 1)⁻¹ • Δ^[k + 1] f 0` converges to `padicDeriv f 0`, which is the
pointwise `p`-adic derivative of `f` at `0`. -/
theorem hasPadicDerivAt_zero_of_tendsto_fwdDiff_succ {f : C(ℤ_[p], E)}
    (hb : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0) atTop (𝓝 0)) :
    HasSum (fun k : ℕ ↦
        (-1 : ℚ_[p]) ^ k • (((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0))
      (padicDeriv f 0) ∧
    HasPadicDerivAt f
      (∑' k : ℕ, (-1 : ℚ_[p]) ^ k • (((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0)) 0 := by
  obtain ⟨L, hsum, hderiv⟩ := hasPadicDerivAt_zero_of_tendsto_aux hb
  rw [hderiv.padicDeriv]; exact ⟨hsum, hsum.tsum_eq ▸ hderiv⟩

/-- Whenever `f : C(ℤ_[p], E)` is `p`-adically differentiable at `0`, the alternating Mahler series
`∑ (-1)^k (k + 1)⁻¹ • Δ^[k + 1] f 0` converges to `padicDeriv f 0`. -/
theorem hasSum_padicDeriv_zero_of_padicDifferentiableAt {f : C(ℤ_[p], E)}
    (hf : PadicDifferentiableAt f 0) :
    HasSum (fun k : ℕ ↦
        (-1 : ℚ_[p]) ^ k • (((k + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[k + 1] f 0))
      (padicDeriv f 0) :=
  (hasSum_and_tendsto_of_hasPadicDerivAt_zero hf.hasPadicDerivAt).2

end VectorSpace

end MahlerCriterion

/-! ### 5. Non-archimedean zero-derivative indicator and non-$C^1$ Mahler series witnesses -/

section Witnesses

variable (p : ℕ) [hp : Fact p.Prime]

private theorem isLocallyConstant_vanDerPutTerm {E : Type*} [TopologicalSpace E] [Zero E]
    (a : E) (n : ℕ) : IsLocallyConstant (vanDerPutTerm (p := p) a n) := by
  have heq : ⇑(vanDerPutTerm (p := p) a n) =
      (fun m : ℕ ↦ if m = n then a else 0) ∘ fun x : ℤ_[p] ↦ x.appr (p.digits n).length :=
    funext (vanDerPutTerm_apply a n)
  rw [heq]
  exact ((IsLocallyConstant.iff_continuous _).mpr (continuous_appr _)).comp _

/-- The van der Put basis indicator `e₁ = vanDerPutTerm 1 1` of the clopen ball `1 + pℤ_[p]`
belongs to `C^1(ℤ_[p], ℚ_[p])`. -/
theorem contDiffOne_vanDerPutTerm_one : ContDiffOne (vanDerPutTerm (p := p) (1 : ℚ_[p]) 1) :=
  ContDiffOne.of_isLocallyConstant (isLocallyConstant_vanDerPutTerm p 1 1)

/-- The van der Put indicator `e₁ = vanDerPutTerm 1 1` has identically zero `p`-adic derivative. -/
@[simp]
theorem padicDeriv_vanDerPutTerm_one (x : ℤ_[p]) :
    padicDeriv (vanDerPutTerm (p := p) (1 : ℚ_[p]) 1) x = 0 :=
  padicDeriv_eq_zero_of_isLocallyConstant (isLocallyConstant_vanDerPutTerm p 1 1) x

/-- Evaluation `e₁(1) = 1` for `e₁ = vanDerPutTerm 1 1`. -/
@[simp]
theorem vanDerPutTerm_one_apply_one : vanDerPutTerm (p := p) (1 : ℚ_[p]) 1 1 = 1 := by
  simpa using vanDerPutTerm_natCast_self (p := p) (1 : ℚ_[p]) 1

/-- Evaluation `e₁(0) = 0` for `e₁ = vanDerPutTerm 1 1`. -/
@[simp]
theorem vanDerPutTerm_one_apply_zero : vanDerPutTerm (p := p) (1 : ℚ_[p]) 1 0 = 0 := by
  simpa using vanDerPutTerm_natCast (p := p) (1 : ℚ_[p]) 1 0

/-- Non-constant `C^1(ℤ_[p], ℚ_[p])` witness with identically vanishing derivative. -/
theorem contDiffOne_and_padicDeriv_zero_vanDerPutTerm_one :
    ContDiffOne (vanDerPutTerm (p := p) (1 : ℚ_[p]) 1) ∧
      (∀ x : ℤ_[p], padicDeriv (vanDerPutTerm (p := p) (1 : ℚ_[p]) 1) x = 0) ∧
      vanDerPutTerm (p := p) (1 : ℚ_[p]) 1 1 = 1 ∧
      vanDerPutTerm (p := p) (1 : ℚ_[p]) 1 0 = 0 :=
  ⟨contDiffOne_vanDerPutTerm_one p, padicDeriv_vanDerPutTerm_one p,
    vanDerPutTerm_one_apply_one p, vanDerPutTerm_one_apply_zero p⟩

private noncomputable def nonDiffMahlerSeqFun (n : ℕ) : ℚ_[p] :=
  @ite ℚ_[p] (n ≠ 0 ∧ 2 ∣ Nat.log p n ∧ Nat.log p n ≠ 0 ∧ n = p ^ Nat.log p n)
    (Classical.propDecidable _) ((p : ℚ_[p]) ^ (Nat.log p n / 2)) 0

private noncomputable def nonDiffMahlerSeq : C₀(ℕ, ℚ_[p]) :=
  mkOfDiscrete (nonDiffMahlerSeqFun p) <| by
    rw [Nat.cofinite_eq_atTop]
    have hpow : Tendsto (fun k : ℕ ↦ ‖(p : ℚ_[p])‖ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (Padic.norm_p (p := p) ▸ inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
    refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
    filter_upwards [eventually_ge_atTop (p ^ (2 * max K 1))] with n hn
    dsimp only [nonDiffMahlerSeqFun]
    split_ifs with h
    · have hlog : 2 * max K 1 ≤ Nat.log p n := (Nat.le_log_iff_pow_le hp.out.one_lt h.1).mpr hn
      have hp_le : ‖(p : ℚ_[p])‖ ≤ 1 :=
        Padic.norm_p (p := p) ▸ inv_le_one_of_one_le₀ (mod_cast hp.out.one_le)
      rw [norm_pow]
      exact (pow_le_pow_of_le_one (norm_nonneg _) hp_le (by omega : K ≤ Nat.log p n / 2)).trans_lt
        hK
    · simpa using hε

private theorem nonDiffMahlerSeq_pow_two_mul {k : ℕ} (hk : 1 ≤ k) :
    nonDiffMahlerSeq p (p ^ (2 * k)) = (p : ℚ_[p]) ^ k := by
  rw [nonDiffMahlerSeq, coe_mkOfDiscrete, nonDiffMahlerSeqFun]
  have hlog : Nat.log p (p ^ (2 * k)) = 2 * k := Nat.log_pow hp.out.one_lt (2 * k)
  have hcond : p ^ (2 * k) ≠ 0 ∧ 2 ∣ Nat.log p (p ^ (2 * k)) ∧
      Nat.log p (p ^ (2 * k)) ≠ 0 ∧ p ^ (2 * k) = p ^ Nat.log p (p ^ (2 * k)) :=
    ⟨pow_ne_zero _ hp.out.ne_zero, by rw [hlog]; exact dvd_mul_right 2 k, by omega, by rw [hlog]⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hlog, Nat.mul_div_right _ two_pos]

/-- Continuous Mahler series `f(x) = ∑_{k=1}^∞ p^k (x choose p^{2k})` in `C(ℤ_[p], ℚ_[p])`,
constructed via `(mahlerEquiv ℚ_[p]).symm` from the null sequence assigning `p ^ k` at
`n = p ^ (2k)` (`k ≥ 1`) and `0` elsewhere. -/
noncomputable def nonDiffMahlerWitness : C(ℤ_[p], ℚ_[p]) :=
  (mahlerEquiv (p := p) ℚ_[p]).symm (nonDiffMahlerSeq p)

/-- At `n = p ^ (2k)` (`k ≥ 1`), the Mahler coefficient `Δ^[p^(2k)] f(0)` of
`nonDiffMahlerWitness p` equals `p ^ k`. -/
theorem fwdDiff_nonDiffMahlerWitness_pow_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (fwdDiff 1)^[p ^ (2 * k)] (nonDiffMahlerWitness p) 0 = (p : ℚ_[p]) ^ k := by
  rw [fwdDiff_iter_zero_eq_mahlerEquiv, nonDiffMahlerWitness,
    LinearIsometryEquiv.apply_symm_apply, nonDiffMahlerSeq_pow_two_mul p hk]

/-- The continuous Mahler series `nonDiffMahlerWitness p` is not `p`-adically differentiable at `0`
because `|p^{-2k} p^k|_p = p^k → ∞`. -/
theorem not_padicDifferentiableAt_zero_nonDiffMahlerWitness :
    ¬ PadicDifferentiableAt (nonDiffMahlerWitness p) 0 := by
  rw [padicDifferentiableAt_zero_iff_tendsto_fwdDiff]
  intro ht
  have hsub : Tendsto (fun k : ℕ ↦ p ^ (2 * (k + 1))) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by
      calc k ≤ 2 * (k + 1) := by omega
        _ ≤ p ^ (2 * (k + 1)) := (Nat.lt_pow_self hp.out.one_lt).le) tendsto_id
  have hc := (ht.comp hsub).norm; rw [norm_zero] at hc
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc 1 zero_lt_one
  specialize hK K le_rfl
  rw [Real.dist_0_eq_abs, abs_norm] at hK
  dsimp only [Function.comp_apply] at hK
  rw [fwdDiff_nonDiffMahlerWitness_pow_two_mul p (Nat.le_add_left 1 K), smul_eq_mul, norm_mul,
    norm_inv, Nat.cast_pow, norm_pow, norm_pow, Padic.norm_p] at hK
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hge : (1 : ℝ) ≤ ((p : ℝ)⁻¹ ^ (2 * (K + 1)))⁻¹ * (p : ℝ)⁻¹ ^ (K + 1) := by
    rw [inv_pow, inv_inv, two_mul, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hp_pos.ne', one_pow, mul_one]
    exact one_le_pow₀ (mod_cast hp.out.one_le)
  linarith

/-- For every `L : ℚ_[p]`, `nonDiffMahlerWitness p` does not have pointwise `p`-adic derivative
`L` at `0` (nontrivial negative witness for `HasPadicDerivAt`). -/
theorem not_hasPadicDerivAt_zero_nonDiffMahlerWitness (L : ℚ_[p]) :
    ¬ HasPadicDerivAt (nonDiffMahlerWitness p) L 0 :=
  fun h ↦ not_padicDifferentiableAt_zero_nonDiffMahlerWitness p h.padicDifferentiableAt

/-- For every `L : ℚ_[p]`, `nonDiffMahlerWitness p` does not have strict `p`-adic derivative `L`
at `0` (nontrivial negative witness for `HasStrictPadicDerivAt`). -/
theorem not_hasStrictPadicDerivAt_zero_nonDiffMahlerWitness (L : ℚ_[p]) :
    ¬ HasStrictPadicDerivAt (nonDiffMahlerWitness p) L 0 :=
  fun h ↦ not_hasPadicDerivAt_zero_nonDiffMahlerWitness p L h.hasPadicDerivAt

/-- The continuous Mahler series `nonDiffMahlerWitness p` does not belong to `C^1(ℤ_[p], ℚ_[p])`. -/
theorem not_contDiffOne_nonDiffMahlerWitness :
    ¬ ContDiffOne (nonDiffMahlerWitness p : ℤ_[p] → ℚ_[p]) :=
  fun hf ↦ not_padicDifferentiableAt_zero_nonDiffMahlerWitness p ⟨_, hf.hasPadicDerivAt 0⟩

end Witnesses

end PadicInt
