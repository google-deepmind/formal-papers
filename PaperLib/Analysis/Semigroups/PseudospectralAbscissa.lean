module

public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
public import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
public import TauCeti.Analysis.Semigroups.Identity
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

/-!
# Pseudospectral Abscissa and Domain Coercivity for Contraction Semigroups

This module formalizes the Gallagher–Gallay–Nier pseudospectral abscissa
`LinearPMap.pseudospectralAbscissa` of an unbounded complex-linear operator along the imaginary
axis `i ℝ`, the domain coercivity lower-bound criterion for complex generators of contraction
semigroups on complex Hilbert spaces, and concrete damped-scalar and identity witnesses on `ℂ`
under standard Lean axioms.

Given an unbounded complex-linear operator `H : X →ₗ.[ℂ] X` on a complex normed space `X`, its
pseudospectral abscissa is defined by `Ψ(H) = (⨆ ω : ℝ, ‖R(iω, H)‖)⁻¹` whenever `i ℝ ⊆ ρ(H)` and
`ω ↦ ‖R(iω, H)‖` is bounded above, and `Ψ(H) = 0` otherwise. Since `R(-z, -H) = -R(z, H)` and
`ω ↦ -ω` bijects `ℝ`, one has `Ψ(-H) = Ψ(H)`, reconciling the dissipative semigroup convention
`S(t) = e^{t A}` with the accretive operator convention `S(t) = e^{-t H}` (`H = -A`).

## Main declarations

* `LinearPMap.pseudospectralAbscissa` — pseudospectral abscissa `Ψ(H)` along `i ℝ`, with
  `pseudospectralAbscissa_def`, `pseudospectralAbscissa_eq_inv_iSup`,
  `pseudospectralAbscissa_eq_zero_of_not_mem_resolventSet`,
  `pseudospectralAbscissa_eq_zero_of_not_bddAbove`, `pseudospectralAbscissa_nonneg`,
  `pseudospectralAbscissa_of_subsingleton`, `pseudospectralAbscissa_neg`,
  `mem_resolventSet_imag_of_pseudospectralAbscissa_pos`,
  `bddAbove_norm_resolvent_imag_of_pseudospectralAbscissa_pos`,
  `norm_resolvent_imag_le_inv_pseudospectralAbscissa`, `pseudospectralAbscissa_mul_norm_le`,
  `inv_le_pseudospectralAbscissa_of_forall_norm_resolvent_le`, and
  `le_pseudospectralAbscissa_of_forall_norm_resolvent_le`.
* `TauCeti.Semigroups.ContractionSemigroup.re_inner_complexGenerator_nonpos`,
  `TauCeti.Semigroups.ContractionSemigroup.re_inner_self_complexGenerator_nonpos`,
  `TauCeti.Semigroups.ContractionSemigroup.mem_resolventSet_imag_of_forall_norm_le`,
  `TauCeti.Semigroups.ContractionSemigroup.norm_resolvent_imag_le_of_forall_norm_le`,
  `TauCeti.Semigroups.ContractionSemigroup.le_pseudospectralAbscissa_of_forall_norm_le`, and
  `TauCeti.Semigroups.ContractionSemigroup.le_pseudospectralAbscissa_neg_of_forall_norm_le` —
  domain coercivity criteria placing `i ℝ ⊆ ρ(A)` and bounding `Ψ(A)` and `Ψ(-A)` from below.
* `OperatorSemigroup.dampedScalarContractionSemigroup`,
  `OperatorSemigroup.pseudospectralAbscissa_dampedScalar_eq`, and
  `OperatorSemigroup.pseudospectralAbscissa_id_complex_eq_zero` — concrete witnesses on `ℂ`.

## References

* Te Li, Le Zhang, *Enhanced dissipation and Taylor dispersion by a parallel shear flow in an
  infinite cylinder with unbounded cross section*, arXiv:2510.13097 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped NNReal Topology InnerProductSpace

/-! ### Section 1: Pseudospectral abscissa along the imaginary axis -/

namespace LinearPMap

section PseudospectralAbscissa

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The **pseudospectral abscissa** `Ψ(H)` of an unbounded complex-linear operator `H : X →ₗ.[ℂ] X`
along the imaginary axis `i ℝ`: equal to `(⨆ ω : ℝ, ‖R(iω, H)‖)⁻¹` when `i ℝ ⊆ ρ(H)` and
`ω ↦ ‖R(iω, H)‖` is bounded above, and `0` otherwise. -/
def pseudospectralAbscissa (H : X →ₗ.[ℂ] X) : ℝ := by
  classical
  exact
    if (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ H.continuousResolventSet) ∧
        BddAbove (Set.range fun ω : ℝ ↦ ‖H.resolvent ((ω : ℂ) * Complex.I)‖)
    then (⨆ ω : ℝ, ‖H.resolvent ((ω : ℂ) * Complex.I)‖)⁻¹
    else 0

/-- Definitional unfolding of `LinearPMap.pseudospectralAbscissa`. -/
theorem pseudospectralAbscissa_def (H : X →ₗ.[ℂ] X) :
    H.pseudospectralAbscissa = by
      classical
      exact
        if (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ H.continuousResolventSet) ∧
            BddAbove (Set.range fun ω : ℝ ↦ ‖H.resolvent ((ω : ℂ) * Complex.I)‖)
        then (⨆ ω : ℝ, ‖H.resolvent ((ω : ℂ) * Complex.I)‖)⁻¹
        else 0 := by
  unfold pseudospectralAbscissa
  rfl

/-- Evaluation of `pseudospectralAbscissa` when `i ℝ ⊆ ρ(H)` and the imaginary-axis resolvent norm
is bounded above. -/
theorem pseudospectralAbscissa_eq_inv_iSup {H : X →ₗ.[ℂ] X}
    (hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ H.continuousResolventSet)
    (hbdd : BddAbove (Set.range fun ω : ℝ ↦ ‖H.resolvent ((ω : ℂ) * Complex.I)‖)) :
    H.pseudospectralAbscissa = (⨆ ω : ℝ, ‖H.resolvent ((ω : ℂ) * Complex.I)‖)⁻¹ := by
  classical
  rw [pseudospectralAbscissa_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hmem, hbdd⟩ h

/-- If some point on `i ℝ` lies outside `ρ(H)`, then `H.pseudospectralAbscissa = 0`. -/
theorem pseudospectralAbscissa_eq_zero_of_not_mem_resolventSet {H : X →ₗ.[ℂ] X} {ω : ℝ}
    (hnot : ((ω : ℂ) * Complex.I) ∉ H.continuousResolventSet) :
    H.pseudospectralAbscissa = 0 := by
  classical
  rw [pseudospectralAbscissa_def]
  split_ifs with h
  · exact absurd (h.1 ω) hnot
  · rfl

/-- If the imaginary-axis resolvent norm is not bounded above, then
`H.pseudospectralAbscissa = 0`. -/
theorem pseudospectralAbscissa_eq_zero_of_not_bddAbove {H : X →ₗ.[ℂ] X}
    (hnot : ¬ BddAbove (Set.range fun ω : ℝ ↦ ‖H.resolvent ((ω : ℂ) * Complex.I)‖)) :
    H.pseudospectralAbscissa = 0 := by
  classical
  rw [pseudospectralAbscissa_def]
  split_ifs with h
  · exact absurd h.2 hnot
  · rfl

/-- The pseudospectral abscissa is always nonnegative. -/
theorem pseudospectralAbscissa_nonneg (H : X →ₗ.[ℂ] X) : 0 ≤ H.pseudospectralAbscissa := by
  classical
  rw [pseudospectralAbscissa_def]
  split_ifs
  · exact inv_nonneg.mpr (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
  · exact le_rfl

/-- On a subsingleton space, `H.pseudospectralAbscissa = 0`. -/
@[simp]
theorem pseudospectralAbscissa_of_subsingleton [Subsingleton X] (H : X →ₗ.[ℂ] X) :
    H.pseudospectralAbscissa = 0 := by
  classical
  rw [pseudospectralAbscissa_def]
  split_ifs <;> simp

/-- Negating an unbounded operator preserves its pseudospectral abscissa: `Ψ(-H) = Ψ(H)`. -/
@[simp]
theorem pseudospectralAbscissa_neg (H : X →ₗ.[ℂ] X) :
    (-H).pseudospectralAbscissa = H.pseudospectralAbscissa := by
  classical
  have hmem_iff :
      (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ (-H).continuousResolventSet) ↔
        ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ H.continuousResolventSet := by
    refine ⟨fun h ω ↦ ?_, fun h ω ↦ ?_⟩
    · have h1 := h (-ω)
      have heq : (((-ω : ℝ) : ℂ) * Complex.I) = -((ω : ℂ) * Complex.I) := by push_cast; ring
      rwa [heq, LinearPMap.mem_continuousResolventSet_neg_iff] at h1
    · have heq : ((ω : ℂ) * Complex.I) = -(((-ω : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [heq]; exact LinearPMap.mem_continuousResolventSet_neg_iff.mpr (h (-ω))
  by_cases hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ H.continuousResolventSet
  · have hmem_neg := hmem_iff.mpr hmem
    have hnorm : ∀ ω : ℝ, ‖(-H).resolvent ((ω : ℂ) * Complex.I)‖ =
        ‖H.resolvent (((-ω : ℝ) : ℂ) * Complex.I)‖ := fun ω ↦ by
      have heq : ((ω : ℂ) * Complex.I) = -(((-ω : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [heq, LinearPMap.resolvent_neg (hmem (-ω)), norm_neg]
    have hrange : (Set.range fun ω : ℝ ↦ ‖(-H).resolvent ((ω : ℂ) * Complex.I)‖) =
        Set.range fun ω : ℝ ↦ ‖H.resolvent ((ω : ℂ) * Complex.I)‖ := by
      ext r; simp only [Set.mem_range, hnorm]
      exact ⟨fun ⟨ω, hω⟩ ↦ ⟨-ω, hω⟩, fun ⟨ω, hω⟩ ↦ ⟨-ω, by simpa using hω⟩⟩
    have hiSup : (⨆ ω : ℝ, ‖(-H).resolvent ((ω : ℂ) * Complex.I)‖) =
        ⨆ ω : ℝ, ‖H.resolvent ((ω : ℂ) * Complex.I)‖ := by
      simp_rw [hnorm]
      exact (Equiv.neg ℝ).iSup_comp
        (g := fun ω : ℝ ↦ ‖H.resolvent ((ω : ℂ) * Complex.I)‖)
    rw [pseudospectralAbscissa_def, pseudospectralAbscissa_def, hrange, hiSup]
    simp only [hmem, hmem_neg]
  · have hnot1 : ¬ ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ (-H).continuousResolventSet :=
      fun h ↦ hmem (hmem_iff.mp h)
    rw [pseudospectralAbscissa_def, pseudospectralAbscissa_def]
    split_ifs <;> tauto

/-- If `0 < H.pseudospectralAbscissa`, then the entire imaginary axis lies in `ρ(H)`. -/
theorem mem_resolventSet_imag_of_pseudospectralAbscissa_pos {H : X →ₗ.[ℂ] X}
    (h : 0 < H.pseudospectralAbscissa) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ H.continuousResolventSet := by
  by_contra hnot
  exact lt_irrefl 0 (pseudospectralAbscissa_eq_zero_of_not_mem_resolventSet hnot ▸ h)

/-- If `0 < H.pseudospectralAbscissa`, then `ω ↦ ‖R(iω, H)‖` is bounded above on `ℝ`. -/
theorem bddAbove_norm_resolvent_imag_of_pseudospectralAbscissa_pos {H : X →ₗ.[ℂ] X}
    (h : 0 < H.pseudospectralAbscissa) :
    BddAbove (Set.range fun ω : ℝ ↦ ‖H.resolvent ((ω : ℂ) * Complex.I)‖) := by
  by_contra hnot
  exact lt_irrefl 0 (pseudospectralAbscissa_eq_zero_of_not_bddAbove hnot ▸ h)

/-- If `0 < H.pseudospectralAbscissa`, then `‖R(iω, H)‖ ≤ (H.pseudospectralAbscissa)⁻¹` for every
`ω ∈ ℝ`. -/
theorem norm_resolvent_imag_le_inv_pseudospectralAbscissa {H : X →ₗ.[ℂ] X}
    (h : 0 < H.pseudospectralAbscissa) (ω : ℝ) :
    ‖H.resolvent ((ω : ℂ) * Complex.I)‖ ≤ H.pseudospectralAbscissa⁻¹ := by
  have hmem := mem_resolventSet_imag_of_pseudospectralAbscissa_pos h
  have hbdd := bddAbove_norm_resolvent_imag_of_pseudospectralAbscissa_pos h
  rw [pseudospectralAbscissa_eq_inv_iSup hmem hbdd, inv_inv]
  exact le_ciSup hbdd ω

/-- Unconditional domain coercivity inequality: for any partial linear operator `H : X →ₗ.[ℂ] X`,
`ω ∈ ℝ`, and `x ∈ D(H)`, one has `Ψ(H) * ‖x‖ ≤ ‖(iω) x - H x‖`. -/
theorem pseudospectralAbscissa_mul_norm_le (H : X →ₗ.[ℂ] X) (ω : ℝ) (x : H.domain) :
    H.pseudospectralAbscissa * ‖(x : X)‖ ≤ ‖((ω : ℂ) * Complex.I) • (x : X) - H x‖ := by
  rcases (pseudospectralAbscissa_nonneg H).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul]; exact norm_nonneg _
  · exact ((LinearPMap.isResolventAt_resolvent
      (mem_resolventSet_imag_of_pseudospectralAbscissa_pos hpos ω)).norm_le_inv_iff hpos).mp
        (norm_resolvent_imag_le_inv_pseudospectralAbscissa hpos ω) x

/-- On a nontrivial complex normed space, a uniform upper bound `K > 0` on `‖R(iω, H)‖` along
`i ℝ ⊆ ρ(H)` yields the lower bound `K⁻¹ ≤ H.pseudospectralAbscissa`. -/
theorem inv_le_pseudospectralAbscissa_of_forall_norm_resolvent_le [Nontrivial X]
    {H : X →ₗ.[ℂ] X} {K : ℝ} (hK : 0 < K)
    (hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ H.continuousResolventSet)
    (hbound : ∀ ω : ℝ, ‖H.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K) :
    K⁻¹ ≤ H.pseudospectralAbscissa := by
  have hbdd : BddAbove (Set.range fun ω : ℝ ↦ ‖H.resolvent ((ω : ℂ) * Complex.I)‖) :=
    ⟨K, by rintro _ ⟨ω, rfl⟩; exact hbound ω⟩
  rw [pseudospectralAbscissa_eq_inv_iSup hmem hbdd]
  obtain ⟨y, hy⟩ := exists_ne (0 : X)
  have h0 := hmem 0
  have hR_ne : H.resolvent (((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := fun hzero ↦ by
    have hright := LinearPMap.smul_sub_apply_resolvent h0 y
    have hRy : H.resolvent (((0 : ℝ) : ℂ) * Complex.I) y = 0 := by
      rw [hzero]; rfl
    have hdom0 : (⟨H.resolvent (((0 : ℝ) : ℂ) * Complex.I) y,
        LinearPMap.resolvent_mem_domain h0 y⟩ : H.domain) = 0 := Subtype.ext hRy
    have hH0 : H ⟨H.resolvent (((0 : ℝ) : ℂ) * Complex.I) y,
        LinearPMap.resolvent_mem_domain h0 y⟩ = 0 := by rw [hdom0, H.map_zero]
    rw [hH0, hRy, smul_zero, sub_zero] at hright
    exact hy hright.symm
  exact (inv_le_inv₀ hK ((norm_pos_iff.mpr hR_ne).trans_le (le_ciSup hbdd 0))).mpr (ciSup_le hbound)

/-- On a nontrivial complex normed space, a uniform bound `‖R(iω, H)‖ ≤ c⁻¹` (`c > 0`) along
`i ℝ ⊆ ρ(H)` yields `c ≤ H.pseudospectralAbscissa`. -/
theorem le_pseudospectralAbscissa_of_forall_norm_resolvent_le [Nontrivial X]
    {H : X →ₗ.[ℂ] X} {c : ℝ} (hc : 0 < c)
    (hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ H.continuousResolventSet)
    (hbound : ∀ ω : ℝ, ‖H.resolvent ((ω : ℂ) * Complex.I)‖ ≤ c⁻¹) :
    c ≤ H.pseudospectralAbscissa := by
  simpa only [inv_inv] using
    inv_le_pseudospectralAbscissa_of_forall_norm_resolvent_le (inv_pos.mpr hc) hmem hbound

end PseudospectralAbscissa

end LinearPMap

/-! ### Section 2: Coercivity lower-bound criterion for contraction semigroups -/

namespace TauCeti.Semigroups.ContractionSemigroup

section Coercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Dissipativity of the complex generator of a contraction semigroup on a complex Hilbert space:
`re ⟪A x, x⟫_ℂ ≤ 0` for every `x ∈ D(A)`. -/
theorem re_inner_complexGenerator_nonpos (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain) :
    (⟪S.toStronglyContinuousSemigroup.complexGenerator hS x, (x : H)⟫_ℂ).re ≤ 0 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let vx : H := (x : H)
  have hx : vx ∈ S.toStronglyContinuousSemigroup.generator.domain := by
    have hp : vx ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).domain := x.property
    rwa [S.toStronglyContinuousSemigroup.complexGenerator_domain hS,
      S.toStronglyContinuousSemigroup.mem_complexDomain_iff hS,
      ← S.toStronglyContinuousSemigroup.generator_domain] at hp
  have hreal := S.real_inner_generator_nonpos ⟨vx, hx⟩
  rw [real_inner_eq_re_inner] at hreal
  simpa using hreal

/-- Symmetric form `re ⟪x, A x⟫_ℂ ≤ 0` of complex-generator dissipativity. -/
theorem re_inner_self_complexGenerator_nonpos (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain) :
    (⟪(x : H), S.toStronglyContinuousSemigroup.complexGenerator hS x⟫_ℂ).re ≤ 0 := by
  rw [← Complex.conj_re, inner_conj_symm]
  exact S.re_inner_complexGenerator_nonpos hS x

variable [CompleteSpace H]

/-- **Imaginary-axis resolvent existence from domain coercivity**: if a complex-linear contraction
semigroup on a complex Hilbert space satisfies `c * ‖x‖ ≤ ‖(iω) x - A x‖` (`c > 0`) for all
`ω ∈ ℝ` and `x ∈ D(A)`, then `i ℝ ⊆ ρ(A)`. -/
theorem mem_resolventSet_imag_of_forall_norm_le (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ (ω : ℝ) (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
      c * ‖(x : H)‖ ≤ ‖((ω : ℂ) * Complex.I) • (x : H) -
        S.toStronglyContinuousSemigroup.complexGenerator hS x‖)
    (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈
      (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet := by
  set A := S.toStronglyContinuousSemigroup.complexGenerator hS
  set σ : ℝ := c / 2
  have hσ : 0 < σ := half_pos hc
  set z₀ : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
  have hz₀_mem : z₀ ∈ A.continuousResolventSet :=
    S.toStronglyContinuousSemigroup.mem_continuousResolventSet_complexGenerator hS S.hasGrowthBound
      (by simp [z₀, hσ])
  have hz₀_coer : ∀ x : A.domain, c * ‖(x : H)‖ ≤ ‖z₀ • (x : H) - A x‖ := fun x ↦ by
    set u : H := (σ : ℂ) • (x : H)
    set v : H := ((ω : ℂ) * Complex.I) • (x : H) - A x
    have hsplit : z₀ • (x : H) - A x = u + v := by
      dsimp only [z₀, u, v]; rw [add_smul, add_sub_assoc]
    have hre_nonneg : 0 ≤ RCLike.re ⟪u, v⟫_ℂ := by
      dsimp only [u, v]
      rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hdiss := S.re_inner_self_complexGenerator_nonpos hS x
      have him : (((ω : ℂ) * Complex.I) * ((‖(x : H)‖ : ℂ) ^ 2)).re = 0 := by simp [sq]
      change 0 ≤ ((starRingEnd ℂ (σ : ℂ)) *
        (((ω : ℂ) * Complex.I) * ((‖(x : H)‖ : ℂ) ^ 2) - ⟪(x : H), A x⟫_ℂ)).re
      rw [Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.sub_re, him, zero_sub]
      exact mul_nonneg hσ.le (neg_nonneg.mpr hdiss)
    have hsq : (c * ‖(x : H)‖) ^ 2 ≤ ‖z₀ • (x : H) - A x‖ ^ 2 := by
      calc (c * ‖(x : H)‖) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hcoer ω x) 2
        _ ≤ ‖u‖ ^ 2 + 2 * RCLike.re ⟪u, v⟫_ℂ + ‖v‖ ^ 2 := by linarith [sq_nonneg ‖u‖]
        _ = ‖z₀ • (x : H) - A x‖ ^ 2 := by rw [← norm_add_sq (𝕜 := ℂ) u v, hsplit]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  have hRz₀ : ‖A.resolvent z₀‖ ≤ c⁻¹ :=
    (LinearPMap.isResolventAt_resolvent hz₀_mem).norm_le_inv hc hz₀_coer
  have hnorm_sub : ‖((ω : ℂ) * Complex.I) - z₀‖ = σ := by
    rw [show ((ω : ℂ) * Complex.I) - z₀ = -(σ : ℂ) by dsimp only [z₀]; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg hσ.le]
  have hlt_one : ‖((ω : ℂ) * Complex.I) - z₀‖ * ‖A.resolvent z₀‖ < 1 := by
    rw [hnorm_sub]
    calc σ * ‖A.resolvent z₀‖
        ≤ (c / 2) * c⁻¹ := mul_le_mul_of_nonneg_left hRz₀ hσ.le
      _ < 1 := by field_simp [hc.ne']; norm_num
  exact TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hz₀_mem hlt_one

/-- Under the hypotheses of `mem_resolventSet_imag_of_forall_norm_le`, the imaginary-axis resolvent
satisfies `‖R(iω, A)‖ ≤ c⁻¹` for every `ω ∈ ℝ`. -/
theorem norm_resolvent_imag_le_of_forall_norm_le (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ (ω : ℝ) (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
      c * ‖(x : H)‖ ≤ ‖((ω : ℂ) * Complex.I) • (x : H) -
        S.toStronglyContinuousSemigroup.complexGenerator hS x‖)
    (ω : ℝ) :
    ‖(S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
      ((ω : ℂ) * Complex.I)‖ ≤ c⁻¹ :=
  (LinearPMap.isResolventAt_resolvent
    (S.mem_resolventSet_imag_of_forall_norm_le hS hc hcoer ω)).norm_le_inv hc (hcoer ω)

/-- **Coercivity lower-bound criterion (`A` form)**: on a nontrivial complex Hilbert space, if
`c > 0` and `c * ‖x‖ ≤ ‖(iω) x - A x‖` for all `ω ∈ ℝ` and `x ∈ D(A)`, then
`c ≤ A.pseudospectralAbscissa`. -/
theorem le_pseudospectralAbscissa_of_forall_norm_le [Nontrivial H] (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ (ω : ℝ) (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
      c * ‖(x : H)‖ ≤ ‖((ω : ℂ) * Complex.I) • (x : H) -
        S.toStronglyContinuousSemigroup.complexGenerator hS x‖) :
    c ≤ (S.toStronglyContinuousSemigroup.complexGenerator hS).pseudospectralAbscissa :=
  LinearPMap.le_pseudospectralAbscissa_of_forall_norm_resolvent_le hc
    (S.mem_resolventSet_imag_of_forall_norm_le hS hc hcoer)
    (S.norm_resolvent_imag_le_of_forall_norm_le hS hc hcoer)

/-- **Coercivity lower-bound criterion (`-A` accretive form)**: on a nontrivial complex Hilbert
space, if `c > 0` and `c * ‖x‖ ≤ ‖(-A) x - (iω) x‖` for all `ω ∈ ℝ` and `x ∈ D(-A)`, then
`c ≤ (-A).pseudospectralAbscissa`. -/
theorem le_pseudospectralAbscissa_neg_of_forall_norm_le [Nontrivial H]
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ (ω : ℝ) (x : (-S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
      c * ‖(x : H)‖ ≤ ‖(-S.toStronglyContinuousSemigroup.complexGenerator hS) x -
        ((ω : ℂ) * Complex.I) • (x : H)‖) :
    c ≤ (-S.toStronglyContinuousSemigroup.complexGenerator hS).pseudospectralAbscissa := by
  rw [LinearPMap.pseudospectralAbscissa_neg]
  refine S.le_pseudospectralAbscissa_of_forall_norm_le hS hc fun ω x ↦ ?_
  have h1 := hcoer (-ω) x
  have heq : (-S.toStronglyContinuousSemigroup.complexGenerator hS) x -
      (((-ω : ℝ) : ℂ) * Complex.I) • (x : H) =
      ((ω : ℂ) * Complex.I) • (x : H) -
        S.toStronglyContinuousSemigroup.complexGenerator hS x := by
    simp only [LinearPMap.neg_apply, Complex.ofReal_neg, neg_mul, neg_smul]; abel
  rwa [heq] at h1

end Coercivity

end TauCeti.Semigroups.ContractionSemigroup

/-! ### Section 3: Concrete witnesses on `ℂ` -/

namespace OperatorSemigroup

open TauCeti.Semigroups

private lemma linearPMap_apply_of_eq {X : Type*} [AddCommGroup X] [Module ℂ X]
    {A B : X →ₗ.[ℂ] X} (h : A = B) (v : X) (hv : v ∈ A.domain) :
    A ⟨v, hv⟩ = B ⟨v, h ▸ hv⟩ := by
  subst h; rfl

/-- The damped complex scalar contraction semigroup `t ↦ exp (-α t) • id` on `ℂ` for `α ≥ 0`. -/
def dampedScalarContractionSemigroup (α : ℝ) (hα : 0 ≤ α) : ContractionSemigroup ℂ where
  toStronglyContinuousSemigroup := (StronglyContinuousSemigroup.id ℂ).expShift α
  contracting t := by
    change ‖(StronglyContinuousSemigroup.id ℂ).expShift α t‖ ≤ 1
    rw [StronglyContinuousSemigroup.expShift_apply, StronglyContinuousSemigroup.id_apply]
    calc ‖Real.exp (-(α * (t : ℝ))) • ContinuousLinearMap.id ℝ ℂ‖
        ≤ ‖Real.exp (-(α * (t : ℝ)))‖ * ‖ContinuousLinearMap.id ℝ ℂ‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ Real.exp (-(α * (t : ℝ))) * 1 := by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_nonneg _)
      _ ≤ 1 := by
          rw [mul_one, ← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith [mul_nonneg hα t.coe_nonneg])

@[simp]
theorem dampedScalarContractionSemigroup_toStronglyContinuousSemigroup (α : ℝ) (hα : 0 ≤ α) :
    (dampedScalarContractionSemigroup α hα).toStronglyContinuousSemigroup =
      (StronglyContinuousSemigroup.id ℂ).expShift α := by rfl

/-- The damped scalar contraction semigroup on `ℂ` is complex linear. -/
theorem dampedScalarContractionSemigroup_isComplexLinear (α : ℝ) (hα : 0 ≤ α) :
    (dampedScalarContractionSemigroup α hα).toStronglyContinuousSemigroup.IsComplexLinear :=
  StronglyContinuousSemigroup.isComplexLinear_iff _ |>.mpr fun t (z x : ℂ) ↦ by
    simp [dampedScalarContractionSemigroup]
    ring

/-- The complex generator of `dampedScalarContractionSemigroup α hα` on `ℂ` is the everywhere
defined scalar multiplication map `x ↦ -(α : ℂ) * x`. -/
theorem dampedScalarContractionSemigroup_complexGenerator (α : ℝ) (hα : 0 ≤ α) :
    (dampedScalarContractionSemigroup α hα).toStronglyContinuousSemigroup.complexGenerator
        (dampedScalarContractionSemigroup_isComplexLinear α hα) =
      ((-(α : ℂ) • ContinuousLinearMap.id ℂ ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤ := by
  refine StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars _ _ ?_
  change ((StronglyContinuousSemigroup.id ℂ).expShift α).generator = _
  rw [StronglyContinuousSemigroup.generator_expShift,
    StronglyContinuousSemigroup.id_generator_eq_zero]
  refine LinearPMap.ext (by ext x; simp) fun x _ _ ↦ ?_
  rw [LinearPMap.subScalar_apply, LinearPMap.restrictScalars_apply]
  simp [Complex.real_smul]

/-- **Positive witness on `ℂ`**: for `α > 0`, the damped scalar contraction semigroup
`S_α(t) = exp (-α t)` has exact pseudospectral abscissa `Ψ(A_α) = α`. -/
theorem pseudospectralAbscissa_dampedScalar_eq {α : ℝ} (hα : 0 < α) :
    ((dampedScalarContractionSemigroup α hα.le).toStronglyContinuousSemigroup.complexGenerator
      (dampedScalarContractionSemigroup_isComplexLinear α hα.le)).pseudospectralAbscissa = α := by
  set S := dampedScalarContractionSemigroup α hα.le
  set hS := dampedScalarContractionSemigroup_isComplexLinear α hα.le
  set A := S.toStronglyContinuousSemigroup.complexGenerator hS
  have hA_eq : A = ((-(α : ℂ) • ContinuousLinearMap.id ℂ ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤ :=
    dampedScalarContractionSemigroup_complexGenerator α hα.le
  have hval : ∀ (v : ℂ) (hv : v ∈ A.domain), A ⟨v, hv⟩ = -(α : ℂ) * v := fun v hv ↦ by
    rw [linearPMap_apply_of_eq hA_eq v hv]; simp
  apply le_antisymm
  · have h1 : (1 : ℂ) ∈ A.domain := by rw [hA_eq]; trivial
    have hle := A.pseudospectralAbscissa_mul_norm_le 0 ⟨1, h1⟩
    rw [norm_one, mul_one, hval 1 h1, mul_one] at hle
    simpa [abs_of_pos hα] using hle
  · refine S.le_pseudospectralAbscissa_of_forall_norm_le hS hα fun ω x ↦ ?_
    have hrew : ((ω : ℂ) * Complex.I) • (x : ℂ) - A x =
        ((α : ℂ) + (ω : ℂ) * Complex.I) * (x : ℂ) := by
      rw [hval x.val x.property, smul_eq_mul]; ring
    rw [hrew, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by calc α = |(α + (ω : ℂ) * Complex.I).re| := by simp [abs_of_pos hα]
            _ ≤ ‖(α : ℂ) + (ω : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _)
      (norm_nonneg _)

/-- The identity contraction semigroup on `ℂ` is complex linear. -/
theorem id_contractionSemigroup_complex_isComplexLinear :
    (ContractionSemigroup.id ℂ).toStronglyContinuousSemigroup.IsComplexLinear :=
  StronglyContinuousSemigroup.isComplexLinear_iff _ |>.mpr fun _ _ _ ↦ by
    simp [ContractionSemigroup.id_toStronglyContinuousSemigroup]

/-- **Boundary witness on `ℂ`**: the identity contraction semigroup `S(t) = id` on `ℂ` has
`pseudospectralAbscissa = 0` and constant operator norm `‖S(t)‖ = 1` for `t ≥ 0`. -/
theorem pseudospectralAbscissa_id_complex_eq_zero :
    ((ContractionSemigroup.id ℂ).toStronglyContinuousSemigroup.complexGenerator
        id_contractionSemigroup_complex_isComplexLinear).pseudospectralAbscissa = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖(ContractionSemigroup.id ℂ).toStronglyContinuousSemigroup.realOperator t‖ = 1 := by
  set A := (ContractionSemigroup.id ℂ).toStronglyContinuousSemigroup.complexGenerator
    id_contractionSemigroup_complex_isComplexLinear
  have hA_zero : A = (0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤ := by
    refine StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars _ _ ?_
    rw [ContractionSemigroup.id_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.id_generator_eq_zero]
    exact LinearPMap.ext (by ext x; simp) (fun _ _ _ ↦ by simp)
  refine ⟨LinearPMap.pseudospectralAbscissa_eq_zero_of_not_mem_resolventSet (ω := 0) ?_,
    fun t _ ↦ ?_⟩
  · intro hmem
    rw [Complex.ofReal_zero, zero_mul] at hmem
    have h1_mem : (1 : ℂ) ∈ A.domain := by rw [hA_zero]; trivial
    have hA1 : A ⟨1, h1_mem⟩ = (0 : ℂ) • (1 : ℂ) := by
      rw [linearPMap_apply_of_eq hA_zero 1 h1_mem]; simp
    exact one_ne_zero (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hmem ⟨1, h1_mem⟩
      hA1))
  · rw [ContractionSemigroup.id_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]
    exact ContinuousLinearMap.norm_id

end OperatorSemigroup

end
