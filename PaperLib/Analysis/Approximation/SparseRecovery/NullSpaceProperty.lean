module

public import PaperLib.Analysis.Approximation.SparseRecovery.Basic

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Null Space Property and Sparse Recovery Characterization in Banach Spaces

Unique $\ell^0$- and $\ell^1$-minimization solution predicates
(`PaperLib.NormedSpace.IsUniqueL0Solution`, `PaperLib.NormedSpace.IsUniqueL1Solution`), the Null
Space Property (`PaperLib.NormedSpace.HasNullSpaceProperty`), its equivalence to unique
$\ell^1$-recovery of all $k$-sparse elements
(`PaperLib.NormedSpace.hasNullSpaceProperty_iff_forall_isUniqueL1Solution`), global feasibility
from surjectivity (`PaperLib.NormedSpace.exists_l1Synthesis_eq_of_surjective`), and concrete
infinite-dimensional redundant-frame witnesses on `lp (fun _ : ℕ ↦ 𝕜) 1` separating NSP orders.

## Main definitions

* `PaperLib.NormedSpace.IsUniqueL0Solution`, `PaperLib.NormedSpace.IsUniqueL1Solution`: unique
  $\ell^0$- and $\ell^1$-minimization solution predicates on `lp (fun _ : ι ↦ 𝕜) 1`.
* `PaperLib.NormedSpace.HasNullSpaceProperty`: Null Space Property of order `k`
  (`∀ M : Set ι, M.encard ≤ k → ∀ d ∈ LinearMap.ker θ, d ≠ 0 →
  ‖PaperLib.lp.restrictL1 M d‖ < (1 / 2 : ℝ) * ‖d‖`).
* `PaperLib.NormedSpace.redundantL1WitnessSeq`, `PaperLib.NormedSpace.redundantL1WitnessOp`,
  `PaperLib.NormedSpace.redundantL1WitnessKerVec`: infinite-dimensional redundant witnesses on
  `lp (fun _ : ℕ ↦ 𝕜) 1` (`[RCLike 𝕜]`).

## Main results

* `PaperLib.NormedSpace.isUniqueL0Solution_zero`, `PaperLib.NormedSpace.isUniqueL1Solution_zero`,
  `PaperLib.NormedSpace.IsUniqueL0Solution.smul`, `PaperLib.NormedSpace.IsUniqueL1Solution.smul`,
  `PaperLib.NormedSpace.exists_l1Synthesis_eq_of_surjective`: basic properties of unique sparse
  solutions and feasibility from surjectivity.
* `PaperLib.NormedSpace.HasNullSpaceProperty.mono`,
  `PaperLib.NormedSpace.hasNullSpaceProperty_zero`,
  `PaperLib.NormedSpace.hasNullSpaceProperty_of_ker_eq_bot`,
  `PaperLib.NormedSpace.hasNullSpaceProperty_iff_finset`,
  `PaperLib.NormedSpace.HasNullSpaceProperty.norm_restrictL1_lt_compl`: structural properties of
  the Null Space Property.
* `PaperLib.NormedSpace.hasNullSpaceProperty_iff_forall_isUniqueL1Solution`,
  `PaperLib.NormedSpace.hasNullSpaceProperty_iff_forall_eq_isUniqueL1Solution`: equivalence between
  the Null Space Property of order `k` and unique $\ell^1$-recovery of every `k`-sparse element.
* `PaperLib.NormedSpace.surjective_redundantL1WitnessOp`,
  `PaperLib.NormedSpace.ker_redundantL1WitnessOp_ne_bot`,
  `PaperLib.NormedSpace.hasNullSpaceProperty_redundantL1WitnessOp_nine`,
  `PaperLib.NormedSpace.not_hasNullSpaceProperty_redundantL1WitnessOp_nine`,
  `PaperLib.NormedSpace.hasNullSpaceProperty_redundantL1WitnessOp_four`,
  `PaperLib.NormedSpace.not_hasNullSpaceProperty_redundantL1WitnessOp_four`: separation of NSP
  orders by infinite-dimensional redundant-frame witnesses.

## References

* R. Gribonval and M. Nielsen, *Sparse representations in unions of bases*,
  IEEE Trans. Inform. Theory 49(12) (2003), 3320--3325, DOI `10.1109/tit.2003.820031`.
* A. Cohen, W. Dahmen, and R. DeVore, *Compressed sensing and best $k$-term approximation*,
  J. Amer. Math. Soc. 22(1) (2008), 211--231, DOI `10.1090/s0894-0347-08-00610-3`.
* H. Rauhut, K. Schnass, and P. Vandergheynst, *Compressed sensing and redundant dictionaries*,
  IEEE Trans. Inform. Theory 54(5) (2008), 2210--2219, DOI `10.1109/tit.2008.920190`.
* M.-J. Lai and Y. Liu, *The null space property for sparse recovery from multiple measurement
  vectors*, Appl. Comput. Harmon. Anal. 30(3) (2011), 402--406,
  DOI `10.1016/j.acha.2010.11.002`.
* M. Elad, *Sparse and Redundant Representations*, Springer New York, 2010,
  DOI `10.1007/978-1-4419-7011-4`.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*,
  Springer New York, 2013, DOI `10.1007/978-0-8176-4948-7`.
* K. Mahesh Krishna, *A Functional Version of the Sparsity Theorem*, arXiv:2510.09609 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal

namespace PaperLib.NormedSpace

/-! ### Unique `ℓ⁰` and `ℓ¹` Solutions -/

section Solutions

variable {𝕜 ι X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `c` is the unique $\ell^0$-solution to `θ d = x` if `θ c = x` and every other `d` with
`θ d = x` satisfies `l0Encard c < l0Encard d` in `ℕ∞`. -/
@[expose] def IsUniqueL0Solution (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) (x : X)
    (c : lp (fun _ : ι ↦ 𝕜) 1) : Prop :=
  θ c = x ∧
    ∀ d : lp (fun _ : ι ↦ 𝕜) 1, θ d = x → d ≠ c →
      l0Encard (c : ι → 𝕜) < l0Encard (d : ι → 𝕜)

/-- `c` is the unique $\ell^1$-solution to `θ d = x` if `θ c = x` and every other `d` with
`θ d = x` satisfies `‖c‖ < ‖d‖`. -/
@[expose] def IsUniqueL1Solution (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) (x : X)
    (c : lp (fun _ : ι ↦ 𝕜) 1) : Prop :=
  θ c = x ∧
    ∀ d : lp (fun _ : ι ↦ 𝕜) 1, θ d = x → d ≠ c → ‖c‖ < ‖d‖

/-- Definitional equation for `PaperLib.NormedSpace.IsUniqueL0Solution`. -/
lemma isUniqueL0Solution_def (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) (x : X)
    (c : lp (fun _ : ι ↦ 𝕜) 1) :
    IsUniqueL0Solution θ x c ↔
      θ c = x ∧
        ∀ d : lp (fun _ : ι ↦ 𝕜) 1, θ d = x → d ≠ c →
          l0Encard (c : ι → 𝕜) < l0Encard (d : ι → 𝕜) :=
  Iff.rfl

@[grind =]
lemma isUniqueL0Solution_iff {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {x : X}
    {c : lp (fun _ : ι ↦ 𝕜) 1} :
    IsUniqueL0Solution θ x c ↔
      θ c = x ∧
        ∀ d : lp (fun _ : ι ↦ 𝕜) 1, θ d = x → d ≠ c →
          l0Encard (c : ι → 𝕜) < l0Encard (d : ι → 𝕜) :=
  Iff.rfl

/-- Definitional equation for `PaperLib.NormedSpace.IsUniqueL1Solution`. -/
lemma isUniqueL1Solution_def (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) (x : X)
    (c : lp (fun _ : ι ↦ 𝕜) 1) :
    IsUniqueL1Solution θ x c ↔
      θ c = x ∧ ∀ d : lp (fun _ : ι ↦ 𝕜) 1, θ d = x → d ≠ c → ‖c‖ < ‖d‖ :=
  Iff.rfl

@[grind =]
lemma isUniqueL1Solution_iff {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {x : X}
    {c : lp (fun _ : ι ↦ 𝕜) 1} :
    IsUniqueL1Solution θ x c ↔
      θ c = x ∧ ∀ d : lp (fun _ : ι ↦ 𝕜) 1, θ d = x → d ≠ c → ‖c‖ < ‖d‖ :=
  Iff.rfl

/-- The unique $\ell^0$-solution `c` satisfies `θ c = x`. -/
lemma IsUniqueL0Solution.apply_eq {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {x : X}
    {c : lp (fun _ : ι ↦ 𝕜) 1} (h : IsUniqueL0Solution θ x c) : θ c = x :=
  h.1

/-- Any competing feasible vector `d ≠ c` has strictly larger `l0Encard` than a unique
$\ell^0$-solution `c`. -/
lemma IsUniqueL0Solution.lt_of_ne {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {x : X}
    {c d : lp (fun _ : ι ↦ 𝕜) 1} (h : IsUniqueL0Solution θ x c) (hd : θ d = x) (hne : d ≠ c) :
    l0Encard (c : ι → 𝕜) < l0Encard (d : ι → 𝕜) :=
  h.2 d hd hne

/-- The unique $\ell^1$-solution `c` satisfies `θ c = x`. -/
lemma IsUniqueL1Solution.apply_eq {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {x : X}
    {c : lp (fun _ : ι ↦ 𝕜) 1} (h : IsUniqueL1Solution θ x c) : θ c = x :=
  h.1

/-- Any competing feasible vector `d ≠ c` has strictly larger $\ell^1$-norm than a unique
$\ell^1$-solution `c`. -/
lemma IsUniqueL1Solution.lt_of_ne {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {x : X}
    {c d : lp (fun _ : ι ↦ 𝕜) 1} (h : IsUniqueL1Solution θ x c) (hd : θ d = x) (hne : d ≠ c) :
    ‖c‖ < ‖d‖ :=
  h.2 d hd hne

/-- `0` is always the unique $\ell^0$-solution for `x = 0`. -/
theorem isUniqueL0Solution_zero (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) :
    IsUniqueL0Solution θ 0 0 :=
  ⟨map_zero θ, fun d _ hne ↦ by
    have hd0 : (d : ι → 𝕜) ≠ 0 := fun h ↦ hne (lp.ext h)
    have hpos := l0Encard_pos_iff.mpr hd0
    rw [FunLike.coe_zero, l0Encard_zero]
    exact hpos⟩

/-- `0` is always the unique $\ell^1$-solution for `x = 0`. -/
theorem isUniqueL1Solution_zero (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) :
    IsUniqueL1Solution θ 0 0 :=
  ⟨map_zero θ, fun d _ hne ↦ by
    simpa [norm_zero] using norm_pos_iff.mpr hne⟩

/-- Nonzero scalar multiplication preserves unique $\ell^0$-solutions. -/
theorem IsUniqueL0Solution.smul {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {x : X}
    {c : lp (fun _ : ι ↦ 𝕜) 1} (h : IsUniqueL0Solution θ x c) {r : 𝕜} (hr : r ≠ 0) :
    IsUniqueL0Solution θ (r • x) (r • c) := by
  refine ⟨by rw [map_smul, h.1], fun d hd hne ↦ ?_⟩
  have hinv : θ (r⁻¹ • d) = x := by
    rw [map_smul, hd, inv_smul_smul₀ hr]
  have hne' : r⁻¹ • d ≠ c := fun heq ↦ hne (by rw [← heq, smul_inv_smul₀ hr])
  have hlt := h.lt_of_ne hinv hne'
  rw [FunLike.coe_smul, l0Encard_smul_of_ne_zero (inv_ne_zero hr)] at hlt
  rwa [FunLike.coe_smul, l0Encard_smul_of_ne_zero hr]

/-- Nonzero scalar multiplication preserves unique $\ell^1$-solutions. -/
theorem IsUniqueL1Solution.smul {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {x : X}
    {c : lp (fun _ : ι ↦ 𝕜) 1} (h : IsUniqueL1Solution θ x c) {r : 𝕜} (hr : r ≠ 0) :
    IsUniqueL1Solution θ (r • x) (r • c) := by
  refine ⟨by rw [map_smul, h.1], fun d hd hne ↦ ?_⟩
  have hinv : θ (r⁻¹ • d) = x := by
    rw [map_smul, hd, inv_smul_smul₀ hr]
  have hne' : r⁻¹ • d ≠ c := fun heq ↦ hne (by rw [← heq, smul_inv_smul₀ hr])
  have hlt := h.lt_of_ne hinv hne'
  have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  calc ‖r • c‖ = ‖r‖ * ‖c‖ := norm_smul r c
    _ < ‖r‖ * ‖r⁻¹ • d‖ := mul_lt_mul_of_pos_left hlt hrpos
    _ = ‖r • (r⁻¹ • d)‖ := (norm_smul r (r⁻¹ • d)).symm
    _ = ‖d‖ := by rw [smul_inv_smul₀ hr]

/-- Surjectivity of `θ` guarantees feasibility of `θ d = x` for every `x : X`. -/
theorem exists_l1Synthesis_eq_of_surjective {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X}
    (hsurj : Function.Surjective θ) (x : X) :
    ∃ c : lp (fun _ : ι ↦ 𝕜) 1, θ c = x :=
  hsurj x

end Solutions

/-! ### Null Space Property and Equivalence with Unique `ℓ¹`-Recovery -/

section NullSpaceProperty

variable {𝕜 ι X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A $\mathbb{K}$-linear map `θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X` has the *null space property*
of order `k : ℕ` if every nonzero kernel vector `d` satisfies
`‖PaperLib.lp.restrictL1 M d‖ < (1 / 2) * ‖d‖` for every subset `M : Set ι` with `M.encard ≤ k`. -/
@[expose] def HasNullSpaceProperty (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) (k : ℕ) : Prop :=
  ∀ M : Set ι, M.encard ≤ k → ∀ d ∈ LinearMap.ker θ, d ≠ 0 →
    ‖lp.restrictL1 M d‖ < (1 / 2 : ℝ) * ‖d‖

/-- Definitional equation for `PaperLib.NormedSpace.HasNullSpaceProperty`. -/
lemma hasNullSpaceProperty_def (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) (k : ℕ) :
    HasNullSpaceProperty θ k ↔
      ∀ M : Set ι, M.encard ≤ k → ∀ d ∈ LinearMap.ker θ, d ≠ 0 →
        ‖lp.restrictL1 M d‖ < (1 / 2 : ℝ) * ‖d‖ :=
  Iff.rfl

@[grind =]
lemma hasNullSpaceProperty_iff {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {k : ℕ} :
    HasNullSpaceProperty θ k ↔
      ∀ M : Set ι, M.encard ≤ k → ∀ d ∈ LinearMap.ker θ, d ≠ 0 →
        ‖lp.restrictL1 M d‖ < (1 / 2 : ℝ) * ‖d‖ :=
  Iff.rfl

/-- Downward monotonicity of the Null Space Property in the sparsity order `k`. -/
theorem HasNullSpaceProperty.mono {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : HasNullSpaceProperty θ k₂) : HasNullSpaceProperty θ k₁ :=
  fun M hM d hd hne ↦ h M (hM.trans (Nat.cast_le.mpr hk)) d hd hne

/-- Every linear map satisfies the Null Space Property of order `0`. -/
theorem hasNullSpaceProperty_zero (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) :
    HasNullSpaceProperty θ 0 := by
  intro M hM d _ hne
  have hM0 : M = ∅ := Set.encard_eq_zero.mp (le_antisymm (by simpa using hM) bot_le)
  rw [hM0, lp.restrictL1_empty, norm_zero]
  exact mul_pos (by norm_num) (norm_pos_iff.mpr hne)

/-- Any injective linear map satisfies the Null Space Property of every order `k : ℕ`. -/
theorem hasNullSpaceProperty_of_ker_eq_bot {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X}
    (hker : LinearMap.ker θ = ⊥) (k : ℕ) : HasNullSpaceProperty θ k := by
  intro M _ d hd hne
  rw [hker, Submodule.mem_bot] at hd
  exact (hne hd).elim

/-- Equivalent finite-subset (`Finset ι`) formulation of the Null Space Property of order `k`. -/
theorem hasNullSpaceProperty_iff_finset (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) (k : ℕ) :
    HasNullSpaceProperty θ k ↔
      ∀ M : Finset ι, M.card ≤ k → ∀ d ∈ LinearMap.ker θ, d ≠ 0 →
        ∑ i ∈ M, ‖d i‖ < (1 / 2 : ℝ) * ‖d‖ := by
  constructor
  · intro h M hM d hd hne
    rw [← lp.norm_restrictL1_eq_sum M d]
    refine h (M : Set ι) ?_ d hd hne
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr hM
  · intro h M hM d hd hne
    have hfin : M.Finite := Set.finite_of_encard_le_coe hM
    have hcard : hfin.toFinset.card ≤ k := by
      rw [← Nat.cast_le (α := ℕ∞), ← hfin.encard_eq_coe_toFinset_card]
      exact hM
    have hset : (hfin.toFinset : Set ι) = M := hfin.coe_toFinset
    rw [← hset, lp.norm_restrictL1_eq_sum]
    exact h hfin.toFinset hcard d hd hne

/-- Under the Null Space Property of order `k`, `‖lp.restrictL1 M d‖ < ‖lp.restrictL1 Mᶜ d‖`
for every subset `M` with `M.encard ≤ k` and every nonzero kernel element `d`. -/
theorem HasNullSpaceProperty.norm_restrictL1_lt_compl
    {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {k : ℕ} (h : HasNullSpaceProperty θ k)
    {M : Set ι} (hM : M.encard ≤ k) {d : lp (fun _ : ι ↦ 𝕜) 1}
    (hd : d ∈ LinearMap.ker θ) (hne : d ≠ 0) :
    ‖lp.restrictL1 M d‖ < ‖lp.restrictL1 Mᶜ d‖ := by
  have hlt := h M hM d hd hne
  have hsplit := lp.norm_restrictL1_add_compl M d
  linarith

/-- Under the Null Space Property of order `k`, every `k`-sparse element `c` is the unique
$\ell^1$-solution to `θ d = θ c`. -/
theorem HasNullSpaceProperty.isUniqueL1Solution
    {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {k : ℕ} (h : HasNullSpaceProperty θ k)
    {c : lp (fun _ : ι ↦ 𝕜) 1} (hc : l0Encard (c : ι → 𝕜) ≤ k) :
    IsUniqueL1Solution θ (θ c) c := by
  refine ⟨rfl, fun b hb hne ↦ ?_⟩
  let M : Set ι := Function.support (c : ι → 𝕜)
  have hM : M.encard ≤ k := hc
  let a : lp (fun _ : ι ↦ 𝕜) 1 := b - c
  have ha_ker : a ∈ LinearMap.ker θ := by
    rw [LinearMap.mem_ker, map_sub, hb, sub_self]
  have ha_ne : a ≠ 0 := sub_ne_zero.mpr hne
  have hlt : ‖lp.restrictL1 M a‖ < ‖lp.restrictL1 Mᶜ a‖ :=
    h.norm_restrictL1_lt_compl hM ha_ker ha_ne
  have hsupp : Function.support (c : ι → 𝕜) ⊆ M := Subset.rfl
  have hcM : lp.restrictL1 M c = c := lp.restrictL1_eq_self_of_support_subset hsupp
  have hcMc : lp.restrictL1 Mᶜ c = 0 := lp.restrictL1_compl_eq_zero_of_support_subset hsupp
  have haMc : lp.restrictL1 Mᶜ a = lp.restrictL1 Mᶜ b := by
    change lp.restrictL1 Mᶜ (b - c) = lp.restrictL1 Mᶜ b
    rw [lp.restrictL1_sub, hcMc, sub_zero]
  have hc_eq : c = lp.restrictL1 M b - lp.restrictL1 M a := by
    change c = lp.restrictL1 M b - lp.restrictL1 M (b - c)
    rw [lp.restrictL1_sub, hcM]
    abel
  calc ‖c‖ = ‖lp.restrictL1 M b - lp.restrictL1 M a‖ := congrArg norm hc_eq
    _ ≤ ‖lp.restrictL1 M b‖ + ‖lp.restrictL1 M a‖ := norm_sub_le _ _
    _ < ‖lp.restrictL1 M b‖ + ‖lp.restrictL1 Mᶜ a‖ := by gcongr
    _ = ‖lp.restrictL1 M b‖ + ‖lp.restrictL1 Mᶜ b‖ := by rw [haMc]
    _ = ‖b‖ := lp.norm_restrictL1_add_compl M b

/-- **Null Space Property Characterization**: `θ` satisfies the Null Space Property of order `k`
if and only if every `k`-sparse element `c` is the unique $\ell^1$-solution to `θ d = θ c`. -/
theorem hasNullSpaceProperty_iff_forall_isUniqueL1Solution
    (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) (k : ℕ) :
    HasNullSpaceProperty θ k ↔
      ∀ c : lp (fun _ : ι ↦ 𝕜) 1, l0Encard (c : ι → 𝕜) ≤ k → IsUniqueL1Solution θ (θ c) c := by
  refine ⟨fun h c hc ↦ h.isUniqueL1Solution hc, fun h M hM d hd hne ↦ ?_⟩
  let c : lp (fun _ : ι ↦ 𝕜) 1 := lp.restrictL1 M d
  let b : lp (fun _ : ι ↦ 𝕜) 1 := -lp.restrictL1 Mᶜ d
  have hc_card : l0Encard (c : ι → 𝕜) ≤ k := (lp.l0Encard_restrictL1_le M d).trans hM
  have hcb_eq : c - b = d := by
    change lp.restrictL1 M d - (-lp.restrictL1 Mᶜ d) = d
    rw [sub_neg_eq_add, lp.restrictL1_add_compl]
  have hb_apply : θ b = θ c := by
    have hd0 : θ d = 0 := hd
    have hsub : θ c - θ b = 0 := by rw [← map_sub, hcb_eq, hd0]
    exact (sub_eq_zero.mp hsub).symm
  have hbc_ne : b ≠ c := by
    intro hbc
    apply hne
    rw [← hcb_eq, hbc, sub_self]
  have hlt := (h c hc_card).lt_of_ne hb_apply hbc_ne
  rw [norm_neg] at hlt
  have hsplit := lp.norm_restrictL1_add_compl M d
  linarith

/-- Equivalence with the existential target form `∀ x c, x = θ c → l0Encard c ≤ k → ...`. -/
theorem hasNullSpaceProperty_iff_forall_eq_isUniqueL1Solution
    (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) (k : ℕ) :
    HasNullSpaceProperty θ k ↔
      ∀ (x : X) (c : lp (fun _ : ι ↦ 𝕜) 1),
        x = θ c → l0Encard (c : ι → 𝕜) ≤ k → IsUniqueL1Solution θ x c := by
  rw [hasNullSpaceProperty_iff_forall_isUniqueL1Solution]
  constructor
  · intro h x c rfl hc
    exact h c hc
  · intro h c hc
    exact h (θ c) c rfl hc

end NullSpaceProperty

/-! ### Infinite-Dimensional Redundant Frame Witnesses on `ℓ¹(ℕ)` -/

section Witnesses

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Sequence in `lp (fun _ : ℕ ↦ 𝕜) 1` whose `0`-th vector is `(1 / 3) * ∑ j < m, e_j` and
whose `(k + 1)`-th vector is `e_k`. -/
@[expose] noncomputable def redundantL1WitnessSeq (m : ℕ) : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1
  | 0 => ((1 / 3 : ℝ) : 𝕜) • ∑ j ∈ Finset.range m, lp.single (1 : ℝ≥0∞) j (1 : 𝕜)
  | k + 1 => lp.single (1 : ℝ≥0∞) k (1 : 𝕜)

/-- Zeroth term of `redundantL1WitnessSeq 𝕜 m`. -/
lemma redundantL1WitnessSeq_zero (m : ℕ) :
    redundantL1WitnessSeq 𝕜 m 0 =
      ((1 / 3 : ℝ) : 𝕜) • ∑ j ∈ Finset.range m, lp.single (1 : ℝ≥0∞) j (1 : 𝕜) := rfl

/-- Shifted unit basis terms of `redundantL1WitnessSeq 𝕜 m`. -/
lemma redundantL1WitnessSeq_succ (m k : ℕ) :
    redundantL1WitnessSeq 𝕜 m (k + 1) = lp.single (1 : ℝ≥0∞) k (1 : 𝕜) := rfl

/-- Uniform coordinatewise norm upper bound for `redundantL1WitnessSeq 𝕜 m`. -/
lemma norm_redundantL1WitnessSeq_le (m n : ℕ) :
    ‖redundantL1WitnessSeq 𝕜 m n‖ ≤ max ((m : ℝ) / 3) 1 := by
  cases n with
  | zero =>
    rw [redundantL1WitnessSeq_zero, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (by norm_num)]
    have hsum : ‖∑ j ∈ Finset.range m, lp.single (1 : ℝ≥0∞) j (1 : 𝕜)‖ = (m : ℝ) := by
      simpa [Real.rpow_one] using lp.norm_sum_single (E := fun _ : ℕ ↦ 𝕜) (p := 1)
        (by norm_num) (fun _ ↦ (1 : 𝕜)) (Finset.range m)
    rw [hsum]
    calc (1 / 3 : ℝ) * (m : ℝ) = (m : ℝ) / 3 := by ring
      _ ≤ max ((m : ℝ) / 3) 1 := le_max_left _ _
  | succ k =>
    rw [redundantL1WitnessSeq_succ, lp.norm_single (by simp), norm_one]
    exact le_max_right _ _

/-- Uniform norm upper bound on `redundantL1WitnessSeq 𝕜 m`. -/
theorem redundantL1WitnessSeq_bddAbove (m : ℕ) :
    BddAbove (Set.range fun n ↦ ‖redundantL1WitnessSeq 𝕜 m n‖) :=
  ⟨max ((m : ℝ) / 3) 1, by rintro _ ⟨n, rfl⟩; exact norm_redundantL1WitnessSeq_le 𝕜 m n⟩

/-- Bounded linear synthesis operator associated to `redundantL1WitnessSeq 𝕜 m`. -/
noncomputable def redundantL1WitnessOp (m : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
  l1SynthesisCLM 𝕜 (redundantL1WitnessSeq 𝕜 m) (redundantL1WitnessSeq_bddAbove 𝕜 m)

/-- `redundantL1WitnessOp 𝕜 m` is surjective onto `lp (fun _ : ℕ ↦ 𝕜) 1`. -/
theorem surjective_redundantL1WitnessOp (m : ℕ) :
    Function.Surjective (redundantL1WitnessOp 𝕜 m) := by
  intro y
  let d : ℕ → 𝕜 := fun n ↦ match n with | 0 => 0 | k + 1 => y k
  have hd_mem : Memℓp d 1 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    have hy : Summable fun k : ℕ ↦ ‖y k‖ ^ (1 : ℝ≥0∞).toReal :=
      (lp.memℓp y).summable (by norm_num)
    refine (summable_nat_add_iff 1).mp ?_
    simpa [d] using hy
  refine ⟨⟨d, hd_mem⟩, ?_⟩
  have hhas_op := hasSum_l1SynthesisCLM 𝕜 (redundantL1WitnessSeq 𝕜 m)
    (redundantL1WitnessSeq_bddAbove 𝕜 m) ⟨d, hd_mem⟩
  have hy_single := lp.hasSum_single (E := fun _ : ℕ ↦ 𝕜) ENNReal.one_ne_top y
  have hseries : HasSum (fun n : ℕ ↦ (⟨d, hd_mem⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) n •
      redundantL1WitnessSeq 𝕜 m n) y := by
    rw [← hasSum_nat_add_iff' (k := 1)]
    have h0 : (⟨d, hd_mem⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) 0 • redundantL1WitnessSeq 𝕜 m 0 = 0 := by
      change d 0 • redundantL1WitnessSeq 𝕜 m 0 = 0
      simp [d]
    rw [Finset.sum_range_one, h0, sub_zero]
    refine hy_single.congr_fun fun k ↦ ?_
    change y k • lp.single (E := fun _ : ℕ ↦ 𝕜) (1 : ℝ≥0∞) k (1 : 𝕜) =
      lp.single (E := fun _ : ℕ ↦ 𝕜) (1 : ℝ≥0∞) k (y k)
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  exact hhas_op.unique hseries

private lemma redundantL1WitnessOp_apply_coord (m : ℕ) (a : lp (fun _ : ℕ ↦ 𝕜) 1) (j : ℕ) :
    redundantL1WitnessOp 𝕜 m a j =
      (if j < m then ((1 / 3 : ℝ) : 𝕜) * a 0 else 0) + a (j + 1) := by
  have hhas := (hasSum_l1SynthesisCLM 𝕜 (redundantL1WitnessSeq 𝕜 m)
    (redundantL1WitnessSeq_bddAbove 𝕜 m) a).map
    (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 j) (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 j).continuous
  have htsum : redundantL1WitnessOp 𝕜 m a j =
      ∑' n : ℕ, a n * (redundantL1WitnessSeq 𝕜 m n j) := by
    simpa [redundantL1WitnessOp, lp.evalCLM_apply, smul_eq_mul] using hhas.tsum_eq.symm
  rw [htsum, Summable.tsum_eq_zero_add]
  · have htail : ∑' k : ℕ, a (k + 1) * redundantL1WitnessSeq 𝕜 m (k + 1) j = a (j + 1) := by
      rw [tsum_eq_single j]
      · simp [redundantL1WitnessSeq_succ]
      · intro k hk
        rw [redundantL1WitnessSeq_succ,
          lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 1 k (1 : 𝕜) hk.symm, mul_zero]
    have hsum_ind : ∑ i ∈ Finset.range m,
        lp.single (E := fun _ : ℕ ↦ 𝕜) (1 : ℝ≥0∞) i (1 : 𝕜) j =
          if j < m then (1 : 𝕜) else 0 := by
      by_cases hj : j < m
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          exact lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 1 i (1 : 𝕜) hij.symm
        · intro hnot
          exact (hnot (Finset.mem_range.mpr hj)).elim
      · simp only [hj, ↓reduceIte]
        exact Finset.sum_eq_zero fun i hi ↦
          lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 1 i (1 : 𝕜)
            (fun h ↦ hj (h ▸ Finset.mem_range.mp hi))
    have hhead : a 0 * redundantL1WitnessSeq 𝕜 m 0 j =
        if j < m then ((1 / 3 : ℝ) : 𝕜) * a 0 else 0 := by
      rw [redundantL1WitnessSeq_zero, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
        Finset.sum_apply, hsum_ind, smul_eq_mul]
      by_cases hj : j < m
      · simp [hj, mul_comm]
      · simp [hj]
    rw [htail, hhead]
  · exact hhas.summable.congr fun n ↦ by
      simp [lp.evalCLM_apply, smul_eq_mul]

private lemma mem_ker_redundantL1WitnessOp_iff (m : ℕ) (d : lp (fun _ : ℕ ↦ 𝕜) 1) :
    d ∈ LinearMap.ker (redundantL1WitnessOp 𝕜 m).toLinearMap ↔
      (∀ j < m, d (j + 1) = -(((1 / 3 : ℝ) : 𝕜) * d 0)) ∧
      (∀ j, m ≤ j → d (j + 1) = 0) := by
  rw [LinearMap.mem_ker]
  change redundantL1WitnessOp 𝕜 m d = 0 ↔ _
  rw [lp.ext_iff, funext_iff]
  change (∀ j : ℕ, redundantL1WitnessOp 𝕜 m d j = 0) ↔ _
  simp_rw [redundantL1WitnessOp_apply_coord]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have h0 := h j
      simp only [hj, ↓reduceIte] at h0
      exact eq_neg_of_add_eq_zero_right h0
    · have h0 := h j
      simp only [not_lt.mpr hj, ↓reduceIte, zero_add] at h0
      exact h0
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j < m
    · simp only [hj, ↓reduceIte]
      rw [h1 j hj, add_neg_cancel]
    · simp only [hj, ↓reduceIte, zero_add]
      exact h2 j (not_lt.mp hj)

private lemma norm_mem_ker_redundantL1WitnessOp {m : ℕ} {d : lp (fun _ : ℕ ↦ 𝕜) 1}
    (hd : d ∈ LinearMap.ker (redundantL1WitnessOp 𝕜 m).toLinearMap) :
    ‖d‖ = (1 + (m : ℝ) / 3) * ‖d 0‖ := by
  obtain ⟨h1, h2⟩ := (mem_ker_redundantL1WitnessOp_iff 𝕜 m d).mp hd
  have hhas := lp.hasSum_norm_one d
  have hzero : ∀ n ∉ Finset.range (m + 1), ‖d n‖ = 0 := fun n hn ↦ by
    have hge : m + 1 ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.zero_lt_succ m) hge))
    have hmj : m ≤ j := by omega
    simp [h2 j hmj]
  have hfin : HasSum (fun n : ℕ ↦ ‖d n‖) (∑ n ∈ Finset.range (m + 1), ‖d n‖) :=
    hasSum_sum_of_ne_finset_zero hzero
  have hsum_eq : ∑ n ∈ Finset.range (m + 1), ‖d n‖ = (1 + (m : ℝ) / 3) * ‖d 0‖ := by
    rw [Finset.sum_range_succ']
    have hsum : ∑ j ∈ Finset.range m, ‖d (j + 1)‖ = (m : ℝ) / 3 * ‖d 0‖ := by
      have hterm : ∀ j ∈ Finset.range m, ‖d (j + 1)‖ = (1 / 3 : ℝ) * ‖d 0‖ := fun j hj ↦ by
        rw [h1 j (Finset.mem_range.mp hj), norm_neg, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (by norm_num)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsum]
    ring
  rw [hsum_eq] at hfin
  exact hhas.unique hfin

/-- The canonical kernel vector `e₀ - (1/3) ∑ j < m, e_{j+1}` of `redundantL1WitnessOp 𝕜 m`. -/
noncomputable def redundantL1WitnessKerVec (m : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 1 :=
  lp.single (1 : ℝ≥0∞) 0 (1 : 𝕜) -
    ((1 / 3 : ℝ) : 𝕜) • ∑ j ∈ Finset.range m, lp.single (1 : ℝ≥0∞) (j + 1) (1 : 𝕜)

/-- Coordinate formula for `redundantL1WitnessKerVec 𝕜 m`. -/
lemma redundantL1WitnessKerVec_apply (m i : ℕ) :
    redundantL1WitnessKerVec 𝕜 m i =
      if i = 0 then (1 : 𝕜)
      else if i ≤ m then -(((1 / 3 : ℝ) : 𝕜)) else 0 := by
  rw [redundantL1WitnessKerVec, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, Pi.sub_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  cases i with
  | zero =>
    have hsum0 : ∑ x ∈ Finset.range m,
        lp.single (E := fun _ : ℕ ↦ 𝕜) (1 : ℝ≥0∞) (x + 1) (1 : 𝕜) 0 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ lp.single_apply_ne 1 (k + 1) (1 : 𝕜) (Nat.succ_ne_zero k).symm
    rw [hsum0]
    simp
  | succ j =>
    have h0 : lp.single (E := fun _ : ℕ ↦ 𝕜) (1 : ℝ≥0∞) 0 (1 : 𝕜) (j + 1) = 0 :=
      lp.single_apply_ne 1 0 1 (Nat.succ_ne_zero j)
    rw [h0, zero_sub]
    by_cases hj : j < m
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_le_of_lt hj]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        exact lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 1 (k + 1) (1 : 𝕜) (by omega)
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hj)).elim
    · have hnotle : ¬ j + 1 ≤ m := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, hnotle]
      rw [Finset.sum_eq_zero]
      · simp
      · intro k hk
        have hkm := Finset.mem_range.mp hk
        exact lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 1 (k + 1) (1 : 𝕜) (by omega)

/-- `redundantL1WitnessOp 𝕜 m` has nontrivial kernel for every `m`. -/
theorem ker_redundantL1WitnessOp_ne_bot (m : ℕ) :
    LinearMap.ker (redundantL1WitnessOp 𝕜 m).toLinearMap ≠ ⊥ := by
  intro hbot
  have hmem : redundantL1WitnessKerVec 𝕜 m ∈
      LinearMap.ker (redundantL1WitnessOp 𝕜 m).toLinearMap := by
    rw [mem_ker_redundantL1WitnessOp_iff]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · simp [redundantL1WitnessKerVec_apply, Nat.succ_le_of_lt hj]
    · simp [redundantL1WitnessKerVec_apply, show ¬ j + 1 ≤ m by omega]
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ x 0) hmem
  simp [redundantL1WitnessKerVec_apply] at h0

private lemma sum_norm_ker_redundantL1WitnessOp_le (m : ℕ)
    {d : lp (fun _ : ℕ ↦ 𝕜) 1}
    (hd : d ∈ LinearMap.ker (redundantL1WitnessOp 𝕜 m).toLinearMap) (M : Finset ℕ) :
    ∑ i ∈ M, ‖d i‖ ≤
      ((if 0 ∈ M then (1 : ℝ) else 0) +
        ((M.erase 0).card : ℝ) / 3) * ‖d 0‖ := by
  obtain ⟨h1, h2⟩ := (mem_ker_redundantL1WitnessOp_iff 𝕜 m d).mp hd
  have hbound : ∀ i ∈ M.erase 0, ‖d i‖ ≤ (1 / 3 : ℝ) * ‖d 0‖ := fun i hi ↦ by
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    by_cases hj : j < m
    · rw [h1 j hj, norm_neg, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
    · rw [h2 j (not_lt.mp hj), norm_zero]
      positivity
  have hsplit : ∑ i ∈ M, ‖d i‖ = (if 0 ∈ M then ‖d 0‖ else 0) + ∑ i ∈ M.erase 0, ‖d i‖ := by
    by_cases h0 : 0 ∈ M
    · simp only [h0, ↓reduceIte]
      exact (Finset.add_sum_erase M (fun i ↦ ‖d i‖) h0).symm
    · simp only [h0, ↓reduceIte, Finset.erase_eq_of_notMem h0, zero_add]
  rw [hsplit]
  have hsum_er : ∑ i ∈ M.erase 0, ‖d i‖ ≤ ((M.erase 0).card : ℝ) / 3 * ‖d 0‖ := by
    calc ∑ i ∈ M.erase 0, ‖d i‖
        ≤ ∑ _ ∈ M.erase 0, (1 / 3 : ℝ) * ‖d 0‖ := Finset.sum_le_sum hbound
      _ = ((M.erase 0).card : ℝ) * ((1 / 3 : ℝ) * ‖d 0‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((M.erase 0).card : ℝ) / 3 * ‖d 0‖ := by ring
  by_cases h0 : 0 ∈ M
  · simp only [h0, ↓reduceIte]
    linarith
  · simp only [h0, ↓reduceIte]
    linarith

/-- Positive infinite-dimensional witness: `redundantL1WitnessOp 𝕜 9` satisfies the Null Space
Property of order `3` (hence uniquely recovers every `3`-sparse vector). -/
theorem hasNullSpaceProperty_redundantL1WitnessOp_nine :
    HasNullSpaceProperty (redundantL1WitnessOp 𝕜 9).toLinearMap 3 := by
  rw [hasNullSpaceProperty_iff_finset]
  intro M hM d hd hne
  have hdnorm : ‖d‖ = 4 * ‖d 0‖ := by
    have h := norm_mem_ker_redundantL1WitnessOp 𝕜 hd
    norm_num at h
    exact h
  have hd0 : d 0 ≠ 0 := by
    intro h0
    apply hne
    rw [← norm_eq_zero, hdnorm, h0, norm_zero, mul_zero]
  have hd0_pos : 0 < ‖d 0‖ := norm_pos_iff.mpr hd0
  have hle := sum_norm_ker_redundantL1WitnessOp_le 𝕜 9 hd M
  rw [hdnorm]
  by_cases h0 : 0 ∈ M
  · have her : (M.erase 0).card ≤ 2 := by
      have := Finset.card_erase_add_one h0
      omega
    have herR : ((M.erase 0).card : ℝ) ≤ 2 := by exact_mod_cast her
    simp only [h0, ↓reduceIte] at hle
    nlinarith
  · have her : (M.erase 0).card ≤ 3 := by
      rw [Finset.erase_eq_of_notMem h0]
      exact hM
    have herR : ((M.erase 0).card : ℝ) ≤ 3 := by exact_mod_cast her
    simp only [h0, ↓reduceIte] at hle
    nlinarith

/-- Sharpness witness: `redundantL1WitnessOp 𝕜 9` fails the Null Space Property at order `4`. -/
theorem not_hasNullSpaceProperty_redundantL1WitnessOp_nine :
    ¬ HasNullSpaceProperty (redundantL1WitnessOp 𝕜 9).toLinearMap 4 := by
  rw [hasNullSpaceProperty_iff_finset]
  push Not
  refine ⟨Finset.range 4, by simp, redundantL1WitnessKerVec 𝕜 9, ?_, ?_, ?_⟩
  · rw [mem_ker_redundantL1WitnessOp_iff]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · simp [redundantL1WitnessKerVec_apply, Nat.succ_le_of_lt hj]
    · simp [redundantL1WitnessKerVec_apply, show ¬ j + 1 ≤ 9 by omega]
  · intro h0
    have hz := congrArg (fun x : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ x 0) h0
    simp [redundantL1WitnessKerVec_apply] at hz
  · have hker : redundantL1WitnessKerVec 𝕜 9 ∈
        LinearMap.ker (redundantL1WitnessOp 𝕜 9).toLinearMap := by
      rw [mem_ker_redundantL1WitnessOp_iff]
      exact ⟨fun j hj ↦ by simp [redundantL1WitnessKerVec_apply, Nat.succ_le_of_lt hj],
        fun j hj ↦ by simp [redundantL1WitnessKerVec_apply, show ¬ j + 1 ≤ 9 by omega]⟩
    have hnorm : ‖redundantL1WitnessKerVec 𝕜 9‖ = 4 := by
      have h := norm_mem_ker_redundantL1WitnessOp 𝕜 hker
      simp only [redundantL1WitnessKerVec_apply, ↓reduceIte, norm_one, mul_one] at h
      norm_num at h
      exact h
    have hsum : ∑ i ∈ Finset.range 4, ‖redundantL1WitnessKerVec 𝕜 9 i‖ = 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [redundantL1WitnessKerVec_apply, one_ne_zero, ↓reduceIte, Nat.reduceLeDiff,
        norm_neg, RCLike.norm_ofReal, norm_one]
      norm_num
    rw [hnorm, hsum]
    norm_num

/-- Positive infinite-dimensional witness: `redundantL1WitnessOp 𝕜 4` satisfies the Null Space
Property of order `1`. -/
theorem hasNullSpaceProperty_redundantL1WitnessOp_four :
    HasNullSpaceProperty (redundantL1WitnessOp 𝕜 4).toLinearMap 1 := by
  rw [hasNullSpaceProperty_iff_finset]
  intro M hM d hd hne
  have hdnorm : ‖d‖ = (7 / 3 : ℝ) * ‖d 0‖ := by
    have h := norm_mem_ker_redundantL1WitnessOp 𝕜 hd
    norm_num at h
    exact h
  have hd0 : d 0 ≠ 0 := by
    intro h0
    apply hne
    rw [← norm_eq_zero, hdnorm, h0, norm_zero, mul_zero]
  have hd0_pos : 0 < ‖d 0‖ := norm_pos_iff.mpr hd0
  have hle := sum_norm_ker_redundantL1WitnessOp_le 𝕜 4 hd M
  rw [hdnorm]
  by_cases h0 : 0 ∈ M
  · have her : (M.erase 0).card = 0 := by
      have := Finset.card_erase_add_one h0
      omega
    simp only [h0, ↓reduceIte, her, Nat.cast_zero, zero_div, add_zero] at hle
    nlinarith
  · have her : (M.erase 0).card ≤ 1 := by
      rw [Finset.erase_eq_of_notMem h0]
      exact hM
    have herR : ((M.erase 0).card : ℝ) ≤ 1 := by exact_mod_cast her
    simp only [h0, ↓reduceIte] at hle
    nlinarith

/-- Sharpness witness: `redundantL1WitnessOp 𝕜 4` fails the Null Space Property at order `2`. -/
theorem not_hasNullSpaceProperty_redundantL1WitnessOp_four :
    ¬ HasNullSpaceProperty (redundantL1WitnessOp 𝕜 4).toLinearMap 2 := by
  rw [hasNullSpaceProperty_iff_finset]
  push Not
  refine ⟨Finset.range 2, by simp, redundantL1WitnessKerVec 𝕜 4, ?_, ?_, ?_⟩
  · rw [mem_ker_redundantL1WitnessOp_iff]
    exact ⟨fun j hj ↦ by simp [redundantL1WitnessKerVec_apply, Nat.succ_le_of_lt hj],
      fun j hj ↦ by simp [redundantL1WitnessKerVec_apply, show ¬ j + 1 ≤ 4 by omega]⟩
  · intro h0
    have hz := congrArg (fun x : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ x 0) h0
    simp [redundantL1WitnessKerVec_apply] at hz
  · have hker : redundantL1WitnessKerVec 𝕜 4 ∈
        LinearMap.ker (redundantL1WitnessOp 𝕜 4).toLinearMap := by
      rw [mem_ker_redundantL1WitnessOp_iff]
      exact ⟨fun j hj ↦ by simp [redundantL1WitnessKerVec_apply, Nat.succ_le_of_lt hj],
        fun j hj ↦ by simp [redundantL1WitnessKerVec_apply, show ¬ j + 1 ≤ 4 by omega]⟩
    have hnorm : ‖redundantL1WitnessKerVec 𝕜 4‖ = (7 / 3 : ℝ) := by
      have h := norm_mem_ker_redundantL1WitnessOp 𝕜 hker
      simp only [redundantL1WitnessKerVec_apply, ↓reduceIte, norm_one, mul_one] at h
      norm_num at h
      exact h
    have hsum : ∑ i ∈ Finset.range 2, ‖redundantL1WitnessKerVec 𝕜 4 i‖ = (4 / 3 : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [redundantL1WitnessKerVec_apply, one_ne_zero, ↓reduceIte, Nat.one_le_ofNat,
        norm_neg, RCLike.norm_ofReal, norm_one]
      norm_num
    rw [hnorm, hsum]
    norm_num

end Witnesses

end PaperLib.NormedSpace
