module

public import PaperLib.LinearAlgebra.QuantumInformation.LocalCommutator

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Local Commutator Injectivity, Two-Sided Bridge Theorem, and Boost Equivalence

This module establishes single-site traceless commutator injectivity for nearest-neighbor spin
chains, the unique two-sided local commutator bridge resolution, and the boost linear isomorphism
between adjacent commutator-bounded strictly local submodules under standard Lean axioms.

## Main declarations

- `QuantumInformation.IsLocallyCommutatorInjective`,
  `QuantumInformation.isLocallyCommutatorInjective_def`: single-site traceless commutator
  injectivity predicate for nearest-neighbor interactions `H2`.
- `QuantumInformation.commutator_left_eq_zero_of_mem_strictlyLocalAt`,
  `QuantumInformation.commutator_right_eq_zero_of_mem_strictlyLocalAt`: anchored left- and
  right-bond commutator injectivity on `strictlyLocalAtSubmodule b r`.
- `QuantumInformation.exists_unique_bridge_of_boundary_eq`: unique two-sided local commutator
  bridge resolution of `⁅A, H2 (i + (m - 1))⁆ + ⁅B, H2 i⁆ = 0`.
- `QuantumInformation.boostLocalMap`, `QuantumInformation.boostLocalMap_coe`,
  `QuantumInformation.boostLocalEquiv`, `QuantumInformation.boostLocalEquiv_apply_coe`: boost
  linear equivalence `commutatorBoundedSubmodule b H (k - 1) ≃ₗ[𝕜] commutatorBoundedSubmodule b H k`
  for `3 ≤ k` and `2 * k ≤ N`.

## References

* Shunsuke Sengoku, Haruki Watanabe, *Absence of nontrivial local conserved quantities in a
  class of $U(1)$-symmetric spin-1 chains*, arXiv:2608.17548 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace QuantumInformation

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma repr_sum_apply {ι σ τ R β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (s : Finset β)
    (f : β → Matrix (ι → σ) (ι → σ) R) (α : ι → Option τ) :
    (piKroneckerBasis b).repr (∑ x ∈ s, f x) α =
      ∑ x ∈ s, (piKroneckerBasis b).repr (f x) α := by
  change (FunLike.evalLinearMap R _ α) ((piKroneckerBasis b).repr (∑ x ∈ s, f x)) = _
  rw [map_sum, map_sum]
  rfl

private lemma sum_lie {ι A : Type*} [Ring A] (s : Finset ι) (f : ι → A) (y : A) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_sum {ι A : Type*} [Ring A] (x : A) (s : Finset ι) (f : ι → A) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

section TwoSidedBridgeAndBoost

/-- Single-site traceless commutator injectivity of a nearest-neighbor interaction family `H2`:
no nonzero traceless single-site matrix at `i` or `i + 1` commutes with `H2 i`. -/
def IsLocallyCommutatorInjective {N : ℕ} [NeZero N] {σ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing 𝕜]
    (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) : Prop :=
  ∀ (i : ZMod N) (A : Matrix σ σ 𝕜), A.trace = 0 →
    (⁅Matrix.subsystemLift (α := fun _ ↦ σ) (i + 1) A, H2 i⁆ = 0 → A = 0) ∧
      (⁅Matrix.subsystemLift (α := fun _ ↦ σ) i A, H2 i⁆ = 0 → A = 0)

theorem isLocallyCommutatorInjective_def {N : ℕ} [NeZero N] {σ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing 𝕜]
    (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) :
    IsLocallyCommutatorInjective H2 ↔
      ∀ (i : ZMod N) (A : Matrix σ σ 𝕜), A.trace = 0 →
        (⁅Matrix.subsystemLift (α := fun _ ↦ σ) (i + 1) A, H2 i⁆ = 0 → A = 0) ∧
          (⁅Matrix.subsystemLift (α := fun _ ↦ σ) i A, H2 i⁆ = 0 → A = 0) := Iff.rfl

private lemma piKroneckerBasis_mul_disjoint {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    {α β : ι → Option τ} (hα : stringSupport α ⊆ s₁) (hβ : stringSupport β ⊆ s₂) :
    piKroneckerBasis b α * piKroneckerBasis b β =
      piKroneckerBasis b (fun z ↦ if z ∈ s₁ then α z else β z) := by
  rw [piKroneckerBasis_apply, piKroneckerBasis_apply, piKroneckerBasis_apply,
    Matrix.piKronecker_mul]
  congr 1; funext z
  by_cases hz₁ : z ∈ s₁
  · have hz₂ : z ∉ s₂ := Finset.disjoint_left.mp hdisj hz₁
    have hβz : β z = none := by
      by_contra hne; exact hz₂ (hβ ((mem_stringSupport_iff β z).mpr hne))
    simp [hz₁, hβz, hb_one]
  · have hαz : α z = none := by
      by_contra hne; exact hz₁ (hα ((mem_stringSupport_iff α z).mpr hne))
    simp [hz₁, hαz, hb_one]

private lemma repr_sum_mul_basis_disjoint {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (Y : (ι → Option τ) → Matrix (ι → σ) (ι → σ) R)
    (hY : ∀ μ, stringSupport μ ⊆ s₂ → Y μ ∈ supportSubmodule b s₁)
    {ν μ₀ : ι → Option τ} (hν : stringSupport ν ⊆ s₁) (hμ₀ : stringSupport μ₀ ⊆ s₂) :
    (piKroneckerBasis b).repr
      (∑ μ ∈ Finset.univ.filter (fun μ : ι → Option τ ↦ stringSupport μ ⊆ s₂),
        Y μ * piKroneckerBasis b μ)
      (fun z ↦ if z ∈ s₁ then ν z else μ₀ z) =
        (piKroneckerBasis b).repr (Y μ₀) ν := by
  classical
  let γ : ι → Option τ := fun z ↦ if z ∈ s₁ then ν z else μ₀ z
  rw [repr_sum_apply, Finset.sum_eq_single μ₀]
  · conv_lhs => rw [← sum_support_repr b (hY μ₀ hμ₀)]
    rw [Finset.sum_mul, repr_sum_apply, Finset.sum_eq_single ν]
    · rw [smul_mul_assoc, piKroneckerBasis_mul_disjoint b hb_one hdisj hν hμ₀,
        map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro ν' hν' hne
      rw [Finset.mem_filter] at hν'
      rw [smul_mul_assoc, piKroneckerBasis_mul_disjoint b hb_one hdisj hν'.2 hμ₀,
        map_smul, smul_apply, Module.Basis.repr_self]
      have hne_γ : (fun z ↦ if z ∈ s₁ then ν' z else μ₀ z) ≠ γ := by
        intro heq; apply hne; funext z
        by_cases hz₁ : z ∈ s₁
        · have hz := congrFun heq z; simpa [γ, hz₁] using hz
        · have h1 : ν' z = none := by
            by_contra h; exact hz₁ (hν'.2 ((mem_stringSupport_iff ν' z).mpr h))
          have h2 : ν z = none := by
            by_contra h; exact hz₁ (hν ((mem_stringSupport_iff ν z).mpr h))
          rw [h1, h2]
      rw [Finsupp.single_eq_of_ne hne_γ.symm, smul_zero]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ν, hν⟩) hnot
  · intro μ hμ hne
    rw [Finset.mem_filter] at hμ
    rw [← sum_support_repr b (hY μ hμ.2), Finset.sum_mul, repr_sum_apply]
    refine Finset.sum_eq_zero fun ν' hν' ↦ ?_
    rw [Finset.mem_filter] at hν'
    rw [smul_mul_assoc, piKroneckerBasis_mul_disjoint b hb_one hdisj hν'.2 hμ.2,
      map_smul, smul_apply, Module.Basis.repr_self]
    have hne_γ : (fun z ↦ if z ∈ s₁ then ν' z else μ z) ≠ γ := by
      intro heq; apply hne; funext z
      by_cases hz₁ : z ∈ s₁
      · have hz₂ : z ∉ s₂ := Finset.disjoint_left.mp hdisj hz₁
        have h1 : μ z = none := by
          by_contra h; exact hz₂ (hμ.2 ((mem_stringSupport_iff μ z).mpr h))
        have h2 : μ₀ z = none := by
          by_contra h; exact hz₂ (hμ₀ ((mem_stringSupport_iff μ₀ z).mpr h))
        rw [h1, h2]
      · have hz := congrFun heq z; simpa [γ, hz₁] using hz
    rw [Finsupp.single_eq_of_ne hne_γ.symm, smul_zero]
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ μ₀, hμ₀⟩) hnot

private noncomputable def sliceMatrix {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ι)
    (X : Matrix (ι → σ) (ι → σ) R) (μ : ι → Option τ) : Matrix σ σ R :=
  ∑ a : τ, (piKroneckerBasis b).repr X (Function.update μ k (some a)) • b (some a)

private lemma sliceMatrix_trace_eq_zero {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    (k : ι) (X : Matrix (ι → σ) (ι → σ) R) (μ : ι → Option τ) :
    (sliceMatrix b k X μ).trace = 0 := by
  simp [sliceMatrix, Matrix.trace_sum, Matrix.trace_smul, hb_tr]

private lemma sum_subsystemLift_sliceMatrix_mul {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {s : Finset ι} {k : ι} (hk : k ∉ s) {X : Matrix (ι → σ) (ι → σ) R}
    (hX_supp : X ∈ supportSubmodule b (insert k s))
    (hX_k : ∀ α, (piKroneckerBasis b).repr X α ≠ 0 → α k ≠ none) :
    (∑ μ ∈ Finset.univ.filter (fun μ : ι → Option τ ↦ stringSupport μ ⊆ s),
        Matrix.subsystemLift (α := fun _ ↦ σ) k (sliceMatrix b k X μ) *
          piKroneckerBasis b μ) = X := by
  classical
  have hterm : ∀ (μ : ι → Option τ), stringSupport μ ⊆ s → ∀ a : τ,
      Matrix.subsystemLift (α := fun _ ↦ σ) k (b (some a)) * piKroneckerBasis b μ =
        piKroneckerBasis b (Function.update μ k (some a)) := by
    intro μ hμ a
    have hμk : μ k = none := by
      by_contra hne; exact hk (hμ ((mem_stringSupport_iff μ k).mpr hne))
    rw [subsystemLift_eq_piKronecker_update, piKroneckerBasis_apply, piKroneckerBasis_apply,
      Matrix.piKronecker_mul]
    congr 1; funext z
    by_cases hzk : z = k
    · subst hzk; simp [hμk, hb_one]
    · simp [hzk]
  have hexp :
      (∑ μ ∈ Finset.univ.filter (fun μ : ι → Option τ ↦ stringSupport μ ⊆ s),
          Matrix.subsystemLift (α := fun _ ↦ σ) k (sliceMatrix b k X μ) *
            piKroneckerBasis b μ) =
        ∑ μ ∈ Finset.univ.filter (fun μ : ι → Option τ ↦ stringSupport μ ⊆ s),
          ∑ a : τ, (piKroneckerBasis b).repr X (Function.update μ k (some a)) •
            piKroneckerBasis b (Function.update μ k (some a)) := by
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [Finset.mem_filter] at hμ
    rw [← subsystemLiftAlgHom_apply (α := fun _ ↦ σ) k (sliceMatrix b k X μ), sliceMatrix,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [subsystemLiftAlgHom_apply, Matrix.subsystemLift_smul, smul_mul_assoc, hterm μ hμ.2 a]
  rw [hexp]
  apply (piKroneckerBasis b).repr.injective
  ext α
  rw [repr_sum_apply]
  cases hαk : α k with
  | none =>
    have hX0 : (piKroneckerBasis b).repr X α = 0 := by
      by_contra hnz; exact hX_k α hnz hαk
    rw [hX0]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [repr_sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : Function.update μ k (some a) ≠ α := fun h ↦ by
      have := congrFun h k; simp [hαk] at this
    rw [map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm,
      smul_zero]
  | some a₀ =>
    let μ₀ : ι → Option τ := Function.update α k none
    by_cases hμ₀_s : stringSupport μ₀ ⊆ s
    · rw [Finset.sum_eq_single μ₀]
      · rw [repr_sum_apply, Finset.sum_eq_single a₀]
        · have hupd : Function.update μ₀ k (some a₀) = α := by
            funext z; by_cases hzk : z = k
            · subst hzk; simp [hαk]
            · simp [μ₀, hzk]
          rw [hupd, map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
            smul_eq_mul, mul_one]
        · intro a _ ha
          have hne : Function.update μ₀ k (some a) ≠ α := fun h ↦ ha (by
            have := congrFun h k; simpa [hαk] using this)
          rw [map_smul, smul_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne hne.symm, smul_zero]
        · simp
      · intro μ hμ hne_μ
        rw [Finset.mem_filter] at hμ
        rw [repr_sum_apply]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : Function.update μ k (some a) ≠ α := by
          intro heq; apply hne_μ; funext z
          by_cases hzk : z = k
          · subst hzk
            have hμk : μ z = none := by
              by_contra h; exact hk (hμ.2 ((mem_stringSupport_iff μ z).mpr h))
            simp [μ₀, hμk]
          · have hz := congrFun heq z; simpa [μ₀, hzk] using hz
        rw [map_smul, smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hne.symm, smul_zero]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ μ₀, hμ₀_s⟩) hnot
    · have hX0 : (piKroneckerBasis b).repr X α = 0 := by
        by_contra hnz; apply hμ₀_s; intro z hz
        have hzk : z ≠ k := fun h ↦ (mem_stringSupport_iff μ₀ z).mp hz (by simp [μ₀, h])
        have hzα : z ∈ stringSupport α := (mem_stringSupport_iff α z).mpr (by
          have := (mem_stringSupport_iff μ₀ z).mp hz; simpa [μ₀, hzk] using this)
        exact Finset.mem_of_mem_insert_of_ne
          ((mem_supportSubmodule_iff ..).mp hX_supp α hnz hzα) hzk
      rw [hX0]
      refine Finset.sum_eq_zero fun μ hμ ↦ ?_
      rw [Finset.mem_filter] at hμ
      rw [repr_sum_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : Function.update μ k (some a) ≠ α := by
        intro heq; apply hμ₀_s; intro z hz
        have hzk : z ≠ k := fun h ↦ (mem_stringSupport_iff μ₀ z).mp hz (by simp [μ₀, h])
        have hzμ : μ z = α z := by have := congrFun heq z; simpa [hzk] using this
        exact hμ.2 ((mem_stringSupport_iff μ z).mpr (by
          have := (mem_stringSupport_iff μ₀ z).mp hz; simpa [μ₀, hzk, ← hzμ] using this))
      rw [map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm,
        smul_zero]

private lemma mul_lie_of_commute_right {R : Type*} [Ring R] {u v w : R} (hvw : ⁅v, w⁆ = 0) :
    ⁅u * v, w⁆ = ⁅u, w⁆ * v := by
  simp only [Ring.lie_def] at hvw ⊢
  have h := sub_eq_zero.mp hvw
  rw [mul_assoc, h, ← mul_assoc, ← mul_assoc w u v, ← sub_mul]

/-- Left-bond commutator injectivity on `strictlyLocalAtSubmodule b r (j + 1)` (`1 ≤ r`,
`r + 1 ≤ N`). -/
theorem commutator_left_eq_zero_of_mem_strictlyLocalAt {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ i, H2 i ∈ strictlyLocalAtSubmodule b 2 i)
    (hInj : IsLocallyCommutatorInjective H2)
    {r : ℕ} (hr1 : 1 ≤ r) (hrN : r + 1 ≤ N) (j : ZMod N)
    {X : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hX : X ∈ strictlyLocalAtSubmodule b r (j + 1)) (hcomm : ⁅X, H2 j⁆ = 0) :
    X = 0 := by
  classical
  let s_rest : Finset (ZMod N) := (periodicArc N (j + 1) r).erase (j + 1)
  have hj1_in : j + 1 ∈ periodicArc N (j + 1) r :=
    mem_periodicArc_iff.mpr ⟨0, by omega, by simp⟩
  have hins : insert (j + 1) s_rest = periodicArc N (j + 1) r := Finset.insert_erase hj1_in
  have hX_supp : X ∈ supportSubmodule b (insert (j + 1) s_rest) := by
    rw [hins]; exact strictlyLocalAtSubmodule_le_supportSubmodule b r (j + 1) hX
  have hdisj : Disjoint (periodicArc N j 2) s_rest := by
    rw [Finset.disjoint_left]; intro z hz2 hzr
    obtain ⟨q₁, hq₁, hq₁z⟩ := mem_periodicArc_iff.mp hz2
    obtain ⟨q₂, hq₂, hq₂z⟩ := mem_periodicArc_iff.mp (Finset.mem_of_mem_erase hzr)
    have hq₂0 : q₂ ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hzr (by rw [← hq₂z, h]; simp)
    have heq : j + (q₁ : ZMod N) = j + ((1 + q₂ : ℕ) : ZMod N) := by
      rw [hq₁z, Nat.cast_add, Nat.cast_one, ← add_assoc, hq₂z]
    have := periodicArc_injOn hrN j (by omega : q₁ < r + 1) (by omega : 1 + q₂ < r + 1) heq
    omega
  have hH2j := strictlyLocalAtSubmodule_le_supportSubmodule b 2 j (hH2 j)
  have hX_eq := sum_subsystemLift_sliceMatrix_mul b hb_one (Finset.notMem_erase (j + 1) _) hX_supp
    (fun α hnz ↦ ((isStringAt_def ..).mp ((mem_strictlyLocalAtSubmodule_iff ..).mp hX α hnz)).2.2.1)
  have hcomm_sum :
      (∑ μ ∈ Finset.univ.filter (fun μ : ZMod N → Option τ ↦ stringSupport μ ⊆ s_rest),
          ⁅Matrix.subsystemLift (α := fun _ ↦ σ) (j + 1)
              (sliceMatrix b (j + 1) X μ), H2 j⁆ * piKroneckerBasis b μ) = 0 := by
    rw [← hcomm]
    conv_rhs => rw [← hX_eq]
    rw [sum_lie]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [Finset.mem_filter] at hμ
    have hμ_supp : piKroneckerBasis b μ ∈ supportSubmodule b s_rest := by
      rw [mem_supportSubmodule_iff]
      intro δ hδ; rw [Module.Basis.repr_self, Finsupp.single_apply] at hδ
      by_cases h : δ = μ
      · subst h; exact hμ.2
      · simp [h] at hδ
    exact (mul_lie_of_commute_right
      (commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj.symm hμ_supp hH2j)).symm
  have hY_supp : ∀ μ, stringSupport μ ⊆ s_rest →
      ⁅Matrix.subsystemLift (α := fun _ ↦ σ) (j + 1) (sliceMatrix b (j + 1) X μ), H2 j⁆ ∈
        supportSubmodule b (periodicArc N j 2) := by
    intro μ _
    have hj1_arc : ({j + 1} : Finset (ZMod N)) ⊆ periodicArc N j 2 :=
      Finset.singleton_subset_iff.mpr (mem_periodicArc_iff.mpr ⟨1, by omega, by simp⟩)
    exact supportSubmodule_mono b (Finset.union_subset hj1_arc (Finset.Subset.refl _))
      (commutator_mem_supportSubmodule_union b hb_one
        (subsystemLift_mem_supportSubmodule b hb_one (j + 1) _) hH2j)
  conv_lhs => rw [← hX_eq]
  refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  rw [Finset.mem_filter] at hμ
  have hcomm_μ :
      ⁅Matrix.subsystemLift (α := fun _ ↦ σ) (j + 1) (sliceMatrix b (j + 1) X μ), H2 j⁆ = 0 := by
    rw [← sum_support_repr b (hY_supp μ hμ.2)]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    rw [Finset.mem_filter] at hν
    have hcoord := repr_sum_mul_basis_disjoint b hb_one hdisj
      (fun m ↦ ⁅Matrix.subsystemLift (α := fun _ ↦ σ) (j + 1) (sliceMatrix b (j + 1) X m), H2 j⁆)
      hY_supp hν.2 hμ.2
    rw [hcomm_sum, map_zero, zero_apply] at hcoord
    rw [← hcoord, zero_smul]
  rw [(hInj j _ (sliceMatrix_trace_eq_zero b hb_tr (j + 1) X μ)).1 hcomm_μ,
    Matrix.subsystemLift_zero, zero_mul]

/-- Right-bond commutator injectivity on `strictlyLocalAtSubmodule b r j` (`1 ≤ r`,
`r + 1 ≤ N`). -/
theorem commutator_right_eq_zero_of_mem_strictlyLocalAt {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ i, H2 i ∈ strictlyLocalAtSubmodule b 2 i)
    (hInj : IsLocallyCommutatorInjective H2)
    {r : ℕ} (hr1 : 1 ≤ r) (hrN : r + 1 ≤ N) (j : ZMod N)
    {X : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hX : X ∈ strictlyLocalAtSubmodule b r j)
    (hcomm : ⁅X, H2 (j + ((r - 1 : ℕ) : ZMod N))⁆ = 0) :
    X = 0 := by
  classical
  let k : ZMod N := j + ((r - 1 : ℕ) : ZMod N)
  let s_rest : Finset (ZMod N) := (periodicArc N j r).erase k
  have hk_in : k ∈ periodicArc N j r := mem_periodicArc_iff.mpr ⟨r - 1, by omega, rfl⟩
  have hins : insert k s_rest = periodicArc N j r := Finset.insert_erase hk_in
  have hX_supp : X ∈ supportSubmodule b (insert k s_rest) := by
    rw [hins]; exact strictlyLocalAtSubmodule_le_supportSubmodule b r j hX
  have hdisj : Disjoint (periodicArc N k 2) s_rest := by
    rw [Finset.disjoint_left]; intro z hz2 hzr
    obtain ⟨q₁, hq₁, hq₁z⟩ := mem_periodicArc_iff.mp hz2
    obtain ⟨q₂, hq₂, hq₂z⟩ := mem_periodicArc_iff.mp (Finset.mem_of_mem_erase hzr)
    have hq₂r : q₂ ≠ r - 1 := fun h ↦ Finset.ne_of_mem_erase hzr (by rw [← hq₂z, h])
    have heq : j + ((r - 1 + q₁ : ℕ) : ZMod N) = j + (q₂ : ZMod N) := by
      rw [Nat.cast_add, ← add_assoc, hq₁z, hq₂z]
    have := periodicArc_injOn hrN j (by omega : r - 1 + q₁ < r + 1) (by omega : q₂ < r + 1) heq
    omega
  have hH2k := strictlyLocalAtSubmodule_le_supportSubmodule b 2 k (hH2 k)
  have hX_eq := sum_subsystemLift_sliceMatrix_mul b hb_one (Finset.notMem_erase k _) hX_supp
    (fun α hnz ↦ ((isStringAt_def ..).mp ((mem_strictlyLocalAtSubmodule_iff ..).mp hX α hnz)).2.2.2)
  have hcomm_sum :
      (∑ μ ∈ Finset.univ.filter (fun μ : ZMod N → Option τ ↦ stringSupport μ ⊆ s_rest),
          ⁅Matrix.subsystemLift (α := fun _ ↦ σ) k (sliceMatrix b k X μ), H2 k⁆ *
            piKroneckerBasis b μ) = 0 := by
    rw [← hcomm]
    conv_rhs => rw [← hX_eq]
    rw [sum_lie]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [Finset.mem_filter] at hμ
    have hμ_supp : piKroneckerBasis b μ ∈ supportSubmodule b s_rest := by
      rw [mem_supportSubmodule_iff]
      intro β hβ; rw [Module.Basis.repr_self, Finsupp.single_apply] at hβ
      by_cases h : β = μ
      · subst h; exact hμ.2
      · simp [h] at hβ
    exact (mul_lie_of_commute_right
      (commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj.symm hμ_supp hH2k)).symm
  have hY_supp : ∀ μ, stringSupport μ ⊆ s_rest →
      ⁅Matrix.subsystemLift (α := fun _ ↦ σ) k (sliceMatrix b k X μ), H2 k⁆ ∈
        supportSubmodule b (periodicArc N k 2) := by
    intro μ _
    have hk_arc : ({k} : Finset (ZMod N)) ⊆ periodicArc N k 2 :=
      Finset.singleton_subset_iff.mpr (mem_periodicArc_iff.mpr ⟨0, by omega, by simp⟩)
    exact supportSubmodule_mono b (Finset.union_subset hk_arc (Finset.Subset.refl _))
      (commutator_mem_supportSubmodule_union b hb_one
        (subsystemLift_mem_supportSubmodule b hb_one k _) hH2k)
  conv_lhs => rw [← hX_eq]
  refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  rw [Finset.mem_filter] at hμ
  have hcomm_μ :
      ⁅Matrix.subsystemLift (α := fun _ ↦ σ) k (sliceMatrix b k X μ), H2 k⁆ = 0 := by
    rw [← sum_support_repr b (hY_supp μ hμ.2)]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    rw [Finset.mem_filter] at hν
    have hcoord := repr_sum_mul_basis_disjoint b hb_one hdisj
      (fun m ↦ ⁅Matrix.subsystemLift (α := fun _ ↦ σ) k (sliceMatrix b k X m), H2 k⁆)
      hY_supp hν.2 hμ.2
    rw [hcomm_sum, map_zero, zero_apply] at hcoord
    rw [← hcoord, zero_smul]
  rw [(hInj k _ (sliceMatrix_trace_eq_zero b hb_tr k X μ)).2 hcomm_μ,
    Matrix.subsystemLift_zero, zero_mul]

/-- Two-sided local commutator bridge theorem: under `IsLocallyCommutatorInjective H2`, for `3 ≤ m`
and `2 * m ≤ N`, any anchored operators `A ∈ strictlyLocalAtSubmodule b m i` and
`B ∈ strictlyLocalAtSubmodule b m (i + 1)` satisfying `⁅A, H2 (i + (m - 1))⁆ + ⁅B, H2 i⁆ = 0`
arise from a unique `W ∈ strictlyLocalAtSubmodule b (m - 1) (i + 1)` via `A = -⁅W, H2 i⁆` and
`B = ⁅W, H2 (i + (m - 1))⁆`. -/
theorem exists_unique_bridge_of_boundary_eq {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hInj : IsLocallyCommutatorInjective H2)
    {m : ℕ} (hm3 : 3 ≤ m) (hmN : 2 * m ≤ N) (i : ZMod N)
    {A B : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hA : A ∈ strictlyLocalAtSubmodule b m i)
    (hB : B ∈ strictlyLocalAtSubmodule b m (i + 1))
    (hAB : ⁅A, H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ + ⁅B, H2 i⁆ = 0) :
    ∃! W : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜,
      W ∈ strictlyLocalAtSubmodule b (m - 1) (i + 1) ∧
        A = -⁅W, H2 i⁆ ∧ B = ⁅W, H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ := by
  classical
  have hm1N : m + 1 ≤ N := by omega
  let kL : ZMod N := i + 1
  let kR : ZMod N := i + ((m - 1 : ℕ) : ZMod N)
  let sL : Finset (ZMod N) := periodicArc N i 2
  let sM : Finset (ZMod N) := periodicArc N (i + 2) (m - 3)
  let sR : Finset (ZMod N) := periodicArc N kR 2
  have hsL_idx : ∀ z ∈ sL, ∃ r : ℕ, r < 2 ∧ i + (r : ZMod N) = z :=
    fun z hz ↦ mem_periodicArc_iff.mp hz
  have hsM_idx : ∀ z ∈ sM, ∃ r : ℕ, r < m - 3 ∧ i + ((2 + r : ℕ) : ZMod N) = z := by
    intro z hz
    obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp hz
    exact ⟨r, hr, by rw [Nat.cast_add, ← add_assoc]; simpa using hrz⟩
  have hsR_idx : ∀ z ∈ sR, ∃ r : ℕ, r < 2 ∧ i + ((m - 1 + r : ℕ) : ZMod N) = z := by
    intro z hz
    obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp hz
    exact ⟨r, hr, by rw [Nat.cast_add, ← add_assoc]; exact hrz⟩
  have hdisj_LM : Disjoint sL sM := by
    rw [Finset.disjoint_left]; intro z hzL hzM
    obtain ⟨r₁, hr₁, h₁⟩ := hsL_idx z hzL; obtain ⟨r₂, hr₂, h₂⟩ := hsM_idx z hzM
    have := periodicArc_injOn hm1N i (by omega : r₁ < m + 1) (by omega : 2 + r₂ < m + 1)
      (h₁.trans h₂.symm); omega
  have hdisj_LR : Disjoint sL sR := by
    rw [Finset.disjoint_left]; intro z hzL hzR
    obtain ⟨r₁, hr₁, h₁⟩ := hsL_idx z hzL; obtain ⟨r₂, hr₂, h₂⟩ := hsR_idx z hzR
    have := periodicArc_injOn hm1N i (by omega : r₁ < m + 1) (by omega : m - 1 + r₂ < m + 1)
      (h₁.trans h₂.symm); omega
  have hdisj_MR : Disjoint sM sR := by
    rw [Finset.disjoint_left]; intro z hzM hzR
    obtain ⟨r₁, hr₁, h₁⟩ := hsM_idx z hzM; obtain ⟨r₂, hr₂, h₂⟩ := hsR_idx z hzR
    have := periodicArc_injOn hm1N i (by omega : 2 + r₁ < m + 1) (by omega : m - 1 + r₂ < m + 1)
      (h₁.trans h₂.symm); omega
  have hkR_not_LM : kR ∉ sL ∪ sM := by
    intro hkR_in
    have hkR_R : kR ∈ sR := mem_periodicArc_iff.mpr ⟨0, by omega, by simp⟩
    exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨hdisj_LR, hdisj_MR⟩) hkR_in hkR_R
  have hkL_not_MR : kL ∉ sM ∪ sR := by
    intro hkL_in
    have hkL_L : kL ∈ sL := mem_periodicArc_iff.mpr ⟨1, by omega, by simp [kL]⟩
    exact Finset.disjoint_left.mp
      (Finset.disjoint_union_right.mpr ⟨hdisj_LM, hdisj_LR⟩) hkL_L hkL_in
  have harc_A : periodicArc N i m ⊆ insert kR (sL ∪ sM) := by
    intro z hz
    obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp hz
    by_cases hr2 : r < 2
    · exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (mem_periodicArc_iff.mpr ⟨r, hr2, hrz⟩))
    · by_cases hr_end : r = m - 1
      · subst hr_end; exact Finset.mem_insert.mpr (Or.inl hrz.symm)
      · refine Finset.mem_insert_of_mem (Finset.mem_union_right _
          (mem_periodicArc_iff.mpr ⟨r - 2, by omega, ?_⟩))
        have h2 : (2 : ZMod N) + ((r - 2 : ℕ) : ZMod N) = (r : ZMod N) := by
          rw [← Nat.cast_two, ← Nat.cast_add]; congr 1; omega
        rw [add_assoc, h2, hrz]
  have harc_B : periodicArc N (i + 1) m ⊆ insert kL (sM ∪ sR) := by
    intro z hz
    obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp hz
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp only [Nat.cast_zero, add_zero] at hrz
      exact Finset.mem_insert.mpr (Or.inl hrz.symm)
    · by_cases hrm : 1 + r < m - 1
      · refine Finset.mem_insert_of_mem (Finset.mem_union_left _
          (mem_periodicArc_iff.mpr ⟨r - 1, by omega, ?_⟩))
        have hnat : 2 + (r - 1) = 1 + r := by omega
        rw [add_assoc, ← Nat.cast_two, ← Nat.cast_add, hnat, Nat.cast_add, Nat.cast_one,
          ← add_assoc, hrz]
      · refine Finset.mem_insert_of_mem (Finset.mem_union_right _
          (mem_periodicArc_iff.mpr ⟨1 + r - (m - 1), by omega, ?_⟩))
        have hnat : m - 1 + (1 + r - (m - 1)) = 1 + r := by omega
        dsimp [kR]
        rw [add_assoc, ← Nat.cast_add, hnat, Nat.cast_add, Nat.cast_one, ← add_assoc, hrz]
  have hA_supp : A ∈ supportSubmodule b (insert kR (sL ∪ sM)) :=
    supportSubmodule_mono b harc_A (strictlyLocalAtSubmodule_le_supportSubmodule b m i hA)
  have hB_supp : B ∈ supportSubmodule b (insert kL (sM ∪ sR)) :=
    supportSubmodule_mono b harc_B (strictlyLocalAtSubmodule_le_supportSubmodule b m (i + 1) hB)
  have hA_eq := sum_subsystemLift_sliceMatrix_mul b hb_one hkR_not_LM hA_supp
    (fun α hnz ↦ ((isStringAt_def ..).mp ((mem_strictlyLocalAtSubmodule_iff ..).mp hA α hnz)).2.2.2)
  have hB_eq := sum_subsystemLift_sliceMatrix_mul b hb_one hkL_not_MR hB_supp
    (fun α hnz ↦ ((isStringAt_def ..).mp ((mem_strictlyLocalAtSubmodule_iff ..).mp hB α hnz)).2.2.1)
  have hH2R := strictlyLocalAtSubmodule_le_supportSubmodule b 2 kR (hH2 kR)
  have hH2L := strictlyLocalAtSubmodule_le_supportSubmodule b 2 i (hH2 i)
  have hdisj_R_LM : Disjoint sR (sL ∪ sM) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_LR.symm, hdisj_MR.symm⟩
  have hdisj_L_MR : Disjoint sL (sM ∪ sR) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_LM, hdisj_LR⟩
  have hYR_supp : ∀ α, stringSupport α ⊆ sL ∪ sM →
      ⁅Matrix.subsystemLift (α := fun _ ↦ σ) kR (sliceMatrix b kR A α), H2 kR⁆ ∈
        supportSubmodule b sR := by
    intro α _
    have hkR_sR : ({kR} : Finset (ZMod N)) ⊆ sR :=
      Finset.singleton_subset_iff.mpr (mem_periodicArc_iff.mpr ⟨0, by omega, by simp⟩)
    exact supportSubmodule_mono b (Finset.union_subset hkR_sR (Finset.Subset.refl _))
      (commutator_mem_supportSubmodule_union b hb_one
        (subsystemLift_mem_supportSubmodule b hb_one kR _) hH2R)
  have hYL_supp : ∀ β, stringSupport β ⊆ sM ∪ sR →
      -⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL (sliceMatrix b kL B β), H2 i⁆ ∈
        supportSubmodule b sL := by
    intro β _
    have hkL_sL : ({kL} : Finset (ZMod N)) ⊆ sL :=
      Finset.singleton_subset_iff.mpr (mem_periodicArc_iff.mpr ⟨1, by omega, by simp [kL]⟩)
    exact Submodule.neg_mem _ (supportSubmodule_mono b
      (Finset.union_subset hkL_sL (Finset.Subset.refl _))
      (commutator_mem_supportSubmodule_union b hb_one
        (subsystemLift_mem_supportSubmodule b hb_one kL _) hH2L))
  have hcomm_eq :
      (∑ α ∈ Finset.univ.filter (fun α : ZMod N → Option τ ↦ stringSupport α ⊆ sL ∪ sM),
          ⁅Matrix.subsystemLift (α := fun _ ↦ σ) kR (sliceMatrix b kR A α), H2 kR⁆ *
            piKroneckerBasis b α) =
        ∑ β ∈ Finset.univ.filter (fun β : ZMod N → Option τ ↦ stringSupport β ⊆ sM ∪ sR),
          (-⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL (sliceMatrix b kL B β), H2 i⁆) *
            piKroneckerBasis b β := by
    have h1 : ⁅A, H2 kR⁆ = -⁅B, H2 i⁆ := eq_neg_of_add_eq_zero_left hAB
    calc
      (∑ α ∈ Finset.univ.filter (fun α : ZMod N → Option τ ↦ stringSupport α ⊆ sL ∪ sM),
          ⁅Matrix.subsystemLift (α := fun _ ↦ σ) kR (sliceMatrix b kR A α), H2 kR⁆ *
            piKroneckerBasis b α)
        = ⁅A, H2 kR⁆ := by
            conv_rhs => rw [← hA_eq]
            rw [sum_lie]
            refine Finset.sum_congr rfl fun α hα ↦ ?_
            rw [Finset.mem_filter] at hα
            have hα_s : piKroneckerBasis b α ∈ supportSubmodule b (sL ∪ sM) := by
              rw [mem_supportSubmodule_iff]
              intro δ hδ; rw [Module.Basis.repr_self, Finsupp.single_apply] at hδ
              by_cases h : δ = α
              · subst h; exact hα.2
              · simp [h] at hδ
            exact (mul_lie_of_commute_right
              (commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one
                hdisj_R_LM.symm hα_s hH2R)).symm
      _ = -⁅B, H2 i⁆ := h1
      _ = ∑ β ∈ Finset.univ.filter (fun β : ZMod N → Option τ ↦ stringSupport β ⊆ sM ∪ sR),
            (-⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL (sliceMatrix b kL B β), H2 i⁆) *
              piKroneckerBasis b β := by
            conv_lhs => rw [← hB_eq]
            rw [sum_lie, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun β hβ ↦ ?_
            rw [Finset.mem_filter] at hβ
            have hβ_s : piKroneckerBasis b β ∈ supportSubmodule b (sM ∪ sR) := by
              rw [mem_supportSubmodule_iff]
              intro δ hδ; rw [Module.Basis.repr_self, Finsupp.single_apply] at hδ
              by_cases h : δ = β
              · subst h; exact hβ.2
              · simp [h] at hδ
            rw [mul_lie_of_commute_right
              (commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one
                hdisj_L_MR.symm hβ_s hH2L), neg_mul]
  let embedTr : (τ → 𝕜) →ₗ[𝕜] Matrix σ σ 𝕜 :=
    { toFun := fun v ↦ ∑ a : τ, v a • b (some a)
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [Finset.smul_sum, mul_smul] }
  let ΦR : (τ → 𝕜) →ₗ[𝕜] ((ZMod N → Option τ) → 𝕜) :=
    { toFun := fun v νR ↦
        if stringSupport νR ⊆ sR then
          (piKroneckerBasis b).repr ⁅Matrix.subsystemLift (α := fun _ ↦ σ) kR (embedTr v),
            H2 kR⁆ νR
        else 0
      map_add' := fun u v ↦ by
        funext νR; by_cases h : stringSupport νR ⊆ sR
        · simp [h, map_add, Matrix.subsystemLift_add, add_lie]
        · simp [h]
      map_smul' := fun c v ↦ by
        funext νR; by_cases h : stringSupport νR ⊆ sR
        · simp [h, map_smul, Matrix.subsystemLift_smul, smul_lie]
        · simp [h] }
  have hΦR_inj : LinearMap.ker ΦR = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro u v huv
    rw [← sub_eq_zero] at huv ⊢
    have hfg : ΦR (u - v) = 0 := by rw [map_sub, huv]
    let d := u - v
    have hd_tr : (embedTr d).trace = 0 := by
      simp [embedTr, Matrix.trace_sum, Matrix.trace_smul, hb_tr]
    have hd_supp :
        ⁅Matrix.subsystemLift (α := fun _ ↦ σ) kR (embedTr d), H2 kR⁆ ∈
          supportSubmodule b sR := by
      have hkR_sR : ({kR} : Finset (ZMod N)) ⊆ sR :=
        Finset.singleton_subset_iff.mpr (mem_periodicArc_iff.mpr ⟨0, by omega, by simp⟩)
      exact supportSubmodule_mono b (Finset.union_subset hkR_sR (Finset.Subset.refl _))
        (commutator_mem_supportSubmodule_union b hb_one
          (subsystemLift_mem_supportSubmodule b hb_one kR _) hH2R)
    have hcomm0 : ⁅Matrix.subsystemLift (α := fun _ ↦ σ) kR (embedTr d), H2 kR⁆ = 0 := by
      rw [← sum_support_repr b hd_supp]
      refine Finset.sum_eq_zero fun νR hνR ↦ ?_
      rw [Finset.mem_filter] at hνR
      have h0 : ΦR d νR = 0 := congrFun hfg νR
      simp only [ΦR, LinearMap.coe_mk, AddHom.coe_mk, hνR.2, ↓reduceIte] at h0
      rw [h0, zero_smul]
    have hemb0 : embedTr d = 0 := (hInj kR (embedTr d) hd_tr).2 hcomm0
    funext a
    change d a = 0
    have hrepr0 : b.repr (embedTr d) (some a) = 0 := by rw [hemb0, map_zero, zero_apply]
    change (FunLike.evalLinearMap 𝕜 _ (some a)) (b.repr (∑ c : τ, d c • b (some c))) = 0 at hrepr0
    rw [map_sum, map_sum, Finset.sum_eq_single a] at hrepr0
    · simpa [Module.Basis.repr_self] using hrepr0
    · intro c _ hca
      rw [map_smul, map_smul, smul_eq_mul, FunLike.evalLinearMap_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (by simpa using hca.symm), mul_zero]
    · simp
  obtain ⟨ΨR, hΨR⟩ := LinearMap.exists_leftInverse_of_injective ΦR hΦR_inj
  have hΨR_id : ∀ v : τ → 𝕜, ΨR (ΦR v) = v := fun v ↦ congrFun (congrArg DFunLike.coe hΨR) v
  let sR_set := Finset.univ.filter (fun νR : ZMod N → Option τ ↦ stringSupport νR ⊆ sR)
  let sM_set := Finset.univ.filter (fun μM : ZMod N → Option τ ↦ stringSupport μM ⊆ sM)
  let sL_set := Finset.univ.filter (fun νL : ZMod N → Option τ ↦ stringSupport νL ⊆ sL)
  let mergeString : Finset (ZMod N) → (ZMod N → Option τ) → (ZMod N → Option τ) →
      (ZMod N → Option τ) := fun s u v z ↦ if z ∈ s then u z else v z
  let U : (ZMod N → Option τ) → τ → Matrix σ σ 𝕜 := fun μM a ↦
    ∑ νR ∈ sR_set, (ΨR (Pi.single νR 1) a) • sliceMatrix b kL B (mergeString sR νR μM)
  let W : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 :=
    ∑ μM ∈ sM_set, ∑ a : τ,
      Matrix.subsystemLift (α := fun _ ↦ σ) kL (U μM a) * piKroneckerBasis b μM *
        Matrix.subsystemLift (α := fun _ ↦ σ) kR (b (some a))
  have hU_coord : ∀ μM ∈ sM_set, ∀ νL ∈ sL_set, ∀ a : τ,
      (piKroneckerBasis b).repr (-⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL (U μM a), H2 i⁆) νL =
        (piKroneckerBasis b).repr A (Function.update (mergeString sL νL μM) kR (some a)) := by
    intro μM hμM_mem νL hνL_mem a
    have hμM := (Finset.mem_filter.mp hμM_mem).2
    have hνL := (Finset.mem_filter.mp hνL_mem).2
    have hα_LM : stringSupport (mergeString sL νL μM) ⊆ sL ∪ sM := by
      intro z hz; by_cases hzL : z ∈ sL
      · exact Finset.mem_union_left _ hzL
      · have hz' := (mem_stringSupport_iff _ z).mp hz
        simp only [mergeString, hzL, ↓reduceIte] at hz'
        exact Finset.mem_union_right _ (hμM ((mem_stringSupport_iff μM z).mpr hz'))
    have hslice_eq : ∀ νR ∈ sR_set,
        (piKroneckerBasis b).repr
          (-⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL
              (sliceMatrix b kL B (mergeString sR νR μM)), H2 i⁆) νL =
          (piKroneckerBasis b).repr
            ⁅Matrix.subsystemLift (α := fun _ ↦ σ) kR
              (sliceMatrix b kR A (mergeString sL νL μM)), H2 kR⁆ νR := by
      intro νR hνR_mem
      have hνR := (Finset.mem_filter.mp hνR_mem).2
      have hβ_MR : stringSupport (mergeString sR νR μM) ⊆ sM ∪ sR := by
        intro z hz; by_cases hzR : z ∈ sR
        · exact Finset.mem_union_right _ hzR
        · have hz' := (mem_stringSupport_iff _ z).mp hz
          simp only [mergeString, hzR, ↓reduceIte] at hz'
          exact Finset.mem_union_left _ (hμM ((mem_stringSupport_iff μM z).mpr hz'))
      have hγ_eq' : (fun z ↦ if z ∈ sL then νL z else mergeString sR νR μM z) =
          (fun z ↦ if z ∈ sR then νR z else mergeString sL νL μM z) := by
        funext z
        by_cases hzL : z ∈ sL
        · have hzR : z ∉ sR := Finset.disjoint_left.mp hdisj_LR hzL
          simp [mergeString, hzL, hzR]
        · simp [mergeString, hzL]
      have hL := repr_sum_mul_basis_disjoint b hb_one hdisj_L_MR
        (fun β ↦ -⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL (sliceMatrix b kL B β), H2 i⁆)
        hYL_supp hνL hβ_MR
      have hR := repr_sum_mul_basis_disjoint b hb_one hdisj_R_LM
        (fun α ↦ ⁅Matrix.subsystemLift (α := fun _ ↦ σ) kR (sliceMatrix b kR A α), H2 kR⁆)
        hYR_supp hνR hα_LM
      change _ = _ at hL hR
      rw [← hL, ← hcomm_eq, hγ_eq', hR]
    let tA : τ → 𝕜 := fun c ↦
      (piKroneckerBasis b).repr A (Function.update (mergeString sL νL μM) kR (some c))
    have hemb_tA : embedTr tA = sliceMatrix b kR A (mergeString sL νL μM) := rfl
    have hΦ_sum : ∑ νR ∈ sR_set, (ΦR tA νR) • (Pi.single νR (1 : 𝕜)) = ΦR tA := by
      funext νR; rw [Finset.sum_apply]
      by_cases hνR : stringSupport νR ⊆ sR
      · rw [Finset.sum_eq_single νR]
        · simp
        · intro ν' _ hne; simp [Pi.single_eq_of_ne hne.symm]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ νR, hνR⟩) hnot
      · simp only [ΦR, LinearMap.coe_mk, AddHom.coe_mk, hνR, ↓reduceIte]
        refine Finset.sum_eq_zero fun ν' _ ↦ ?_
        by_cases h : ν' = νR
        · subst h; simp [hνR]
        · simp [Pi.single_eq_of_ne (Ne.symm h)]
    calc
      (piKroneckerBasis b).repr (-⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL (U μM a), H2 i⁆) νL
        = ∑ νR ∈ sR_set, (ΨR (Pi.single νR 1) a) *
            (piKroneckerBasis b).repr
              (-⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL
                  (sliceMatrix b kL B (mergeString sR νR μM)), H2 i⁆) νL := by
            have hsite : Matrix.subsystemLift (α := fun _ ↦ σ) kL (U μM a) = ∑ νR ∈ sR_set,
                (ΨR (Pi.single νR 1) a) •
                  Matrix.subsystemLift (α := fun _ ↦ σ) kL
                    (sliceMatrix b kL B (mergeString sR νR μM)) := by
              rw [← subsystemLiftAlgHom_apply (α := fun _ ↦ σ), map_sum]
              refine Finset.sum_congr rfl fun νR _ ↦ by
                rw [subsystemLiftAlgHom_apply, Matrix.subsystemLift_smul]
            rw [hsite, sum_lie, ← Finset.sum_neg_distrib, repr_sum_apply]
            refine Finset.sum_congr rfl fun νR _ ↦ ?_
            rw [smul_lie, ← smul_neg, map_smul, smul_apply, smul_eq_mul]
      _ = ∑ νR ∈ sR_set, (ΦR tA νR) * (ΨR (Pi.single νR 1) a) := by
            refine Finset.sum_congr rfl fun νR hνR_mem ↦ ?_
            have hνR := (Finset.mem_filter.mp hνR_mem).2
            rw [hslice_eq νR hνR_mem, mul_comm]
            simp [ΦR, hνR, hemb_tA]
      _ = ΨR (∑ νR ∈ sR_set, (ΦR tA νR) • Pi.single νR (1 : 𝕜)) a := by
            rw [map_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun νR _ ↦ ?_
            rw [map_smul, Pi.smul_apply, smul_eq_mul]
      _ = tA a := by rw [hΦ_sum, hΨR_id]
  have hW_mem : W ∈ strictlyLocalAtSubmodule b (m - 1) (i + 1) := by
    refine Submodule.sum_mem _ fun μM hμM_mem ↦ Submodule.sum_mem _ fun a _ ↦ ?_
    have hμM := (Finset.mem_filter.mp hμM_mem).2
    have hU_tr : (U μM a).trace = 0 := by
      simp [U, Matrix.trace_sum, Matrix.trace_smul, sliceMatrix_trace_eq_zero b hb_tr]
    have hU_exp : U μM a = ∑ c : τ, b.repr (U μM a) (some c) • b (some c) := by
      conv_lhs => rw [← b.sum_repr (U μM a)]
      rw [Fintype.sum_option, repr_none_eq_zero_of_trace_eq_zero b hb_one hb_tr hU_tr,
        zero_smul, zero_add]
    rw [hU_exp, ← subsystemLiftAlgHom_apply (α := fun _ ↦ σ), map_sum, Finset.sum_mul,
      Finset.sum_mul]
    refine Submodule.sum_mem _ fun c _ ↦ ?_
    rw [subsystemLiftAlgHom_apply, Matrix.subsystemLift_smul, smul_mul_assoc, smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    have hkL_not_M : kL ∉ sM := Finset.disjoint_left.mp hdisj_LM
      (mem_periodicArc_iff.mpr ⟨1, by omega, by simp [kL]⟩)
    have hkR_not_M : kR ∉ sM := fun h ↦ hkR_not_LM (Finset.mem_union_right _ h)
    have hkL_ne_kR : kL ≠ kR := fun h ↦ by
      have := periodicArc_injOn hm1N i (r₁ := 1) (r₂ := m - 1) (by omega) (by omega)
        (by simpa [kL, kR] using h); omega
    let γ₀ : ZMod N → Option τ := Function.update (Function.update μM kL (some c)) kR (some a)
    have hprod_eq : Matrix.subsystemLift (α := fun _ ↦ σ) kL (b (some c)) *
          piKroneckerBasis b μM * Matrix.subsystemLift (α := fun _ ↦ σ) kR (b (some a)) =
        piKroneckerBasis b γ₀ := by
      have hμM_kL : μM kL = none := by
        by_contra h; exact hkL_not_M (hμM ((mem_stringSupport_iff μM kL).mpr h))
      have hμM_kR : μM kR = none := by
        by_contra h; exact hkR_not_M (hμM ((mem_stringSupport_iff μM kR).mpr h))
      rw [subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
        piKroneckerBasis_apply, piKroneckerBasis_apply,
        Matrix.piKronecker_mul, Matrix.piKronecker_mul]
      congr 1; funext z
      by_cases hzR : z = kR
      · subst hzR; simp [γ₀, hkL_ne_kR.symm, hμM_kR, hb_one]
      · by_cases hzL : z = kL
        · subst hzL; simp [γ₀, hzR, hμM_kL, hb_one]
        · simp [γ₀, hzR, hzL]
    rw [hprod_eq]
    rw [mem_strictlyLocalAtSubmodule_iff]
    intro δ hδ
    rw [Module.Basis.repr_self, Finsupp.single_apply] at hδ
    have hγδ : δ = γ₀ := by by_contra h; simp [h] at hδ
    subst hγδ
    have hkR_end : (i + 1) + ((m - 1 - 1 : ℕ) : ZMod N) = kR := by
      dsimp [kR]
      have hc : (1 : ZMod N) + ((m - 1 - 1 : ℕ) : ZMod N) = ((m - 1 : ℕ) : ZMod N) := by
        rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
      rw [add_assoc, hc]
    refine (isStringAt_def ..).mpr ⟨by omega, ?_, ?_, ?_⟩
    · intro z hz
      by_cases hzR : z = kR
      · subst hzR; exact mem_periodicArc_iff.mpr ⟨m - 1 - 1, by omega, hkR_end⟩
      · by_cases hzL : z = kL
        · subst hzL; exact mem_periodicArc_iff.mpr ⟨0, by omega, by simp [kL]⟩
        · have hzμ : z ∈ stringSupport μM := (mem_stringSupport_iff μM z).mpr (by
            have := (mem_stringSupport_iff γ₀ z).mp hz; simpa [γ₀, hzR, hzL] using this)
          obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp (hμM hzμ)
          refine mem_periodicArc_iff.mpr ⟨1 + r, by omega, ?_⟩
          rw [Nat.cast_add, Nat.cast_one]
          calc
            i + 1 + (1 + (r : ZMod N)) = (i + 2) + (r : ZMod N) := by ring
            _ = z := hrz
    · simp [γ₀, hkL_ne_kR, kL]
    · rw [hkR_end]; simp [γ₀]
  have hWA : A = -⁅W, H2 i⁆ := by
    have hsplit_LM : ∀ α : ZMod N → Option τ, stringSupport α ⊆ sL ∪ sM →
        ∃! p : (ZMod N → Option τ) × (ZMod N → Option τ),
          p.1 ∈ sL_set ∧ p.2 ∈ sM_set ∧ mergeString sL p.1 p.2 = α := by
      intro α hα
      refine ⟨(fun z ↦ if z ∈ sL then α z else none, fun z ↦ if z ∈ sM then α z else none),
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ by
          by_contra h; exact (mem_stringSupport_iff _ z).mp hz (by simp [h])⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ by
          by_contra h; exact (mem_stringSupport_iff _ z).mp hz (by simp [h])⟩, ?_⟩, ?_⟩
      · funext z
        by_cases hzL : z ∈ sL
        · simp [mergeString, hzL]
        · by_cases hzM : z ∈ sM
          · simp [mergeString, hzL, hzM]
          · have hαz : α z = none := by
              by_contra h
              rcases Finset.mem_union.mp (hα ((mem_stringSupport_iff α z).mpr h)) with h1 | h2
              · exact hzL h1
              · exact hzM h2
            simp [mergeString, hzL, hzM, hαz]
      · rintro ⟨νL, μM⟩ ⟨hνL_m, hμM_m, hmerge⟩
        have hνL := (Finset.mem_filter.mp hνL_m).2
        have hμM := (Finset.mem_filter.mp hμM_m).2
        apply Prod.ext <;> funext z
        · by_cases hzL : z ∈ sL
          · simpa [mergeString, hzL] using congrFun hmerge z
          · have h0 : νL z = none := by
              by_contra h; exact hzL (hνL ((mem_stringSupport_iff νL z).mpr h))
            simp [hzL, h0]
        · by_cases hzM : z ∈ sM
          · have hzL : z ∉ sL := Finset.disjoint_right.mp hdisj_LM hzM
            simpa [mergeString, hzL, hzM] using congrFun hmerge z
          · have h0 : μM z = none := by
              by_contra h; exact hzM (hμM ((mem_stringSupport_iff μM z).mpr h))
            simp [hzM, h0]
    have hW_comm : -⁅W, H2 i⁆ =
        ∑ μM ∈ sM_set, ∑ a : τ,
          (-⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL (U μM a), H2 i⁆) *
            piKroneckerBasis b μM * Matrix.subsystemLift (α := fun _ ↦ σ) kR (b (some a)) := by
      dsimp [W]
      rw [sum_lie, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μM hμM_mem ↦ ?_
      have hμM := (Finset.mem_filter.mp hμM_mem).2
      rw [sum_lie, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hMR_mem : piKroneckerBasis b μM *
            Matrix.subsystemLift (α := fun _ ↦ σ) kR (b (some a)) ∈
          supportSubmodule b (sM ∪ sR) := by
        have hμM_s : piKroneckerBasis b μM ∈ supportSubmodule b sM := by
          rw [mem_supportSubmodule_iff]
          intro δ hδ; rw [Module.Basis.repr_self, Finsupp.single_apply] at hδ
          by_cases h : δ = μM
          · subst h; exact hμM
          · simp [h] at hδ
        have hkR_s : Matrix.subsystemLift (α := fun _ ↦ σ) kR (b (some a)) ∈
            supportSubmodule b sR :=
          supportSubmodule_mono b (Finset.singleton_subset_iff.mpr
            (mem_periodicArc_iff.mpr ⟨0, by omega, by simp⟩))
            (subsystemLift_mem_supportSubmodule b hb_one kR _)
        exact mul_mem_supportSubmodule_union b hb_one hμM_s hkR_s
      rw [mul_assoc, mul_lie_of_commute_right
        (commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one
          hdisj_L_MR.symm hMR_mem hH2L), ← mul_assoc, neg_mul, neg_mul]
    rw [hW_comm, ← hA_eq]
    have hU_exp : ∀ μM ∈ sM_set, ∀ a : τ,
        -⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL (U μM a), H2 i⁆ =
          ∑ νL ∈ sL_set,
            (piKroneckerBasis b).repr A (Function.update (mergeString sL νL μM) kR (some a)) •
              piKroneckerBasis b νL := by
      intro μM hμM_mem a
      have hkL_sL : ({kL} : Finset (ZMod N)) ⊆ sL :=
        Finset.singleton_subset_iff.mpr (mem_periodicArc_iff.mpr ⟨1, by omega, by simp [kL]⟩)
      have hsupp : -⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL (U μM a), H2 i⁆ ∈
          supportSubmodule b sL :=
        Submodule.neg_mem _ (supportSubmodule_mono b
          (Finset.union_subset hkL_sL (Finset.Subset.refl _))
          (commutator_mem_supportSubmodule_union b hb_one
            (subsystemLift_mem_supportSubmodule b hb_one kL _) hH2L))
      conv_lhs => rw [← sum_support_repr b hsupp]
      refine Finset.sum_congr rfl fun νL hνL_mem ↦ ?_
      rw [hU_coord μM hμM_mem νL hνL_mem a]
    have hrhs :
        (∑ μM ∈ sM_set, ∑ a : τ,
            (-⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL (U μM a), H2 i⁆) *
              piKroneckerBasis b μM *
              Matrix.subsystemLift (α := fun _ ↦ σ) kR (b (some a))) =
          ∑ νL ∈ sL_set, ∑ μM ∈ sM_set,
            Matrix.subsystemLift (α := fun _ ↦ σ) kR
                (sliceMatrix b kR A (mergeString sL νL μM)) *
              piKroneckerBasis b (mergeString sL νL μM) := by
      calc
        (∑ μM ∈ sM_set, ∑ a : τ,
            (-⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL (U μM a), H2 i⁆) *
              piKroneckerBasis b μM *
              Matrix.subsystemLift (α := fun _ ↦ σ) kR (b (some a)))
          = ∑ μM ∈ sM_set, ∑ νL ∈ sL_set,
              piKroneckerBasis b (mergeString sL νL μM) *
                Matrix.subsystemLift (α := fun _ ↦ σ) kR
                  (sliceMatrix b kR A (mergeString sL νL μM)) := by
            refine Finset.sum_congr rfl fun μM hμM_mem ↦ ?_
            have hμM := (Finset.mem_filter.mp hμM_mem).2
            calc
              (∑ a : τ, (-⁅Matrix.subsystemLift (α := fun _ ↦ σ) kL (U μM a), H2 i⁆) *
                  piKroneckerBasis b μM *
                  Matrix.subsystemLift (α := fun _ ↦ σ) kR (b (some a)))
                = ∑ a : τ, ∑ νL ∈ sL_set,
                    (piKroneckerBasis b).repr A
                      (Function.update (mergeString sL νL μM) kR (some a)) •
                      (piKroneckerBasis b (mergeString sL νL μM) *
                        Matrix.subsystemLift (α := fun _ ↦ σ) kR (b (some a))) := by
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [hU_exp μM hμM_mem a, Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun νL hνL_mem ↦ ?_
                  have hνL := (Finset.mem_filter.mp hνL_mem).2
                  rw [smul_mul_assoc, smul_mul_assoc,
                    piKroneckerBasis_mul_disjoint b hb_one hdisj_LM hνL hμM]
              _ = ∑ νL ∈ sL_set,
                    piKroneckerBasis b (mergeString sL νL μM) *
                      Matrix.subsystemLift (α := fun _ ↦ σ) kR
                        (sliceMatrix b kR A (mergeString sL νL μM)) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun νL _ ↦ ?_
                  rw [sliceMatrix, ← subsystemLiftAlgHom_apply (α := fun _ ↦ σ), map_sum,
                    Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [subsystemLiftAlgHom_apply, Matrix.subsystemLift_smul, mul_smul_comm]
        _ = ∑ νL ∈ sL_set, ∑ μM ∈ sM_set,
              Matrix.subsystemLift (α := fun _ ↦ σ) kR
                  (sliceMatrix b kR A (mergeString sL νL μM)) *
                piKroneckerBasis b (mergeString sL νL μM) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun νL _ ↦ Finset.sum_congr rfl fun μM hμM_mem ↦ ?_
            have hμM := (Finset.mem_filter.mp hμM_mem).2
            have hα_s : piKroneckerBasis b (mergeString sL νL μM) ∈
                supportSubmodule b (sL ∪ sM) := by
              rw [mem_supportSubmodule_iff]
              intro δ hδ; rw [Module.Basis.repr_self, Finsupp.single_apply] at hδ
              by_cases h : δ = mergeString sL νL μM
              · subst h
                intro z hz; by_cases hzL : z ∈ sL
                · exact Finset.mem_union_left _ hzL
                · have hz' := (mem_stringSupport_iff _ z).mp hz
                  simp only [mergeString, hzL, ↓reduceIte] at hz'
                  exact Finset.mem_union_right _ (hμM ((mem_stringSupport_iff μM z).mpr hz'))
              · simp [h] at hδ
            exact (commute_of_mem_supportSubmodule_disjoint b hb_one
              (Finset.disjoint_singleton_right.mpr hkR_not_LM) hα_s
              (subsystemLift_mem_supportSubmodule b hb_one kR _)).eq
    rw [hrhs, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ ↦ mergeString sL p.1 p.2) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_) (fun _ _ ↦ rfl)
    · rcases Finset.mem_product.mp hp with ⟨_, h₂⟩
      have hμM := (Finset.mem_filter.mp h₂).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ ?_⟩
      by_cases hzL : z ∈ sL
      · exact Finset.mem_union_left _ hzL
      · have hz' := (mem_stringSupport_iff _ z).mp hz
        simp only [mergeString, hzL, ↓reduceIte] at hz'
        exact Finset.mem_union_right _ (hμM ((mem_stringSupport_iff p.2 z).mpr hz'))
    · rcases Finset.mem_product.mp hp₁ with ⟨h₁L, h₁M⟩
      rcases Finset.mem_product.mp hp₂ with ⟨h₂L, h₂M⟩
      have hα : stringSupport (mergeString sL p₁.1 p₁.2) ⊆ sL ∪ sM := by
        intro z hz; by_cases hzL : z ∈ sL
        · exact Finset.mem_union_left _ hzL
        · have hz' := (mem_stringSupport_iff _ z).mp hz
          simp only [mergeString, hzL, ↓reduceIte] at hz'
          exact Finset.mem_union_right _
            ((Finset.mem_filter.mp h₁M).2 ((mem_stringSupport_iff _ z).mpr hz'))
      obtain ⟨_, _, hunique⟩ := hsplit_LM _ hα
      exact (hunique p₁ ⟨h₁L, h₁M, rfl⟩).trans (hunique p₂ ⟨h₂L, h₂M, heq.symm⟩).symm
    · obtain ⟨p, ⟨hpL, hpM, hp_eq⟩, _⟩ := hsplit_LM α (Finset.mem_filter.mp hα).2
      exact ⟨p, Finset.mem_product.mpr ⟨hpL, hpM⟩, hp_eq⟩
  have hWB : B = ⁅W, H2 kR⁆ := by
    have hcomm_H2 : ⁅H2 i, H2 kR⁆ = 0 :=
      commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj_LR hH2L hH2R
    have hjac : ⁅⁅W, H2 kR⁆, H2 i⁆ = ⁅B, H2 i⁆ := by
      have hjac' : ⁅⁅W, H2 i⁆, H2 kR⁆ = ⁅⁅W, H2 kR⁆, H2 i⁆ + ⁅W, ⁅H2 i, H2 kR⁆⁆ := by
        simp only [Ring.lie_def]; noncomm_ring
      rw [hcomm_H2, lie_zero, add_zero] at hjac'
      have hW_neg : ⁅W, H2 i⁆ = -A := by rw [hWA, neg_neg]
      rw [hW_neg, neg_lie] at hjac'
      exact hjac'.symm.trans (eq_neg_of_add_eq_zero_right hAB).symm
    have hkR_shift : (i + 1) + ((m - 1 - 1 : ℕ) : ZMod N) = kR := by
      dsimp [kR]
      have hc : (1 : ZMod N) + ((m - 1 - 1 : ℕ) : ZMod N) = ((m - 1 : ℕ) : ZMod N) := by
        rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
      rw [add_assoc, hc]
    have hWR_mem : ⁅W, H2 kR⁆ ∈ strictlyLocalAtSubmodule b m (i + 1) := by
      have hmem := commutator_mem_strictlyLocalAt_of_right_overlap b hb_one hb_tr
        (l := m - 1) (by omega) (by omega) hW_mem (by rw [hkR_shift]; exact hH2 kR)
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hmem
    have hdiff0 : ⁅W, H2 kR⁆ - B = 0 :=
      commutator_left_eq_zero_of_mem_strictlyLocalAt b hb_one hb_tr hH2 hInj
        (by omega : 1 ≤ m) hm1N i (Submodule.sub_mem _ hWR_mem hB)
        (by rw [sub_lie, hjac, sub_self])
    exact (sub_eq_zero.mp hdiff0).symm
  refine ⟨W, ⟨hW_mem, hWA, hWB⟩, fun W' ⟨hW'_mem, hW'A, _⟩ ↦ ?_⟩
  have hW'0 : ⁅W', H2 i⁆ = -A := neg_eq_iff_eq_neg.mp hW'A.symm
  have hW0 : ⁅W, H2 i⁆ = -A := neg_eq_iff_eq_neg.mp hWA.symm
  have hdiff0 : W' - W = 0 :=
    commutator_left_eq_zero_of_mem_strictlyLocalAt b hb_one hb_tr hH2 hInj
      (by omega : 1 ≤ m - 1) (by omega : m - 1 + 1 ≤ N) i
      (Submodule.sub_mem _ hW'_mem hW_mem)
      (by rw [sub_lie, hW'0, hW0, sub_self])
  exact sub_eq_zero.mp hdiff0

/-- Boost linear map `commutatorBoundedSubmodule b H (k - 1) →ₗ[𝕜] commutatorBoundedSubmodule b H k`
(`3 ≤ k`, `2 * k ≤ N`) sending `X` to `∑ i, ⁅localPartAt b (k - 1) i X, H2 (i + (k - 2))⁆`. -/
noncomputable def boostLocalMap {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    {k : ℕ} (hk3 : 3 ≤ k) (hkN : 2 * k ≤ N) :
    commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) (k - 1) →ₗ[𝕜]
      commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) k where
  toFun X :=
    ⟨∑ i : ZMod N, ⁅localPartAt b (k - 1) i X.val, H2 (i + ((k - 2 : ℕ) : ZMod N))⁆,
      (mem_commutatorBoundedSubmodule_iff ..).mpr (by
        have hk1_sub : k - 1 - 1 = k - 2 := rfl
        have hYi : ∀ i : ZMod N,
            ⁅localPartAt b (k - 1) i X.val, H2 (i + ((k - 2 : ℕ) : ZMod N))⁆ ∈
              strictlyLocalAtSubmodule b k i := by
          intro i
          have h := commutator_mem_strictlyLocalAt_of_right_overlap b hb_one hb_tr
            (l := k - 1) (by omega) (by omega) (localPartAt_mem b (k - 1) i X.val)
            (by simpa [hk1_sub] using hH2 (i + ((k - 2 : ℕ) : ZMod N)))
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using h
        have hY_mem : (∑ i : ZMod N,
            ⁅localPartAt b (k - 1) i X.val, H2 (i + ((k - 2 : ℕ) : ZMod N))⁆) ∈
              strictlyLocalSubmodule b k := sum_mem_strictlyLocalSubmodule b hkN hYi
        refine ⟨hY_mem, (opLen_commutator_le_iff_boundary b hb_one hb_tr hH2 hH1
          (by omega) hkN hY_mem).mpr fun i ↦ ?_⟩
        rw [localPartAt_sum_of_mem_strictlyLocalAtSubmodule b hkN hYi i,
          localPartAt_sum_of_mem_strictlyLocalAtSubmodule b hkN hYi (i + 1)]
        have hXmem := (mem_commutatorBoundedSubmodule_iff ..).mp X.property
        have hbd := (opLen_commutator_le_iff_boundary b hb_one hb_tr hH2 hH1
          (l := k - 1) (by omega) (by omega) hXmem.1).mp hXmem.2 i
        have hYi_eq : ⁅localPartAt b (k - 1) i X.val, H2 (i + ((k - 2 : ℕ) : ZMod N))⁆ =
            -⁅localPartAt b (k - 1) (i + 1) X.val, H2 i⁆ :=
          eq_neg_of_add_eq_zero_left (by simpa [hk1_sub] using hbd)
        have hshift : (i + 1) + ((k - 2 : ℕ) : ZMod N) = i + ((k - 1 : ℕ) : ZMod N) := by
          have hc : (1 : ZMod N) + ((k - 2 : ℕ) : ZMod N) = ((k - 1 : ℕ) : ZMod N) := by
            rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
          rw [add_assoc, hc]
        have hdisj : Disjoint (periodicArc N i 2)
            (periodicArc N (i + ((k - 1 : ℕ) : ZMod N)) 2) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨r₁, hr₁, h₁⟩ := mem_periodicArc_iff.mp hz1
          obtain ⟨r₂, hr₂, h₂⟩ := mem_periodicArc_iff.mp hz2
          have heq : i + (r₁ : ZMod N) = i + ((k - 1 + r₂ : ℕ) : ZMod N) := by
            rw [h₁, Nat.cast_add, ← add_assoc, h₂]
          have := periodicArc_injOn (by omega : k + 1 ≤ N) i
            (by omega : r₁ < k + 1) (by omega : k - 1 + r₂ < k + 1) heq; omega
        have hcomm0 : ⁅H2 i, H2 (i + ((k - 1 : ℕ) : ZMod N))⁆ = 0 :=
          commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj
            (strictlyLocalAtSubmodule_le_supportSubmodule b 2 i (hH2 i))
            (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _))
        have hjac :
            ⁅⁅localPartAt b (k - 1) (i + 1) X.val, H2 i⁆, H2 (i + ((k - 1 : ℕ) : ZMod N))⁆ =
              ⁅⁅localPartAt b (k - 1) (i + 1) X.val, H2 (i + ((k - 1 : ℕ) : ZMod N))⁆, H2 i⁆ +
                ⁅localPartAt b (k - 1) (i + 1) X.val,
                  ⁅H2 i, H2 (i + ((k - 1 : ℕ) : ZMod N))⁆⁆ := by
          simp only [Ring.lie_def]; noncomm_ring
        rw [hYi_eq, hshift, neg_lie, hjac, hcomm0, lie_zero, add_zero, neg_add_cancel])⟩
  map_add' X Y := by ext1; simp [add_lie, Finset.sum_add_distrib]
  map_smul' c X := by ext1; simp [smul_lie, Finset.smul_sum]

@[simp]
theorem boostLocalMap_coe {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    {k : ℕ} (hk3 : 3 ≤ k) (hkN : 2 * k ≤ N)
    (X : commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) (k - 1)) :
    (boostLocalMap b hb_one hb_tr hH2 hH1 hk3 hkN X :
      Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) =
      ∑ i : ZMod N, ⁅localPartAt b (k - 1) i X.val, H2 (i + ((k - 2 : ℕ) : ZMod N))⁆ := by rfl

private lemma boostLocalMap_bijective {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    (hInj : IsLocallyCommutatorInjective H2)
    {k : ℕ} (hk3 : 3 ≤ k) (hkN : 2 * k ≤ N) :
    Function.Bijective (boostLocalMap b hb_one hb_tr hH2 hH1 hk3 hkN) := ⟨by
  intro X Y hXY
  rw [← sub_eq_zero] at hXY ⊢
  let D := X - Y
  have hD0 : boostLocalMap b hb_one hb_tr hH2 hH1 hk3 hkN D = 0 := by
    simpa [D, map_sub] using hXY
  have hD_coe : (∑ i : ZMod N,
      ⁅localPartAt b (k - 1) i D.val, H2 (i + ((k - 2 : ℕ) : ZMod N))⁆) = 0 :=
    (boostLocalMap_coe b hb_one hb_tr hH2 hH1 hk3 hkN D).symm.trans (congrArg Subtype.val hD0)
  have hYi : ∀ i : ZMod N,
      ⁅localPartAt b (k - 1) i D.val, H2 (i + ((k - 2 : ℕ) : ZMod N))⁆ ∈
        strictlyLocalAtSubmodule b k i := by
    intro i
    have h := commutator_mem_strictlyLocalAt_of_right_overlap b hb_one hb_tr
      (l := k - 1) (by omega) (by omega) (localPartAt_mem b (k - 1) i D.val)
      (hH2 (i + ((k - 2 : ℕ) : ZMod N)))
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using h
  ext1
  have hDmem := ((mem_commutatorBoundedSubmodule_iff ..).mp D.property).1
  refine (eq_zero_iff_forall_localPartAt_eq_zero b (by omega) (by omega) hDmem).mpr fun i ↦ ?_
  have hcomm_i : ⁅localPartAt b (k - 1) i D.val, H2 (i + ((k - 2 : ℕ) : ZMod N))⁆ = 0 := by
    have h := localPartAt_sum_of_mem_strictlyLocalAtSubmodule b hkN hYi i
    rw [hD_coe, map_zero] at h; exact h.symm
  exact commutator_right_eq_zero_of_mem_strictlyLocalAt b hb_one hb_tr hH2 hInj
    (by omega : 1 ≤ k - 1) (by omega : k - 1 + 1 ≤ N) i
    (localPartAt_mem b (k - 1) i D.val) hcomm_i,
by
  intro Y
  have hYmem := (mem_commutatorBoundedSubmodule_iff ..).mp Y.property
  have hbd : ∀ i : ZMod N,
      ⁅localPartAt b k i Y.val, H2 (i + ((k - 1 : ℕ) : ZMod N))⁆ +
        ⁅localPartAt b k (i + 1) Y.val, H2 i⁆ = 0 :=
    (opLen_commutator_le_iff_boundary b hb_one hb_tr hH2 hH1 (by omega) hkN hYmem.1).mp hYmem.2
  have hbr : ∀ j : ZMod N,
      ∃ W : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜,
        W ∈ strictlyLocalAtSubmodule b (k - 1) j ∧
          localPartAt b k (j - 1) Y.val = -⁅W, H2 (j - 1)⁆ ∧
          localPartAt b k j Y.val = ⁅W, H2 ((j - 1) + ((k - 1 : ℕ) : ZMod N))⁆ := by
    intro j
    obtain ⟨W, ⟨hWm, hWA, hWB⟩, _⟩ := exists_unique_bridge_of_boundary_eq b hb_one hb_tr hH2 hInj
      hk3 hkN (j - 1) (localPartAt_mem b k (j - 1) Y.val)
      (by simpa using localPartAt_mem b k j Y.val) (by simpa using hbd (j - 1))
    exact ⟨W, by simpa using hWm, hWA, by simpa using hWB⟩
  choose W hW_mem hW_left hW_right using hbr
  have hshift : ∀ j : ZMod N,
      (j - 1) + ((k - 1 : ℕ) : ZMod N) = j + ((k - 2 : ℕ) : ZMod N) := by
    intro j
    have hnat : k - 1 = 1 + (k - 2) := by omega
    rw [hnat, Nat.cast_add, Nat.cast_one]; ring
  let Xval : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 := ∑ j : ZMod N, W j
  have hX_mem : Xval ∈ strictlyLocalSubmodule b (k - 1) :=
    sum_mem_strictlyLocalSubmodule b (by omega) hW_mem
  have hX_part : ∀ j : ZMod N, localPartAt b (k - 1) j Xval = W j :=
    localPartAt_sum_of_mem_strictlyLocalAtSubmodule b (by omega) hW_mem
  have hX_bd : opLen b ⁅Xval, ∑ j : ZMod N, (H2 j + H1 j)⁆ ≤ k - 1 := by
    refine (opLen_commutator_le_iff_boundary b hb_one hb_tr hH2 hH1
      (l := k - 1) (by omega) (by omega) hX_mem).mpr fun i ↦ ?_
    rw [hX_part i, hX_part (i + 1)]
    have h1 := hW_right i
    rw [hshift i] at h1
    have h2 := hW_left (i + 1)
    simp only [add_sub_cancel_right] at h2
    have hneg : ⁅W (i + 1), H2 i⁆ = -localPartAt b k i Y.val :=
      (neg_eq_iff_eq_neg.mpr h2).symm
    change ⁅W i, H2 (i + ((k - 2 : ℕ) : ZMod N))⁆ + ⁅W (i + 1), H2 i⁆ = 0
    rw [← h1, hneg, add_neg_cancel]
  refine ⟨⟨Xval, (mem_commutatorBoundedSubmodule_iff ..).mpr ⟨hX_mem, hX_bd⟩⟩, ?_⟩
  ext1
  rw [boostLocalMap_coe]
  calc
    (∑ i : ZMod N, ⁅localPartAt b (k - 1) i Xval, H2 (i + ((k - 2 : ℕ) : ZMod N))⁆)
      = ∑ i : ZMod N, localPartAt b k i Y.val := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hX_part i, ← hshift i, ← hW_right i]
    _ = Y.val := sum_localPartAt_eq_self b (by omega) hkN hYmem.1⟩

/-- Linear isomorphism
`commutatorBoundedSubmodule b H (k - 1) ≃ₗ[𝕜] commutatorBoundedSubmodule b H k` (`3 ≤ k`,
`2 * k ≤ N`) under local commutator injectivity `IsLocallyCommutatorInjective H2`. -/
noncomputable def boostLocalEquiv {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    (hInj : IsLocallyCommutatorInjective H2)
    {k : ℕ} (hk3 : 3 ≤ k) (hkN : 2 * k ≤ N) :
    commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) (k - 1) ≃ₗ[𝕜]
      commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) k :=
  LinearEquiv.ofBijective (boostLocalMap b hb_one hb_tr hH2 hH1 hk3 hkN)
    (boostLocalMap_bijective b hb_one hb_tr hH2 hH1 hInj hk3 hkN)

@[simp]
theorem boostLocalEquiv_apply_coe {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    (hInj : IsLocallyCommutatorInjective H2)
    {k : ℕ} (hk3 : 3 ≤ k) (hkN : 2 * k ≤ N)
    (X : commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) (k - 1)) :
    (boostLocalEquiv b hb_one hb_tr hH2 hH1 hInj hk3 hkN X :
      Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) =
      ∑ i : ZMod N, ⁅localPartAt b (k - 1) i X.val, H2 (i + ((k - 2 : ℕ) : ZMod N))⁆ := by
  unfold boostLocalEquiv
  rw [LinearEquiv.ofBijective_apply, boostLocalMap_coe]

end TwoSidedBridgeAndBoost

end QuantumInformation

end
