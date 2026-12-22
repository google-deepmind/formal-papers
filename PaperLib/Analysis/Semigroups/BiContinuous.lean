module

public import PaperLib.Analysis.LocallyConvex.MixedTopology
public import PaperLib.Analysis.LocallyConvex.SemiReflexive
public import PaperLib.Analysis.Semigroups.LocallyConvexDissipative
public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.LinearEquiv
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Resolvent.LowerBound

/-!
# Bi-Continuous Semigroups on Saks Spaces

Foundations for bi-continuous semigroups on Saks spaces `(X, ‖·‖, τ)` over `𝕜`
(`[RCLike 𝕜]`), under Mathlib's topological order where `t₁ ≤ t₂` means `t₁` is **finer** than `t₂`,
so `(UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ S.mixedTopology ≤ S.coarseTopology`.
All results are proved under standard Lean axioms.

## Main declarations

* `LinearPMap.IsNormDissipative`,
  `LinearPMap.isNormDissipative_iff_isSeminormDissipative_singleton`,
  `LinearPMap.isNormDissipative_iff_tauCeti_isDissipative`,
  `LinearPMap.IsSeminormDissipative.isNormDissipative_of_isNormingSeminormSystem`.
* `LocallyConvex.SaksSpace.IsBiClosed`, `LocallyConvex.SaksSpace.IsBiDenseDomain`, equivalences with
  sequential closedness / density in `S.Mixed` and any topology sharing convergent sequences with
  `S.mixedTopology`.
* `LocallyConvex.BiContinuousSemigroup`, `LocallyConvex.BiContinuousSemigroup.HasType`,
  `LocallyConvex.BiContinuousSemigroup.IsContraction`,
  `LocallyConvex.BiContinuousSemigroup.rescale`,
  `LocallyConvex.BiContinuousSemigroup.ofSeqEquicontinuous`,
  `LocallyConvex.LCSemigroup.toBiContinuousSemigroup`,
  `LocallyConvex.BiContinuousSemigroup.toLCSemigroupMixed`,
  `LocallyConvex.SaksSpace.IsEquitightFamily`,
  `LocallyConvex.BiContinuousSemigroup.IsLocallyEquitight`,
  `LocallyConvex.BiContinuousSemigroup.IsQuasiEquitight`,
  `LocallyConvex.BiContinuousSemigroup.isQuasiEquitight_of_isCSequential`.

## References

* Karsten Kruse, Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous
  semigroups*, arXiv:2206.00887 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped NNReal

universe u v

/-! ### 1. Banach `𝕜`-Dissipativity and Norming Seminorm Systems -/

namespace LinearPMap

section NormDissipative

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Banach-space `𝕜`-dissipativity: `λ * ‖x‖ ≤ ‖(λ : 𝕜) • x - A x‖` for all `λ > 0` and
`x ∈ D(A)`. -/
def IsNormDissipative (A : X →ₗ.[𝕜] X) : Prop :=
  ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ x : A.domain,
    lam * ‖(x : X)‖ ≤ ‖algebraMap ℝ 𝕜 lam • (x : X) - A x‖

theorem isNormDissipative_def (A : X →ₗ.[𝕜] X) :
    A.IsNormDissipative = ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ x : A.domain,
      lam * ‖(x : X)‖ ≤ ‖algebraMap ℝ 𝕜 lam • (x : X) - A x‖ := by rfl

theorem isNormDissipative_iff (A : X →ₗ.[𝕜] X) :
    A.IsNormDissipative ↔ ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ x : A.domain,
      lam * ‖(x : X)‖ ≤ ‖algebraMap ℝ 𝕜 lam • (x : X) - A x‖ := by rfl

/-- `IsNormDissipative` coincides with `IsSeminormDissipative` for `{normSeminorm 𝕜 X}`. -/
theorem isNormDissipative_iff_isSeminormDissipative_singleton (A : X →ₗ.[𝕜] X) :
    A.IsNormDissipative ↔ A.IsSeminormDissipative {normSeminorm 𝕜 X} := by
  simp only [isNormDissipative_iff, isSeminormDissipative_iff, mem_singleton_iff, forall_eq,
    coe_normSeminorm]

/-- Dissipativity passes to smaller operators: `A ≤ B` and `B.IsNormDissipative` implies
`A.IsNormDissipative`. -/
theorem IsNormDissipative.of_le {A B : X →ₗ.[𝕜] X} (hB : B.IsNormDissipative) (hAB : A ≤ B) :
    A.IsNormDissipative := by
  intro lam hlam x
  obtain ⟨y, hy, hAy⟩ := LinearPMap.exists_of_le hAB x
  rw [hAy, hy]
  exact hB hlam y

private lemma withSeminorms_singleton_normSeminorm :
    WithSeminorms (fun p : ({normSeminorm 𝕜 X} : Set (Seminorm 𝕜 X)) ↦ p.val) :=
  (norm_withSeminorms 𝕜 X).congr
    (fun p ↦ ⟨{()}, 1, fun x ↦ by rw [p.property]; simp⟩)
    (fun _ ↦ ⟨{⟨normSeminorm 𝕜 X, mem_singleton _⟩}, 1, fun x ↦ by simp⟩)

/-- A priori resolvent-range norm bound `‖x‖ ≤ λ⁻¹ * ‖λ • x - A x‖` for `λ > 0`. -/
theorem IsNormDissipative.norm_le_inv_mul {A : X →ₗ.[𝕜] X} (hA : A.IsNormDissipative)
    {lam : ℝ} (hlam : 0 < lam) (x : A.domain) :
    ‖(x : X)‖ ≤ lam⁻¹ * ‖algebraMap ℝ 𝕜 lam • (x : X) - A x‖ := by
  simpa [inv_mul_cancel_left₀ hlam.ne'] using
    mul_le_mul_of_nonneg_left (hA hlam x) (inv_nonneg.mpr hlam.le)

/-- For a norm-dissipative operator `A`, `λ • I - A` is injective for every `λ > 0`. -/
theorem IsNormDissipative.smul_sub_injective {A : X →ₗ.[𝕜] X} (hA : A.IsNormDissipative)
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x) :=
  ((isNormDissipative_iff_isSeminormDissipative_singleton A).mp hA).smul_sub_injective
    withSeminorms_singleton_normSeminorm hlam

/-- Surjectivity of `λ • I - A` (`λ > 0`) for norm-dissipative `A` places `λ` in
`A.continuousResolventSet`. -/
theorem IsNormDissipative.mem_resolventSet_of_surjective {A : X →ₗ.[𝕜] X}
    (hA : A.IsNormDissipative) {lam : ℝ} (hlam : 0 < lam)
    (hsurj : Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) :
    algebraMap ℝ 𝕜 lam ∈ A.continuousResolventSet :=
  ((isNormDissipative_iff_isSeminormDissipative_singleton A).mp hA).mem_resolventSet_of_surjective
    withSeminorms_singleton_normSeminorm hlam hsurj

/-- Resolvent norm contraction bound `‖A.resolvent (λ : 𝕜)‖ ≤ λ⁻¹` for norm-dissipative `A`. -/
theorem IsNormDissipative.resolvent_norm_le {A : X →ₗ.[𝕜] X} (hA : A.IsNormDissipative)
    {lam : ℝ} (hlam : 0 < lam) (hres : algebraMap ℝ 𝕜 lam ∈ A.continuousResolventSet) :
    ‖A.resolvent (algebraMap ℝ 𝕜 lam)‖ ≤ lam⁻¹ :=
  (A.isResolventAt_resolvent hres).norm_le_inv hlam (hA hlam)

/-- On a Banach space `X`, surjectivity of `λ₀ • I - A` for one `λ₀ > 0` puts `(0, ∞)` in
`A.continuousResolventSet` with `‖R(λ, A)‖ ≤ λ⁻¹`. -/
theorem IsNormDissipative.mem_resolventSet_of_exists_surjective [CompleteSpace X]
    {A : X →ₗ.[𝕜] X} (hA : A.IsNormDissipative) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hsurj₀ : Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam₀ • (x : X) - A x))
    {lam : ℝ} (hlam : 0 < lam) :
    algebraMap ℝ 𝕜 lam ∈ A.continuousResolventSet :=
  ((isNormDissipative_iff_isSeminormDissipative_singleton A).mp
    hA).mem_resolventSet_of_exists_surjective (fun _ hc ↦ cauchySeq_tendsto_of_complete hc)
      withSeminorms_singleton_normSeminorm hlam₀ hsurj₀ hlam

/-- Characterization of norm-dissipativity by positive real resolvent bounds `‖R(λ, A)‖ ≤ λ⁻¹`. -/
theorem isNormDissipative_of_forall_mem_resolventSet_norm_le {A : X →ₗ.[𝕜] X}
    (hres : ∀ lam : ℝ, 0 < lam → algebraMap ℝ 𝕜 lam ∈ A.continuousResolventSet)
    (hnorm : ∀ lam : ℝ, 0 < lam → ‖A.resolvent (algebraMap ℝ 𝕜 lam)‖ ≤ lam⁻¹) :
    A.IsNormDissipative := fun lam hlam ↦
  ((A.isResolventAt_resolvent (hres lam hlam)).norm_le_inv_iff hlam).mp (hnorm lam hlam)

/-- If `A` is `Γ`-dissipative for a norming seminorm system `Γ` on `(X, υ)`, then `A` is
norm-dissipative on `(X, ‖·‖)`. -/
theorem IsSeminormDissipative.isNormDissipative_of_isNormingSeminormSystem
    {υ : TopologicalSpace X} {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : LocallyConvex.IsNormingSeminormSystem 𝕜 υ Γ)
    {A : X →ₗ.[𝕜] X} (hA : A.IsSeminormDissipative Γ) : A.IsNormDissipative := by
  intro lam hlam x
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨p, hpΓ, hp⟩ := hΓ.exists_lt_of_lt_norm ((div_lt_iff₀' hlam).mpr hr)
  have h1 : r < lam * p (x : X) := (div_lt_iff₀' hlam).mp hp
  have h2 : lam * p (x : X) ≤ p (algebraMap ℝ 𝕜 lam • (x : X) - A x) :=
    (isSeminormDissipative_iff A Γ).mp hA hlam x p hpΓ
  exact h1.trans_le (h2.trans (hΓ.le_norm_of_mem hpΓ _))

end NormDissipative
section RealNormDissipative
/-- Over `𝕜 = ℝ`, `LinearPMap.IsNormDissipative` coincides with `TauCeti.Semigroups.IsDissipative`.
-/
theorem isNormDissipative_iff_tauCeti_isDissipative {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (A : X →ₗ.[ℝ] X) :
    A.IsNormDissipative ↔ TauCeti.Semigroups.IsDissipative A := by
  simp only [isNormDissipative_iff, TauCeti.Semigroups.isDissipative_iff,
    Algebra.algebraMap_self, RingHom.id_apply]
end RealNormDissipative
end LinearPMap

/-! ### 2. Bi-Closed and Bi-Densely Defined Operators on Saks Spaces -/

namespace LocallyConvex
namespace SaksSpace
section BiClosedAndBiDense
variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] (S : SaksSpace 𝕜 X)

/-- An unbounded linear operator `A : X →ₗ.[𝕜] X` is **bi-closed** on `S` if whenever
`u n ∈ D(A)` has `(u n)` and `(A (u n))` norm-bounded with `u n → x` and `A (u n) → y` in
`S.coarseTopology`, one has `x ∈ D(A)` and `A x = y`. -/
def IsBiClosed (A : X →ₗ.[𝕜] X) : Prop :=
  ∀ ⦃u : ℕ → A.domain⦄ ⦃x y : X⦄,
    Bornology.IsBounded (Set.range fun n ↦ (u n : X)) →
    Bornology.IsBounded (Set.range fun n ↦ A (u n)) →
    Tendsto (fun n ↦ (u n : X)) atTop (@nhds X S.coarseTopology x) →
    Tendsto (fun n ↦ A (u n)) atTop (@nhds X S.coarseTopology y) →
    ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = y

theorem isBiClosed_def (A : X →ₗ.[𝕜] X) :
    S.IsBiClosed A = ∀ ⦃u : ℕ → A.domain⦄ ⦃x y : X⦄,
      Bornology.IsBounded (Set.range fun n ↦ (u n : X)) →
      Bornology.IsBounded (Set.range fun n ↦ A (u n)) →
      Tendsto (fun n ↦ (u n : X)) atTop (@nhds X S.coarseTopology x) →
      Tendsto (fun n ↦ A (u n)) atTop (@nhds X S.coarseTopology y) →
      ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = y := by rfl

theorem isBiClosed_iff (A : X →ₗ.[𝕜] X) :
    S.IsBiClosed A ↔ ∀ ⦃u : ℕ → A.domain⦄ ⦃x y : X⦄,
      Bornology.IsBounded (Set.range fun n ↦ (u n : X)) →
      Bornology.IsBounded (Set.range fun n ↦ A (u n)) →
      Tendsto (fun n ↦ (u n : X)) atTop (@nhds X S.coarseTopology x) →
      Tendsto (fun n ↦ A (u n)) atTop (@nhds X S.coarseTopology y) →
      ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = y := by rfl

/-- An unbounded linear operator `A : X →ₗ.[𝕜] X` is **bi-densely defined** on `S` if every
`x ∈ X` is the `S.coarseTopology`-limit of a norm-bounded sequence in `A.domain`. -/
def IsBiDenseDomain (A : X →ₗ.[𝕜] X) : Prop :=
  ∀ x : X, ∃ u : ℕ → A.domain,
    Bornology.IsBounded (Set.range fun n ↦ (u n : X)) ∧
    Tendsto (fun n ↦ (u n : X)) atTop (@nhds X S.coarseTopology x)

theorem isBiDenseDomain_def (A : X →ₗ.[𝕜] X) :
    S.IsBiDenseDomain A = ∀ x : X, ∃ u : ℕ → A.domain,
      Bornology.IsBounded (Set.range fun n ↦ (u n : X)) ∧
      Tendsto (fun n ↦ (u n : X)) atTop (@nhds X S.coarseTopology x) := by rfl

theorem isBiDenseDomain_iff (A : X →ₗ.[𝕜] X) :
    S.IsBiDenseDomain A ↔ ∀ x : X, ∃ u : ℕ → A.domain,
      Bornology.IsBounded (Set.range fun n ↦ (u n : X)) ∧
      Tendsto (fun n ↦ (u n : X)) atTop (@nhds X S.coarseTopology x) := by rfl

/-- `A` is bi-closed on `S` iff `A` has sequentially closed graph in `S.Mixed`. -/
theorem isBiClosed_iff_isSeqClosedGraph_mixed (A : X →ₗ.[𝕜] X) :
    S.IsBiClosed A ↔
      (PaperLib.LinearPMap.conj (toWithLinTop 𝕜 S.mixedTopology) A).IsSeqClosedGraph := by
  let e := toWithLinTop 𝕜 S.mixedTopology
  rw [isBiClosed_iff, LinearPMap.isSeqClosedGraph_iff]
  constructor
  · intro hbi u x y hx hy
    let v : ℕ → A.domain :=
      fun n ↦ ⟨e.symm (u n : S.Mixed), PaperLib.LinearPMap.mem_conj_domain.mp (u n).property⟩
    have hvx : Bornology.IsBounded (Set.range fun n ↦ (v n : X)) ∧
        Tendsto (fun n ↦ (v n : X)) atTop (@nhds X S.coarseTopology (e.symm x)) :=
      S.tendsto_mixedTopology_iff.mp hx
    have hvy_m : Tendsto (fun n ↦ A (v n)) atTop (@nhds X S.mixedTopology (e.symm y)) :=
      hy.congr fun n ↦ by rw [PaperLib.LinearPMap.conj_apply]; rfl
    have hvy : Bornology.IsBounded (Set.range fun n ↦ A (v n)) ∧
        Tendsto (fun n ↦ A (v n)) atTop (@nhds X S.coarseTopology (e.symm y)) :=
      S.tendsto_mixedTopology_iff.mp hvy_m
    obtain ⟨hx_dom, hAx⟩ := hbi hvx.1 hvy.1 hvx.2 hvy.2
    refine ⟨PaperLib.LinearPMap.mem_conj_domain.mpr (by simpa [e] using hx_dom), ?_⟩
    rw [PaperLib.LinearPMap.conj_apply]
    exact congrArg e ((congrArg A (Subtype.ext rfl)).trans hAx)
  · intro hseq u x y hbx hby hx hy
    let v : ℕ → (PaperLib.LinearPMap.conj e A).domain :=
      fun n ↦ ⟨e (u n : X), PaperLib.LinearPMap.map_mem_conj_domain e A (u n)⟩
    have hvx : Tendsto (fun n ↦ (v n : S.Mixed)) atTop (𝓝 (e x)) :=
      S.tendsto_mixedTopology_iff.mpr ⟨hbx, hx⟩
    have hvy : Tendsto (fun n ↦ PaperLib.LinearPMap.conj e A (v n)) atTop (𝓝 (e y)) :=
      (S.tendsto_mixedTopology_iff.mpr ⟨hby, hy⟩).congr fun n ↦
        (PaperLib.LinearPMap.conj_apply_map e A (u n)).symm
    obtain ⟨hx_dom, hAx⟩ := hseq hvx hvy
    refine ⟨PaperLib.LinearPMap.mem_conj_domain.mp hx_dom, ?_⟩
    have h1 := PaperLib.LinearPMap.conj_apply e A ⟨e x, hx_dom⟩; rw [hAx] at h1
    exact (congrArg e.symm h1).symm

/-- `A` is bi-densely defined on `S` iff `A` has sequentially dense domain in `S.Mixed`. -/
theorem isBiDenseDomain_iff_isSeqDenseDomain_mixed (A : X →ₗ.[𝕜] X) :
    S.IsBiDenseDomain A ↔
      (PaperLib.LinearPMap.conj (toWithLinTop 𝕜 S.mixedTopology) A).IsSeqDenseDomain := by
  let e := toWithLinTop 𝕜 S.mixedTopology
  rw [isBiDenseDomain_iff, LinearPMap.isSeqDenseDomain_iff]
  constructor
  · intro hbi x; obtain ⟨u, hbdd, hu⟩ := hbi (e.symm x)
    exact ⟨fun n ↦ ⟨e (u n : X), PaperLib.LinearPMap.map_mem_conj_domain e A (u n)⟩,
      S.tendsto_mixedTopology_iff.mpr ⟨hbdd, hu⟩⟩
  · intro hseq x; obtain ⟨u, hu⟩ := hseq (e x)
    obtain ⟨hbdd, htau⟩ := S.tendsto_mixedTopology_iff.mp hu
    exact ⟨fun n ↦ ⟨e.symm (u n : S.Mixed), PaperLib.LinearPMap.mem_conj_domain.mp (u n).property⟩,
      hbdd, htau⟩

/-- For any topology `υ` on `X` sharing its convergent sequences with `S.mixedTopology`, `A` is
bi-closed on `S` iff `A` has sequentially closed graph in `WithLinTop υ`. -/
theorem isBiClosed_iff_isSeqClosedGraph_of_seqEq (υ : TopologicalSpace X)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X υ x) ↔ Tendsto u atTop (@nhds X S.mixedTopology x))
    (A : X →ₗ.[𝕜] X) :
    S.IsBiClosed A ↔ (PaperLib.LinearPMap.conj (toWithLinTop 𝕜 υ) A).IsSeqClosedGraph := by
  rw [S.isBiClosed_iff_isSeqClosedGraph_mixed A,
    LinearPMap.isSeqClosedGraph_iff, LinearPMap.isSeqClosedGraph_iff]
  let em := toWithLinTop 𝕜 S.mixedTopology
  let ev := toWithLinTop 𝕜 υ
  constructor
  · intro hm u x y hx hy
    let v : ℕ → (PaperLib.LinearPMap.conj em A).domain := fun n ↦
      ⟨em (ev.symm (u n : WithLinTop υ)),
        PaperLib.LinearPMap.mem_conj_domain.mpr (PaperLib.LinearPMap.mem_conj_domain.mp
            (u n).property)⟩
    have hvx : Tendsto (fun n ↦ (v n : S.Mixed)) atTop (𝓝 (em (ev.symm x))) := (h_seq _ _).mp hx
    have hvy : Tendsto (fun n ↦ PaperLib.LinearPMap.conj em A (v n)) atTop (𝓝 (em (ev.symm y))) :=
      ((h_seq _ _).mp hy).congr fun n ↦ by
        rw [PaperLib.LinearPMap.conj_apply, PaperLib.LinearPMap.conj_apply]; rfl
    obtain ⟨hx_dom, hAx⟩ := hm hvx hvy
    refine ⟨PaperLib.LinearPMap.mem_conj_domain.mpr
      (PaperLib.LinearPMap.mem_conj_domain.mp hx_dom), ?_⟩
    rw [PaperLib.LinearPMap.conj_apply]
    have h1 := PaperLib.LinearPMap.conj_apply em A ⟨em (ev.symm x), hx_dom⟩; rw [hAx] at h1
    have h2 : A ⟨ev.symm x, PaperLib.LinearPMap.mem_conj_domain.mp hx_dom⟩ = ev.symm y := by
      simpa [em] using congrArg em.symm h1.symm
    exact congrArg ev h2
  · intro hv u x y hx hy
    let v : ℕ → (PaperLib.LinearPMap.conj ev A).domain := fun n ↦
      ⟨ev (em.symm (u n : S.Mixed)),
        PaperLib.LinearPMap.mem_conj_domain.mpr (PaperLib.LinearPMap.mem_conj_domain.mp
            (u n).property)⟩
    have hvx : Tendsto (fun n ↦ (v n : WithLinTop υ)) atTop (𝓝 (ev (em.symm x))) :=
      (h_seq _ _).mpr hx
    have hvy :
        Tendsto (fun n ↦ PaperLib.LinearPMap.conj ev A (v n)) atTop (𝓝 (ev (em.symm y))) :=
      ((h_seq _ _).mpr hy).congr fun n ↦ by
        rw [PaperLib.LinearPMap.conj_apply, PaperLib.LinearPMap.conj_apply]; rfl
    obtain ⟨hx_dom, hAx⟩ := hv hvx hvy
    refine ⟨PaperLib.LinearPMap.mem_conj_domain.mpr
      (PaperLib.LinearPMap.mem_conj_domain.mp hx_dom), ?_⟩
    rw [PaperLib.LinearPMap.conj_apply]
    have h1 := PaperLib.LinearPMap.conj_apply ev A ⟨ev (em.symm x), hx_dom⟩; rw [hAx] at h1
    have h2 : A ⟨em.symm x, PaperLib.LinearPMap.mem_conj_domain.mp hx_dom⟩ = em.symm y := by
      simpa [ev] using congrArg ev.symm h1.symm
    exact congrArg em h2

/-- For any topology `υ` on `X` sharing its convergent sequences with `S.mixedTopology`, `A` is
bi-densely defined on `S` iff `A` has sequentially dense domain in `WithLinTop υ`. -/
theorem isBiDenseDomain_iff_isSeqDenseDomain_of_seqEq (υ : TopologicalSpace X)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X υ x) ↔ Tendsto u atTop (@nhds X S.mixedTopology x))
    (A : X →ₗ.[𝕜] X) :
    S.IsBiDenseDomain A ↔ (PaperLib.LinearPMap.conj (toWithLinTop 𝕜 υ) A).IsSeqDenseDomain := by
  rw [S.isBiDenseDomain_iff_isSeqDenseDomain_mixed A,
    LinearPMap.isSeqDenseDomain_iff, LinearPMap.isSeqDenseDomain_iff]
  let em := toWithLinTop 𝕜 S.mixedTopology; let ev := toWithLinTop 𝕜 υ
  constructor
  · intro hm x; obtain ⟨u, hu⟩ := hm (em (ev.symm x))
    exact ⟨fun n ↦ ⟨ev (em.symm (u n : S.Mixed)),
      PaperLib.LinearPMap.mem_conj_domain.mpr (PaperLib.LinearPMap.mem_conj_domain.mp
          (u n).property)⟩,
      (h_seq _ _).mpr hu⟩
  · intro hv x; obtain ⟨u, hu⟩ := hv (ev (em.symm x))
    exact ⟨fun n ↦ ⟨em (ev.symm (u n : WithLinTop υ)),
      PaperLib.LinearPMap.mem_conj_domain.mpr (PaperLib.LinearPMap.mem_conj_domain.mp
          (u n).property)⟩,
      (h_seq _ _).mp hu⟩

omit [CompleteSpace X] in
private lemma isBounded_range_of_tendsto {u : ℕ → X} {x : X}
    (hu : Tendsto u atTop (𝓝 x)) : Bornology.IsBounded (Set.range u) :=
  hu.cauchySeq.totallyBounded_range.isBounded

/-- Every bi-closed operator on `S` is norm-closed in the Banach space `(X, ‖·‖)`. -/
theorem IsBiClosed.isClosed {A : X →ₗ.[𝕜] X} (hA : S.IsBiClosed A) : A.IsClosed := by
  rw [LinearPMap.IsClosed]; refine IsSeqClosed.isClosed ?_
  rw [← LinearPMap.isSeqClosedGraph_def, LinearPMap.isSeqClosedGraph_iff]
  intro u x y hx hy
  exact hA (isBounded_range_of_tendsto hx) (isBounded_range_of_tendsto hy)
    (hx.mono_right (nhds_mono S.norm_le_coarse)) (hy.mono_right (nhds_mono S.norm_le_coarse))

/-- A bi-densely defined operator has dense domain in `S.Mixed`. -/
theorem IsBiDenseDomain.dense_mixed {A : X →ₗ.[𝕜] X} (hA : S.IsBiDenseDomain A) :
    Dense ((PaperLib.LinearPMap.conj (toWithLinTop 𝕜 S.mixedTopology) A).domain : Set S.Mixed) :=
  ((S.isBiDenseDomain_iff_isSeqDenseDomain_mixed A).mp hA).dense_domain

/-- A bi-densely defined operator has `S.coarseTopology`-dense domain in `S.Coarse`. -/
theorem IsBiDenseDomain.dense_coarse {A : X →ₗ.[𝕜] X} (hA : S.IsBiDenseDomain A) :
    Dense ((PaperLib.LinearPMap.conj (toWithLinTop 𝕜 S.coarseTopology) A).domain : Set S.Coarse) :=
  by
  intro x; obtain ⟨u, _, hu⟩ := hA ((toWithLinTop 𝕜 S.coarseTopology).symm x)
  exact mem_closure_of_tendsto hu (Eventually.of_forall fun n ↦
    PaperLib.LinearPMap.map_mem_conj_domain (toWithLinTop 𝕜 S.coarseTopology) A (u n))

/-- Bi-closedness is preserved under scalar shifts `A - ω • I`. -/
theorem IsBiClosed.subScalar {A : X →ₗ.[𝕜] X} (hA : S.IsBiClosed A) (ω : 𝕜) :
    S.IsBiClosed (A.subScalar ω) := by
  have _ : ContinuousAdd S.Coarse := S.isHausdorffLCS_coarse.toIsTopologicalAddGroup.toContinuousAdd
  have _ : ContinuousSMul 𝕜 S.Coarse := S.isHausdorffLCS_coarse.toContinuousSMul
  intro u x y hbx hby hx hy
  let u' : ℕ → A.domain := fun n ↦ ⟨(u n : X), (LinearPMap.subScalar_domain A ω) ▸ (u n).property⟩
  have hAu' : Bornology.IsBounded (Set.range fun n ↦ A (u' n)) := by
    obtain ⟨C₁, hC₁⟩ := hbx.exists_norm_le; obtain ⟨C₂, hC₂⟩ := hby.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨C₂ + ‖ω‖ * C₁, ?_⟩
    rintro _ ⟨n, rfl⟩; dsimp only
    have heq : A (u' n) = (A.subScalar ω) (u n) + ω • (u n : X) := by
      rw [LinearPMap.subScalar_apply]; abel
    rw [heq]
    have h1 : ‖(A.subScalar ω) (u n)‖ ≤ C₂ := hC₂ _ (mem_range_self n)
    have h2 : ‖ω • (u n : X)‖ ≤ ‖ω‖ * C₁ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC₁ _ (mem_range_self n)) (norm_nonneg ω)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have htau' : Tendsto (fun n ↦ A (u' n)) atTop (@nhds X S.coarseTopology (y + ω • x)) := by
    let e := toWithLinTop 𝕜 S.coarseTopology
    change Tendsto (fun n ↦ e (A (u' n))) atTop (𝓝 (e (y + ω • x)))
    have h1 : Tendsto (fun n ↦ e ((A.subScalar ω) (u n)) + ω • e (u n : X)) atTop
        (𝓝 (e y + ω • e x)) :=
      (show Tendsto (fun n ↦ e ((A.subScalar ω) (u n))) atTop (𝓝 (e y)) from hy).add
        ((show Tendsto (fun n ↦ e (u n : X)) atTop (𝓝 (e x)) from hx).const_smul ω)
    refine h1.congr fun n ↦ ?_
    rw [← map_smul, ← map_add]; congr 1; rw [LinearPMap.subScalar_apply]; abel
  obtain ⟨hx_dom, hAx⟩ := hA hbx hAu' hx htau'
  refine ⟨(LinearPMap.subScalar_domain A ω).symm ▸ hx_dom, ?_⟩
  rw [LinearPMap.subScalar_apply, show A ⟨x, _⟩ = y + ω • x from hAx]; abel

/-- Bi-density of the domain is preserved under scalar shifts `A - ω • I`. -/
theorem IsBiDenseDomain.subScalar {A : X →ₗ.[𝕜] X} (hA : S.IsBiDenseDomain A) (ω : 𝕜) :
    S.IsBiDenseDomain (A.subScalar ω) := by
  intro x; obtain ⟨u, hb, ht⟩ := hA x
  exact ⟨fun n ↦ ⟨(u n : X), (LinearPMap.subScalar_domain A ω).symm ▸ (u n).property⟩, hb, ht⟩

end BiClosedAndBiDense
end SaksSpace

/-! ### 3. Bi-Continuous Semigroups, Sequential Equivalence, and Equitightness -/

section BiContinuousSemigroupDef

/-- A **bi-continuous semigroup** on a Saks space `S` over `𝕜`: a semigroup of Banach-continuous
linear operators `(T(t))_{t ≥ 0}` on `(X, ‖·‖)` that is exponentially norm-bounded, `τ`-strongly
continuous, and locally bi-equicontinuous. -/
@[ext]
structure BiContinuousSemigroup {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (S : SaksSpace 𝕜 X) where
  /-- Underlying family of bounded linear operators on the Banach space `(X, ‖·‖)`. -/
  toFun : ℝ≥0 → X →L[𝕜] X
  /-- Identity law `T(0) = I`. -/
  map_zero' : toFun 0 = ContinuousLinearMap.id 𝕜 X
  /-- Semigroup composition law `T(t + s) = T(t) ∘ T(s)`. -/
  map_add' : ∀ t s : ℝ≥0, toFun (t + s) = (toFun t).comp (toFun s)
  /-- `S.coarseTopology`-strong continuity of every orbit `t ↦ T(t) x`. -/
  coarse_strongly_continuous' :
    ∀ x : X, Continuous (fun t : ℝ≥0 ↦ toWithLinTop 𝕜 S.coarseTopology (toFun t x))
  /-- Exponential norm growth bound `‖T(t)‖ ≤ M e^{ω t}` with `1 ≤ M`. -/
  exp_bounded' : ∃ M ω : ℝ, 1 ≤ M ∧ ∀ t : ℝ≥0, ‖toFun t‖ ≤ M * Real.exp (ω * (t : ℝ))
  /-- Local bi-equicontinuity: bounded `τ`-convergent sequences `u n → x` satisfy
  `T(t)(u n - x) → 0` in `τ` uniformly for `t ∈ [0, T]`. -/
  locally_bi_equicontinuous' : ∀ (T : ℝ≥0) (u : ℕ → X) (x : X),
    Bornology.IsBounded (Set.range u) →
    Tendsto u atTop (@nhds X S.coarseTopology x) →
    TendstoUniformlyOn (fun n (t : ℝ≥0) ↦ toWithLinTop 𝕜 S.coarseTopology (toFun t (u n - x)))
      0 atTop (Icc 0 T)

namespace BiContinuousSemigroup

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] {S : SaksSpace 𝕜 X}

instance instCoeFun : CoeFun (BiContinuousSemigroup S) (fun _ ↦ ℝ≥0 → X →L[𝕜] X) :=
  ⟨BiContinuousSemigroup.toFun⟩

@[simp] theorem map_zero (T : BiContinuousSemigroup S) : T 0 = .id 𝕜 X := T.map_zero'

theorem map_zero_apply (T : BiContinuousSemigroup S) (x : X) : T 0 x = x := by
  rw [T.map_zero]; rfl

theorem map_add (T : BiContinuousSemigroup S) (t s : ℝ≥0) :
    T (t + s) = (T t).comp (T s) := T.map_add' t s

theorem map_add_apply (T : BiContinuousSemigroup S) (t s : ℝ≥0) (x : X) :
    T (t + s) x = T t (T s x) := by rw [T.map_add]; rfl

theorem commute (T : BiContinuousSemigroup S) (t s : ℝ≥0) :
    (T t).comp (T s) = (T s).comp (T t) := by rw [← T.map_add, add_comm, T.map_add]

theorem continuous_coarse_orbit (T : BiContinuousSemigroup S) (x : X) :
    Continuous (fun t : ℝ≥0 ↦ toWithLinTop 𝕜 S.coarseTopology (T t x)) :=
  T.coarse_strongly_continuous' x

theorem exp_bounded (T : BiContinuousSemigroup S) :
    ∃ M ω : ℝ, 1 ≤ M ∧ ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * (t : ℝ)) := T.exp_bounded'

/-- A bi-continuous semigroup `T` has **exponential type `ω`** if `‖T t‖ ≤ M e^{ω t}` for some
`M ≥ 1`. -/
def HasType (T : BiContinuousSemigroup S) (ω : ℝ) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * (t : ℝ))

theorem hasType_def (T : BiContinuousSemigroup S) (ω : ℝ) :
    T.HasType ω = ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * (t : ℝ)) := by rfl

theorem hasType_iff (T : BiContinuousSemigroup S) (ω : ℝ) :
    T.HasType ω ↔ ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * (t : ℝ)) := by rfl

theorem exists_hasType (T : BiContinuousSemigroup S) : ∃ ω : ℝ, T.HasType ω := by
  obtain ⟨M, ω, hM, h⟩ := T.exp_bounded; exact ⟨ω, M, hM, h⟩

theorem HasType.mono {T : BiContinuousSemigroup S} {ω₁ ω₂ : ℝ} (h : T.HasType ω₁)
    (hle : ω₁ ≤ ω₂) : T.HasType ω₂ := by
  obtain ⟨M, hM, hbd⟩ := h
  exact ⟨M, hM, fun t ↦ (hbd t).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle t.val_nonneg)) (by positivity))⟩

/-- A bi-continuous semigroup `T` is a **contraction** semigroup if `‖T t‖ ≤ 1` for all `t ≥ 0`.
-/
def IsContraction (T : BiContinuousSemigroup S) : Prop := ∀ t : ℝ≥0, ‖T t‖ ≤ 1

theorem isContraction_def (T : BiContinuousSemigroup S) :
    T.IsContraction = ∀ t : ℝ≥0, ‖T t‖ ≤ 1 := by rfl

theorem isContraction_iff (T : BiContinuousSemigroup S) :
    T.IsContraction ↔ ∀ t : ℝ≥0, ‖T t‖ ≤ 1 := by rfl

theorem IsContraction.hasType_zero {T : BiContinuousSemigroup S} (hT : T.IsContraction) :
    T.HasType 0 := ⟨1, le_rfl, fun t ↦ by simpa using hT t⟩

/-- Seminorm formulation of local bi-equicontinuity for any generating seminorm system `Γ` of
`S.coarseTopology`. -/
theorem locally_bi_equicontinuous_iff_seminorms (T : BiContinuousSemigroup S)
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsSeminormSystem 𝕜 S.coarseTopology Γ) :
    (∀ (T₀ : ℝ≥0) (u : ℕ → X) (x : X), Bornology.IsBounded (Set.range u) →
        Tendsto u atTop (@nhds X S.coarseTopology x) →
        ∀ p ∈ Γ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ≥0) T₀,
          p (T t (u n - x)) < ε) ↔ True := by
  refine iff_true_intro fun T₀ u x hbdd hu p hp ε hε ↦ ?_
  have htu := T.locally_bi_equicontinuous' T₀ u x hbdd hu
  rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero S.Coarse,
    tendsto_comap_iff] at htu
  have hmem := (hΓ.withSeminorms.tendsto_nhds _ 0).mp htu ⟨p, hp⟩ ε hε
  obtain ⟨S₁, hS₁, S₂, hS₂, hprod⟩ := mem_prod_iff.mp hmem
  obtain ⟨N, hN⟩ := eventually_atTop.mp hS₁
  refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
  have hpt := hprod (mk_mem_prod (hN n hn) (hS₂ ht))
  simpa [map_neg_eq_map] using hpt

/-- Local bi-equicontinuity in seminorm form for `p ∈ S.canonicalSeminorms`. -/
theorem tendsto_seminorm_of_biEquicontinuous (T : BiContinuousSemigroup S) (T₀ : ℝ≥0)
    {u : ℕ → X} {x : X} (hbdd : Bornology.IsBounded (Set.range u))
    (hu : Tendsto u atTop (@nhds X S.coarseTopology x))
    {p : Seminorm 𝕜 X} (hp : @Continuous X ℝ S.coarseTopology _ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ≥0) T₀, p (T t (u n - x)) < ε := by
  have htu := T.locally_bi_equicontinuous' T₀ u x hbdd hu
  rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero S.Coarse,
    tendsto_comap_iff] at htu
  have hws := PolynormableSpace.withSeminorms 𝕜 S.Coarse
  have hmem := (hws.tendsto_nhds _ 0).mp htu
    ⟨p.comp (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap, hp⟩ ε hε
  obtain ⟨S₁, hS₁, S₂, hS₂, hprod⟩ := mem_prod_iff.mp hmem
  obtain ⟨N, hN⟩ := eventually_atTop.mp hS₁
  refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
  simpa [map_neg_eq_map] using hprod (mk_mem_prod (hN n hn) (hS₂ ht))

/-- Local bi-equicontinuity implies uniform `S.mixedTopology` convergence on `[0, T₀]` for
`S.mixedTopology`-convergent sequences. -/
theorem tendstoUniformlyOn_mixed_of_tendsto_mixed (T : BiContinuousSemigroup S) (T₀ : ℝ≥0)
    {u : ℕ → X} {x : X} (hu : Tendsto u atTop (@nhds X S.mixedTopology x)) :
    TendstoUniformlyOn (fun n (t : ℝ≥0) ↦ toWithLinTop 𝕜 S.mixedTopology (T t (u n - x)))
      0 atTop (Icc 0 T₀) := by
  obtain ⟨hbdd, htau⟩ := S.tendsto_mixedTopology_iff.mp hu
  obtain ⟨C₀, hC₀⟩ := hbdd.exists_norm_le
  obtain ⟨M, ω, hM, hexp⟩ := T.exp_bounded
  let R_T : ℝ := M * Real.exp (max ω 0 * (T₀ : ℝ)) * (C₀ + ‖x‖ + 1)
  have hRT_pos : 0 < R_T := by
    have : 0 ≤ C₀ + ‖x‖ := by
      have h0 := (norm_nonneg (u 0)).trans (hC₀ _ (mem_range_self 0))
      linarith [norm_nonneg x]
    positivity
  rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero S.Mixed, tendsto_comap_iff]
  have hws := (isSeminormSystem_mixedSeminorms 𝕜 S.coarseTopology).withSeminorms
  refine (hws.tendsto_nhds _ 0).mpr fun q ε hε ↦ ?_
  obtain ⟨p, hp_cont, hp_le⟩ :=
      (mem_mixedSeminorms_iff.mp q.property) (ε / (2 * R_T)) (by positivity)
  have htau_p := T.tendsto_seminorm_of_biEquicontinuous T₀ hbdd htau hp_cont (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp htau_p
  refine mem_prod_iff.mpr ⟨Ici N, eventually_ge_atTop N, Icc 0 T₀, mem_principal_self _, ?_⟩
  rintro ⟨n, t⟩ ⟨hn, ht⟩
  have hnorm_u : ‖u n - x‖ ≤ C₀ + ‖x‖ + 1 := by
    have hn0 : ‖u n‖ ≤ C₀ := hC₀ _ (mem_range_self n)
    linarith [norm_sub_le (u n) x]
  have hnorm_T : ‖T t (u n - x)‖ ≤ R_T := by
    have ht_le : ‖T t‖ ≤ M * Real.exp (max ω 0 * (T₀ : ℝ)) :=
      (hexp t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul (le_max_left ω 0) ht.2 t.val_nonneg (le_max_right ω 0))) (by positivity))
    calc ‖T t (u n - x)‖ ≤ ‖T t‖ * ‖u n - x‖ := (T t).le_opNorm _
      _ ≤ (M * Real.exp (max ω 0 * (T₀ : ℝ))) * (C₀ + ‖x‖ + 1) :=
        mul_le_mul ht_le hnorm_u (norm_nonneg _) (by positivity)
  have hq_val : q.val (T t (u n - x)) ≤ p (T t (u n - x)) + (ε / (2 * R_T)) * ‖T t (u n - x)‖ :=
    hp_le _
  have h1 : p (T t (u n - x)) < ε / 2 := hN n hn t ht
  have h2 : (ε / (2 * R_T)) * ‖T t (u n - x)‖ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hnorm_T (by positivity)).trans_eq (by field_simp [hRT_pos.ne'])
  have hlt : q.val (T t (u n - x)) < ε := by linarith
  dsimp only [Set.mem_ofPred_eq, Function.comp_apply, Pi.zero_apply, Seminorm.coe_comp,
    LinearEquiv.coe_toLinearMap]
  rw [sub_zero, sub_zero, ← S.mixedTopology_def, toWithLinTop_symm_apply]
  exact hlt

/-- Rescaling a bi-continuous semigroup: `t ↦ e^{-α t} T(t)`. -/
def rescale (T : BiContinuousSemigroup S) (α : ℝ) : BiContinuousSemigroup S where
  toFun t := algebraMap ℝ 𝕜 (Real.exp (-α * (t : ℝ))) • T t
  map_zero' := by simp
  map_add' t s := by
    ext x; simp only [smul_apply, ContinuousLinearMap.comp_apply, T.map_add_apply]
    rw [map_smul, smul_smul, ← RingHom.map_mul, ← Real.exp_add]; congr 2; push_cast; ring_nf
  coarse_strongly_continuous' x := by
    let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
    let _ : IsScalarTower ℝ 𝕜 X := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let _ : ContinuousSMul ℝ S.Coarse := S.isHausdorffLCS_coarse.toReal.toContinuousSMul
    let φ : ℝ≥0 → 𝕜 := fun t ↦ algebraMap ℝ 𝕜 (Real.exp (-α * (t : ℝ)))
    have hφ : Continuous φ := RCLike.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
    refine (hφ.smul (T.continuous_coarse_orbit x)).congr fun t ↦ ?_
    change φ t • toWithLinTop 𝕜 S.coarseTopology (T t x) =
      toWithLinTop 𝕜 S.coarseTopology ((φ t • T t) x)
    rw [← map_smul]; rfl
  exp_bounded' := by
    obtain ⟨M, ω, hM, hexp⟩ := T.exp_bounded
    refine ⟨M, ω - α, hM, fun t ↦ ?_⟩
    rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp _)]
    calc ‖T t‖ * Real.exp (-α * (t : ℝ))
        ≤ (M * Real.exp (ω * (t : ℝ))) * Real.exp (-α * (t : ℝ)) :=
          mul_le_mul_of_nonneg_right (hexp t) (Real.exp_pos _).le
      _ = M * Real.exp ((ω - α) * (t : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  locally_bi_equicontinuous' T₀ u x hbdd hu := by
    rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero S.Coarse, tendsto_comap_iff]
    have hws := PolynormableSpace.withSeminorms 𝕜 S.Coarse
    refine (hws.tendsto_nhds _ 0).mpr fun p ε hε ↦ ?_
    let K : ℝ := Real.exp (max (-α) 0 * (T₀ : ℝ))
    have hK_pos : 0 < K := Real.exp_pos _
    have hp_cont : @Continuous X ℝ S.coarseTopology _
        (p.val.comp (toWithLinTop 𝕜 S.coarseTopology).toLinearMap) := p.property
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (T.tendsto_seminorm_of_biEquicontinuous T₀ hbdd hu hp_cont (div_pos hε hK_pos))
    refine mem_prod_iff.mpr ⟨Ici N, eventually_ge_atTop N, Icc 0 T₀, mem_principal_self _, ?_⟩
    rintro ⟨n, t⟩ ⟨hn, ht⟩
    have hexp_le : Real.exp (-α * (t : ℝ)) ≤ K :=
      Real.exp_le_exp.mpr (mul_le_mul (le_max_left (-α) 0) ht.2 t.val_nonneg (le_max_right (-α) 0))
    have hlt : p.val (toWithLinTop 𝕜 S.coarseTopology
        ((algebraMap ℝ 𝕜 (Real.exp (-α * (t : ℝ))) • T t) (u n - x))) < ε := by
      rw [smul_apply, map_smul, map_smul_eq_mul, norm_algebraMap',
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-α * (t : ℝ)) * p.val (toWithLinTop 𝕜 S.coarseTopology (T t (u n - x)))
          ≤ K * p.val (toWithLinTop 𝕜 S.coarseTopology (T t (u n - x))) :=
            mul_le_mul_of_nonneg_right hexp_le (apply_nonneg p.val _)
        _ < K * (ε / K) := mul_lt_mul_of_pos_left (hN n hn t ht) hK_pos
        _ = ε := mul_div_cancel₀ _ hK_pos.ne'
    simpa [Function.comp_apply, sub_zero] using hlt

@[simp] theorem rescale_apply (T : BiContinuousSemigroup S) (α : ℝ) (t : ℝ≥0) (x : X) :
    T.rescale α t x = algebraMap ℝ 𝕜 (Real.exp (-α * (t : ℝ))) • T t x := by rfl

theorem rescale_apply_real [Module ℝ X] [IsScalarTower ℝ 𝕜 X] (T : BiContinuousSemigroup S)
    (α : ℝ) (t : ℝ≥0) (x : X) :
    T.rescale α t x = Real.exp (-α * (t : ℝ)) • T t x := by rw [rescale_apply, algebraMap_smul]

theorem HasType.rescale {T : BiContinuousSemigroup S} {ω : ℝ} (hT : T.HasType ω) (α : ℝ) :
    (T.rescale α).HasType (ω - α) := by
  obtain ⟨M, hM, hexp⟩ := hT
  refine ⟨M, hM, fun t ↦ ?_⟩
  change ‖algebraMap ℝ 𝕜 (Real.exp (-α * (t : ℝ))) • T t‖ ≤ M * Real.exp ((ω - α) * (t : ℝ))
  rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp _)]
  calc ‖T t‖ * Real.exp (-α * (t : ℝ))
      ≤ (M * Real.exp (ω * (t : ℝ))) * Real.exp (-α * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right (hexp t) (Real.exp_pos _).le
    _ = M * Real.exp ((ω - α) * (t : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end BiContinuousSemigroup
end BiContinuousSemigroupDef

/-! ### 4. Sequential Equivalence and C-Sequentiality -/

section SequentialEquivalence

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] {S : SaksSpace 𝕜 X}

private structure TopBox (X : Type v) where
  top : TopologicalSpace X

private lemma continuousLinearMapOfSeqContinuousMixed_bound (w : TopBox X)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X w.top x) ↔ Tendsto u atTop (@nhds X S.mixedTopology x))
    (L : X →ₗ[𝕜] X)
    (hL_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X w.top x) → Tendsto (fun n ↦ L (u n)) atTop (@nhds X w.top (L x))) :
    ∃ C : ℝ, ∀ x : X, ‖L x‖ ≤ C * ‖x‖ := by
  have hunit : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : X, ‖y‖ ≤ 1 → ‖L y‖ ≤ C := by
    by_contra hnot; push Not at hnot
    choose y hy_norm hy_gt using fun k : ℕ ↦ hnot ((k + 1 : ℝ) ^ 2) (by positivity)
    let u : ℕ → X := fun n ↦ (algebraMap ℝ 𝕜 ((n + 1 : ℝ)⁻¹)) • y n
    have hu_norm : Tendsto u atTop (𝓝 (0 : X)) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
        change ‖algebraMap ℝ 𝕜 ((n + 1 : ℝ)⁻¹) • y n‖ ≤ (n + 1 : ℝ)⁻¹
        rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (hy_norm n))
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    have hLu_mix : Tendsto (fun n ↦ L (u n)) atTop (@nhds X S.mixedTopology 0) := by
      rw [← map_zero L]
      exact (h_seq _ _).mp
        (hL_seq u 0 ((h_seq _ _).mpr (hu_norm.mono_right (nhds_mono S.norm_le_mixed))))
    obtain ⟨C, hC⟩ := (S.tendsto_mixedTopology_iff.mp hLu_mix).1.exists_norm_le
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hL_uk : (k + 1 : ℝ) < ‖L (u k)‖ := by
      have hpos : (0 : ℝ) < k + 1 := by positivity
      change (k + 1 : ℝ) < ‖L (algebraMap ℝ 𝕜 ((k + 1 : ℝ)⁻¹) • y k)‖
      rw [LinearMap.map_smul, norm_smul, norm_algebraMap', Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), lt_inv_mul_iff₀ hpos]
      nlinarith [hy_gt k]
    linarith [hC _ (mem_range_self k)]
  refine ⟨hunit.choose, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hy := hunit.choose_spec.2 ((algebraMap ℝ 𝕜 ‖x‖⁻¹) • x) (by
      rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_cancel₀ hx_pos.ne'])
    rw [LinearMap.map_smul, norm_smul, norm_algebraMap', Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx_pos), inv_mul_le_iff₀ hx_pos, mul_comm] at hy
    exact hy

private def continuousLinearMapOfSeqContinuousMixed (w : TopBox X)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X w.top x) ↔ Tendsto u atTop (@nhds X S.mixedTopology x))
    (L : X →ₗ[𝕜] X)
    (hL_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X w.top x) → Tendsto (fun n ↦ L (u n)) atTop (@nhds X w.top (L x))) :
    X →L[𝕜] X :=
  have hb := continuousLinearMapOfSeqContinuousMixed_bound w h_seq L hL_seq
  L.mkContinuous hb.choose hb.choose_spec

@[simp] private lemma continuousLinearMapOfSeqContinuousMixed_apply (w : TopBox X)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X w.top x) ↔ Tendsto u atTop (@nhds X S.mixedTopology x))
    (L : X →ₗ[𝕜] X)
    (hL_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X w.top x) → Tendsto (fun n ↦ L (u n)) atTop (@nhds X w.top (L x)))
    (x : X) :
    continuousLinearMapOfSeqContinuousMixed w h_seq L hL_seq x = L x := by
  rfl

namespace BiContinuousSemigroup

/-- Forward direction of the sequential equivalence: every bi-continuous semigroup is `υ`-strongly
continuous and locally sequentially `υ`-equicontinuous for any topology `υ` sharing its convergent
sequences with `S.mixedTopology`. -/
theorem continuous_and_seqEquicontinuous_of_seqEq (T : BiContinuousSemigroup S)
    {υ : TopologicalSpace X} (hυ : @IsTopologicalAddGroup X υ _)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X υ x) ↔ Tendsto u atTop (@nhds X S.mixedTopology x)) :
    (∀ x : X, Continuous (fun t : ℝ≥0 ↦ toWithLinTop 𝕜 υ (T t x))) ∧
    ∀ (T₀ : ℝ≥0) (u : ℕ → X), Tendsto u atTop (@nhds X υ 0) →
      let _ : IsTopologicalAddGroup (WithLinTop υ) := hυ
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ≥0) ↦ toWithLinTop 𝕜 υ (T t (u n)))
        0 atTop (Icc 0 T₀) := by
  let _ : IsTopologicalAddGroup (WithLinTop υ) := hυ
  constructor
  · intro x
    refine SeqContinuous.continuous fun {tn} {t₀} ht ↦ ?_
    have hm : Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology (T (tn n) x)) atTop
        (𝓝 (toWithLinTop 𝕜 S.mixedTopology (T t₀ x))) := by
      refine S.tendsto_mixedTopology_iff.mpr
        ⟨?_, ((T.continuous_coarse_orbit x).tendsto t₀).comp ht⟩
      obtain ⟨M, ω, _, hexp⟩ := T.exp_bounded
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ht (Iio_mem_nhds (lt_add_one t₀)))
      let R : ℝ := ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        (fun k ↦ (tn k : ℝ))) ⊔ (t₀ + 1)
      have htn_le (n : ℕ) : (tn n : ℝ) ≤ R := by
        by_cases hn : n < N + 1
        · exact (Finset.le_sup' (fun k ↦ (tn k : ℝ)) (Finset.mem_range.mpr hn)).trans
            (le_max_left _ _)
        · exact (NNReal.coe_le_coe.mpr (hN n (le_trans (Nat.le_succ N)
            (Nat.le_of_not_lt hn))).le).trans (le_max_right _ _)
      refine isBounded_iff_forall_norm_le.mpr ⟨M * Real.exp (max ω 0 * R) * ‖x‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hTt : ‖T (tn n)‖ ≤ M * Real.exp (max ω 0 * R) :=
        (hexp (tn n)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul (le_max_left ω 0) (htn_le n) (tn n).val_nonneg (le_max_right ω 0)))
              (by positivity))
      exact ((T (tn n)).le_opNorm x).trans (mul_le_mul_of_nonneg_right hTt (norm_nonneg x))
    exact (h_seq _ _).mpr hm
  · intro T₀ u hu
    have htu := T.tendstoUniformlyOn_mixed_of_tendsto_mixed T₀ ((h_seq _ _).mp hu)
    rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero (WithLinTop υ),
      tendsto_comap_iff]
    intro W hW; by_contra hnot
    have hfreq : ∀ n : ℕ, ∃ k ≥ n, ∃ t ∈ Icc (0 : ℝ≥0) T₀,
        toWithLinTop 𝕜 υ (T t (u k)) - 0 ∉ W := by
      intro n; by_contra hn; push Not at hn
      exact hnot (Filter.mem_prod_iff.mpr ⟨Ici n, eventually_ge_atTop n, Icc 0 T₀,
        mem_principal_self _, fun ⟨k, t⟩ ⟨hk, ht⟩ ↦ hn k hk t ht⟩)
    choose k hk_ge t ht_mem ht_not using hfreq
    have hseq_mix : Tendsto (fun n ↦ T (t n) (u (k n))) atTop (@nhds X S.mixedTopology 0) := by
      rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero S.Mixed,
        tendsto_comap_iff] at htu
      intro V hV
      obtain ⟨S₁, hS₁, S₂, hS₂, hprod⟩ := mem_prod_iff.mp (htu hV)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hS₁
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hmem := hprod (mk_mem_prod (hN (k n) (hn.trans (hk_ge n))) (hS₂ (ht_mem n)))
      change toWithLinTop 𝕜 S.mixedTopology (T (t n) (u (k n) - 0)) - (0 : S.Mixed) ∈ V at hmem
      rwa [sub_zero, sub_zero] at hmem
    have hseq_υ : Tendsto (fun n ↦ toWithLinTop 𝕜 υ (T (t n) (u (k n))) - 0) atTop
        (@nhds (WithLinTop υ) _ 0) := by
      have hm := (h_seq (fun n ↦ T (t n) (u (k n))) 0).mpr hseq_mix
      change Tendsto (fun n ↦ toWithLinTop 𝕜 υ (T (t n) (u (k n)))) atTop
        (@nhds (WithLinTop υ) _ 0) at hm
      simpa [sub_zero] using hm
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hseq_υ hW)
    exact ht_not n (hn n le_rfl)

private def ofSeqEquicontinuousAux (w : TopBox X) (hυ : @IsTopologicalAddGroup X w.top _)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X w.top x) ↔ Tendsto u atTop (@nhds X S.mixedTopology x))
    (T : ℝ≥0 → X →ₗ[𝕜] X) (h0 : T 0 = LinearMap.id)
    (hadd : ∀ t s : ℝ≥0, T (t + s) = (T t).comp (T s))
    (hcont : ∀ x : X, Continuous (fun t : ℝ≥0 ↦ toWithLinTop 𝕜 w.top (T t x)))
    (heq : ∀ (T₀ : ℝ≥0) (u : ℕ → X), Tendsto u atTop (@nhds X w.top 0) →
      let _ : IsTopologicalAddGroup (WithLinTop w.top) := hυ
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ≥0) ↦ toWithLinTop 𝕜 w.top (T t (u n)))
        0 atTop (Icc 0 T₀)) :
    BiContinuousSemigroup S :=
  let _ : IsTopologicalAddGroup (WithLinTop w.top) := hυ
  have hT_seq (t : ℝ≥0) : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X w.top x) →
        Tendsto (fun n ↦ T t (u n)) atTop (@nhds X w.top (T t x)) := by
    intro u x hu
    have hm_sub : Tendsto (fun n ↦ u n - x) atTop (@nhds X S.mixedTopology 0) := by
      have hm : Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology (u n)) atTop
          (𝓝 (toWithLinTop 𝕜 S.mixedTopology x)) := (h_seq u x).mp hu
      have hsub := hm.sub_const (toWithLinTop 𝕜 S.mixedTopology x)
      rwa [sub_self] at hsub
    have h0_t := (heq t (fun n ↦ u n - x) ((h_seq _ _).mpr hm_sub)).tendsto_at ⟨zero_le, le_rfl⟩
    have h0_m : Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology (T t (u n)) -
        toWithLinTop 𝕜 S.mixedTopology (T t x)) atTop (𝓝 0) := by
      refine ((h_seq (fun n ↦ T t (u n - x)) 0).mp h0_t).congr fun n ↦ ?_
      change toWithLinTop 𝕜 S.mixedTopology (T t (u n - x)) =
        toWithLinTop 𝕜 S.mixedTopology (T t (u n)) - toWithLinTop 𝕜 S.mixedTopology (T t x)
      rw [map_sub]; rfl
    have hm_add := h0_m.add_const (toWithLinTop 𝕜 S.mixedTopology (T t x))
    simp only [zero_add, sub_add_cancel] at hm_add
    exact (h_seq (fun n ↦ T t (u n)) (T t x)).mpr hm_add
  let Tclm (t : ℝ≥0) : X →L[𝕜] X :=
    continuousLinearMapOfSeqContinuousMixed w h_seq (T t) (hT_seq t)
  have hTclm_exp : ∃ M ω : ℝ, 1 ≤ M ∧ ∀ t : ℝ≥0, ‖Tclm t‖ ≤ M * Real.exp (ω * (t : ℝ)) := by
    have hpt : ∀ x : X, ∃ C : ℝ, ∀ s : Icc (0 : ℝ≥0) 1, ‖Tclm s.val x‖ ≤ C := by
      intro x; by_contra hnot; push Not at hnot; choose s hs_gt using hnot
      obtain ⟨s₀, _, φ, hφ_mono, hφ_lim⟩ :=
          isCompact_Icc.tendsto_subseq (fun n : ℕ ↦ (s n).property)
      have hconv_υ : Tendsto (fun k ↦ T (s (φ k)).val x) atTop (@nhds X w.top (T s₀ x)) :=
        ((hcont x).tendsto s₀).comp hφ_lim
      obtain ⟨B, hB⟩ := (S.tendsto_mixedTopology_iff.mp ((h_seq _ _).mp hconv_υ)).1.exists_norm_le
      obtain ⟨k, hk⟩ := exists_nat_gt B
      have hgt : B < ‖T (s (φ k)).val x‖ := by
        have hk' : B < ((φ k : ℕ) : ℝ) := hk.trans_le (Nat.cast_le.mpr (hφ_mono.id_le k))
        exact hk'.trans (by simpa [Tclm] using hs_gt (φ k))
      linarith [hB _ (mem_range_self k)]
    obtain ⟨C, hC⟩ := banach_steinhaus (g := fun s : Icc (0 : ℝ≥0) 1 ↦ Tclm s.val) hpt
    let M : ℝ := max C 1; have hM : 1 ≤ M := le_max_right C 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    have hunit (s : ℝ≥0) (hs : s ≤ 1) : ‖Tclm s‖ ≤ M :=
        (hC ⟨s, zero_le, hs⟩).trans (le_max_left C 1)
    have hpow : ∀ n : ℕ, ‖Tclm 1 ^ n‖ ≤ M ^ n := fun n ↦ by
      induction n with
      | zero => change ‖(1 : X →L[𝕜] X)‖ ≤ 1; exact ContinuousLinearMap.norm_id_le
      | succ n ih =>
        rw [pow_succ, pow_succ]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ih (hunit 1 le_rfl) (norm_nonneg _) (pow_nonneg hM_pos.le n))
    refine ⟨M, Real.log M, hM, fun t ↦ ?_⟩
    let n : ℕ := Nat.floor (t : ℝ)
    let r : ℝ≥0 := ⟨(t : ℝ) - (n : ℝ), sub_nonneg.mpr (Nat.floor_le t.val_nonneg)⟩
    have hr_le : r ≤ 1 := by
      change (t : ℝ) - (n : ℝ) ≤ 1; linarith [Nat.lt_floor_add_one (t : ℝ)]
    have hsplit : t = (n : ℝ≥0) + r := by
      ext; change (t : ℝ) = (n : ℝ) + ((t : ℝ) - (n : ℝ)); ring
    have hcomp_n : ∀ m : ℕ, Tclm (m : ℝ≥0) = Tclm 1 ^ m := fun m ↦ by
      induction m with
      | zero => refine ContinuousLinearMap.ext fun x ↦ ?_; simp [Tclm, h0]
      | succ m ih =>
        refine ContinuousLinearMap.ext fun x ↦ ?_
        rw [Nat.cast_add, Nat.cast_one, add_comm]
        have heq2 : (Tclm 1 ^ (m + 1)) x = Tclm 1 ((Tclm 1 ^ m) x) := by rw [pow_succ']; rfl
        have h1 : Tclm (m : ℝ≥0) x = (Tclm 1 ^ m) x := congrArg (fun f : X →L[𝕜] X ↦ f x) ih
        simp only [Tclm, continuousLinearMapOfSeqContinuousMixed_apply] at h1 ⊢
        rw [heq2, hadd, LinearMap.comp_apply, ← h1]; rfl
    have hTsplit : Tclm t = (Tclm 1 ^ n).comp (Tclm r) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [hsplit]
      simp only [Tclm, continuousLinearMapOfSeqContinuousMixed_apply,
        ContinuousLinearMap.comp_apply]
      have h1 : Tclm (n : ℝ≥0) (T r x) = (Tclm 1 ^ n) (T r x) :=
        congrArg (fun f : X →L[𝕜] X ↦ f (T r x)) (hcomp_n n)
      simp only [Tclm, continuousLinearMapOfSeqContinuousMixed_apply] at h1
      rw [← h1, hadd, LinearMap.comp_apply]
    have hnorm_t : ‖Tclm t‖ ≤ M ^ (n + 1) := by
      rw [hTsplit, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hpow n) (hunit r hr_le) (norm_nonneg _) (pow_nonneg hM_pos.le n))
    have hexp_n : M ^ n ≤ Real.exp (Real.log M * (t : ℝ)) := by
      calc M ^ n = (Real.exp (Real.log M)) ^ n := by rw [Real.exp_log hM_pos]
        _ = Real.exp ((n : ℝ) * Real.log M) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp (Real.log M * (n : ℝ)) := by rw [mul_comm]
        _ ≤ Real.exp (Real.log M * (t : ℝ)) := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Nat.floor_le t.val_nonneg) (Real.log_nonneg hM))
    calc ‖Tclm t‖ ≤ M ^ (n + 1) := hnorm_t
      _ = M * M ^ n := by rw [pow_succ']
      _ ≤ M * Real.exp (Real.log M * (t : ℝ)) := mul_le_mul_of_nonneg_left hexp_n hM_pos.le
  { toFun := Tclm
    map_zero' := ContinuousLinearMap.ext fun x ↦ by simp [Tclm, h0]
    map_add' := fun t s ↦ ContinuousLinearMap.ext fun x ↦ by simp [Tclm, hadd]
    coarse_strongly_continuous' := fun x ↦ SeqContinuous.continuous fun {tn} {t₀} ht ↦
      (S.tendsto_mixedTopology_iff.mp ((h_seq _ _).mp (((hcont x).tendsto t₀).comp ht))).2
    exp_bounded' := hTclm_exp
    locally_bi_equicontinuous' := fun T₀ u x hbdd hu ↦ by
      rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero S.Coarse,
        tendsto_comap_iff]
      intro W hW; by_contra hnot
      have hu_mix : Tendsto (fun n ↦ u n - x) atTop (@nhds X S.mixedTopology 0) := by
        have hm : Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology (u n)) atTop
            (𝓝 (toWithLinTop 𝕜 S.mixedTopology x)) := S.tendsto_mixedTopology_iff.mpr ⟨hbdd, hu⟩
        have hsub := hm.sub_const (toWithLinTop 𝕜 S.mixedTopology x)
        rwa [sub_self] at hsub
      have htu := heq T₀ (fun n ↦ u n - x) ((h_seq _ _).mpr hu_mix)
      rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero (WithLinTop w.top),
        tendsto_comap_iff] at htu
      have hfreq : ∀ n : ℕ, ∃ k ≥ n, ∃ t ∈ Icc (0 : ℝ≥0) T₀,
          toWithLinTop 𝕜 S.coarseTopology (T t (u k - x)) - 0 ∉ W := by
        intro n; by_contra hn; push Not at hn
        exact hnot (Filter.mem_prod_iff.mpr ⟨Ici n, eventually_ge_atTop n, Icc 0 T₀,
          mem_principal_self _, fun ⟨k, t⟩ ⟨hk, ht⟩ ↦ hn k hk t ht⟩)
      choose k hk_ge t ht_mem ht_not using hfreq
      have hseq_υ : Tendsto (fun n ↦ T (t n) (u (k n) - x)) atTop (@nhds X w.top 0) := by
        intro V hV
        obtain ⟨S₁, hS₁, S₂, hS₂, hprod⟩ := mem_prod_iff.mp (htu hV)
        obtain ⟨N, hN⟩ := eventually_atTop.mp hS₁
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hmem := hprod (mk_mem_prod (hN (k n) (hn.trans (hk_ge n))) (hS₂ (ht_mem n)))
        change toWithLinTop 𝕜 w.top (T (t n) (u (k n) - x)) - (0 : WithLinTop w.top) ∈ V at hmem
        rwa [sub_zero] at hmem
      have hseq_tau : Tendsto (fun n ↦ toWithLinTop 𝕜 S.coarseTopology (T (t n) (u (k n) - x)) - 0)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ toWithLinTop 𝕜 S.coarseTopology (T (t n) (u (k n) - x)))
            atTop (𝓝 0) := (S.tendsto_mixedTopology_iff.mp ((h_seq _ _).mp hseq_υ)).2
        simpa [sub_zero] using h1
      obtain ⟨n, hn⟩ := eventually_atTop.mp (hseq_tau hW)
      exact ht_not n (hn n le_rfl) }

/-- **Sequential equivalence**: any semigroup `T : ℝ≥0 → X →ₗ[𝕜] X` that is `υ`-strongly continuous
and locally sequentially `υ`-equicontinuous for a topological additive group `υ` sharing its
convergent sequences with `S.mixedTopology` defines a `BiContinuousSemigroup S`. -/
def ofSeqEquicontinuous {υ : TopologicalSpace X} (hυ : @IsTopologicalAddGroup X υ _)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X υ x) ↔ Tendsto u atTop (@nhds X S.mixedTopology x))
    (T : ℝ≥0 → X →ₗ[𝕜] X) (h0 : T 0 = LinearMap.id)
    (hadd : ∀ t s : ℝ≥0, T (t + s) = (T t).comp (T s))
    (hcont : ∀ x : X, Continuous (fun t : ℝ≥0 ↦ toWithLinTop 𝕜 υ (T t x)))
    (heq : ∀ (T₀ : ℝ≥0) (u : ℕ → X), Tendsto u atTop (@nhds X υ 0) →
      let _ : IsTopologicalAddGroup (WithLinTop υ) := hυ
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ≥0) ↦ toWithLinTop 𝕜 υ (T t (u n)))
        0 atTop (Icc 0 T₀)) :
    BiContinuousSemigroup S :=
  ofSeqEquicontinuousAux ⟨υ⟩ hυ h_seq T h0 hadd hcont heq

@[simp] theorem ofSeqEquicontinuous_apply {υ : TopologicalSpace X}
    (hυ : @IsTopologicalAddGroup X υ _)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X υ x) ↔ Tendsto u atTop (@nhds X S.mixedTopology x))
    (T : ℝ≥0 → X →ₗ[𝕜] X) (h0 : T 0 = LinearMap.id)
    (hadd : ∀ t s : ℝ≥0, T (t + s) = (T t).comp (T s))
    (hcont : ∀ x : X, Continuous (fun t : ℝ≥0 ↦ toWithLinTop 𝕜 υ (T t x)))
    (heq : ∀ (T₀ : ℝ≥0) (u : ℕ → X), Tendsto u atTop (@nhds X υ 0) →
      let _ : IsTopologicalAddGroup (WithLinTop υ) := hυ
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ≥0) ↦ toWithLinTop 𝕜 υ (T t (u n)))
        0 atTop (Icc 0 T₀))
    (t : ℝ≥0) (x : X) :
    ofSeqEquicontinuous hυ h_seq T h0 hadd hcont heq t x = T t x := by
  rfl

end BiContinuousSemigroup

/-- Any locally sequentially equicontinuous `LCSemigroup` on `S.Mixed` defines a
`BiContinuousSemigroup S`. -/
def LCSemigroup.toBiContinuousSemigroup (U : LCSemigroup 𝕜 S.Mixed)
    (hU : U.IsLocallySeqEquicontinuous) : BiContinuousSemigroup S :=
  BiContinuousSemigroup.ofSeqEquicontinuous (S.isHausdorffLCS_mixed.toIsTopologicalAddGroup)
    (fun _ _ ↦ Iff.rfl)
    (fun t ↦ (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap.comp
      ((U t).toLinearMap.comp (toWithLinTop 𝕜 S.mixedTopology).toLinearMap))
    (by ext x; simp) (fun t s ↦ by ext x; simp [U.map_add_apply])
    (fun x ↦ U.continuous_orbit (toWithLinTop 𝕜 S.mixedTopology x))
    (fun T₀ u hu ↦ (U.isLocallySeqEquicontinuous_iff.mp hU) T₀ u hu)

@[simp] theorem LCSemigroup.toBiContinuousSemigroup_apply (U : LCSemigroup 𝕜 S.Mixed)
    (hU : U.IsLocallySeqEquicontinuous) (t : ℝ≥0) (x : X) :
    U.toBiContinuousSemigroup hU t x =
      (toWithLinTop 𝕜 S.mixedTopology).symm (U t (toWithLinTop 𝕜 S.mixedTopology x)) := by
  rfl

namespace BiContinuousSemigroup

/-- When `S.Mixed` is C-sequential, every operator `T(t)` of a bi-continuous semigroup `T` is
`S.Mixed`-continuous, yielding `T.toLCSemigroupMixed : LCSemigroup 𝕜 S.Mixed`. -/
def toLCSemigroupMixed [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [IsCSequential S.Mixed]
    (T : BiContinuousSemigroup S) : LCSemigroup 𝕜 S.Mixed where
  toFun t :=
    { toLinearMap := (toWithLinTop 𝕜 S.mixedTopology).toLinearMap.comp
        ((T t).toLinearMap.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap)
      cont := by
        have hws := PolynormableSpace.withSeminorms 𝕜 S.Mixed
        refine hws.continuous_of_continuous_comp _ fun q ↦ ?_
        let q' : Seminorm 𝕜 S.Mixed := q.val.comp (toWithLinTop 𝕜 S.mixedTopology).toLinearMap
          |>.comp (T t).toLinearMap |>.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap
        have hq'_seq : IsSeqContinuous q' := by
          rw [isSeqContinuous_def]
          intro u x hu
          have htu : Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology
              (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n) -
                (toWithLinTop 𝕜 S.mixedTopology).symm x))) atTop (𝓝 0) :=
            (T.tendstoUniformlyOn_mixed_of_tendsto_mixed t hu).tendsto_at ⟨zero_le, le_rfl⟩
          refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
          have hq_lim : Tendsto (fun n ↦ q.val (toWithLinTop 𝕜 S.mixedTopology
              (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n) -
                (toWithLinTop 𝕜 S.mixedTopology).symm x)))) atTop (𝓝 0) := by
            have h1 := (q.property.tendsto 0).comp htu
            change Tendsto (fun n ↦ q.val (toWithLinTop 𝕜 S.mixedTopology
              (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n) -
                (toWithLinTop 𝕜 S.mixedTopology).symm x)))) atTop (𝓝 (q.val 0)) at h1
            rwa [_root_.map_zero q.val] at h1
          filter_upwards [(tendsto_order.mp hq_lim).2 ε hε] with n hn
          rw [Real.dist_eq]
          have hsub1 : q' (u n) - q' x ≤ q.val (toWithLinTop 𝕜 S.mixedTopology
              (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n) -
                (toWithLinTop 𝕜 S.mixedTopology).symm x))) := sub_le_iff_le_add.mpr (by
            have h := map_add_le_add q.val (toWithLinTop 𝕜 S.mixedTopology (T t
              ((toWithLinTop 𝕜 S.mixedTopology).symm (u n) -
                (toWithLinTop 𝕜 S.mixedTopology).symm x)))
              (toWithLinTop 𝕜 S.mixedTopology (T t ((toWithLinTop 𝕜 S.mixedTopology).symm x)))
            simpa [q', map_sub, _root_.map_sub, sub_add_cancel] using h)
          have hsub2 : q' x - q' (u n) ≤ q.val (toWithLinTop 𝕜 S.mixedTopology
              (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n) -
                (toWithLinTop 𝕜 S.mixedTopology).symm x))) := by
            have h := map_add_le_add q.val (toWithLinTop 𝕜 S.mixedTopology (T t
              ((toWithLinTop 𝕜 S.mixedTopology).symm x -
                (toWithLinTop 𝕜 S.mixedTopology).symm (u n))))
              (toWithLinTop 𝕜 S.mixedTopology (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n))))
            have h' : q.val (toWithLinTop 𝕜 S.mixedTopology
                (T t ((toWithLinTop 𝕜 S.mixedTopology).symm x))) ≤
                q.val (toWithLinTop 𝕜 S.mixedTopology (T t
                  ((toWithLinTop 𝕜 S.mixedTopology).symm x -
                    (toWithLinTop 𝕜 S.mixedTopology).symm (u n)))) +
                q.val (toWithLinTop 𝕜 S.mixedTopology
                  (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n)))) := by
              simpa [map_sub, _root_.map_sub, sub_add_cancel] using h
            rw [← neg_sub ((toWithLinTop 𝕜 S.mixedTopology).symm (u n)), map_neg, _root_.map_neg,
              map_neg_eq_map] at h'
            exact sub_le_iff_le_add.mpr h'
          exact (abs_sub_le_iff.mpr ⟨hsub1, hsub2⟩).trans_lt hn
        exact IsCSequential.continuous_of_isSeqContinuous_seminorm (𝕜 := 𝕜) hq'_seq }
  map_zero' := by ext x; simp
  map_add' t s := by ext x; simp [T.map_add_apply]
  strong_continuous' x :=
    (T.continuous_and_seqEquicontinuous_of_seqEq
      S.isHausdorffLCS_mixed.toIsTopologicalAddGroup (fun _ _ ↦ Iff.rfl)).1 x

@[simp] theorem toLCSemigroupMixed_apply [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [IsCSequential S.Mixed]
    (T : BiContinuousSemigroup S) (t : ℝ≥0) (x : S.Mixed) :
    T.toLCSemigroupMixed t x =
      toWithLinTop 𝕜 S.mixedTopology (T t ((toWithLinTop 𝕜 S.mixedTopology).symm x)) := by
  rfl

/-- **Remark 2.11 (Quasi-Equicontinuity)**: when `S.Mixed` is C-sequential, `T.toLCSemigroupMixed`
is quasi-equicontinuous (and hence locally equicontinuous) on `S.Mixed`. -/
theorem isQuasiEquicontinuous_toLCSemigroupMixed [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsCSequential S.Mixed] (T : BiContinuousSemigroup S) :
    T.toLCSemigroupMixed.IsQuasiEquicontinuous := by
  obtain ⟨M, ω, hM, hexp⟩ := T.exp_bounded
  let α : ℝ := max ω 0 + 1
  rw [LCSemigroup.isQuasiEquicontinuous_iff]
  refine ⟨α, ?_⟩
  rw [isEquicontinuousFamily_iff]
  intro q hq
  let q₀ : Seminorm 𝕜 X := q.comp (toWithLinTop 𝕜 S.mixedTopology).toLinearMap
  have hq₀_cont : @Continuous X ℝ S.mixedTopology _ q₀ := hq
  have hq₀_norm : @Continuous X ℝ UniformSpace.toTopologicalSpace _ q₀ :=
    @Continuous.comp X S.Mixed ℝ UniformSpace.toTopologicalSpace S.mixedTopology _ _ _
      hq ((@continuous_id_iff_le X UniformSpace.toTopologicalSpace S.mixedTopology).mpr
        S.norm_le_mixed)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Seminorm.bound_of_continuous_normedSpace q₀ hq₀_norm
  have hbdd_sup (x : X) : BddAbove (Set.range fun t : ℝ≥0 ↦
      Real.exp (-α * (t : ℝ)) * q₀ (T t x)) := ⟨C₀ * M * ‖x‖, by
    rintro _ ⟨t, rfl⟩
    have hωα : ω - α ≤ 0 := by dsimp [α]; linarith [le_max_left ω 0]
    rw [mul_assoc C₀ M ‖x‖]
    calc Real.exp (-α * (t : ℝ)) * q₀ (T t x)
        ≤ Real.exp (-α * (t : ℝ)) * (C₀ * (M * Real.exp (ω * (t : ℝ)) * ‖x‖)) := by
          gcongr; exact (hC₀ _).trans (mul_le_mul_of_nonneg_left
            (((T t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hexp t)
              (norm_nonneg x))) hC₀_pos.le)
      _ = C₀ * (M * ‖x‖) * Real.exp ((ω - α) * (t : ℝ)) := by
          rw [show (ω - α) * (t : ℝ) = -α * (t : ℝ) + ω * (t : ℝ) by ring, Real.exp_add]; ring
      _ ≤ C₀ * (M * ‖x‖) * 1 := by
          gcongr; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hωα t.val_nonneg)
      _ = C₀ * (M * ‖x‖) := mul_one _⟩
  let q_star : Seminorm 𝕜 S.Mixed := Seminorm.ofSMulLE (𝕜 := 𝕜)
    (fun y ↦ sSup (Set.range fun t : ℝ≥0 ↦
      Real.exp (-α * (t : ℝ)) * q₀ (T t ((toWithLinTop 𝕜 S.mixedTopology).symm y))))
    (by simp)
    (fun y₁ y₂ ↦ csSup_le (range_nonempty _) <| by
      rintro _ ⟨t, rfl⟩
      have htri : Real.exp (-α * (t : ℝ)) *
          q₀ (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (y₁ + y₂))) ≤
          Real.exp (-α * (t : ℝ)) * q₀ (T t ((toWithLinTop 𝕜 S.mixedTopology).symm y₁)) +
          Real.exp (-α * (t : ℝ)) * q₀ (T t ((toWithLinTop 𝕜 S.mixedTopology).symm y₂)) := by
        have hsum : (T t) ((toWithLinTop 𝕜 S.mixedTopology).symm (y₁ + y₂)) =
            (T t) ((toWithLinTop 𝕜 S.mixedTopology).symm y₁) +
              (T t) ((toWithLinTop 𝕜 S.mixedTopology).symm y₂) := by
          change T t ((toWithLinTop 𝕜 S.mixedTopology).symm y₁ +
            (toWithLinTop 𝕜 S.mixedTopology).symm y₂) = _
          exact _root_.map_add (T t) _ _
        rw [hsum, ← mul_add]
        exact mul_le_mul_of_nonneg_left (map_add_le_add q₀ _ _) (Real.exp_pos _).le
      exact htri.trans (add_le_add (le_csSup (hbdd_sup _) (mem_range_self t))
        (le_csSup (hbdd_sup _) (mem_range_self t))))
    (fun c y ↦ csSup_le (range_nonempty _) <| by
      rintro _ ⟨t, rfl⟩
      have hsm : q₀ (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (c • y))) =
          ‖c‖ * q₀ (T t ((toWithLinTop 𝕜 S.mixedTopology).symm y)) := by
        change q₀ (T t (c • (toWithLinTop 𝕜 S.mixedTopology).symm y)) = _
        rw [_root_.map_smul, map_smul_eq_mul]
      change Real.exp (-α * (t : ℝ)) *
          q₀ (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (c • y))) ≤ _
      rw [hsm, ← mul_assoc, mul_comm _ ‖c‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_csSup (hbdd_sup _) (mem_range_self t)) (norm_nonneg c))
  have hq_star_seq : IsSeqContinuous q_star := by
    rw [isSeqContinuous_def]
    intro u y hu
    have hdiff_zero : Tendsto (fun n ↦ q_star (u n - y)) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have h0_mix : Tendsto (fun n ↦ (toWithLinTop 𝕜 S.mixedTopology).symm (u n - y)) atTop
          (@nhds X S.mixedTopology 0) := by
        have hsub := hu.sub_const y; rw [sub_self] at hsub; exact hsub
      obtain ⟨hbdd, htau⟩ := S.tendsto_mixedTopology_iff.mp h0_mix
      obtain ⟨R, hR⟩ := hbdd.exists_norm_le
      have hR_nn : 0 ≤ R := (norm_nonneg _).trans (hR _ (mem_range_self 0))
      obtain ⟨t₀, ht₀⟩ :
          ∃ t₀ : ℝ≥0, C₀ * M * (R + 1) * Real.exp (-(1 : ℝ) * (t₀ : ℝ)) < ε / 4 := by
        have hlim : Tendsto (fun s : ℝ ↦ C₀ * M * (R + 1) * Real.exp (-(1 : ℝ) * s))
            atTop (𝓝 0) := by
          have hneg : Tendsto (fun s : ℝ ↦ -(1 : ℝ) * s) atTop atBot :=
            tendsto_id.const_mul_atTop_of_neg (by norm_num)
          simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (C₀ * M * (R + 1))
        obtain ⟨s, hs⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (ε / 4) (by positivity))
        refine ⟨(max s 0).toNNReal, ?_⟩
        have hs' := hs (max s 0) (le_max_left s 0)
        rwa [← Real.coe_toNNReal (max s 0) (le_max_right s 0)] at hs'
      let R_T : ℝ := M * Real.exp (max ω 0 * (t₀ : ℝ)) * (R + 1) + 1
      have hRT_pos : 0 < R_T := by positivity
      have hq₀_cont' : @Continuous X ℝ (mixedTopology 𝕜 S.coarseTopology) _ q₀ := by
        rw [← S.mixedTopology_def]; exact hq₀_cont
      have hq₀_mem : q₀ ∈ mixedSeminorms 𝕜 S.coarseTopology :=
        (continuous_seminorm_mixedTopology_iff (τ := S.coarseTopology)).mp hq₀_cont'
      obtain ⟨p, hp_cont, hp_le⟩ :=
        (mem_mixedSeminorms_iff.mp hq₀_mem) (ε / (4 * R_T)) (by positivity)
      have htau_p := T.tendsto_seminorm_of_biEquicontinuous t₀ hbdd htau
        (by simpa [sub_zero] using hp_cont) (show 0 < ε / 4 by positivity)
      filter_upwards [htau_p] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg q_star _)]
      refine (csSup_le (range_nonempty _) ?_).trans_lt (half_lt_self hε)
      rintro _ ⟨t, rfl⟩
      have hnorm_u : ‖(toWithLinTop 𝕜 S.mixedTopology).symm (u n - y)‖ ≤ R + 1 :=
        (hR _ (mem_range_self n)).trans (by linarith)
      by_cases ht : t ≤ t₀
      · have hp_lt : p (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n - y))) < ε / 4 := by
          simpa using hn t ⟨zero_le, ht⟩
        have hnorm_T : ‖T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n - y))‖ ≤ R_T := by
          have ht_le : ‖T t‖ ≤ M * Real.exp (max ω 0 * (t₀ : ℝ)) :=
            (hexp t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul (le_max_left ω 0) ht t.val_nonneg (le_max_right ω 0))) (by positivity))
          exact ((T t).le_opNorm _).trans
            ((mul_le_mul ht_le hnorm_u (norm_nonneg _) (by positivity)).trans
              (le_add_of_nonneg_right zero_le_one))
        have h2 : (ε / (4 * R_T)) * ‖T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n - y))‖ ≤
            ε / 4 :=
          (mul_le_mul_of_nonneg_left hnorm_T (by positivity)).trans_eq (by field_simp [hRT_pos.ne'])
        have hq₀_lt : q₀ (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n - y))) ≤ ε / 2 := by
          linarith [hp_le (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n - y)))]
        have hα_nn : -α ≤ 0 := by dsimp [α]; linarith [le_max_right ω 0]
        exact (mul_le_of_le_one_left (apply_nonneg q₀ _) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg hα_nn t.val_nonneg))).trans hq₀_lt
      · push Not at ht
        have hωα_le : ω - α ≤ -1 := by dsimp [α]; linarith [le_max_left ω 0]
        have hexp_tail : Real.exp ((ω - α) * (t : ℝ)) ≤ Real.exp (-(1 : ℝ) * (t₀ : ℝ)) :=
          Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hωα_le t.val_nonneg).trans
            (mul_le_mul_of_nonpos_left ht.le (by norm_num)))
        have hT_bd : Real.exp (-α * (t : ℝ)) *
            q₀ (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n - y))) ≤
            C₀ * M * (R + 1) * Real.exp ((ω - α) * (t : ℝ)) := by
          have hq₀_T : q₀ (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n - y))) ≤
              C₀ * (M * Real.exp (ω * (t : ℝ)) * (R + 1)) :=
            (hC₀ _).trans (mul_le_mul_of_nonneg_left (((T t).le_opNorm _).trans
              (mul_le_mul (hexp t) hnorm_u (norm_nonneg _) (by positivity))) hC₀_pos.le)
          calc Real.exp (-α * (t : ℝ)) *
                q₀ (T t ((toWithLinTop 𝕜 S.mixedTopology).symm (u n - y)))
              ≤ Real.exp (-α * (t : ℝ)) * (C₀ * (M * Real.exp (ω * (t : ℝ)) * (R + 1))) :=
                mul_le_mul_of_nonneg_left hq₀_T (Real.exp_pos _).le
            _ = C₀ * M * (R + 1) * Real.exp ((ω - α) * (t : ℝ)) := by
                rw [show (ω - α) * (t : ℝ) = -α * (t : ℝ) + ω * (t : ℝ) by ring, Real.exp_add]
                ring
        exact (hT_bd.trans ((mul_le_mul_of_nonneg_left hexp_tail (by positivity)).trans
          ht₀.le)).trans (by linarith)
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_order.mp hdiff_zero).2 ε hε] with n hn
    rw [Real.dist_eq]
    have h1 : q_star (u n) - q_star y ≤ q_star (u n - y) := sub_le_iff_le_add.mpr (by
      have h := map_add_le_add q_star (u n - y) y; rwa [sub_add_cancel] at h)
    have h2 : q_star y - q_star (u n) ≤ q_star (u n - y) := by
      have h := map_add_le_add q_star (y - u n) (u n)
      rw [sub_add_cancel, ← neg_sub (u n) y, map_neg_eq_map] at h
      exact sub_le_iff_le_add.mpr h
    exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans_lt hn
  refine ⟨q_star, IsCSequential.continuous_of_isSeqContinuous_seminorm (𝕜 := 𝕜) hq_star_seq,
    fun t x ↦ ?_⟩
  change q (Real.exp (-α * (t : ℝ)) • T.toLCSemigroupMixed t x) ≤ q_star x
  rw [← algebraMap_smul 𝕜, map_smul_eq_mul, norm_algebraMap',
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact le_csSup (hbdd_sup _) (mem_range_self t)

/-- Corollary of Remark 2.11: when `S.Mixed` is C-sequential, `T.toLCSemigroupMixed` is locally
equicontinuous on `S.Mixed`. -/
theorem isLocallyEquicontinuous_toLCSemigroupMixed [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsCSequential S.Mixed] (T : BiContinuousSemigroup S) :
    T.toLCSemigroupMixed.IsLocallyEquicontinuous :=
  T.isQuasiEquicontinuous_toLCSemigroupMixed.isLocallyEquicontinuous
end BiContinuousSemigroup
end SequentialEquivalence

/-! ### 5. Equitightness of Operator Families and Bi-Continuous Semigroups (Definition 2.12) -/

section Equitightness
variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Equitightness (Definition 2.12)**: a family `F : I → X →ₗ[𝕜] X` is `(‖·‖, τ)`-equitight on
`S` if for every `ε > 0` and `p ∈ S.canonicalSeminorms`, there exist `p' ∈ S.canonicalSeminorms` and
`C ≥ 0` such that `p (F i x) ≤ C * p' x + ε * ‖x‖` for all `i : I` and `x : X`. -/
def SaksSpace.IsEquitightFamily (S : SaksSpace 𝕜 X) (I : Type*) (F : I → X →ₗ[𝕜] X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ p ∈ S.canonicalSeminorms,
    ∃ p' ∈ S.canonicalSeminorms, ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : I) (x : X), p (F i x) ≤ C * p' x + ε * ‖x‖

theorem SaksSpace.isEquitightFamily_def (S : SaksSpace 𝕜 X) (I : Type*) (F : I → X →ₗ[𝕜] X) :
    S.IsEquitightFamily I F = ∀ ε : ℝ, 0 < ε → ∀ p ∈ S.canonicalSeminorms,
      ∃ p' ∈ S.canonicalSeminorms, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (i : I) (x : X), p (F i x) ≤ C * p' x + ε * ‖x‖ := by rfl

@[simp] theorem SaksSpace.isEquitightFamily_iff (S : SaksSpace 𝕜 X) (I : Type*)
    (F : I → X →ₗ[𝕜] X) :
    S.IsEquitightFamily I F ↔ ∀ ε : ℝ, 0 < ε → ∀ p ∈ S.canonicalSeminorms,
      ∃ p' ∈ S.canonicalSeminorms, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (i : I) (x : X), p (F i x) ≤ C * p' x + ε * ‖x‖ := by rfl

omit [CompleteSpace X] in
private lemma isEquitight_transfer {τ : TopologicalSpace X} {I : Type*} {F : I → X →ₗ[𝕜] X}
    {Γ₁ Γ₂ : Set (Seminorm 𝕜 X)} (hΓ₁ : IsSeminormSystem 𝕜 τ Γ₁)
    (hΓ₂ : IsSeminormSystem 𝕜 τ Γ₂)
    (heq : ∀ ε : ℝ, 0 < ε → ∀ p ∈ Γ₁,
      ∃ p' ∈ Γ₁, ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : I) (x : X), p (F i x) ≤ C * p' x + ε * ‖x‖) :
    ∀ ε : ℝ, 0 < ε → ∀ p ∈ Γ₂,
      ∃ p' ∈ Γ₂, ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : I) (x : X), p (F i x) ≤ C * p' x + ε * ‖x‖ := by
  intro ε hε p hp
  obtain ⟨p₁, hp₁, C₁, hp_le⟩ := hΓ₁.continuous_seminorm_iff.mp (hΓ₂.continuous_of_mem hp)
  obtain ⟨p₁', hp₁', C₂, hC₂_nn, hF⟩ := heq (ε / ((C₁ : ℝ) + 1)) (by positivity) p₁ hp₁
  obtain ⟨p', hp', C₃, hp₁'_le⟩ := hΓ₂.continuous_seminorm_iff.mp (hΓ₁.continuous_of_mem hp₁')
  refine ⟨p', hp', (C₁ : ℝ) * C₂ * (C₃ : ℝ), by positivity, fun i x ↦ ?_⟩
  have h4 : (C₁ : ℝ) * (ε / ((C₁ : ℝ) + 1)) ≤ ε := by
    calc (C₁ : ℝ) * (ε / ((C₁ : ℝ) + 1)) = ((C₁ : ℝ) / ((C₁ : ℝ) + 1)) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) hε.le
      _ = ε := one_mul ε
  calc p (F i x) ≤ (C₁ : ℝ) * p₁ (F i x) := hp_le (F i x)
    _ ≤ (C₁ : ℝ) * (C₂ * p₁' x + (ε / ((C₁ : ℝ) + 1)) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hF i x) C₁.val_nonneg
    _ ≤ (C₁ : ℝ) * (C₂ * ((C₃ : ℝ) * p' x) + (ε / ((C₁ : ℝ) + 1)) * ‖x‖) := by
        have hp1_le : p₁' x ≤ (C₃ : ℝ) * p' x := hp₁'_le x; gcongr
    _ = (C₁ : ℝ) * C₂ * (C₃ : ℝ) * p' x + ((C₁ : ℝ) * (ε / ((C₁ : ℝ) + 1))) * ‖x‖ := by ring
    _ ≤ (C₁ : ℝ) * C₂ * (C₃ : ℝ) * p' x + ε * ‖x‖ := by gcongr

/-- Equivalent formulation of `SaksSpace.IsEquitightFamily` with respect to an arbitrary
generating seminorm system `Γ` of `S.coarseTopology`. -/
theorem SaksSpace.isEquitightFamily_iff_of_isSeminormSystem (S : SaksSpace 𝕜 X) {I : Type*}
    {F : I → X →ₗ[𝕜] X} {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsSeminormSystem 𝕜 S.coarseTopology Γ) :
    S.IsEquitightFamily I F ↔
      ∀ ε : ℝ, 0 < ε → ∀ p ∈ Γ,
        ∃ p' ∈ Γ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : I) (x : X), p (F i x) ≤ C * p' x + ε * ‖x‖ :=
  ⟨isEquitight_transfer S.isNormingSeminormSystem_canonicalSeminorms.isSeminormSystem hΓ,
   isEquitight_transfer hΓ S.isNormingSeminormSystem_canonicalSeminorms.isSeminormSystem⟩

/-- If a uniformly norm-bounded family `F : I → X →L[𝕜] X` is equitight on `S`, then `F` is
equicontinuous on `S.Mixed`. -/
theorem SaksSpace.IsEquitightFamily.isEquicontinuousFamily_mixed {S : SaksSpace 𝕜 X}
    {I : Type*} {F : I → X →L[𝕜] X}
    (hbdd : Bornology.IsBounded (Set.range fun i : I ↦ ‖F i‖))
    (heq : S.IsEquitightFamily I (fun i ↦ (F i).toLinearMap)) :
    IsEquicontinuousFamily (E := S.Mixed) I (fun i ↦
      (toWithLinTop 𝕜 S.mixedTopology).toLinearMap.comp
        ((F i).toLinearMap.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap)) := by
  rw [isEquicontinuousFamily_iff]
  by_cases hI : IsEmpty I
  · exact fun q hq ↦ ⟨q, hq, fun i ↦ hI.elim i⟩
  rw [not_isEmpty_iff] at hI
  obtain ⟨M₀, hM₀⟩ := hbdd.exists_norm_le
  let M : ℝ := max M₀ 0 + 1; have hM_pos : 0 < M := by positivity
  have hF_op (i : I) : ‖F i‖ ≤ M := by
    have h1 := hM₀ _ (mem_range_self i); rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self ‖F i‖, le_max_left M₀ 0]
  intro q hq
  let q₀ : Seminorm 𝕜 X := q.comp (toWithLinTop 𝕜 S.mixedTopology).toLinearMap
  have hq₀_norm : @Continuous X ℝ UniformSpace.toTopologicalSpace _ q₀ :=
    @Continuous.comp X S.Mixed ℝ UniformSpace.toTopologicalSpace S.mixedTopology _ _ _
      hq ((@continuous_id_iff_le X UniformSpace.toTopologicalSpace S.mixedTopology).mpr
        S.norm_le_mixed)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Seminorm.bound_of_continuous_normedSpace q₀ hq₀_norm
  have hbdd_sup (x : X) : BddAbove (Set.range fun i : I ↦ q₀ (F i x)) := ⟨C₀ * M * ‖x‖, by
    rintro _ ⟨i, rfl⟩; rw [mul_assoc C₀ M ‖x‖]
    exact (hC₀ _).trans (mul_le_mul_of_nonneg_left
      (((F i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hF_op i) (norm_nonneg x)))
      hC₀_pos.le)⟩
  let r₀ : Seminorm 𝕜 X := Seminorm.ofSMulLE (𝕜 := 𝕜)
    (fun x ↦ sSup (Set.range fun i : I ↦ q₀ (F i x))) (by simp)
    (fun x₁ x₂ ↦ csSup_le (range_nonempty _) <| by
      rintro _ ⟨i, rfl⟩
      have htri : q₀ (F i (x₁ + x₂)) ≤ q₀ (F i x₁) + q₀ (F i x₂) := by
        rw [_root_.map_add]; exact map_add_le_add q₀ _ _
      exact htri.trans (add_le_add (le_csSup (hbdd_sup x₁) (mem_range_self i))
        (le_csSup (hbdd_sup x₂) (mem_range_self i))))
    (fun c x ↦ csSup_le (range_nonempty _) <| by
      rintro _ ⟨i, rfl⟩; change q₀ (F i (c • x)) ≤ _
      rw [_root_.map_smul, map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_csSup (hbdd_sup x) (mem_range_self i)) (norm_nonneg c))
  have hr₀_cont : @Continuous X ℝ S.mixedTopology _ r₀ := by
    rw [S.mixedTopology_def, continuous_seminorm_mixedTopology_iff, mem_mixedSeminorms_iff]
    intro ε hε
    obtain ⟨p, hp_mem, C, hp_le⟩ :=
      (S.continuous_seminorm_mixedTopology_iff_forall_le
        S.isNormingSeminormSystem_canonicalSeminorms.isSeminormSystem).mp
        (show @Continuous X ℝ S.mixedTopology _ q₀ from hq) (ε / (2 * M)) (by positivity)
    obtain ⟨p', hp', C', hC'_nn, hF_eq⟩ :=
      heq (ε / (2 * ((C : ℝ) + 1))) (by positivity) p hp_mem
    refine ⟨((C : ℝ) * C').toNNReal • p',
      (show Continuous (p'.comp (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap) from
        (S.mem_canonicalSeminorms_iff.mp hp').1).const_smul _,
      fun x ↦ csSup_le (range_nonempty _) ?_⟩
    rintro _ ⟨i, rfl⟩
    have hnorm_F : (ε / (2 * M)) * ‖F i x‖ ≤ (ε / 2) * ‖x‖ := by
      calc (ε / (2 * M)) * ‖F i x‖ ≤ (ε / (2 * M)) * (M * ‖x‖) :=
            mul_le_mul_of_nonneg_left (((F i).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (hF_op i) (norm_nonneg x))) (by positivity)
        _ = (ε / 2) * ‖x‖ := by field_simp [hM_pos.ne']
    have hC_1 : (C : ℝ) * (ε / (2 * ((C : ℝ) + 1))) ≤ ε / 2 := by
      have hdiv : (C : ℝ) / ((C : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc (C : ℝ) * (ε / (2 * ((C : ℝ) + 1))) = ((C : ℝ) / ((C : ℝ) + 1)) * (ε / 2) := by
              field_simp
        _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = ε / 2 := one_mul _
    have hcoef_eq : ((((C : ℝ) * C').toNNReal • p') : Seminorm 𝕜 X) x = (C : ℝ) * C' * p' x := by
      have hcoe : ((((C : ℝ) * C').toNNReal : ℝ≥0) : ℝ) = (C : ℝ) * C' :=
        Real.coe_toNNReal _ (mul_nonneg C.val_nonneg hC'_nn)
      change ((((C : ℝ) * C').toNNReal : ℝ≥0) : ℝ) * p' x = (C : ℝ) * C' * p' x
      rw [hcoe]
    have h1 : q₀ (F i x) ≤ (C : ℝ) * p (F i x) + (ε / (2 * M)) * ‖F i x‖ := hp_le (F i x)
    have h2 : (C : ℝ) * p (F i x) ≤ (C : ℝ) * (C' * p' x + (ε / (2 * ((C : ℝ) + 1))) * ‖x‖) :=
      mul_le_mul_of_nonneg_left (hF_eq i x) C.val_nonneg
    have h3 : (C : ℝ) * (C' * p' x + (ε / (2 * ((C : ℝ) + 1))) * ‖x‖) ≤
        (C : ℝ) * C' * p' x + (ε / 2) * ‖x‖ := by
      rw [mul_add, ← mul_assoc (C : ℝ) C' (p' x), ← mul_assoc (C : ℝ) (ε / _) ‖x‖]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hC_1 (norm_nonneg x))
    change q₀ (F i x) ≤ ((((C : ℝ) * C').toNNReal • p') : Seminorm 𝕜 X) x + ε * ‖x‖
    rw [hcoef_eq]; linarith
  exact ⟨r₀.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap, hr₀_cont, fun i x ↦
    le_csSup (hbdd_sup ((toWithLinTop 𝕜 S.mixedTopology).symm x)) (mem_range_self i)⟩

/-- Every `S.Mixed`-equicontinuous family of linear maps is equitight on `S`. -/
theorem SaksSpace.isEquitightFamily_of_isEquicontinuousFamily_mixed {S : SaksSpace 𝕜 X}
    {I : Type*} {F : I → X →ₗ[𝕜] X}
    (hequi : IsEquicontinuousFamily (E := S.Mixed) I (fun i ↦
      (toWithLinTop 𝕜 S.mixedTopology).toLinearMap.comp
        ((F i).comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap))) :
    S.IsEquitightFamily I F := by
  intro ε hε p hp
  have hp_mix_cont : @Continuous S.Mixed ℝ _ _
      (p.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap) :=
    @Continuous.comp S.Mixed S.Coarse ℝ S.mixedTopology S.coarseTopology _ _ _
      ((S.mem_canonicalSeminorms_iff.mp hp).1)
      ((@continuous_id_iff_le X S.mixedTopology S.coarseTopology).mpr S.mixed_le_coarse)
  obtain ⟨q, hq_cont, hq_le⟩ := (isEquicontinuousFamily_iff _ _).mp hequi _ hp_mix_cont
  let q₀ : Seminorm 𝕜 X := q.comp (toWithLinTop 𝕜 S.mixedTopology).toLinearMap
  obtain ⟨p', hp', C, hC⟩ :=
    (S.continuous_seminorm_mixedTopology_iff_forall_le
      S.isNormingSeminormSystem_canonicalSeminorms.isSeminormSystem).mp
      (show @Continuous X ℝ S.mixedTopology _ q₀ from hq_cont) ε hε
  exact ⟨p', hp', C, C.val_nonneg, fun i x ↦ (hq_le i (toWithLinTop 𝕜 S.mixedTopology x)).trans
      (hC x)⟩

/-- Characterization of equitightness for uniformly norm-bounded families in `X →L[𝕜] X` via
equicontinuity in `S.Mixed`. -/
theorem SaksSpace.isEquitightFamily_iff_isEquicontinuousFamily_mixed {S : SaksSpace 𝕜 X}
    {I : Type*} {F : I → X →L[𝕜] X}
    (hbdd : Bornology.IsBounded (Set.range fun i : I ↦ ‖F i‖)) :
    S.IsEquitightFamily I (fun i ↦ (F i).toLinearMap) ↔
      IsEquicontinuousFamily (E := S.Mixed) I (fun i ↦
        (toWithLinTop 𝕜 S.mixedTopology).toLinearMap.comp
          ((F i).toLinearMap.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap)) :=
  ⟨fun h ↦ h.isEquicontinuousFamily_mixed hbdd,
   S.isEquitightFamily_of_isEquicontinuousFamily_mixed⟩

namespace BiContinuousSemigroup
variable {S : SaksSpace 𝕜 X}

/-- Local equitightness of a bi-continuous semigroup on every compact interval `[0, T₀]`. -/
def IsLocallyEquitight (T : BiContinuousSemigroup S) : Prop :=
  ∀ T₀ : ℝ≥0, S.IsEquitightFamily (Icc (0 : ℝ≥0) T₀) (fun t ↦ (T t.val).toLinearMap)

theorem isLocallyEquitight_def (T : BiContinuousSemigroup S) :
    T.IsLocallyEquitight =
      ∀ T₀ : ℝ≥0, S.IsEquitightFamily (Icc (0 : ℝ≥0) T₀) (fun t ↦ (T t.val).toLinearMap) := by rfl

@[simp] theorem isLocallyEquitight_iff (T : BiContinuousSemigroup S) :
    T.IsLocallyEquitight ↔
      ∀ T₀ : ℝ≥0, S.IsEquitightFamily (Icc (0 : ℝ≥0) T₀) (fun t ↦ (T t.val).toLinearMap) := by rfl

/-- Quasi-equitightness of a bi-continuous semigroup: `{e^{-α t} T(t)}_{t ≥ 0}` is equitight
for some `α ∈ ℝ`. -/
def IsQuasiEquitight (T : BiContinuousSemigroup S) : Prop :=
  ∃ α : ℝ, S.IsEquitightFamily ℝ≥0 (fun t ↦ (T.rescale α t).toLinearMap)

theorem isQuasiEquitight_def (T : BiContinuousSemigroup S) :
    T.IsQuasiEquitight =
      ∃ α : ℝ, S.IsEquitightFamily ℝ≥0 (fun t ↦ (T.rescale α t).toLinearMap) := by rfl

@[simp] theorem isQuasiEquitight_iff (T : BiContinuousSemigroup S) :
    T.IsQuasiEquitight ↔
      ∃ α : ℝ, S.IsEquitightFamily ℝ≥0 (fun t ↦ (T.rescale α t).toLinearMap) := by rfl

/-- Every quasi-equitight bi-continuous semigroup is locally equitight. -/
theorem IsQuasiEquitight.isLocallyEquitight {T : BiContinuousSemigroup S}
    (hT : T.IsQuasiEquitight) : T.IsLocallyEquitight := by
  obtain ⟨α, hα⟩ := hT
  intro T₀ ε hε p hp
  let K : ℝ := Real.exp (max α 0 * (T₀ : ℝ))
  have hK_pos : 0 < K := Real.exp_pos _
  obtain ⟨p', hp', C, hC, hbd⟩ := hα (ε / K) (div_pos hε hK_pos) p hp
  refine ⟨p', hp', (K * C), mul_nonneg hK_pos.le hC, fun t x ↦ ?_⟩
  have h1 := hbd t.val x
  have h_pos : 0 < Real.exp (-α * (t.val : ℝ)) := Real.exp_pos _
  have h_eq : p ((T.rescale α t.val) x) = Real.exp (-α * (t.val : ℝ)) * p (T t.val x) := by
    rw [rescale_apply, map_smul_eq_mul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos h_pos]
  have h_exp : Real.exp (α * (t.val : ℝ)) ≤ K :=
    Real.exp_le_exp.mpr (mul_le_mul (le_max_left α 0) t.property.2 t.val.val_nonneg
        (le_max_right α 0))
  have h2 : p (T t.val x) ≤ Real.exp (α * (t.val : ℝ)) * (C * p' x + (ε / K) * ‖x‖) := by
    have hmul := mul_le_mul_of_nonneg_left (h_eq ▸ h1) (Real.exp_pos (α * (t.val : ℝ))).le
    rwa [← mul_assoc, ← Real.exp_add, show α * (t.val : ℝ) + -α * (t.val : ℝ) = 0 by ring,
      Real.exp_zero, one_mul] at hmul
  calc p (T t.val x) ≤ K * (C * p' x + (ε / K) * ‖x‖) :=
        h2.trans (mul_le_mul_of_nonneg_right h_exp (add_nonneg (mul_nonneg hC (apply_nonneg p' x))
          (mul_nonneg (div_nonneg hε.le hK_pos.le) (norm_nonneg x))))
    _ = (K * C) * p' x + ε * ‖x‖ := by
        rw [mul_add, mul_assoc K C, ← mul_assoc K (ε / K) ‖x‖, mul_div_cancel₀ _ hK_pos.ne']

/-- When `S.Mixed` is C-sequential, every bi-continuous semigroup on `S` is quasi-equitight
(and hence locally equitight). -/
theorem isQuasiEquitight_of_isCSequential [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsCSequential S.Mixed] (T : BiContinuousSemigroup S) : T.IsQuasiEquitight := by
  obtain ⟨α, hα⟩ :=
    (LCSemigroup.isQuasiEquicontinuous_iff _).mp T.isQuasiEquicontinuous_toLCSemigroupMixed
  refine ⟨α, S.isEquitightFamily_of_isEquicontinuousFamily_mixed ?_⟩
  rw [isEquicontinuousFamily_iff]
  intro q hq
  obtain ⟨p, hp, hbd⟩ := (isEquicontinuousFamily_iff _ _).mp hα q hq
  refine ⟨p, hp, fun t x ↦ ?_⟩
  have h1 : q (Real.exp (-(α * (t : ℝ))) •
      toWithLinTop 𝕜 S.mixedTopology (T t ((toWithLinTop 𝕜 S.mixedTopology).symm x))) ≤ p x := by
    simpa [toLCSemigroupMixed_apply] using hbd t x
  have hsm : toWithLinTop 𝕜 S.mixedTopology
      ((T.rescale α t) ((toWithLinTop 𝕜 S.mixedTopology).symm x)) =
      Real.exp (-(α * (t : ℝ))) • toWithLinTop 𝕜 S.mixedTopology
        (T t ((toWithLinTop 𝕜 S.mixedTopology).symm x)) := by
    rw [rescale_apply, algebraMap_smul, show -α * (t : ℝ) = -(α * (t : ℝ)) by ring]; rfl
  change q (toWithLinTop 𝕜 S.mixedTopology
    ((T.rescale α t) ((toWithLinTop 𝕜 S.mixedTopology).symm x))) ≤ p x
  rwa [hsm]

/-- When `S.Mixed` is C-sequential, every bi-continuous semigroup on `S` is locally equitight. -/
theorem isLocallyEquitight_of_isCSequential [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsCSequential S.Mixed] (T : BiContinuousSemigroup S) : T.IsLocallyEquitight :=
  T.isQuasiEquitight_of_isCSequential.isLocallyEquitight

end BiContinuousSemigroup
end Equitightness
end LocallyConvex
