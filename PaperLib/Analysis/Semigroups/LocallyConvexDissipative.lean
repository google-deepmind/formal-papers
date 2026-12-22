module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Sequences
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dissipative Operators and Equicontinuous Semigroups on Locally Convex Spaces

Spectral, closure, duality, and generation theory of seminorm-dissipative unbounded linear
operators (`namespace LinearPMap`) and strongly continuous equicontinuous one-parameter semigroups
(`namespace LocallyConvex`) on Hausdorff locally convex spaces `(E, τ)` over `𝕜` (`ℝ` or `ℂ`),
proved under standard Lean axioms.

## Main declarations

* `LinearPMap.IsSeqClosedGraph`, `LinearPMap.IsSeqDenseDomain`, `LinearPMap.dualOperator`,
  `LinearPMap.smulIdSub`, `LinearPMap.IsSeminormDissipative`.
* `LinearPMap.IsSeminormDissipative.isClosed_of_isClosed_range`,
  `LinearPMap.IsSeminormDissipative.isClosed_range_of_isClosed`,
  `LinearPMap.IsSeminormDissipative.surjective_iff_forall_surjective`,
  `LinearPMap.IsSeminormDissipative.isClosable_of_dense_domain`,
  `LinearPMap.IsSeminormDissipative.closure_surjective_and_mem_resolventSet`,
  `LinearPMap.dense_range_smul_sub_iff_dualOperator`.
* `LocallyConvex.LCSemigroup`, `LocallyConvex.IsEquicontinuousFamily`,
  `LocallyConvex.withSeminorms_continuous_𝕜`, `LocallyConvex.lcIntervalIntegral`,
  `LocallyConvex.LCSemigroup.lcGenerator`, `LocallyConvex.LCSemigroup.dense_lcGenerator_domain`,
  `LocallyConvex.LCSemigroup.isClosed_lcGenerator`,
  `LocallyConvex.LCSemigroup.eq_of_lcGenerator_eq`.

## References

* Karsten Kruse, Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous
  semigroups*, arXiv:2206.00887 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal

universe u v

namespace LinearPMap

section GraphAndDomain

variable {R : Type*} [CommRing R] {E : Type v} {F : Type*}
  [AddCommGroup E] [AddCommGroup F] [Module R E] [Module R F] [TopologicalSpace E]

/-- Sequential density of the domain of `A : E →ₗ.[R] F` in `E`. -/
def IsSeqDenseDomain (A : E →ₗ.[R] F) : Prop :=
  ∀ x : E, ∃ u : ℕ → A.domain, Tendsto (fun n ↦ (u n : E)) atTop (𝓝 x)

theorem isSeqDenseDomain_def (A : E →ₗ.[R] F) :
    A.IsSeqDenseDomain = ∀ x : E, ∃ u : ℕ → A.domain, Tendsto (fun n ↦ (u n : E)) atTop (𝓝 x) :=
  by rfl

@[simp] theorem isSeqDenseDomain_iff (A : E →ₗ.[R] F) :
    A.IsSeqDenseDomain ↔ ∀ x : E, ∃ u : ℕ → A.domain, Tendsto (fun n ↦ (u n : E)) atTop (𝓝 x) :=
  by rfl

/-- A sequentially dense domain is topologically dense. -/
theorem IsSeqDenseDomain.dense_domain {A : E →ₗ.[R] F} (hA : A.IsSeqDenseDomain) :
    Dense (A.domain : Set E) := fun x ↦
  let ⟨u, hu⟩ := hA x; mem_closure_of_tendsto hu (Eventually.of_forall fun n ↦ (u n).property)

variable [TopologicalSpace F]

/-- If `A` is closed and `(u i : E) → x`, `A (u i) → y` along a `NeBot` filter, then `A x = y`. -/
theorem exists_mem_domain_of_isClosed {A : E →ₗ.[R] F} (hA : A.IsClosed)
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → A.domain} {x : E} {y : F}
    (hx : Tendsto (fun i ↦ (u i : E)) l (𝓝 x)) (hy : Tendsto (fun i ↦ A (u i)) l (𝓝 y)) :
    ∃ hx' : x ∈ A.domain, A ⟨x, hx'⟩ = y := by
  obtain ⟨v, hv₁, hv₂⟩ := A.mem_graph_iff.mp (_root_.IsClosed.mem_of_tendsto hA (hx.prodMk_nhds hy)
    (Eventually.of_forall fun i ↦ A.mem_graph (u i)))
  dsimp only at hv₁ hv₂; subst hv₁; exact ⟨v.property, hv₂⟩

/-- Filter characterization of `LinearPMap.IsClosed` via convergent nets in `A.domain`. -/
theorem isClosed_iff_forall_filter_tendsto (A : E →ₗ.[R] F) :
    A.IsClosed ↔ ∀ ⦃l : Filter A.domain⦄ [l.NeBot] ⦃x : E⦄ ⦃y : F⦄,
      Tendsto (fun v : A.domain ↦ (v : E)) l (𝓝 x) →
      Tendsto (fun v : A.domain ↦ A v) l (𝓝 y) → ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = y := by
  refine ⟨fun hA l _ x y hx hy ↦ exists_mem_domain_of_isClosed hA hx hy, fun h ↦ ?_⟩
  rw [LinearPMap.IsClosed, ← closure_subset_iff_isClosed]; rintro ⟨x, y⟩ hxy
  let g : A.domain → E × F := fun v ↦ ((v : E), A v)
  have hrange : range g = (A.graph : Set (E × F)) := by ext ⟨a, b⟩; simp [g, A.mem_graph_iff]
  have : (comap g (𝓝 (x, y))).NeBot := comap_neBot_iff.mpr fun U hU ↦ by
    obtain ⟨z, hzU, hzG⟩ := mem_closure_iff_nhds.mp hxy U hU
    rw [← hrange] at hzG; obtain ⟨v, rfl⟩ := hzG; exact ⟨v, hzU⟩
  have hg : Tendsto g (comap g (𝓝 (x, y))) (𝓝 (x, y)) := tendsto_comap
  obtain ⟨hx, hAx⟩ := h ((continuous_fst.tendsto _).comp hg) ((continuous_snd.tendsto _).comp hg)
  exact A.mem_graph_iff.mpr ⟨⟨x, hx⟩, rfl, hAx⟩

/-- Sequential graph closedness of an unbounded linear operator `A : E →ₗ.[R] F`. -/
def IsSeqClosedGraph (A : E →ₗ.[R] F) : Prop := IsSeqClosed (A.graph : Set (E × F))

theorem isSeqClosedGraph_def (A : E →ₗ.[R] F) :
    A.IsSeqClosedGraph = IsSeqClosed (A.graph : Set (E × F)) := by rfl

@[simp] theorem isSeqClosedGraph_iff (A : E →ₗ.[R] F) :
    A.IsSeqClosedGraph ↔ ∀ ⦃u : ℕ → A.domain⦄ ⦃x : E⦄ ⦃y : F⦄,
      Tendsto (fun n ↦ (u n : E)) atTop (𝓝 x) → Tendsto (fun n ↦ A (u n)) atTop (𝓝 y) →
      ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = y := by
  refine ⟨fun hA u x y hx hy ↦ ?_, fun h p y hp hy ↦ ?_⟩
  · obtain ⟨v, hv₁, hv₂⟩ := A.mem_graph_iff.mp (hA (fun n ↦ A.mem_graph (u n)) (hx.prodMk_nhds hy))
    dsimp only at hv₁ hv₂; subst hv₁; exact ⟨v.property, hv₂⟩
  · choose u hu using fun n ↦ A.mem_graph_iff.mp (hp n)
    obtain ⟨hx₀, hAx₀⟩ := h
      (((continuous_fst.tendsto y).comp hy).congr' (Eventually.of_forall fun n ↦ ((hu n).1).symm))
      (((continuous_snd.tendsto y).comp hy).congr' (Eventually.of_forall fun n ↦ ((hu n).2).symm))
    exact A.mem_graph_iff.mpr ⟨⟨y.1, hx₀⟩, rfl, hAx₀⟩

/-- Every closed linear operator has a sequentially closed graph. -/
theorem isSeqClosedGraph_of_isClosed {A : E →ₗ.[R] F} (hA : A.IsClosed) : A.IsSeqClosedGraph :=
  _root_.IsClosed.isSeqClosed hA

/-- Filter characterization of `LinearPMap.IsClosable` via nets `(u i)` with `(u i : E) → 0`. -/
theorem isClosable_iff_tendsto_zero [ContinuousAdd E] [ContinuousAdd F]
    [TopologicalSpace R] [ContinuousSMul R E] [ContinuousSMul R F] (A : E →ₗ.[R] F) :
    A.IsClosable ↔ ∀ ⦃l : Filter A.domain⦄ [l.NeBot] ⦃y : F⦄,
      Tendsto (fun v : A.domain ↦ (v : E)) l (𝓝 0) →
      Tendsto (fun v : A.domain ↦ A v) l (𝓝 y) → y = 0 := by
  refine ⟨fun ⟨A', hA'⟩ l _ y hx hy ↦ A'.graph_fst_eq_zero_snd (hA' ▸ mem_closure_of_tendsto
    (hx.prodMk_nhds hy) (Eventually.of_forall fun v ↦ A.mem_graph v)) rfl, fun h ↦ ?_⟩
  refine ⟨A.graph.topologicalClosure.toLinearPMap, ?_⟩
  rw [Submodule.toLinearPMap_graph_eq]; rintro ⟨x, y⟩ hxy rfl
  let g : A.domain → E × F := fun v ↦ ((v : E), A v)
  have hrange : range g = (A.graph : Set (E × F)) := by ext ⟨a, b⟩; simp [g, A.mem_graph_iff]
  have : (comap g (𝓝 (0, y))).NeBot := comap_neBot_iff.mpr fun U hU ↦ by
    obtain ⟨z, hzU, hzG⟩ := mem_closure_iff_nhds.mp hxy U hU
    change z ∈ (A.graph : Set (E × F)) at hzG; rw [← hrange] at hzG
    obtain ⟨v, rfl⟩ := hzG; exact ⟨v, hzU⟩
  have hg : Tendsto g (comap g (𝓝 (0, y))) (𝓝 (0, y)) := tendsto_comap
  exact h ((continuous_fst.tendsto _).comp hg) ((continuous_snd.tendsto _).comp hg)

end GraphAndDomain

section DissipativeAndDual

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]

private def dualOperatorDomain [TopologicalSpace E] (A : E →ₗ.[𝕜] E) :
    Submodule 𝕜 (StrongDual 𝕜 E) where
  carrier := {x' | ∃ y' : StrongDual 𝕜 E, ∀ x : A.domain, x' (A x) = y' (x : E)}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := fun ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ↦ ⟨y₁ + y₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
  smul_mem' := fun c _ ⟨y, h⟩ ↦ ⟨c • y, fun x ↦ by simp [h x]⟩

private lemma dualOperator_unique [TopologicalSpace E] {A : E →ₗ.[𝕜] E}
    (hA : Dense (A.domain : Set E)) {y₁' y₂' : StrongDual 𝕜 E}
    (h : ∀ x : A.domain, y₁' (x : E) = y₂' (x : E)) : y₁' = y₂' :=
  ContinuousLinearMap.ext fun z ↦ congrFun
    (Continuous.ext_on hA y₁'.continuous y₂'.continuous fun x hx ↦ h ⟨x, hx⟩) z

/-- The topological dual (transpose) `A' : StrongDual 𝕜 E →ₗ.[𝕜] StrongDual 𝕜 E` of `A`. -/
def dualOperator [TopologicalSpace E] (A : E →ₗ.[𝕜] E) (hA : Dense (A.domain : Set E)) :
    StrongDual 𝕜 E →ₗ.[𝕜] StrongDual 𝕜 E where
  domain := dualOperatorDomain A
  toFun :=
    { toFun := fun x' ↦ x'.property.choose
      map_add' := fun x₁' x₂' ↦ dualOperator_unique hA fun x ↦ by
        rw [_root_.add_apply, ← x₁'.property.choose_spec x, ← x₂'.property.choose_spec x,
          ← (x₁' + x₂').property.choose_spec x]; rfl
      map_smul' := fun c x' ↦ dualOperator_unique hA fun x ↦ by
        rw [RingHom.id_apply, _root_.smul_apply, ← x'.property.choose_spec x,
          ← (c • x').property.choose_spec x]; rfl }

theorem dualOperator_def [TopologicalSpace E] (A : E →ₗ.[𝕜] E) (hA : Dense (A.domain : Set E)) :
    ∀ x' : StrongDual 𝕜 E, x' ∈ (A.dualOperator hA).domain ↔
      ∃ y' : StrongDual 𝕜 E, ∀ x : A.domain, x' (A x) = y' (x : E) := fun _ ↦ by rfl

@[simp] theorem mem_dualOperator_domain_iff [TopologicalSpace E] (A : E →ₗ.[𝕜] E)
    (hA : Dense (A.domain : Set E)) (x' : StrongDual 𝕜 E) :
    x' ∈ (A.dualOperator hA).domain ↔
      ∃ y' : StrongDual 𝕜 E, ∀ x : A.domain, x' (A x) = y' (x : E) := by rfl

@[simp] theorem dualOperator_apply_apply [TopologicalSpace E] (A : E →ₗ.[𝕜] E)
    (hA : Dense (A.domain : Set E)) (x' : (A.dualOperator hA).domain) (x : A.domain) :
    (A.dualOperator hA x') (x : E) = (x' : StrongDual 𝕜 E) (A x) := (x'.property.choose_spec x).symm

theorem eq_dualOperator_apply_iff [TopologicalSpace E] (A : E →ₗ.[𝕜] E)
    (hA : Dense (A.domain : Set E)) (x' : (A.dualOperator hA).domain) (y' : StrongDual 𝕜 E) :
    A.dualOperator hA x' = y' ↔ ∀ x : A.domain, (x' : StrongDual 𝕜 E) (A x) = y' (x : E) :=
  ⟨by rintro rfl x; exact (dualOperator_apply_apply A hA x' x).symm,
    fun h ↦ dualOperator_unique hA fun x ↦ by rw [dualOperator_apply_apply, h x]⟩

/-- The shifted unbounded operator `μ • I - A` on `A.domain`, mapping `x ↦ μ • (x : E) - A x`. -/
@[expose] def smulIdSub (A : E →ₗ.[𝕜] E) (μ : 𝕜) : E →ₗ.[𝕜] E :=
  ⟨A.domain, μ • A.domain.subtype - A.toFun⟩

theorem smulIdSub_def (A : E →ₗ.[𝕜] E) (μ : 𝕜) :
    A.smulIdSub μ = ⟨A.domain, μ • A.domain.subtype - A.toFun⟩ := rfl

@[simp] theorem smulIdSub_domain (A : E →ₗ.[𝕜] E) (μ : 𝕜) : (A.smulIdSub μ).domain = A.domain := rfl

@[simp] theorem smulIdSub_apply (A : E →ₗ.[𝕜] E) (μ : 𝕜) (x : A.domain) :
    A.smulIdSub μ x = μ • (x : E) - A x := rfl

/-- **Seminorm-system dissipativity**: `λ * p x ≤ p (λ • x - A x)` for `λ > 0`, `p ∈ Γ`. -/
def IsSeminormDissipative (A : E →ₗ.[𝕜] E) (Γ : Set (Seminorm 𝕜 E)) : Prop :=
  ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ x : A.domain, ∀ p ∈ Γ,
    lam * p (x : E) ≤ p (algebraMap ℝ 𝕜 lam • (x : E) - A x)

theorem isSeminormDissipative_def (A : E →ₗ.[𝕜] E) (Γ : Set (Seminorm 𝕜 E)) :
    A.IsSeminormDissipative Γ = ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ x : A.domain, ∀ p ∈ Γ,
      lam * p (x : E) ≤ p (algebraMap ℝ 𝕜 lam • (x : E) - A x) := by rfl

@[simp] theorem isSeminormDissipative_iff (A : E →ₗ.[𝕜] E) (Γ : Set (Seminorm 𝕜 E)) :
    A.IsSeminormDissipative Γ ↔ ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ x : A.domain, ∀ p ∈ Γ,
      lam * p (x : E) ≤ p (algebraMap ℝ 𝕜 lam • (x : E) - A x) := by rfl

/-- A priori resolvent-type seminorm bound `p x ≤ λ⁻¹ * p (λ • x - A x)` for `λ > 0`. -/
theorem IsSeminormDissipative.seminorm_le_inv_mul {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)}
    (hA : A.IsSeminormDissipative Γ) {lam : ℝ} (hlam : 0 < lam) (x : A.domain) {p : Seminorm 𝕜 E}
    (hp : p ∈ Γ) : p (x : E) ≤ lam⁻¹ * p (algebraMap ℝ 𝕜 lam • (x : E) - A x) := by
  simpa [inv_mul_cancel_left₀ hlam.ne'] using
    mul_le_mul_of_nonneg_left (hA hlam x p hp) (inv_nonneg.mpr hlam.le)

private lemma sub_seminorm_le {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)}
    (hA : A.IsSeminormDissipative Γ) {lam : ℝ} (hlam : 0 < lam) (u v : A.domain)
    {p : Seminorm 𝕜 E} (hp : p ∈ Γ) : p ((u : E) - (v : E)) ≤
      lam⁻¹ * p ((algebraMap ℝ 𝕜 lam • (u : E) - A u) - (algebraMap ℝ 𝕜 lam • (v : E) - A v)) := by
  have h := hA.seminorm_le_inv_mul hlam (u - v) hp
  rwa [Submodule.coe_sub, smul_sub, A.map_sub, sub_sub_sub_comm] at h

/-- For a `Γ`-dissipative operator on a Hausdorff space, `λ • I - A` is injective for `λ > 0`. -/
theorem IsSeminormDissipative.smul_sub_injective [TopologicalSpace E] [T2Space E]
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hΓ : WithSeminorms (fun p : Γ ↦ p.val))
    (hA : A.IsSeminormDissipative Γ) {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : E) - A x) := by
  intro x₁ x₂ h; apply Subtype.ext; by_contra hne
  obtain ⟨p, hp0⟩ := hΓ.separating_of_T1 ((x₁ : E) - (x₂ : E)) (sub_ne_zero.mpr hne)
  have hle := sub_seminorm_le hA hlam x₁ x₂ p.property; dsimp only at h
  rw [h, sub_self, _root_.map_zero, mul_zero] at hle
  exact hp0 (le_antisymm hle (apply_nonneg p.val _))

private lemma tendsto_domain_of_smul_sub [TopologicalSpace E] {A : E →ₗ.[𝕜] E}
    {Γ : Set (Seminorm 𝕜 E)} (hΓ : WithSeminorms (fun p : Γ ↦ p.val))
    (hA : A.IsSeminormDissipative Γ) {lam : ℝ} (hlam : 0 < lam) {α : Type*} {l : Filter α}
    {u : α → A.domain} {z : A.domain}
    (hw : Tendsto (fun a ↦ algebraMap ℝ 𝕜 lam • (u a : E) - A (u a)) l
      (𝓝 (algebraMap ℝ 𝕜 lam • (z : E) - A z))) :
    Tendsto (fun a ↦ (u a : E)) l (𝓝 (z : E)) :=
  (hΓ.tendsto_nhds _ _).mpr fun p ε hε ↦
    ((hΓ.tendsto_nhds _ _).mp hw p (lam * ε) (mul_pos hlam hε)).mono fun a ha ↦
      (sub_seminorm_le hA hlam (u a) z p.property).trans_lt
        ((mul_lt_mul_of_pos_left ha (inv_pos.mpr hlam)).trans_eq (inv_mul_cancel_left₀ hlam.ne' ε))

/-- If `A` is `Γ`-dissipative and `λ • I - A` has closed range (`λ > 0`), then `A` is closed. -/
theorem IsSeminormDissipative.isClosed_of_isClosed_range [TopologicalSpace E] [T2Space E]
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hΓ : WithSeminorms (fun p : Γ ↦ p.val))
    (hA : A.IsSeminormDissipative Γ) {lam : ℝ} (hlam : 0 < lam)
    (hrange : _root_.IsClosed (range fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : E) - A x)) :
    A.IsClosed := by
  have : IsTopologicalAddGroup E := hΓ.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 E := hΓ.continuousSMul
  rw [isClosed_iff_forall_filter_tendsto]; intro l _ x y hx hy
  have hw := (hx.const_smul (algebraMap ℝ 𝕜 lam)).sub hy
  obtain ⟨z, hz⟩ := hrange.mem_of_tendsto hw (Eventually.of_forall fun v ↦ mem_range_self v)
  have hxz : x = (z : E) := tendsto_nhds_unique hx
    (tendsto_domain_of_smul_sub hΓ hA hlam (by simpa [← hz] using hw))
  subst hxz
  exact ⟨z.property, by simpa [sub_sub_cancel] using congrArg (algebraMap ℝ 𝕜 lam • (z : E) - ·) hz⟩

/-- Sequential counterpart: sequentially closed range of `λ • I - A` implies `IsSeqClosedGraph`. -/
theorem IsSeminormDissipative.isSeqClosedGraph_of_isSeqClosed_range [TopologicalSpace E] [T2Space E]
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hΓ : WithSeminorms (fun p : Γ ↦ p.val))
    (hA : A.IsSeminormDissipative Γ) {lam : ℝ} (hlam : 0 < lam)
    (hrange : IsSeqClosed (range fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : E) - A x)) :
    A.IsSeqClosedGraph := by
  have : IsTopologicalAddGroup E := hΓ.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 E := hΓ.continuousSMul
  rw [isSeqClosedGraph_iff]; intro u x y hx hy
  have hw := (hx.const_smul (algebraMap ℝ 𝕜 lam)).sub hy
  obtain ⟨z, hz⟩ := hrange (fun n ↦ mem_range_self (u n)) hw
  have hxz : x = (z : E) := tendsto_nhds_unique hx
    (tendsto_domain_of_smul_sub hΓ hA hlam (by simpa [← hz] using hw))
  subst hxz
  exact ⟨z.property, by simpa [sub_sub_cancel] using congrArg (algebraMap ℝ 𝕜 lam • (z : E) - ·) hz⟩

private lemma cauchy_of_dissipative_tendsto [UniformSpace E] [IsUniformAddGroup E]
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hΓ : WithSeminorms (fun p : Γ ↦ p.val))
    (hA : A.IsSeminormDissipative Γ) {lam : ℝ} (hlam : 0 < lam)
    {α : Type*} {l : Filter α} [l.NeBot] {u : α → A.domain} {y : E}
    (hLu : Tendsto (fun a ↦ algebraMap ℝ 𝕜 lam • (u a : E) - A (u a)) l (𝓝 y)) :
    Cauchy (map (fun a ↦ (u a : E)) l) := by
  rw [cauchy_map_iff, uniformity_eq_comap_nhds_zero E, tendsto_comap_iff]
  refine ⟨‹_›, (hΓ.tendsto_nhds _ 0).mpr fun p ε hε ↦ ?_⟩
  filter_upwards [prod_mem_prod ((hΓ.tendsto_nhds _ y).mp hLu p (lam * ε / 2) (by positivity))
    ((hΓ.tendsto_nhds _ y).mp hLu p (lam * ε / 2) (by positivity))] with ⟨a, b⟩ ⟨ha, hb⟩
  rw [Function.comp_apply, sub_zero]
  set La := algebraMap ℝ 𝕜 lam • (u a : E) - A (u a)
  set Lb := algebraMap ℝ 𝕜 lam • (u b : E) - A (u b)
  have htri : p.val (Lb - La) < lam * ε := by
    calc p.val (Lb - La) = p.val ((Lb - y) - (La - y)) := congrArg p.val (by abel)
      _ ≤ p.val (Lb - y) + p.val (La - y) := map_sub_le_add p.val _ _
      _ < lam * ε / 2 + lam * ε / 2 := add_lt_add hb ha
      _ = lam * ε := add_halves _
  exact (sub_seminorm_le hA hlam (u b) (u a) p.property).trans_lt
    ((mul_lt_mul_of_pos_left htri (inv_pos.mpr hlam)).trans_eq (inv_mul_cancel_left₀ hlam.ne' ε))

/-- Converse on complete spaces: closed `Γ`-dissipative `A` has closed range of `λ • I - A`. -/
theorem IsSeminormDissipative.isClosed_range_of_isClosed [UniformSpace E] [IsUniformAddGroup E]
    [CompleteSpace E] {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)}
    (hΓ : WithSeminorms (fun p : Γ ↦ p.val)) (hA : A.IsSeminormDissipative Γ)
    (hclosed : A.IsClosed) {lam : ℝ} (hlam : 0 < lam) :
    _root_.IsClosed (range fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : E) - A x) := by
  have : ContinuousSMul 𝕜 E := hΓ.continuousSMul
  set L : A.domain → E := fun v ↦ algebraMap ℝ 𝕜 lam • (v : E) - A v
  rw [← closure_subset_iff_isClosed]; intro y hy
  let l : Filter (range L) := comap Subtype.val (𝓝 y)
  have : l.NeBot := comap_neBot_iff.mpr fun U hU ↦
    let ⟨z, hzU, hzR⟩ := mem_closure_iff_nhds.mp hy U hU; ⟨⟨z, hzR⟩, hzU⟩
  choose u hu using fun w : range L ↦ w.property
  have hLu : Tendsto (fun w : range L ↦ L (u w)) l (𝓝 y) := by
    simpa [hu] using (tendsto_comap : Tendsto (Subtype.val : range L → E) l (𝓝 y))
  obtain ⟨x, hx⟩ := CompleteSpace.complete (cauchy_of_dissipative_tendsto hΓ hA hlam hLu)
  have hx' : Tendsto (fun w : range L ↦ (u w : E)) l (𝓝 x) := hx
  obtain ⟨hxd, hAx⟩ := LinearPMap.exists_mem_domain_of_isClosed hclosed hx'
    (by simpa [L, sub_sub_cancel] using (hx'.const_smul (algebraMap ℝ 𝕜 lam)).sub hLu)
  exact ⟨⟨x, hxd⟩, by dsimp only [L]; rw [hAx, sub_sub_cancel]⟩

/-- Sequential converse on sequentially complete spaces for sequentially closed `A`. -/
theorem IsSeminormDissipative.isSeqClosed_range_of_isSeqClosedGraph [UniformSpace E]
    [IsUniformAddGroup E] (hseq : ∀ u : ℕ → E, CauchySeq u → ∃ x : E, Tendsto u atTop (𝓝 x))
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hΓ : WithSeminorms (fun p : Γ ↦ p.val))
    (hA : A.IsSeminormDissipative Γ) (hclosed : A.IsSeqClosedGraph) {lam : ℝ} (hlam : 0 < lam) :
    IsSeqClosed (range fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : E) - A x) := by
  have : ContinuousSMul 𝕜 E := hΓ.continuousSMul
  set L : A.domain → E := fun v ↦ algebraMap ℝ 𝕜 lam • (v : E) - A v
  intro w y hw hwy; choose u hu using hw
  have hLu : Tendsto (fun n ↦ L (u n)) atTop (𝓝 y) := by simpa [hu] using hwy
  obtain ⟨x, hx⟩ := hseq _ (cauchy_of_dissipative_tendsto hΓ hA hlam hLu)
  obtain ⟨hxd, hAx⟩ := (isSeqClosedGraph_iff A).mp hclosed hx
    (by simpa [L, sub_sub_cancel] using (hx.const_smul (algebraMap ℝ 𝕜 lam)).sub hLu)
  exact ⟨⟨x, hxd⟩, by dsimp only [L]; rw [hAx, sub_sub_cancel]⟩

/-- Surjectivity of `λ • I - A` (`λ > 0`) for `Γ`-dissipative `A` gives
`λ ∈ A.continuousResolventSet`. -/
theorem IsSeminormDissipative.mem_resolventSet_of_surjective [TopologicalSpace E] [T2Space E]
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hΓ : WithSeminorms (fun p : Γ ↦ p.val))
    (hA : A.IsSeminormDissipative Γ) {lam : ℝ} (hlam : 0 < lam)
    (hsurj : Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : E) - A x)) :
    algebraMap ℝ 𝕜 lam ∈ A.continuousResolventSet := by
  let e : A.domain ≃ₗ[𝕜] E := LinearEquiv.ofBijective (A.smulIdSub (algebraMap ℝ 𝕜 lam)).toFun
    ⟨hA.smul_sub_injective hΓ hlam, hsurj⟩
  let Rlin : E →ₗ[𝕜] E := A.domain.subtype.comp e.symm.toLinearMap
  refine IsResolventAt.mem_continuousResolventSet (R := ⟨Rlin, hΓ.continuous_of_isBounded hΓ Rlin
    (Seminorm.IsBounded.of_real fun p ↦ ⟨{p}, lam⁻¹, fun y ↦ ?_⟩)⟩)
    ⟨fun y ↦ (e.symm y).property, e.apply_symm_apply,
      fun x ↦ congrArg Subtype.val (e.symm_apply_apply x)⟩
  have hy : algebraMap ℝ 𝕜 lam • (e.symm y : E) - A (e.symm y) = y := e.apply_symm_apply y
  simpa [Rlin, hy] using hA.seminorm_le_inv_mul hlam (e.symm y) p.property

/-- Seminorm bound `p (A.resolvent λ y) ≤ λ⁻¹ * p y` for `λ > 0` in `A.continuousResolventSet`. -/
theorem IsSeminormDissipative.resolvent_seminorm_le [TopologicalSpace E]
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hA : A.IsSeminormDissipative Γ)
    {lam : ℝ} (hlam : 0 < lam) (hres : algebraMap ℝ 𝕜 lam ∈ A.continuousResolventSet)
    {p : Seminorm 𝕜 E} (hp : p ∈ Γ) (y : E) :
    p (A.resolvent (algebraMap ℝ 𝕜 lam) y) ≤ lam⁻¹ * p y := by
  simpa [A.smul_sub_apply_resolvent hres y] using hA.seminorm_le_inv_mul hlam
    ⟨A.resolvent (algebraMap ℝ 𝕜 lam) y, A.resolvent_mem_domain hres y⟩ hp

private lemma pow_resolvent_seminorm_le [TopologicalSpace E]
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hA : A.IsSeminormDissipative Γ)
    {lam : ℝ} (hlam : 0 < lam) (hres : algebraMap ℝ 𝕜 lam ∈ A.continuousResolventSet)
    {p : Seminorm 𝕜 E} (hp : p ∈ Γ) (m : ℕ) (y : E) :
    p (((A.resolvent (algebraMap ℝ 𝕜 lam)) ^ m) y) ≤ (lam⁻¹) ^ m * p y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [show ((A.resolvent (algebraMap ℝ 𝕜 lam)) ^ (m + 1)) y = A.resolvent (algebraMap ℝ 𝕜 lam)
      (((A.resolvent (algebraMap ℝ 𝕜 lam)) ^ m) y) by rw [pow_succ']; rfl, pow_succ', mul_assoc]
    exact (hA.resolvent_seminorm_le hlam hres hp _).trans
      (mul_le_mul_of_nonneg_left (ih y) (inv_nonneg.mpr hlam.le))

private lemma surjective_of_lt_two_mul [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    (hseq : ∀ u : ℕ → E, CauchySeq u → ∃ x : E, Tendsto u atTop (𝓝 x))
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hΓ : WithSeminorms (fun p : Γ ↦ p.val))
    (hA : A.IsSeminormDissipative Γ) {lam₀ mu : ℝ} (hlam₀ : 0 < lam₀) (hmu : 0 < mu)
    (hmu₂ : mu < 2 * lam₀)
    (hsurj₀ : Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam₀ • (x : E) - A x)) :
    Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 mu • (x : E) - A x) := by
  have hseq_mu := hA.isSeqClosed_range_of_isSeqClosedGraph hseq hΓ (isSeqClosedGraph_of_isClosed
    (hA.isClosed_of_isClosed_range hΓ hlam₀ (Set.range_eq_univ.mpr hsurj₀ ▸ isClosed_univ))) hmu
  have hres₀ := hA.mem_resolventSet_of_surjective hΓ hlam₀ hsurj₀
  set R₀ : E →L[𝕜] E := A.resolvent (algebraMap ℝ 𝕜 lam₀)
  set δ : 𝕜 := algebraMap ℝ 𝕜 (lam₀ - mu); intro y
  let v : ℕ → A.domain := fun k ↦ ⟨R₀ ((R₀ ^ k) y), A.resolvent_mem_domain hres₀ ((R₀ ^ k) y)⟩
  let s : ℕ → A.domain := fun N ↦ ∑ k ∈ Finset.range (N + 1), δ ^ k • v k
  have htele (N : ℕ) :
      algebraMap ℝ 𝕜 mu • (s N : E) - A (s N) = y - δ ^ (N + 1) • ((R₀ ^ (N + 1)) y) := by
    let f : A.domain →ₗ[𝕜] E := (A.smulIdSub (algebraMap ℝ 𝕜 mu)).toFun
    change f (s N) = y - δ ^ (N + 1) • ((R₀ ^ (N + 1)) y); rw [_root_.map_sum]
    have hterm (k : ℕ) :
        f (δ ^ k • v k) = δ ^ k • ((R₀ ^ k) y) - δ ^ (k + 1) • ((R₀ ^ (k + 1)) y) := by
      have hpow : (R₀ ^ (k + 1)) y = (v k : E) := by rw [pow_succ']; rfl
      have hδ : algebraMap ℝ 𝕜 mu = algebraMap ℝ 𝕜 lam₀ - δ := by
        dsimp only [δ]; rw [← RingHom.map_sub]; congr 1; ring
      have hfvk : f (v k) = (R₀ ^ k) y - δ • ((R₀ ^ (k + 1)) y) := by
        change algebraMap ℝ 𝕜 mu • (v k : E) - A (v k) = _
        rw [hpow, hδ, sub_smul, ← A.smul_sub_apply_resolvent hres₀ ((R₀ ^ k) y)]; abel
      rw [LinearMap.map_smul, hfvk, smul_sub, smul_smul, ← pow_succ]
    simp_rw [hterm]
    simpa [pow_zero, one_smul] using Finset.sum_range_sub' (fun k ↦ δ ^ k • ((R₀ ^ k) y)) (N + 1)
  have hr_lt : |lam₀ - mu| * lam₀⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ hlam₀, one_mul, abs_lt]; constructor <;> linarith
  refine hseq_mu (fun N ↦ mem_range_self (s N)) ((hΓ.tendsto_nhds _ y).mpr fun p ε hε ↦ ?_)
  have hrem : Tendsto (fun N : ℕ ↦ (|lam₀ - mu| * lam₀⁻¹) ^ (N + 1) * p.val y) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt).comp
      (tendsto_add_atTop_nat 1)).mul_const (p.val y)
  filter_upwards [(tendsto_order.mp hrem).2 ε hε] with N hN
  rw [show (algebraMap ℝ 𝕜 mu • (s N : E) - A (s N)) - y = -(δ ^ (N + 1) • ((R₀ ^ (N + 1)) y)) by
    rw [htele N]; abel, map_neg_eq_map, map_smul_eq_mul, norm_pow, norm_algebraMap',
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (pow_resolvent_seminorm_le hA hlam₀ hres₀ p.property (N + 1) y)
    (by positivity)).trans_lt (by rwa [← mul_assoc, ← mul_pow])

/-- **Neumann-series range propagation**: under sequential completeness, `λ • I - A` is surjective
for some `λ > 0` iff for every `λ > 0`. -/
theorem IsSeminormDissipative.surjective_iff_forall_surjective
    [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    (hseq : ∀ u : ℕ → E, CauchySeq u → ∃ x : E, Tendsto u atTop (𝓝 x))
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hΓ : WithSeminorms (fun p : Γ ↦ p.val))
    (hA : A.IsSeminormDissipative Γ) :
    (∃ lam : ℝ, 0 < lam ∧
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : E) - A x)) ↔
      ∀ lam : ℝ, 0 < lam →
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : E) - A x) := by
  refine ⟨?_, fun h ↦ ⟨1, zero_lt_one, h 1 zero_lt_one⟩⟩; rintro ⟨lam₀, hlam₀, hsurj₀⟩ lam hlam
  have hstep : ∀ n : ℕ, Function.Surjective
      (fun x : A.domain ↦ algebraMap ℝ 𝕜 (((3 / 2 : ℝ) ^ n) * lam₀) • (x : E) - A x) := by
    intro n; induction n with
    | zero => simpa using hsurj₀
    | succ n ih =>
      exact surjective_of_lt_two_mul (lam₀ := ((3 / 2 : ℝ) ^ n) * lam₀)
        (mu := ((3 / 2 : ℝ) ^ (n + 1)) * lam₀) hseq hΓ hA (by positivity) (by positivity)
        (by rw [pow_succ']; linarith [show 0 < ((3 / 2 : ℝ) ^ n) * lam₀ by positivity]) ih
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp (((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 3 / 2)).atTop_mul_const hlam₀).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)) (lam + 1)).exists
  exact surjective_of_lt_two_mul hseq hΓ hA (by positivity) hlam (by linarith) (hstep n)

/-- Under sequential completeness, surjectivity of `λ₀ • I - A` (`λ₀ > 0`) puts `(0, ∞)` in
`A.continuousResolventSet`. -/
theorem IsSeminormDissipative.mem_resolventSet_of_exists_surjective
    [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    (hseq : ∀ u : ℕ → E, CauchySeq u → ∃ x : E, Tendsto u atTop (𝓝 x))
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hΓ : WithSeminorms (fun p : Γ ↦ p.val))
    (hA : A.IsSeminormDissipative Γ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hsurj₀ : Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam₀ • (x : E) - A x))
    {lam : ℝ} (hlam : 0 < lam) : algebraMap ℝ 𝕜 lam ∈ A.continuousResolventSet :=
  hA.mem_resolventSet_of_surjective hΓ hlam
    ((hA.surjective_iff_forall_surjective hseq hΓ).mp ⟨lam₀, hlam₀, hsurj₀⟩ lam hlam)

/-- **Closability of densely defined dissipative operators**: densely defined `Γ`-dissipative
operators on Hausdorff spaces with topology induced by `Γ` are closable. -/
theorem IsSeminormDissipative.isClosable_of_dense_domain
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hΓ : WithSeminorms (fun p : Γ ↦ p.val))
    (hD : Dense (A.domain : Set E)) (hA : A.IsSeminormDissipative Γ) : A.IsClosable := by
  rw [isClosable_iff_tendsto_zero]; intro l _ y hu hAu; by_contra hy0
  obtain ⟨p, hp0⟩ := hΓ.separating_of_T1 y hy0
  have hp_cont : Continuous p.val := hΓ.continuous_seminorm p
  have hp_pos : 0 < p.val y := lt_of_le_of_ne (apply_nonneg p.val y) (Ne.symm hp0)
  have hle_dom : ∀ z : A.domain, p.val (z : E) ≤ p.val ((z : E) - y) := fun z ↦ by
    have hmu : ∀ μ : ℝ, 0 < μ → p.val (z : E) ≤ p.val ((z : E) - y) + μ⁻¹ * p.val (A z) :=
      fun μ hμ ↦ by
      let c : 𝕜 := algebraMap ℝ 𝕜 μ; let cinv : 𝕜 := algebraMap ℝ 𝕜 μ⁻¹
      have hstep : ∀ v : A.domain, p.val (c • (v : E) + (z : E)) ≤
          p.val (c • (v : E) + (z : E) - A v - cinv • A z) := fun v ↦ by
        have hdiss := hA hμ (c • v + z) p.val p.property
        have hcc : c * cinv = 1 := by rw [← _root_.map_mul, mul_inv_cancel₀ hμ.ne', _root_.map_one]
        have hrhs : algebraMap ℝ 𝕜 μ • ((c • v + z : A.domain) : E) - A (c • v + z) =
            c • (c • (v : E) + (z : E) - A v - cinv • A z) := by
          change c • ((c • v + z : A.domain) : E) - A (c • v + z) = _
          rw [Submodule.coe_add, SetLike.val_smul, A.map_add, A.map_smul,
            smul_sub, smul_sub, smul_add, smul_smul, smul_smul, hcc, one_smul]; abel
        rw [hrhs, map_smul_eq_mul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos hμ] at hdiss
        exact le_of_mul_le_mul_left hdiss hμ
      have h1 : Tendsto (fun v : A.domain ↦ c • (v : E) + (z : E)) l (𝓝 (z : E)) := by
        simpa using (hu.const_smul c).add tendsto_const_nhds
      have h2 : Tendsto (fun v : A.domain ↦ c • (v : E) + (z : E) - A v - cinv • A z) l
          (𝓝 ((z : E) - y - cinv • A z)) := by
        simpa using (((hu.const_smul c).add tendsto_const_nhds).sub hAu).sub tendsto_const_nhds
      exact (le_of_tendsto_of_tendsto ((hp_cont.tendsto _).comp h1) ((hp_cont.tendsto _).comp h2)
        (Eventually.of_forall hstep)).trans ((map_sub_le_add p.val _ _).trans_eq
        (by rw [map_smul_eq_mul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)]))
    have ht : Tendsto (fun μ : ℝ ↦ p.val ((z : E) - y) + μ⁻¹ * p.val (A z)) atTop
        (𝓝 (p.val ((z : E) - y) + 0 * p.val (A z))) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const _)
    simpa using ge_of_tendsto ht ((eventually_gt_atTop 0).mono hmu)
  obtain ⟨z, hzy, hz_dom⟩ := mem_closure_iff.mp (hD y) {w : E | p.val (w - y) < p.val y / 2}
    (isOpen_lt (hp_cont.comp (continuous_id.sub continuous_const)) continuous_const)
    (by simp [sub_self, half_pos hp_pos])
  have htri : p.val y ≤ p.val (z - y) + p.val z := by
    simpa [map_sub_rev] using map_add_le_add p.val (y - z) z
  exact lt_irrefl (p.val y) (htri.trans_lt
    ((add_lt_add hzy ((hle_dom ⟨z, hz_dom⟩).trans_lt hzy)).trans_eq (add_halves _)))

/-- The closure `A.closure` of any `Γ`-dissipative operator remains `Γ`-dissipative. -/
theorem IsSeminormDissipative.closure [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)}
    (hΓ : ∀ p ∈ Γ, Continuous p) (hA : A.IsSeminormDissipative Γ) :
    A.closure.IsSeminormDissipative Γ := by
  by_cases hclos : A.IsClosable
  · intro lam hlam x p hp
    have hmem : ((x : E), A.closure x) ∈ _root_.closure (A.graph : Set (E × E)) := by
      change ((x : E), A.closure x) ∈ A.graph.topologicalClosure
      rw [hclos.graph_closure_eq_closure_graph]; exact A.closure.mem_graph x
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let f : E × E → ℝ := fun q ↦ p (algebraMap ℝ 𝕜 lam • q.1 - q.2) - lam * p q.1
    have hf : Continuous f := ((hΓ p hp).comp ((continuous_fst.const_smul _).sub
      continuous_snd)).sub (continuous_const.mul ((hΓ p hp).comp continuous_fst))
    obtain ⟨⟨q₁, q₂⟩, hqU, hqG⟩ := mem_closure_iff_nhds.mp hmem
      {q | f q - f ((x : E), A.closure x) < ε}
      (isOpen_lt (hf.sub continuous_const) continuous_const |>.mem_nhds
        (show f ((x : E), A.closure x) - f ((x : E), A.closure x) < ε by rw [sub_self]; exact hε))
    obtain ⟨w, rfl, rfl⟩ := A.mem_graph_iff.mp hqG
    have hfw : 0 ≤ f ((w : E), A w) := sub_nonneg.mpr (hA hlam w p hp)
    have hfx : f ((w : E), A w) - f ((x : E), A.closure x) < ε := hqU
    dsimp only [f] at hfw hfx; linarith
  · rwa [LinearPMap.closure_def' hclos]

/-- **Closure surjectivity and resolvent set**: on complete Hausdorff `E`, dense domain + dense
range at `λ₀ > 0` makes `λ • I - A.closure` surjective with
`λ ∈ A.closure.continuousResolventSet`. -/
theorem IsSeminormDissipative.closure_surjective_and_mem_resolventSet
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [CompleteSpace E] [T2Space E]
    {A : E →ₗ.[𝕜] E} {Γ : Set (Seminorm 𝕜 E)} (hΓ : WithSeminorms (fun p : Γ ↦ p.val))
    (hD : Dense (A.domain : Set E)) (hA : A.IsSeminormDissipative Γ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hrange : Dense (range fun x : A.domain ↦ algebraMap ℝ 𝕜 lam₀ • (x : E) - A x))
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective
        (fun x : A.closure.domain ↦ algebraMap ℝ 𝕜 lam • (x : E) - A.closure x) ∧
      algebraMap ℝ 𝕜 lam ∈ A.closure.continuousResolventSet := by
  have hclos := hA.isClosable_of_dense_domain hΓ hD
  have hAbar := hA.closure fun p hp ↦ hΓ.continuous_seminorm ⟨p, hp⟩
  have hclosed_rng := hAbar.isClosed_range_of_isClosed hΓ hclos.closure_isClosed hlam₀
  have hsub : (range fun x : A.domain ↦ algebraMap ℝ 𝕜 lam₀ • (x : E) - A x) ⊆
      range fun x : A.closure.domain ↦ algebraMap ℝ 𝕜 lam₀ • (x : E) - A.closure x := by
    rintro _ ⟨x, rfl⟩; exact ⟨⟨x.val, A.le_closure.1 x.property⟩, by
      dsimp only; rw [A.le_closure.2 (x := x) (y := ⟨x.val, A.le_closure.1 x.property⟩) rfl]⟩
  have hsurj₀ : Function.Surjective
      (fun x : A.closure.domain ↦ algebraMap ℝ 𝕜 lam₀ • (x : E) - A.closure x) := by
    rw [← Set.range_eq_univ, ← hclosed_rng.closure_eq]; exact (hrange.mono hsub).closure_eq
  have hsurj := (hAbar.surjective_iff_forall_surjective (fun _ ↦ cauchySeq_tendsto_of_complete)
    hΓ).mp ⟨lam₀, hlam₀, hsurj₀⟩ lam hlam
  exact ⟨hsurj, hAbar.mem_resolventSet_of_surjective hΓ hlam hsurj⟩

/-- **Hahn–Banach dual range density criterion**: for densely defined `A` and `μ : 𝕜`, the range
of `μ • I - A` is dense in `E` iff `μ` is not an eigenvalue of `A.dualOperator hA`. -/
theorem dense_range_smul_sub_iff_dualOperator
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    {A : E →ₗ.[𝕜] E} (hA : Dense (A.domain : Set E)) (μ : 𝕜) :
    Dense (range fun x : A.domain ↦ μ • (x : E) - A x) ↔
      ∀ x' : (A.dualOperator hA).domain,
        A.dualOperator hA x' = μ • (x' : StrongDual 𝕜 E) → x' = 0 := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  set S : Submodule 𝕜 E := LinearMap.range (A.smulIdSub μ).toFun
  change Dense (S : Set E) ↔ _; constructor
  · intro hdense x' hx'; apply Subtype.ext; ext z
    refine congrFun
      (Continuous.ext_on hdense (x' : StrongDual 𝕜 E).continuous continuous_zero fun w hw ↦ ?_) z
    obtain ⟨x, rfl⟩ := hw; let x₀ : A.domain := ⟨x.val, x.property⟩
    have hAx : (A.dualOperator hA x') (x₀ : E) = μ * (x' : StrongDual 𝕜 E) (x₀ : E) := by
      simpa [_root_.smul_apply] using congrArg (fun f : StrongDual 𝕜 E ↦ f (x₀ : E)) hx'
    rw [dualOperator_apply_apply] at hAx
    change (x' : StrongDual 𝕜 E) (μ • (x₀ : E) - A x₀) = 0
    rw [_root_.map_sub, _root_.map_smul, smul_eq_mul, hAx, sub_self]
  · intro hker z; by_contra hz
    obtain ⟨φ, u, hφS, huφ⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
      (S.restrictScalars ℝ).convex.closure isClosed_closure hz
    have hu_pos : 0 < u := by simpa using hφS 0 (subset_closure S.zero_mem)
    have hφ_vanish : ∀ w ∈ S, φ w = 0 := fun w hw ↦ by
      by_contra hw0; let c : 𝕜 := algebraMap ℝ 𝕜 u * (φ w)⁻¹
      have hlt := hφS (c • w) (subset_closure (S.smul_mem c hw))
      have heq : RCLike.re (φ (c • w)) = u := by
        rw [_root_.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0, mul_one,
          RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
      exact lt_irrefl u (heq ▸ hlt)
    have hφ_eq : ∀ x : A.domain, φ (A x) = (μ • φ) (x : E) := fun x ↦ by
      have hx0 : φ (μ • (x : E) - A x) = 0 := hφ_vanish _ ⟨x, rfl⟩
      rw [_root_.map_sub, _root_.map_smul, sub_eq_zero] at hx0
      simpa [_root_.smul_apply] using hx0.symm
    have hφ0 : φ = 0 := congrArg Subtype.val
      (hker ⟨φ, μ • φ, hφ_eq⟩ ((eq_dualOperator_apply_iff A hA _ _).mpr hφ_eq))
    rw [hφ0, _root_.zero_apply, _root_.map_zero] at huφ; exact lt_irrefl 0 (hu_pos.trans huφ)

end DissipativeAndDual

end LinearPMap

namespace LocallyConvex

section SemigroupDefs

/-- A strongly continuous one-parameter semigroup of continuous linear operators on `(E, τ)`. -/
@[ext]
structure LCSemigroup (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] where
  /-- Operator family indexed by nonnegative times `t : ℝ≥0`. -/
  toFun : ℝ≥0 → E →L[𝕜] E
  /-- Identity law `T(0) = I`. -/
  map_zero' : toFun 0 = ContinuousLinearMap.id 𝕜 E
  /-- Semigroup law `T(t + s) = T(t) ∘ T(s)`. -/
  map_add' : ∀ t s : ℝ≥0, toFun (t + s) = (toFun t).comp (toFun s)
  /-- Strong continuity of every orbit `t ↦ T(t) x`. -/
  strong_continuous' : ∀ x : E, Continuous (fun t : ℝ≥0 ↦ toFun t x)

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

instance LCSemigroup.instCoeFun : CoeFun (LCSemigroup 𝕜 E) (fun _ ↦ ℝ≥0 → E →L[𝕜] E) :=
  ⟨LCSemigroup.toFun⟩

@[simp] theorem LCSemigroup.map_zero (S : LCSemigroup 𝕜 E) : S 0 = .id 𝕜 E := S.map_zero'

theorem LCSemigroup.map_zero_apply (S : LCSemigroup 𝕜 E) (x : E) : S 0 x = x := by
  rw [S.map_zero]; rfl

theorem LCSemigroup.map_add (S : LCSemigroup 𝕜 E) (t s : ℝ≥0) : S (t + s) = (S t).comp (S s) :=
  S.map_add' t s

theorem LCSemigroup.map_add_apply (S : LCSemigroup 𝕜 E) (t s : ℝ≥0) (x : E) :
    S (t + s) x = S t (S s x) := by rw [S.map_add]; rfl

theorem LCSemigroup.commute (S : LCSemigroup 𝕜 E) (t s : ℝ≥0) :
    (S t).comp (S s) = (S s).comp (S t) := by rw [← S.map_add, add_comm, S.map_add]

theorem LCSemigroup.continuous_orbit (S : LCSemigroup 𝕜 E) (x : E) :
    Continuous (fun t : ℝ≥0 ↦ S t x) := S.strong_continuous' x

/-- Seminorm-equicontinuity of an indexed family of linear maps `F : I → E →ₗ[𝕜] E`. -/
def IsEquicontinuousFamily (I : Type*) (F : I → E →ₗ[𝕜] E) : Prop :=
  ∀ q : Seminorm 𝕜 E, Continuous q → ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ i x, q (F i x) ≤ p x

theorem isEquicontinuousFamily_def (I : Type*) (F : I → E →ₗ[𝕜] E) :
    IsEquicontinuousFamily I F = ∀ q : Seminorm 𝕜 E, Continuous q →
      ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ i x, q (F i x) ≤ p x := by rfl

@[simp] theorem isEquicontinuousFamily_iff (I : Type*) (F : I → E →ₗ[𝕜] E) :
    IsEquicontinuousFamily I F ↔ ∀ q : Seminorm 𝕜 E, Continuous q →
      ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ i x, q (F i x) ≤ p x := by rfl

omit [TopologicalSpace E] in
private lemma exists_mem_ge_finsetSup {Γ : Set (Seminorm 𝕜 E)} (hΓ_ne : Γ.Nonempty)
    (hΓ_dir : DirectedOn (· ≤ ·) Γ) (s : Finset Γ) :
    ∃ p' ∈ Γ, s.sup (fun q : Γ ↦ q.val) ≤ p' := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨p₀, hp₀⟩ := hΓ_ne; exact ⟨p₀, hp₀, by simp⟩
  | insert a s _ ih =>
    obtain ⟨p₁, hp₁, hle₁⟩ := ih; obtain ⟨p₂, hp₂, ha₂, hp₁₂⟩ := hΓ_dir a.val a.property p₁ hp₁
    exact ⟨p₂, hp₂, Finset.sup_insert.trans_le (sup_le ha₂ (hle₁.trans hp₁₂))⟩

/-- Equivalence of `IsEquicontinuousFamily` with `Γ`-seminorm bounds for nonempty directed `Γ`. -/
theorem isEquicontinuousFamily_iff_withSeminorms {I : Type*} {F : I → E →ₗ[𝕜] E}
    {Γ : Set (Seminorm 𝕜 E)} (hΓ_ne : Γ.Nonempty) (hΓ_dir : DirectedOn (· ≤ ·) Γ)
    (hΓ : WithSeminorms (fun p : Γ ↦ p.val)) :
    IsEquicontinuousFamily I F ↔
      ∀ p ∈ Γ, ∃ p' ∈ Γ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, p (F i x) ≤ C * p' x := by
  have : IsTopologicalAddGroup E := hΓ.isTopologicalAddGroup; constructor
  · intro hequi p hp
    obtain ⟨r, hr, hF⟩ := hequi p (hΓ.continuous_seminorm ⟨p, hp⟩)
    obtain ⟨s, C, _, hCr⟩ := Seminorm.bound_of_continuous hΓ r hr
    obtain ⟨p', hp', hsp⟩ := exists_mem_ge_finsetSup hΓ_ne hΓ_dir s
    refine ⟨p', hp', C, C.val_nonneg, fun i x ↦ (hF i x).trans ((hCr x).trans ?_)⟩
    rw [_root_.smul_apply, NNReal.smul_def]; exact mul_le_mul_of_nonneg_left (hsp x) C.val_nonneg
  · intro h q hq
    obtain ⟨s, C₁, _, hCq⟩ := Seminorm.bound_of_continuous hΓ q hq
    obtain ⟨p, hp, hsp⟩ := exists_mem_ge_finsetSup hΓ_ne hΓ_dir s
    obtain ⟨p', hp', C₂, hC₂, hFp⟩ := h p hp
    let C : ℝ≥0 := C₁ * ⟨C₂, hC₂⟩
    have hp'_cont : Continuous (C • p') :=
      ((continuous_const (y := (C : ℝ))).mul (hΓ.continuous_seminorm ⟨p', hp'⟩)).congr
        fun x ↦ by simp [_root_.smul_apply, NNReal.smul_def]
    refine ⟨C • p', hp'_cont, fun i x ↦ ?_⟩
    calc q (F i x) ≤ (C₁ : ℝ) * p (F i x) := (hCq (F i x)).trans (by
          rw [_root_.smul_apply,
            NNReal.smul_def]; exact mul_le_mul_of_nonneg_left (hsp _) C₁.val_nonneg)
      _ ≤ (C₁ : ℝ) * (C₂ * p' x) := mul_le_mul_of_nonneg_left (hFp i x) C₁.val_nonneg
      _ = (C • p') x := by
        rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul, show (C : ℝ) = (C₁ : ℝ) * C₂ from rfl,
          mul_assoc]

/-- Local equicontinuity of a semigroup `S` on every compact time interval `[0, T]`. -/
def LCSemigroup.IsLocallyEquicontinuous (S : LCSemigroup 𝕜 E) : Prop :=
  ∀ T : ℝ≥0, IsEquicontinuousFamily (Icc (0 : ℝ≥0) T) (fun t ↦ (S t.val).toLinearMap)

theorem LCSemigroup.isLocallyEquicontinuous_def (S : LCSemigroup 𝕜 E) :
    S.IsLocallyEquicontinuous =
      ∀ T : ℝ≥0, IsEquicontinuousFamily (Icc (0 : ℝ≥0) T) (fun t ↦ (S t.val).toLinearMap) := by rfl

@[simp] theorem LCSemigroup.isLocallyEquicontinuous_iff (S : LCSemigroup 𝕜 E) :
    S.IsLocallyEquicontinuous ↔
      ∀ T : ℝ≥0, IsEquicontinuousFamily (Icc (0 : ℝ≥0) T) (fun t ↦ (S t.val).toLinearMap) := by rfl

/-- Quasi-equicontinuity: `{e^{-α t} S(t)}_{t ≥ 0}` is equicontinuous for some `α ∈ ℝ`. -/
def LCSemigroup.IsQuasiEquicontinuous [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (S : LCSemigroup 𝕜 E) : Prop :=
  ∃ α : ℝ, IsEquicontinuousFamily ℝ≥0 (fun t ↦ Real.exp (-α * (t : ℝ)) • (S t).toLinearMap)

theorem LCSemigroup.isQuasiEquicontinuous_def [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (S : LCSemigroup 𝕜 E) : S.IsQuasiEquicontinuous =
      ∃ α : ℝ, IsEquicontinuousFamily ℝ≥0 (fun t ↦ Real.exp (-α * (t : ℝ)) • (S t).toLinearMap) :=
  by rfl

@[simp] theorem LCSemigroup.isQuasiEquicontinuous_iff [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (S : LCSemigroup 𝕜 E) : S.IsQuasiEquicontinuous ↔
      ∃ α : ℝ, IsEquicontinuousFamily ℝ≥0 (fun t ↦ Real.exp (-α * (t : ℝ)) • (S t).toLinearMap) :=
  by rfl

/-- Every quasi-equicontinuous semigroup is locally equicontinuous. -/
theorem LCSemigroup.IsQuasiEquicontinuous.isLocallyEquicontinuous [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] {S : LCSemigroup 𝕜 E} (hS : S.IsQuasiEquicontinuous) :
    S.IsLocallyEquicontinuous := by
  obtain ⟨α, hα⟩ := hS; intro T q hq; obtain ⟨p, hp, hbound⟩ := hα q hq
  let M : ℝ≥0 := ⟨Real.exp (max α 0 * (T : ℝ)), (Real.exp_pos _).le⟩
  refine ⟨M • p, ((continuous_const (y := (M : ℝ))).mul hp).congr
    (fun x ↦ by simp [_root_.smul_apply, NNReal.smul_def]), fun t x ↦ ?_⟩
  have ht := hbound t.val x
  rw [LinearMap.smul_apply, ← algebraMap_smul 𝕜, map_smul_eq_mul, norm_algebraMap',
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at ht
  have hexp : Real.exp (α * (t.val : ℝ)) ≤ (M : ℝ) :=
    Real.exp_le_exp.mpr (mul_le_mul (le_max_left α 0) t.property.2 t.val.val_nonneg
      (le_max_right α 0))
  have h1 : q (S t.val x) ≤ Real.exp (α * (t.val : ℝ)) * p x := by
    have hmul := mul_le_mul_of_nonneg_left ht (Real.exp_pos (α * (t.val : ℝ))).le
    rwa [← mul_assoc, ← Real.exp_add, show α * (t.val : ℝ) + -α * (t.val : ℝ) = 0 by ring,
      Real.exp_zero, one_mul] at hmul
  exact h1.trans ((mul_le_mul_of_nonneg_right hexp (apply_nonneg p x)).trans_eq
    (by simp [_root_.smul_apply, NNReal.smul_def]))

/-- Continuous `𝕜`-seminorms generate the topology of a Hausdorff locally convex space over `𝕜`. -/
theorem withSeminorms_continuous_𝕜 [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] :
    WithSeminorms (fun p : {q : Seminorm 𝕜 E // Continuous q} ↦ p.val) := by
  open scoped ComplexOrder in
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  open scoped ComplexOrder in
  have : LocallyConvexSpace 𝕜 E := ⟨fun x ↦ ((LocallyConvexSpace.convex_basis (𝕜 := ℝ) x).congr
    (fun s ↦ and_congr_right fun _ ↦ ⟨fun hs x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
      obtain ⟨a', ha', rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp ha
      obtain ⟨b', hb', rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp hb
      simpa [← RCLike.ofReal_alg, algebraMap_smul] using
        hs hx₁ hx₂ ha' hb' (RCLike.ofReal_injective (by push_cast; exact hab)),
    fun hs x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
      simpa [← RCLike.ofReal_alg, algebraMap_smul] using
        hs hx₁ hx₂ (RCLike.nonneg_iff_exists_ofReal.mpr ⟨a, ha, rfl⟩)
          (RCLike.nonneg_iff_exists_ofReal.mpr ⟨b, hb, rfl⟩) (by exact_mod_cast hab)⟩)
    fun _ _ ↦ rfl)⟩
  have : PolynormableSpace 𝕜 E := LocallyConvexSpace.toPolynormableSpace
  exact PolynormableSpace.withSeminorms 𝕜 E

end SemigroupDefs

section UniformAndGenerator

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]

/-- Sequential local equicontinuity: `u n → 0` implies `S t (u n) → 0` uniformly on `[0, T]`. -/
def LCSemigroup.IsLocallySeqEquicontinuous [UniformSpace E] (S : LCSemigroup 𝕜 E) : Prop :=
  ∀ (T : ℝ≥0) (u : ℕ → E), Tendsto u atTop (𝓝 0) →
    TendstoUniformlyOn (fun n (t : ℝ≥0) ↦ S t (u n)) 0 atTop (Icc 0 T)

theorem LCSemigroup.isLocallySeqEquicontinuous_def [UniformSpace E] (S : LCSemigroup 𝕜 E) :
    S.IsLocallySeqEquicontinuous = ∀ (T : ℝ≥0) (u : ℕ → E), Tendsto u atTop (𝓝 0) →
      TendstoUniformlyOn (fun n (t : ℝ≥0) ↦ S t (u n)) 0 atTop (Icc 0 T) := by rfl

@[simp] theorem LCSemigroup.isLocallySeqEquicontinuous_iff [UniformSpace E] (S : LCSemigroup 𝕜 E) :
    S.IsLocallySeqEquicontinuous ↔ ∀ (T : ℝ≥0) (u : ℕ → E), Tendsto u atTop (𝓝 0) →
      TendstoUniformlyOn (fun n (t : ℝ≥0) ↦ S t (u n)) 0 atTop (Icc 0 T) := by rfl

/-- Local equicontinuity prevents loss of uniform orbit convergence on compact intervals. -/
theorem LCSemigroup.IsLocallyEquicontinuous.isLocallySeqEquicontinuous [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] {S : LCSemigroup 𝕜 E} (hS : S.IsLocallyEquicontinuous) :
    S.IsLocallySeqEquicontinuous := by
  intro T u hu; have hws := withSeminorms_continuous_𝕜 (𝕜 := 𝕜) (E := E)
  rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero E, tendsto_comap_iff]
  refine (hws.tendsto_nhds _ 0).mpr fun q ε hε ↦ ?_
  obtain ⟨p, hp, hbound⟩ := hS T q.val q.property
  filter_upwards [prod_mem_prod ((hws.tendsto_nhds u 0).mp hu ⟨p, hp⟩ ε hε)
    (mem_principal_self (Icc (0 : ℝ≥0) T))] with ⟨n, t⟩ ⟨hn, ht⟩
  simpa [Function.comp_apply, sub_zero, map_neg_eq_map] using
    (hbound ⟨t, ht⟩ (u n)).trans_lt (by simpa [sub_zero] using hn)

variable [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E]

private def lcGeneratorDomain (S : LCSemigroup 𝕜 E) : Submodule 𝕜 E where
  carrier := {x : E | ∃ y : E, Tendsto (fun t : ℝ ↦ t⁻¹ • (S t.toNNReal x - x)) (𝓝[>] 0) (𝓝 y)}
  zero_mem' := ⟨0, by simpa using tendsto_const_nhds⟩
  add_mem' := fun ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ↦ ⟨y₁ + y₂, (h₁.add h₂).congr fun t ↦ by
    rw [← smul_add, _root_.map_add]; congr 1; abel⟩
  smul_mem' := fun c x ⟨y, hy⟩ ↦ ⟨c • y, (hy.const_smul c).congr fun t ↦ by
    rw [_root_.map_smul, ← smul_sub, ← algebraMap_smul 𝕜 t⁻¹, smul_comm, algebraMap_smul]⟩

variable [T2Space E]

/-- The infinitesimal generator `A : E →ₗ.[𝕜] E` of a locally convex semigroup `S`, with domain
`{x : E | ∃ y, Tendsto (fun t : ℝ ↦ t⁻¹ • (S t.toNNReal x - x)) (𝓝[>] 0) (𝓝 y)}`. -/
def LCSemigroup.lcGenerator (S : LCSemigroup 𝕜 E) : E →ₗ.[𝕜] E where
  domain := lcGeneratorDomain S
  toFun :=
    { toFun := fun x ↦ x.property.choose
      map_add' := fun x₁ x₂ ↦ tendsto_nhds_unique (x₁ + x₂).property.choose_spec
        ((x₁.property.choose_spec.add x₂.property.choose_spec).congr fun t ↦ by
          rw [← smul_add, Submodule.coe_add, _root_.map_add]; congr 1; abel)
      map_smul' := fun c x ↦ tendsto_nhds_unique (c • x).property.choose_spec
        ((x.property.choose_spec.const_smul c).congr fun t ↦ by
          rw [SetLike.val_smul, _root_.map_smul, ← smul_sub, ← algebraMap_smul 𝕜 t⁻¹,
            smul_comm, algebraMap_smul]) }

theorem LCSemigroup.lcGenerator_def (S : LCSemigroup 𝕜 E) :
    ∀ x : E, x ∈ S.lcGenerator.domain ↔
      ∃ y : E, Tendsto (fun t : ℝ ↦ t⁻¹ • (S t.toNNReal x - x)) (𝓝[>] 0) (𝓝 y) := fun _ ↦ by rfl

@[simp] theorem LCSemigroup.mem_lcGenerator_domain_iff (S : LCSemigroup 𝕜 E) (x : E) :
    x ∈ S.lcGenerator.domain ↔
      ∃ y : E, Tendsto (fun t : ℝ ↦ t⁻¹ • (S t.toNNReal x - x)) (𝓝[>] 0) (𝓝 y) := by rfl

theorem LCSemigroup.tendsto_lcGenerator (S : LCSemigroup 𝕜 E) (x : S.lcGenerator.domain) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (S t.toNNReal (x : E) - (x : E))) (𝓝[>] 0) (𝓝 (S.lcGenerator x)) :=
  x.property.choose_spec

theorem LCSemigroup.lcGenerator_eq_iff (S : LCSemigroup 𝕜 E) (x : S.lcGenerator.domain) (y : E) :
    S.lcGenerator x = y ↔
      Tendsto (fun t : ℝ ↦ t⁻¹ • (S t.toNNReal (x : E) - (x : E))) (𝓝[>] 0) (𝓝 y) :=
  ⟨by rintro rfl; exact S.tendsto_lcGenerator x, tendsto_nhds_unique (S.tendsto_lcGenerator x)⟩

private lemma map_mem_lcGenerator_domain (S : LCSemigroup 𝕜 E) (s : ℝ≥0)
    (x : S.lcGenerator.domain) :
    ∃ h : S s (x : E) ∈ S.lcGenerator.domain,
      S.lcGenerator ⟨S s (x : E), h⟩ = S s (S.lcGenerator x) := by
  have ht : Tendsto (fun t : ℝ ↦ t⁻¹ • (S t.toNNReal (S s (x : E)) - S s (x : E))) (𝓝[>] 0)
      (𝓝 (S s (S.lcGenerator x))) :=
    (((S s).continuous.tendsto _).comp (S.tendsto_lcGenerator x)).congr fun t ↦ by
      rw [Function.comp_apply, ← algebraMap_smul 𝕜 t⁻¹, _root_.map_smul, _root_.map_sub,
        ← S.map_add_apply, add_comm, S.map_add_apply, algebraMap_smul]
  exact ⟨⟨S s (S.lcGenerator x), ht⟩, (S.lcGenerator_eq_iff _ _).mpr ht⟩

private lemma isSeminormDissipative_lcGenerator_of_contractive {S : LCSemigroup 𝕜 E}
    {Γ : Set (Seminorm 𝕜 E)} (hΓ_cont : ∀ p ∈ Γ, Continuous p)
    (hcontr : ∀ (t : ℝ≥0), ∀ p ∈ Γ, ∀ x : E, p (S t x) ≤ p x) :
    S.lcGenerator.IsSeminormDissipative Γ := by
  intro lam hlam x p hp
  have hstep : ∀ᶠ t : ℝ in 𝓝[>] 0, lam * p (x : E) ≤
      p (algebraMap ℝ 𝕜 lam • (x : E) - t⁻¹ • (S t.toNNReal (x : E) - (x : E))) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    set q := algebraMap ℝ 𝕜 lam • (x : E) - t⁻¹ • (S t.toNNReal (x : E) - (x : E))
    have hid : algebraMap ℝ 𝕜 (1 + lam * t) • (x : E) =
        S t.toNNReal (x : E) + algebraMap ℝ 𝕜 t • q := by
      dsimp only [q]; rw [← algebraMap_smul 𝕜 t⁻¹, smul_sub, smul_smul, smul_smul,
        ← RingHom.map_mul, ← RingHom.map_mul, mul_inv_cancel₀ ht.ne', RingHom.map_one, one_smul,
        RingHom.map_add, RingHom.map_one, add_smul, one_smul, mul_comm lam t]; abel
    have hle := (map_add_le_add p (S t.toNNReal (x : E)) (algebraMap ℝ 𝕜 t • q)).trans
      (add_le_add (hcontr t.toNNReal p hp (x : E)) (by
        rw [map_smul_eq_mul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos ht]))
    rw [← hid, map_smul_eq_mul, norm_algebraMap', Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 + lam * t), add_mul, one_mul] at hle
    exact le_of_mul_le_mul_right (by linarith) ht
  exact ge_of_tendsto (((hΓ_cont p hp).tendsto _).comp
    (tendsto_const_nhds.sub (S.tendsto_lcGenerator x))) hstep

end UniformAndGenerator

section RiemannIntegral

private lemma seminorm_sum_le {ι R M : Type*} [NormedField R] [AddCommGroup M] [Module R M]
    (p : Seminorm R M) (s : Finset ι) (f : ι → M) : p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)

private lemma sum_range_mul {M : Type*} [AddCommMonoid M] (a k : ℕ) (g : ℕ → M) :
    ∑ i ∈ Finset.range (a * k), g i = ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range k, g (x * k + y) :=
  by induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma dyadicPt_mem {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hk : k ≤ 2 ^ n) :
    a + (k : ℝ) * ((b - a) / 2 ^ n) ∈ Icc a b := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have hle : (k : ℝ) * ((b - a) / (2 : ℝ) ^ n) ≤ b - a := by
    rw [mul_div_assoc', div_le_iff₀ h2, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (sub_nonneg.mpr hab)
  linarith

private def riemannSum {F : Type*} [AddCommGroup F] [Module ℝ F] (f : ℝ → F) (a b : ℝ) (n : ℕ) :
    F := ((b - a) / 2 ^ n) • ∑ k ∈ Finset.range (2 ^ n), f (a + (k : ℝ) * ((b - a) / 2 ^ n))

/-- Dyadic Riemann integral on `[a, b]` in a locally convex space, defined as the limit of
dyadic Riemann sums. -/
def lcIntervalIntegral {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (f : ℝ → F) (a b : ℝ) : F := limUnder atTop (riemannSum f a b)

private lemma riemannSum_sub_seminorm_le {F : Type*} [AddCommGroup F] [Module ℝ F]
    {f : ℝ → F} {a b ε : ℝ} (hab : a ≤ b) (p : Seminorm ℝ F) {n m : ℕ} (hnm : n ≤ m)
    (hosc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u - v| ≤ (b - a) / 2 ^ n → p (f u - f v) ≤ ε) :
    p (riemannSum f a b m - riemannSum f a b n) ≤ (b - a) * ε := by
  set d := m - n
  have hm : 2 ^ m = 2 ^ n * 2 ^ d := by rw [← pow_add, Nat.add_sub_cancel' hnm]
  have hstep_m : 0 ≤ (b - a) / 2 ^ m := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hscale : (b - a) / (2 ^ m : ℝ) * (2 ^ d : ℝ) = (b - a) / 2 ^ n := by
    rw [show (2 ^ m : ℝ) = (2 ^ n : ℝ) * (2 ^ d : ℝ) by exact_mod_cast hm]; field_simp
  have hn_eq : riemannSum f a b n = ((b - a) / 2 ^ m) • ∑ k ∈ Finset.range (2 ^ n),
      ∑ _j ∈ Finset.range (2 ^ d), f (a + (k : ℝ) * ((b - a) / 2 ^ n)) := by
    simp only [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum, smul_smul, Nat.cast_pow, Nat.cast_ofNat, hscale, riemannSum]
  have hm_eq : riemannSum f a b m = ((b - a) / 2 ^ m) • ∑ k ∈ Finset.range (2 ^ n),
      ∑ j ∈ Finset.range (2 ^ d), f (a + ((k * 2 ^ d + j : ℕ) : ℝ) * ((b - a) / 2 ^ m)) := by
    dsimp only [riemannSum]; conv_lhs => rw [hm, sum_range_mul]
  rw [hm_eq, hn_eq, ← smul_sub, ← Finset.sum_sub_distrib, map_smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg hstep_m]
  have hterm : ∀ k ∈ Finset.range (2 ^ n), p (∑ j ∈ Finset.range (2 ^ d),
      f (a + ((k * 2 ^ d + j : ℕ) : ℝ) * ((b - a) / 2 ^ m)) -
      ∑ _j ∈ Finset.range (2 ^ d), f (a + (k : ℝ) * ((b - a) / 2 ^ n))) ≤ (2 ^ d : ℝ) * ε := by
    intro k hk; rw [Finset.mem_range] at hk; rw [← Finset.sum_sub_distrib]
    have hterm2 : ∀ j ∈ Finset.range (2 ^ d),
        p (f (a + ((k * 2 ^ d + j : ℕ) : ℝ) * ((b - a) / 2 ^ m)) -
          f (a + (k : ℝ) * ((b - a) / 2 ^ n))) ≤ ε := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hk_le : k * 2 ^ d + j ≤ 2 ^ m := by
        rw [hm]; nlinarith [Nat.le_sub_one_of_lt hk, Nat.one_le_two_pow (n := d)]
      refine hosc _ (dyadicPt_mem hab hk_le) _ (dyadicPt_mem hab hk.le) ?_
      rw [show (a + ((k * 2 ^ d + j : ℕ) : ℝ) * ((b - a) / 2 ^ m)) -
          (a + (k : ℝ) * ((b - a) / 2 ^ n)) = (j : ℝ) * ((b - a) / 2 ^ m) by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_mul, ← hscale]; ring,
        abs_of_nonneg (mul_nonneg j.cast_nonneg hstep_m), ← hscale]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hstep_m).trans_eq (mul_comm _ _)
    exact (seminorm_sum_le p _ _).trans ((Finset.sum_le_sum hterm2).trans_eq (by simp))
  have hsum : p (∑ k ∈ Finset.range (2 ^ n), (∑ j ∈ Finset.range (2 ^ d),
      f (a + ((k * 2 ^ d + j : ℕ) : ℝ) * ((b - a) / 2 ^ m)) -
      ∑ _j ∈ Finset.range (2 ^ d), f (a + (k : ℝ) * ((b - a) / 2 ^ n)))) ≤ (2 ^ m : ℝ) * ε :=
    (seminorm_sum_le p _ _).trans ((Finset.sum_le_sum hterm).trans_eq
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]; rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnm]))
  exact (mul_le_mul_of_nonneg_left hsum hstep_m).trans_eq (by field_simp)

private lemma tendsto_riemannSum_real {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    Tendsto (riemannSum g a b) atTop (𝓝 (∫ s in a..b, g s)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by simp [riemannSum])
  · have hba : 0 < b - a := sub_pos.mpr hlt
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / (2 * (b - a))) (by positivity)
    obtain ⟨N, hN⟩ := tendsto_atTop_nhds.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (b - a))
      (Iio δ) (by simpa using hδ) isOpen_Iio
    refine ⟨N, fun n hn ↦ ?_⟩
    let pt : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / 2 ^ n)
    have hpt_sub (k : ℕ) : pt (k + 1) - pt k = (b - a) / 2 ^ n := by
      dsimp only [pt]; push_cast; ring
    have hpt_le (k : ℕ) : pt k ≤ pt (k + 1) := by
      linarith [hpt_sub k, show 0 < (b - a) / (2 : ℝ) ^ n by positivity]
    have hint : ∀ k < 2 ^ n, IntervalIntegrable g MeasureTheory.volume (pt k) (pt (k + 1)) :=
      fun k hk ↦ (hg.mono (uIcc_of_le (hpt_le k) ▸ Icc_subset_Icc (dyadicPt_mem hab hk.le).1
        (dyadicPt_mem hab hk).2)).intervalIntegrable
    have hsum_int : ∫ s in a..b, g s =
        ∑ k ∈ Finset.range (2 ^ n), ∫ s in pt k..pt (k + 1), g s := by
      rw [← show pt 0 = a by simp [pt], ← show pt (2 ^ n) = b by
        dsimp only [pt]; push_cast
        rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0), add_sub_cancel],
        ← intervalIntegral.sum_integral_adjacent_intervals hint]
    have hsum_rs : riemannSum g a b n =
        ∑ k ∈ Finset.range (2 ^ n), ∫ _s in pt k..pt (k + 1), g (pt k) := by
      simp only [intervalIntegral.integral_const, hpt_sub, smul_eq_mul, ← Finset.mul_sum,
        riemannSum, pt]
    rw [Real.dist_eq, hsum_rs, hsum_int, ← Finset.sum_sub_distrib]
    have hlt_δ : (b - a) / 2 ^ n < δ := by
      have hN' := hN n hn; rwa [one_div, inv_pow, ← div_eq_mul_inv] at hN'
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        |(∫ _s in pt k..pt (k + 1), g (pt k)) - ∫ s in pt k..pt (k + 1), g s| ≤
          ε / (2 * (b - a)) * ((b - a) / 2 ^ n) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk), ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
        (by rw [hpt_sub, abs_of_nonneg (by positivity)])
      rw [uIoc_of_le (hpt_le k)] at hs
      refine (huc (pt k) (dyadicPt_mem hab hk.le) s
        ⟨(dyadicPt_mem hab hk.le).1.trans hs.1.le, hs.2.trans (dyadicPt_mem hab hk).2⟩ ?_).le
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.1]), neg_sub]
      exact (sub_le_sub_right hs.2 _).trans_lt (by rwa [hpt_sub])
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hterm).trans_lt
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]; field_simp; linarith))

variable {E : Type v} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E] [T2Space E]

omit [CompleteSpace E] in
private lemma eq_of_forall_strongDual_eq {x y : E} (h : ∀ φ : StrongDual ℝ E, φ x = φ y) : x = y :=
  by by_contra hne; exact (geometric_hahn_banach_point_point hne).choose_spec.ne (h _)

private lemma tendsto_riemannSum {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto (riemannSum f a b) atTop (𝓝 (lcIntervalIntegral f a b)) := by
  have hws := PolynormableSpace.withSeminorms ℝ E
  suffices hcauchy : CauchySeq (riemannSum f a b) by
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    rwa [lcIntervalIntegral, hz.limUnder_eq]
  rw [CauchySeq, cauchy_map_iff, uniformity_eq_comap_nhds_zero E, tendsto_comap_iff]
  refine ⟨inferInstance, (hws.tendsto_nhds _ 0).mpr fun p ε hε ↦ ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact Eventually.of_forall fun ⟨m, n⟩ ↦ by simp [riemannSum, hε]
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
    rw [UniformContinuousOn, uniformity_eq_comap_nhds_zero E, tendsto_comap_iff] at huc
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.mp (Filter.mem_inf_principal.mp
      ((hws.tendsto_nhds _ 0).mp huc p (ε / (2 * (b - a))) (by positivity)))
    obtain ⟨N, hN⟩ := tendsto_atTop_nhds.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (b - a))
      (Iio δ) (by simpa using hδ) isOpen_Iio
    filter_upwards [prod_mem_prod (eventually_ge_atTop N) (eventually_ge_atTop N)] with ⟨m, n⟩
      ⟨hm, hn⟩
    dsimp only [Function.comp_apply] at hm hn ⊢; rw [sub_zero, map_sub_rev]
    have hosc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u - v| ≤ (b - a) / 2 ^ min m n →
        p.val (f u - f v) ≤ ε / (2 * (b - a)) := fun u hu v hv huv ↦ by
      have hlt_δ : (b - a) / 2 ^ min m n < δ := by
        have hN' : (b - a) * (1 / 2 : ℝ) ^ min m n < δ := hN (min m n) (le_min hm hn)
        rwa [one_div, inv_pow, ← div_eq_mul_inv] at hN'
      have hd : dist v u < δ := by simpa [Real.dist_eq, abs_sub_comm] using huv.trans_lt hlt_δ
      have hmem : p.val (f u - f v - 0) < ε / (2 * (b - a)) := @hδU v u hd ⟨hv, hu⟩
      rw [sub_zero] at hmem; exact le_of_lt hmem
    have hbound : p.val (riemannSum f a b m - riemannSum f a b n) ≤
        (b - a) * (ε / (2 * (b - a))) := by
      rcases le_total n m with hnm | hmn
      · exact riemannSum_sub_seminorm_le hab p.val hnm (by simpa [min_eq_right hnm] using hosc)
      · rw [map_sub_rev]
        exact riemannSum_sub_seminorm_le hab p.val hmn (by simpa [min_eq_left hmn] using hosc)
    exact hbound.trans_lt (by field_simp; linarith)

/-- Continuous linear functionals commute with `lcIntervalIntegral` over `[a, b]`. -/
theorem strongDual_lcIntervalIntegral {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (φ : StrongDual ℝ E) :
    φ (lcIntervalIntegral f a b) = ∫ s in a..b, φ (f s) :=
  tendsto_nhds_unique (((φ.continuous.tendsto _).comp (tendsto_riemannSum hab hf)).congr
    fun n ↦ by simp [riemannSum, _root_.map_smul, _root_.map_sum])
    (tendsto_riemannSum_real hab (φ.continuous.comp_continuousOn hf))

/-- The locally convex Riemann integral of a constant `c` on `[a, b]` is `(b - a) • c`. -/
theorem lcIntervalIntegral_const (c : E) {a b : ℝ} (hab : a ≤ b) :
    lcIntervalIntegral (fun _ ↦ c) a b = (b - a) • c :=
  eq_of_forall_strongDual_eq fun φ ↦ by
    rw [strongDual_lcIntervalIntegral hab continuousOn_const, intervalIntegral.integral_const,
      _root_.map_smul]

/-- Subtraction distributes over `lcIntervalIntegral` on `[a, b]`. -/
theorem lcIntervalIntegral_sub {f g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    lcIntervalIntegral (fun s ↦ f s - g s) a b =
      lcIntervalIntegral f a b - lcIntervalIntegral g a b :=
  eq_of_forall_strongDual_eq fun φ ↦ by
    rw [strongDual_lcIntervalIntegral (f := fun s ↦ f s - g s) hab (hf.sub hg), _root_.map_sub,
      strongDual_lcIntervalIntegral hab hf, strongDual_lcIntervalIntegral hab hg,
      ← intervalIntegral.integral_sub (f := fun s ↦ φ (f s)) (g := fun s ↦ φ (g s))
        ((φ.continuous.comp_continuousOn hf).mono (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
        ((φ.continuous.comp_continuousOn hg).mono (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable]
    simp only [_root_.map_sub]

/-- Additivity of `lcIntervalIntegral` over adjacent intervals `[a, b]` and `[b, c]`. -/
theorem lcIntervalIntegral_add_adjacent {f : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a c)) :
    lcIntervalIntegral f a b + lcIntervalIntegral f b c = lcIntervalIntegral f a c :=
  eq_of_forall_strongDual_eq fun φ ↦ by
    have hfab := hf.mono (Icc_subset_Icc_right hbc)
    have hfbc := hf.mono (Icc_subset_Icc_left hab)
    have hi₁ : IntervalIntegrable (fun s ↦ φ (f s)) MeasureTheory.volume a b :=
      (uIcc_of_le hab ▸ φ.continuous.comp_continuousOn hfab :
        ContinuousOn _ (uIcc a b)).intervalIntegrable
    have hi₂ : IntervalIntegrable (fun s ↦ φ (f s)) MeasureTheory.volume b c :=
      (uIcc_of_le hbc ▸ φ.continuous.comp_continuousOn hfbc :
        ContinuousOn _ (uIcc b c)).intervalIntegrable
    rw [_root_.map_add, strongDual_lcIntervalIntegral hab hfab,
      strongDual_lcIntervalIntegral hbc hfbc, strongDual_lcIntervalIntegral (hab.trans hbc) hf,
      intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]

/-- Translation invariance of `lcIntervalIntegral` under right shifts `s ↦ s + d`. -/
theorem lcIntervalIntegral_comp_add_right {f : ℝ → E} {a b d : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc (a + d) (b + d))) :
    lcIntervalIntegral (fun s ↦ f (s + d)) a b = lcIntervalIntegral f (a + d) (b + d) :=
  eq_of_forall_strongDual_eq fun φ ↦ by
    have hfd : ContinuousOn (fun s ↦ f (s + d)) (Icc a b) :=
      hf.comp (continuous_id.add continuous_const).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [strongDual_lcIntervalIntegral (f := fun s ↦ f (s + d)) hab hfd,
      strongDual_lcIntervalIntegral (by linarith) hf]
    exact intervalIntegral.integral_comp_add_right (fun s ↦ φ (f s)) d

/-- Fundamental theorem of calculus for `lcIntervalIntegral` using right derivatives on `(a, b)`.
-/
theorem lcIntervalIntegral_eq_sub_of_hasDeriv_right {F f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, Tendsto (fun h : ℝ ↦ h⁻¹ • (F (s + h) - F s)) (𝓝[>] 0) (𝓝 (f s))) :
    lcIntervalIntegral f a b = F b - F a :=
  eq_of_forall_strongDual_eq fun φ ↦ by
    rw [strongDual_lcIntervalIntegral hab hf, _root_.map_sub]
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (φ.continuous.comp_continuousOn hF) (fun s hs ↦ ?_)
      ((φ.continuous.comp_continuousOn hf).mono (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
    change HasDerivWithinAt (fun x' ↦ φ (F x')) (φ (f s)) (Ioi s) s
    rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self (by simp : s ∉ Ioi s)]
    have hcont_sub : Continuous (fun x' : ℝ ↦ x' - s) := continuous_id.sub continuous_const
    have hsh : Tendsto (fun x' : ℝ ↦ x' - s) (𝓝[>] s) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using hcont_sub.tendsto s |>.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x' hx' ↦ sub_pos.mpr hx')
    exact (((φ.continuous.tendsto _).comp (hderiv s hs)).comp hsh).congr fun x' ↦ by
      simp [slope_def_module, Function.comp_apply, _root_.map_smul, _root_.map_sub]

/-- Continuous real-seminorm integral inequality for `lcIntervalIntegral`. -/
theorem seminorm_lcIntervalIntegral_le_integral {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {q : Seminorm ℝ E} (hq : Continuous q) :
    q (lcIntervalIntegral f a b) ≤ ∫ s in a..b, q (f s) :=
  le_of_tendsto_of_tendsto ((hq.tendsto _).comp (tendsto_riemannSum hab hf))
    (tendsto_riemannSum_real hab (hq.comp_continuousOn hf)) (Eventually.of_forall fun n ↦ by
      dsimp only [Function.comp_apply, riemannSum]
      rw [map_smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity)), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (seminorm_sum_le q _ _) (by positivity))

/-- Uniform continuous real-seminorm bound on `lcIntervalIntegral` over `[a, b]`. -/
theorem seminorm_lcIntervalIntegral_le_real {f : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {q : Seminorm ℝ E} (hq : Continuous q)
    (hbound : ∀ s ∈ Icc a b, q (f s) ≤ M) : q (lcIntervalIntegral f a b) ≤ (b - a) * M := by
  have h1 := seminorm_lcIntervalIntegral_le_integral hab hf hq
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
    (f := fun s ↦ q (f s)) fun s hs ↦ by
      rw [uIoc_of_le hab] at hs; rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg q _)]
      exact hbound s ⟨hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at h2
  exact h1.trans ((le_abs_self _).trans h2)

/-- Right-derivative average limit `h⁻¹ • ∫ a..(a + h) f s → f a` as `h → 0⁺`. -/
theorem tendsto_inv_smul_lcIntervalIntegral {f : ℝ → E} {a : ℝ}
    (hcont : ∀ h > 0, ContinuousOn f (Icc a (a + h))) (hlim : Tendsto f (𝓝[≥] a) (𝓝 (f a))) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • lcIntervalIntegral f a (a + h)) (𝓝[>] 0) (𝓝 (f a)) := by
  have hws := PolynormableSpace.withSeminorms ℝ E
  refine (hws.tendsto_nhds _ (f a)).mpr fun q ε hε ↦ ?_
  obtain ⟨U, hU_open, haU, hU_sub⟩ :=
    mem_nhdsWithin.mp ((hws.tendsto_nhds f (f a)).mp hlim q (ε / 2) (half_pos hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open a haU
  filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨hh0, hhδ⟩
  have ha_le : a ≤ a + h := by linarith
  rw [show h⁻¹ • lcIntervalIntegral f a (a + h) - f a =
      h⁻¹ • lcIntervalIntegral (fun s ↦ f s - f a) a (a + h) by
    rw [lcIntervalIntegral_sub ha_le (hcont h hh0) continuousOn_const,
      lcIntervalIntegral_const (f a) ha_le, add_sub_cancel_left, smul_sub, inv_smul_smul₀ hh0.ne'],
    map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh0)]
  have hbnd : q.val (lcIntervalIntegral (fun s ↦ f s - f a) a (a + h)) ≤ (a + h - a) * (ε / 2) :=
    seminorm_lcIntervalIntegral_le_real ha_le ((hcont h hh0).sub continuousOn_const)
      q.property fun s hs ↦ (hU_sub ⟨hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2]), hs.1⟩).le
  rw [add_sub_cancel_left] at hbnd
  exact (mul_le_mul_of_nonneg_left hbnd (inv_pos.mpr hh0).le).trans_lt
    (by rw [inv_mul_cancel_left₀ hh0.ne']; exact half_lt_self hε)

end RiemannIntegral

section SemigroupGeneratorTheory

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [CompleteSpace E] [T2Space E]

/-- Continuous `𝕜`-linear operators commute with `lcIntervalIntegral` over `[a, b]`. -/
theorem clm_lcIntervalIntegral (L : E →L[𝕜] E) {f : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    L (lcIntervalIntegral f a b) = lcIntervalIntegral (fun s ↦ L (f s)) a b := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine eq_of_forall_strongDual_eq fun φ ↦ ?_
  let ψ : StrongDual ℝ E := φ.comp (L.restrictScalars ℝ)
  change ψ (lcIntervalIntegral f a b) = φ (lcIntervalIntegral (fun s ↦ L (f s)) a b)
  rw [strongDual_lcIntervalIntegral hab hf ψ,
    strongDual_lcIntervalIntegral (f := fun s ↦ L (f s)) hab (L.continuous.comp_continuousOn hf) φ]
  rfl

/-- Uniform continuous `𝕜`-seminorm bound on `lcIntervalIntegral` over `[a, b]`. -/
theorem seminorm_lcIntervalIntegral_le_const {f : ℝ → E} {a b : ℝ} (M : ℝ)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {q : Seminorm 𝕜 E}
    (hq : Continuous q) (hbound : ∀ s ∈ Icc a b, q (f s) ≤ M) :
    q (lcIntervalIntegral f a b) ≤ (b - a) * M := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  exact seminorm_lcIntervalIntegral_le_real (q := q.restrictScalars ℝ) hab hf hq hbound

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [CompleteSpace E] [T2Space E] in
private lemma orbit_continuous (S : LCSemigroup 𝕜 E) (x : E) :
    Continuous (fun s : ℝ ↦ S s.toNNReal x) :=
  (S.continuous_orbit x).comp continuous_real_toNNReal

private lemma integral_orbit_mem_lcGenerator_domain (S : LCSemigroup 𝕜 E) (x : E) {t : ℝ}
    (ht : 0 ≤ t) :
    ∃ h : lcIntervalIntegral (fun s ↦ S s.toNNReal x) 0 t ∈ S.lcGenerator.domain,
      S.lcGenerator ⟨lcIntervalIntegral (fun s ↦ S s.toNNReal x) 0 t, h⟩ =
        S t.toNNReal x - x := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  set f : ℝ → E := fun s ↦ S s.toNNReal x
  have hf_cont : Continuous f := orbit_continuous S x
  set z := lcIntervalIntegral f 0 t
  have hlim : Tendsto (fun h : ℝ ↦ h⁻¹ • (S h.toNNReal z - z)) (𝓝[>] 0)
      (𝓝 (S t.toNNReal x - x)) := by
    have heq : ∀ᶠ h : ℝ in 𝓝[>] 0, h⁻¹ • (S h.toNNReal z - z) =
        h⁻¹ • lcIntervalIntegral f t (t + h) - h⁻¹ • lcIntervalIntegral f 0 (0 + h) := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have h1 : S h.toNNReal z = lcIntervalIntegral f h (t + h) := by
        rw [clm_lcIntervalIntegral (S h.toNNReal) ht hf_cont.continuousOn]
        have hcongr : lcIntervalIntegral (fun s ↦ S h.toNNReal (f s)) 0 t =
            lcIntervalIntegral (fun s ↦ f (s + h)) 0 t :=
          eq_of_forall_strongDual_eq fun φ ↦ by
            rw [strongDual_lcIntervalIntegral (f := fun s ↦ S h.toNNReal (f s)) ht
                ((S h.toNNReal).continuous.comp hf_cont).continuousOn,
              strongDual_lcIntervalIntegral (f := fun s ↦ f (s + h)) ht
                (hf_cont.comp (continuous_id.add continuous_const)).continuousOn]
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le ht] at hs
            dsimp only [f]; rw [Real.toNNReal_add hs.1 hh.le, add_comm, S.map_add_apply]
        rw [hcongr, lcIntervalIntegral_comp_add_right ht hf_cont.continuousOn, zero_add]
      have h2 := lcIntervalIntegral_add_adjacent hh.le (le_add_of_nonneg_left ht)
        hf_cont.continuousOn
      have h3 := lcIntervalIntegral_add_adjacent ht (le_add_of_nonneg_right hh.le)
        hf_cont.continuousOn
      rw [h1, zero_add, ← smul_sub]; congr 1
      calc lcIntervalIntegral f h (t + h) - lcIntervalIntegral f 0 t
          = (lcIntervalIntegral f 0 h + lcIntervalIntegral f h (t + h)) -
            lcIntervalIntegral f 0 h - lcIntervalIntegral f 0 t := by abel
        _ = (lcIntervalIntegral f 0 t + lcIntervalIntegral f t (t + h)) -
            lcIntervalIntegral f 0 h - lcIntervalIntegral f 0 t := by rw [h2, ← h3]
        _ = lcIntervalIntegral f t (t + h) - lcIntervalIntegral f 0 h := by abel
    have ht1 := tendsto_inv_smul_lcIntervalIntegral (a := t) (fun _ _ ↦ hf_cont.continuousOn)
      (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have ht0 := tendsto_inv_smul_lcIntervalIntegral (a := 0) (fun _ _ ↦ hf_cont.continuousOn)
      (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [f] using (ht1.sub ht0).congr' (heq.mono fun _ h ↦ h.symm)
  exact ⟨⟨S t.toNNReal x - x, hlim⟩, (S.lcGenerator_eq_iff _ _).mpr hlim⟩

/-- The domain of `S.lcGenerator` is sequentially dense (hence dense) in any complete Hausdorff
locally convex space. -/
theorem LCSemigroup.dense_lcGenerator_domain (S : LCSemigroup 𝕜 E) :
    Dense (S.lcGenerator.domain : Set E) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine LinearPMap.IsSeqDenseDomain.dense_domain fun x ↦ ?_
  let u : ℕ → S.lcGenerator.domain := fun n ↦
    ⟨(((n : ℝ) + 1)⁻¹)⁻¹ • lcIntervalIntegral (fun s ↦ S s.toNNReal x) 0 (((n : ℝ) + 1)⁻¹), by
      rw [← algebraMap_smul 𝕜]
      exact S.lcGenerator.domain.smul_mem _
        (integral_orbit_mem_lcGenerator_domain S x (by positivity)).1⟩
  refine ⟨u, ?_⟩
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun n : ℕ ↦ show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity)
  have hf := orbit_continuous S x
  have hlim := (tendsto_inv_smul_lcIntervalIntegral (a := 0) (fun _ _ ↦ hf.continuousOn)
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).comp hinv
  rw [show S (0 : ℝ).toNNReal x = x by simp] at hlim
  exact hlim.congr fun n ↦ by dsimp only [u, Function.comp_apply]; rw [zero_add]

private lemma sub_eq_lcIntervalIntegral_lcGenerator (S : LCSemigroup 𝕜 E)
    (x : S.lcGenerator.domain) (t : ℝ≥0) :
    S t (x : E) - (x : E) = lcIntervalIntegral (fun s ↦ S s.toNNReal (S.lcGenerator x)) 0 t := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) t, Tendsto
      (fun h : ℝ ↦ h⁻¹ • (S (s + h).toNNReal (x : E) - S s.toNNReal (x : E))) (𝓝[>] 0)
      (𝓝 (S s.toNNReal (S.lcGenerator x))) := fun s hs ↦ by
    obtain ⟨hdom, hgen⟩ := map_mem_lcGenerator_domain S s.toNNReal x
    refine (hgen ▸ S.tendsto_lcGenerator ⟨S s.toNNReal (x : E), hdom⟩).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [Real.toNNReal_add hs.1.le hh.le, add_comm, S.map_add_apply]
  simpa using (lcIntervalIntegral_eq_sub_of_hasDeriv_right t.val_nonneg
    (orbit_continuous S (x : E)).continuousOn
    (orbit_continuous S (S.lcGenerator x)).continuousOn hderiv).symm

/-- For a locally equicontinuous semigroup on a complete Hausdorff locally convex space, the
infinitesimal generator `S.lcGenerator` is a closed linear operator. -/
theorem LCSemigroup.isClosed_lcGenerator {S : LCSemigroup 𝕜 E} (hS : S.IsLocallyEquicontinuous) :
    S.lcGenerator.IsClosed := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  rw [LinearPMap.isClosed_iff_forall_filter_tendsto]; intro l _ x y hx hy
  have hws := withSeminorms_continuous_𝕜 (𝕜 := 𝕜) (E := E)
  have heq : ∀ h : ℝ, 0 < h → S h.toNNReal x - x =
      lcIntervalIntegral (fun s ↦ S s.toNNReal y) 0 h := fun h hh ↦ by
    have h1 : Tendsto (fun v : S.lcGenerator.domain ↦ S h.toNNReal (v : E) - (v : E)) l
        (𝓝 (S h.toNNReal x - x)) := (((S h.toNNReal).continuous.tendsto x).comp hx).sub hx
    have h2 : Tendsto (fun v : S.lcGenerator.domain ↦
        lcIntervalIntegral (fun s ↦ S s.toNNReal (S.lcGenerator v)) 0 h) l
        (𝓝 (lcIntervalIntegral (fun s ↦ S s.toNNReal y) 0 h)) := by
      refine (hws.tendsto_nhds _ _).mpr fun q ε hε ↦ ?_
      obtain ⟨p, hp, hbnd⟩ := hS h.toNNReal q.val q.property
      filter_upwards [(hws.tendsto_nhds _ y).mp hy ⟨p, hp⟩ (ε / (2 * h)) (by positivity)] with v hv
      rw [← lcIntervalIntegral_sub hh.le (orbit_continuous S (S.lcGenerator v)).continuousOn
        (orbit_continuous S y).continuousOn, show lcIntervalIntegral
          (fun s ↦ S s.toNNReal (S.lcGenerator v) - S s.toNNReal y) 0 h =
          lcIntervalIntegral (fun s ↦ S s.toNNReal (S.lcGenerator v - y)) 0 h from
        eq_of_forall_strongDual_eq fun φ ↦ by simp only [_root_.map_sub]]
      have hle := seminorm_lcIntervalIntegral_le_const (ε / (2 * h)) hh.le
        (orbit_continuous S (S.lcGenerator v - y)).continuousOn q.property fun s hs ↦
          (hbnd ⟨s.toNNReal, ⟨by positivity, Real.toNNReal_le_toNNReal hs.2⟩⟩ _).trans hv.le
      refine hle.trans_lt ?_
      rw [sub_zero, show h * (ε / (2 * h)) = ε / 2 by field_simp]; exact half_lt_self hε
    exact tendsto_nhds_unique h1 (h2.congr fun v ↦ by
      have hv_eq := sub_eq_lcIntervalIntegral_lcGenerator S v h.toNNReal
      rw [Real.coe_toNNReal h hh.le] at hv_eq; exact hv_eq.symm)
  have hf := orbit_continuous S y
  have hlim : Tendsto (fun h : ℝ ↦ h⁻¹ • (S h.toNNReal x - x)) (𝓝[>] 0) (𝓝 y) := by
    have ht := tendsto_inv_smul_lcIntervalIntegral (a := 0) (fun _ _ ↦ hf.continuousOn)
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [show S (0 : ℝ).toNNReal y = y by simp] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); rw [zero_add, heq h hh]
  exact ⟨⟨y, hlim⟩, (S.lcGenerator_eq_iff _ _).mpr hlim⟩

omit [CompleteSpace E] [T2Space E] in
private lemma continuousOn_apply_sub_time {U : LCSemigroup 𝕜 E}
    (hU : U.IsLocallyEquicontinuous) {φ : ℝ → E} (t : ℝ≥0) (hφ : ContinuousOn φ (Icc 0 t)) :
    ContinuousOn (fun s : ℝ ↦ U ((t : ℝ) - s).toNNReal (φ s)) (Icc 0 t) := by
  have hws := withSeminorms_continuous_𝕜 (𝕜 := 𝕜) (E := E)
  intro s₀ hs₀; rw [ContinuousWithinAt, hws.tendsto_nhds]
  intro q ε hε; obtain ⟨p, hp, hbnd⟩ := hU t q.val q.property
  have hU_cont : Continuous (fun s : ℝ ↦ U ((t : ℝ) - s).toNNReal (φ s₀)) :=
    (U.continuous_orbit (φ s₀)).comp
      (continuous_real_toNNReal.comp (continuous_const.sub continuous_id))
  filter_upwards [(hws.tendsto_nhds _ _).mp (hφ s₀ hs₀) ⟨p, hp⟩ (ε / 2) (half_pos hε),
    ((hws.tendsto_nhds _ _).mp (hU_cont.tendsto s₀) q (ε / 2) (half_pos hε)).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs1 hs2 hs_mem
  rw [show U ((t : ℝ) - s).toNNReal (φ s) - U ((t : ℝ) - s₀).toNNReal (φ s₀) =
      U ((t : ℝ) - s).toNNReal (φ s - φ s₀) +
        (U ((t : ℝ) - s).toNNReal (φ s₀) - U ((t : ℝ) - s₀).toNNReal (φ s₀)) by
    rw [_root_.map_sub]; abel]
  have hmem : ((t : ℝ) - s).toNNReal ∈ Icc (0 : ℝ≥0) t := ⟨by positivity, by
    simpa using Real.toNNReal_le_toNNReal (sub_le_self (t : ℝ) hs_mem.1)⟩
  exact (map_add_le_add q.val _ _).trans_lt
    ((add_lt_add ((hbnd ⟨_, hmem⟩ _).trans_lt hs1) hs2).trans_eq (add_halves ε))

private lemma duhamel_sub {U V : LCSemigroup 𝕜 E}
    (hU : U.IsLocallyEquicontinuous) (x : V.lcGenerator.domain)
    (hVU : ∀ s : ℝ≥0, V s (x : E) ∈ U.lcGenerator.domain)
    (hcont_gen : Continuous (fun s : ℝ≥0 ↦ U.lcGenerator ⟨V s (x : E), hVU s⟩)) (t : ℝ≥0) :
    V t (x : E) - U t (x : E) = lcIntervalIntegral (fun s : ℝ ↦
      U ((t : ℝ) - s).toNNReal (V s.toNNReal (V.lcGenerator x) -
        U.lcGenerator ⟨V s.toNNReal (x : E), hVU s.toNNReal⟩)) 0 t := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have hws := withSeminorms_continuous_𝕜 (𝕜 := 𝕜) (E := E)
  set g : ℝ → E := fun s ↦ U ((t : ℝ) - s).toNNReal (V s.toNNReal (x : E))
  set w : ℝ → E := fun s ↦ V s.toNNReal (V.lcGenerator x) -
    U.lcGenerator ⟨V s.toNNReal (x : E), hVU s.toNNReal⟩
  have hg_cont := continuousOn_apply_sub_time hU t (orbit_continuous V (x : E)).continuousOn
  have hw_cont : Continuous w :=
    (orbit_continuous V (V.lcGenerator x)).sub (hcont_gen.comp continuous_real_toNNReal)
  have hf_cont := continuousOn_apply_sub_time hU t hw_cont.continuousOn
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) t, Tendsto (fun h : ℝ ↦ h⁻¹ • (g (s + h) - g s)) (𝓝[>] 0)
      (𝓝 (U ((t : ℝ) - s).toNNReal (w s))) := fun s hs ↦ by
    obtain ⟨hVs_dom, hVs_eq⟩ := map_mem_lcGenerator_domain V s.toNNReal x
    let inner : ℝ → E := fun h ↦
      h⁻¹ • (V h.toNNReal (V s.toNNReal (x : E)) - V s.toNNReal (x : E)) -
        h⁻¹ • (U h.toNNReal (V s.toNNReal (x : E)) - V s.toNNReal (x : E))
    have hinner : Tendsto inner (𝓝[>] 0) (𝓝 (w s)) :=
      (hVs_eq ▸ V.tendsto_lcGenerator ⟨V s.toNNReal (x : E), hVs_dom⟩).sub
        (U.tendsto_lcGenerator ⟨V s.toNNReal (x : E), hVU s.toNNReal⟩)
    have hU_ws : Tendsto (fun h : ℝ ↦ U ((t : ℝ) - (s + h)).toNNReal (w s)) (𝓝[>] 0)
        (𝓝 (U ((t : ℝ) - s).toNNReal (w s))) := by
      have hc : Continuous (fun h : ℝ ↦ U ((t : ℝ) - (s + h)).toNNReal (w s)) :=
        (U.continuous_orbit (w s)).comp (continuous_real_toNNReal.comp
          (continuous_const.sub (continuous_const.add continuous_id)))
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    rw [hws.tendsto_nhds]; intro q ε hε; obtain ⟨p, hp, hbnd⟩ := hU t q.val q.property
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2),
      (hws.tendsto_nhds _ _).mp hinner ⟨p, hp⟩ (ε / 2) (half_pos hε),
      (hws.tendsto_nhds _ _).mp hU_ws q (ε / 2) (half_pos hε)] with h ⟨hh0, hht⟩ h1 h2
    have hsub_id : h⁻¹ • (g (s + h) - g s) = U ((t : ℝ) - (s + h)).toNNReal (inner h) := by
      have ht_add : ((t : ℝ) - s).toNNReal = ((t : ℝ) - (s + h)).toNNReal + h.toNNReal := by
        rw [show (t : ℝ) - s = ((t : ℝ) - (s + h)) + h by ring,
          Real.toNNReal_add (by linarith) hh0.le]
      let L : E →L[ℝ] E := (U ((t : ℝ) - (s + h)).toNNReal).restrictScalars ℝ
      have hg1 : g (s + h) = L (V h.toNNReal (V s.toNNReal (x : E))) := by
        dsimp only [g, L]
        rw [Real.toNNReal_add hs.1.le hh0.le, add_comm s.toNNReal, V.map_add_apply]; rfl
      have hg2 : g s = L (U h.toNNReal (V s.toNNReal (x : E))) := by
        dsimp only [g, L]; rw [ht_add, U.map_add_apply]; rfl
      change h⁻¹ • (g (s + h) - g s) = L (inner h)
      rw [hg1, hg2, ← L.map_sub, ← L.map_smul]; congr 1
      dsimp only [inner]; rw [← smul_sub]; congr 1; abel
    have hmem : ((t : ℝ) - (s + h)).toNNReal ∈ Icc (0 : ℝ≥0) t := ⟨by positivity, by
      simpa using Real.toNNReal_le_toNNReal (sub_le_self (t : ℝ) (by linarith [hs.1]))⟩
    rw [hsub_id, show ∀ (z₁ z₂ : E) (r₁ r₂ : ℝ≥0),
        U r₁ z₁ - U r₂ z₂ = U r₁ (z₁ - z₂) + (U r₁ z₂ - U r₂ z₂) from
      fun _ _ _ _ ↦ by rw [_root_.map_sub]; abel]
    exact (map_add_le_add q.val _ _).trans_lt
      ((add_lt_add ((hbnd ⟨_, hmem⟩ _).trans_lt h1) h2).trans_eq (add_halves ε))
  have hftc := lcIntervalIntegral_eq_sub_of_hasDeriv_right t.coe_nonneg hg_cont hf_cont hderiv
  simp only [sub_self, Real.toNNReal_zero, U.map_zero_apply, Real.toNNReal_coe, sub_zero,
    V.map_zero_apply] at hftc
  exact hftc.symm

/-- **Uniqueness of locally equicontinuous semigroups**: two locally equicontinuous semigroups on a
complete Hausdorff locally convex space with equal infinitesimal generators coincide. -/
theorem LCSemigroup.eq_of_lcGenerator_eq {U V : LCSemigroup 𝕜 E} (hU : U.IsLocallyEquicontinuous)
    (hgen : U.lcGenerator = V.lcGenerator) : U = V := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  ext t z
  refine congrFun (Continuous.ext_on V.dense_lcGenerator_domain (U t).continuous (V t).continuous
    fun x hx ↦ ?_) z
  let x₀ : V.lcGenerator.domain := ⟨x, hx⟩
  have hVU : ∀ s : ℝ≥0, V s (x₀ : E) ∈ U.lcGenerator.domain := fun s ↦ by
    rw [hgen]; exact (map_mem_lcGenerator_domain V s x₀).1
  have hval : ∀ s : ℝ≥0, U.lcGenerator ⟨V s (x₀ : E), hVU s⟩ = V s (V.lcGenerator x₀) := fun s ↦ by
    obtain ⟨hVs_dom, hVs_eq⟩ := map_mem_lcGenerator_domain V s x₀
    have hmem : ((V s (x₀ : E)), V.lcGenerator ⟨V s (x₀ : E), hVs_dom⟩) ∈ U.lcGenerator.graph := by
      rw [hgen]; exact V.lcGenerator.mem_graph ⟨V s (x₀ : E), hVs_dom⟩
    obtain ⟨v, hv₁, hv₂⟩ := U.lcGenerator.mem_graph_iff.mp hmem
    dsimp only at hv₁ hv₂
    have hv_eq : v = ⟨V s (x₀ : E), hVU s⟩ := Subtype.ext hv₁
    rw [← hv_eq, hv₂, hVs_eq]
  have hduh := duhamel_sub hU x₀ hVU
    ((V.continuous_orbit (V.lcGenerator x₀)).congr fun s ↦ (hval s).symm) t
  have hzero : lcIntervalIntegral (fun s : ℝ ↦
      U ((t : ℝ) - s).toNNReal (V s.toNNReal (V.lcGenerator x₀) -
        U.lcGenerator ⟨V s.toNNReal (x₀ : E), hVU s.toNNReal⟩)) 0 t = 0 := by
    simp only [hval, sub_self, _root_.map_zero]
    simpa using lcIntervalIntegral_const (E := E) (0 : E) t.val_nonneg
  exact (sub_eq_zero.mp (hduh.trans hzero)).symm

end SemigroupGeneratorTheory

end LocallyConvex
