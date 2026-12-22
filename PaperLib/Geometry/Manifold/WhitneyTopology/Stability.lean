module

public import PaperLib.Geometry.Manifold.WhitneyTopology.Basic
public import PaperLib.Geometry.Manifold.WhitneyTopology.CriticalPoint

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Topological and Smooth Equivalence and Stability of Smooth Maps

This module defines $C^0$-equivalence (`Manifold.AreTopologicallyEquivalent`), $C^r$-equivalence
(`Manifold.AreSmoothlyEquivalent`), $C^0$-stability (`Manifold.IsTopologicallyStable`), and
$C^\infty$-stability (`Manifold.IsSmoothlyStable`) of smooth maps in the strong Whitney
$C^\infty$-topology from `PaperLib.Geometry.Manifold.WhitneyTopology.Basic`, together with
invariance of topological/differential critical fiber multiplicity from
`PaperLib.Geometry.Manifold.WhitneyTopology.CriticalPoint`, basic open and proper-map
characterizations, unconditional base cases, and concrete nontrivial witnesses on `ℝ → ℝ`.

## Main declarations

- `Manifold.AreTopologicallyEquivalent`, `Manifold.areTopologicallyEquivalent_def`,
  `Manifold.areTopologicallyEquivalent_iff`, `Manifold.AreTopologicallyEquivalent.refl`,
  `Manifold.AreTopologicallyEquivalent.symm`, `Manifold.AreTopologicallyEquivalent.trans`,
  `Manifold.AreTopologicallyEquivalent.hasDistinctTopCriticalFiber_iff`,
  `Manifold.AreTopologicallyEquivalent.isProperMap_iff`,
  `Manifold.AreTopologicallyEquivalent.const_iff`.
- `Manifold.AreSmoothlyEquivalent`, `Manifold.areSmoothlyEquivalent_def`,
  `Manifold.areSmoothlyEquivalent_iff`, `Manifold.AreSmoothlyEquivalent.refl`,
  `Manifold.AreSmoothlyEquivalent.symm`, `Manifold.AreSmoothlyEquivalent.trans`,
  `Manifold.AreSmoothlyEquivalent.of_le`,
  `Manifold.AreSmoothlyEquivalent.areTopologicallyEquivalent`,
  `Manifold.AreSmoothlyEquivalent.hasDistinctCriticalFiber_iff`.
- `Manifold.IsTopologicallyStable`, `Manifold.isTopologicallyStable_def`,
  `Manifold.isTopologicallyStable_iff_exists_jetBasicOpen`,
  `Manifold.isTopologicallyStable_properSmoothMap_iff`.
- `Manifold.IsSmoothlyStable`, `Manifold.isSmoothlyStable_def`,
  `Manifold.IsSmoothlyStable.isTopologicallyStable`,
  `Manifold.isSmoothlyStable_iff_exists_jetBasicOpen`,
  `Manifold.isSmoothlyStable_properSmoothMap_iff`.
- Base cases: `Manifold.isSmoothlyStable_of_isEmpty_source`,
  `Manifold.isTopologicallyStable_of_isEmpty_source`,
  `Manifold.isSmoothlyStable_of_discreteTopology_target`,
  `Manifold.isTopologicallyStable_of_discreteTopology_target`,
  `Manifold.isSmoothlyStable_of_finrank_target_eq_zero`,
  `Manifold.isTopologicallyStable_of_finrank_target_eq_zero`.
- Concrete witnesses on `ℝ → ℝ`: `Manifold.isSmoothlyStable_id_real`,
  `Manifold.isTopologicallyStable_id_real`, `Manifold.not_isTopologicallyStable_zero_real`,
  `Manifold.not_isSmoothlyStable_zero_real`.

## References

* Shunsuke Ichiki, *Non-density of $C^0$-stable mappings on non-compact manifolds*,
  arXiv:2301.01553 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Topological ($C^0$) equivalence -/

section TopologicalEquivalence

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Two maps `f g : M → N` between topological spaces are *topologically equivalent*
($C^0$-equivalent) if there exist homeomorphisms `Φ : M ≃ₜ M` and `Ψ : N ≃ₜ N` such that
`g = Ψ ∘ f ∘ Φ.symm`. -/
def AreTopologicallyEquivalent (f g : M → N) : Prop :=
  ∃ (Φ : M ≃ₜ M) (Ψ : N ≃ₜ N), g = Ψ ∘ f ∘ Φ.symm

/-- Defining formula for `Manifold.AreTopologicallyEquivalent`. -/
theorem areTopologicallyEquivalent_def (f g : M → N) :
    AreTopologicallyEquivalent f g ↔
      ∃ (Φ : M ≃ₜ M) (Ψ : N ≃ₜ N), g = Ψ ∘ f ∘ Φ.symm :=
  Iff.rfl

/-- Commutative-square characterization of `Manifold.AreTopologicallyEquivalent`: `g` is
topologically equivalent to `f` if and only if `g ∘ Φ = Ψ ∘ f` for some homeomorphisms
`Φ : M ≃ₜ M` and `Ψ : N ≃ₜ N`. -/
theorem areTopologicallyEquivalent_iff {f g : M → N} :
    AreTopologicallyEquivalent f g ↔
      ∃ (Φ : M ≃ₜ M) (Ψ : N ≃ₜ N), g ∘ Φ = Ψ ∘ f := by
  constructor
  · rintro ⟨Φ, Ψ, rfl⟩
    refine ⟨Φ, Ψ, ?_⟩
    ext x
    simp
  · rintro ⟨Φ, Ψ, h⟩
    refine ⟨Φ, Ψ, ?_⟩
    ext x
    simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using
      congrFun h (Φ.symm x)

/-- Topological equivalence is reflexive. -/
@[refl, simp]
theorem AreTopologicallyEquivalent.refl (f : M → N) : AreTopologicallyEquivalent f f :=
  ⟨Homeomorph.refl M, Homeomorph.refl N, rfl⟩

/-- Topological equivalence is symmetric. -/
@[symm]
theorem AreTopologicallyEquivalent.symm {f g : M → N}
    (h : AreTopologicallyEquivalent f g) : AreTopologicallyEquivalent g f := by
  obtain ⟨Φ, Ψ, rfl⟩ := h
  refine ⟨Φ.symm, Ψ.symm, ?_⟩
  ext x
  simp

/-- Topological equivalence is transitive. -/
@[trans]
theorem AreTopologicallyEquivalent.trans {f g h : M → N}
    (h₁ : AreTopologicallyEquivalent f g) (h₂ : AreTopologicallyEquivalent g h) :
    AreTopologicallyEquivalent f h := by
  obtain ⟨Φ₁, Ψ₁, rfl⟩ := h₁
  obtain ⟨Φ₂, Ψ₂, rfl⟩ := h₂
  refine ⟨Φ₁.trans Φ₂, Ψ₁.trans Ψ₂, ?_⟩
  ext x
  simp

/-- Topologically equivalent maps have the same topologically critical fiber multiplicities. -/
theorem AreTopologicallyEquivalent.hasDistinctTopCriticalFiber_iff {f g : M → N}
    (h : AreTopologicallyEquivalent f g) (d : ℕ) :
    HasDistinctTopCriticalFiber f d ↔ HasDistinctTopCriticalFiber g d := by
  obtain ⟨Φ, Ψ, rfl⟩ := h
  exact (hasDistinctTopCriticalFiber_conj_homeomorph_iff Φ Ψ f d).symm

/-- Topological equivalence preserves and reflects properness. -/
theorem AreTopologicallyEquivalent.isProperMap_iff {f g : M → N}
    (h : AreTopologicallyEquivalent f g) : IsProperMap f ↔ IsProperMap g := by
  obtain ⟨Φ, Ψ, rfl⟩ := h
  constructor
  · intro hf
    exact Ψ.isProperMap.comp (hf.comp Φ.symm.isProperMap)
  · intro hg
    have hcomp : Ψ.symm ∘ (Ψ ∘ f ∘ Φ.symm) ∘ Φ = f := by
      ext x
      simp
    rw [← hcomp]
    exact Ψ.symm.isProperMap.comp (hg.comp Φ.isProperMap)

/-- Topological equivalence preserves and reflects constancy. -/
theorem AreTopologicallyEquivalent.const_iff {f g : M → N}
    (h : AreTopologicallyEquivalent f g) :
    (∀ x y : M, f x = f y) ↔ (∀ x y : M, g x = g y) := by
  obtain ⟨Φ, Ψ, rfl⟩ := h
  constructor
  · intro hf x y
    exact congrArg Ψ (hf (Φ.symm x) (Φ.symm y))
  · intro hg x y
    have hxy := hg (Φ x) (Φ y)
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply] at hxy
    exact Ψ.injective hxy

end TopologicalEquivalence

/-! ### Smooth ($C^r$) equivalence -/

section SmoothEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- Two maps `f g : M → N` between manifolds modeled on `I` and `J` are *$C^r$-equivalent*
(smoothly equivalent when `r = ∞`) if there exist $C^r$ diffeomorphisms `Φ : M ≃ₘ^r⟮I, I⟯ M` and
`Ψ : N ≃ₘ^r⟮J, J⟯ N` such that `g = Ψ ∘ f ∘ Φ.symm`. -/
def AreSmoothlyEquivalent (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (r : ℕ∞ω) (f g : M → N) : Prop :=
  ∃ (Φ : M ≃ₘ^r⟮I, I⟯ M) (Ψ : N ≃ₘ^r⟮J, J⟯ N), g = Ψ ∘ f ∘ Φ.symm

/-- Defining formula for `Manifold.AreSmoothlyEquivalent`. -/
theorem areSmoothlyEquivalent_def (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (r : ℕ∞ω) (f g : M → N) :
    AreSmoothlyEquivalent I J r f g ↔
      ∃ (Φ : M ≃ₘ^r⟮I, I⟯ M) (Ψ : N ≃ₘ^r⟮J, J⟯ N), g = Ψ ∘ f ∘ Φ.symm :=
  Iff.rfl

/-- Commutative-square characterization of `Manifold.AreSmoothlyEquivalent`: `g` is
$C^r$-equivalent to `f` if and only if `g ∘ Φ = Ψ ∘ f` for some $C^r$ diffeomorphisms
`Φ : M ≃ₘ^r⟮I, I⟯ M` and `Ψ : N ≃ₘ^r⟮J, J⟯ N`. -/
theorem areSmoothlyEquivalent_iff {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {r : ℕ∞ω} {f g : M → N} :
    AreSmoothlyEquivalent I J r f g ↔
      ∃ (Φ : M ≃ₘ^r⟮I, I⟯ M) (Ψ : N ≃ₘ^r⟮J, J⟯ N), g ∘ Φ = Ψ ∘ f := by
  constructor
  · rintro ⟨Φ, Ψ, rfl⟩
    refine ⟨Φ, Ψ, ?_⟩
    ext x
    simp
  · rintro ⟨Φ, Ψ, h⟩
    refine ⟨Φ, Ψ, ?_⟩
    ext x
    simpa only [Function.comp_apply, Diffeomorph.apply_symm_apply] using
      congrFun h (Φ.symm x)

/-- $C^r$-equivalence is reflexive. -/
@[refl, simp]
theorem AreSmoothlyEquivalent.refl (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (r : ℕ∞ω) (f : M → N) : AreSmoothlyEquivalent I J r f f :=
  ⟨Diffeomorph.refl I M r, Diffeomorph.refl J N r, rfl⟩

/-- $C^r$-equivalence is symmetric. -/
@[symm]
theorem AreSmoothlyEquivalent.symm {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {r : ℕ∞ω} {f g : M → N} (h : AreSmoothlyEquivalent I J r f g) :
    AreSmoothlyEquivalent I J r g f := by
  obtain ⟨Φ, Ψ, rfl⟩ := h
  refine ⟨Φ.symm, Ψ.symm, ?_⟩
  ext x
  simp

/-- $C^r$-equivalence is transitive. -/
@[trans]
theorem AreSmoothlyEquivalent.trans {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {r : ℕ∞ω} {f g h : M → N} (h₁ : AreSmoothlyEquivalent I J r f g)
    (h₂ : AreSmoothlyEquivalent I J r g h) : AreSmoothlyEquivalent I J r f h := by
  obtain ⟨Φ₁, Ψ₁, rfl⟩ := h₁
  obtain ⟨Φ₂, Ψ₂, rfl⟩ := h₂
  refine ⟨Φ₁.trans Φ₂, Ψ₁.trans Ψ₂, ?_⟩
  ext x
  simp

/-- Downward monotonicity of `Manifold.AreSmoothlyEquivalent` in the regularity exponent:
$C^r$-equivalence implies $C^s$-equivalence whenever `s ≤ r`. -/
theorem AreSmoothlyEquivalent.of_le {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {r s : ℕ∞ω} {f g : M → N} (h : AreSmoothlyEquivalent I J r f g) (hsr : s ≤ r) :
    AreSmoothlyEquivalent I J s f g := by
  obtain ⟨Φ, Ψ, rfl⟩ := h
  refine ⟨⟨Φ.toEquiv, Φ.contMDiff_toFun.of_le hsr, Φ.contMDiff_invFun.of_le hsr⟩,
    ⟨Ψ.toEquiv, Ψ.contMDiff_toFun.of_le hsr, Ψ.contMDiff_invFun.of_le hsr⟩, rfl⟩

/-- Every $C^r$-equivalence induces a topological ($C^0$) equivalence. -/
theorem AreSmoothlyEquivalent.areTopologicallyEquivalent {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F G} {r : ℕ∞ω} {f g : M → N}
    (h : AreSmoothlyEquivalent I J r f g) : AreTopologicallyEquivalent f g := by
  obtain ⟨Φ, Ψ, rfl⟩ := h
  exact ⟨Φ.toHomeomorph, Ψ.toHomeomorph, rfl⟩

/-- $C^r$-equivalent maps (`r ≠ 0`) have the same differential critical fiber multiplicities. -/
theorem AreSmoothlyEquivalent.hasDistinctCriticalFiber_iff {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F G} {r : ℕ∞ω} {f g : M → N}
    (h : AreSmoothlyEquivalent I J r f g) (hr : r ≠ 0) (d : ℕ) :
    HasDistinctCriticalFiber I J f d ↔ HasDistinctCriticalFiber I J g d := by
  obtain ⟨Φ, Ψ, rfl⟩ := h
  exact (hasDistinctCriticalFiber_conj_diffeomorph_iff Φ Ψ hr f d).symm

end SmoothEquivalence

/-! ### Topological and smooth stability in the strong Whitney $C^\infty$-topology -/

section Stability

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]

variable (IM IN) in
/-- A smooth map `f : C^∞⟮IM, M; IN, N⟯` is *topologically stable* ($C^0$-stable) in the strong
Whitney $C^\infty$-topology if there is a Whitney-$C^\infty$ open neighborhood `U` of `f` such that
every `g ∈ U` is topologically equivalent to `f`. -/
def IsTopologicallyStable (f : C^∞⟮IM, M; IN, N⟯) : Prop :=
  let _ := whitneyCInfTopology (IM := IM) (IN := IN) (M := M) (N := N)
  ∃ U : Set C^∞⟮IM, M; IN, N⟯,
    IsOpen U ∧ f ∈ U ∧ ∀ g ∈ U, AreTopologicallyEquivalent (f : M → N) g

variable (IM IN) in
/-- Defining formula for `Manifold.IsTopologicallyStable`. -/
theorem isTopologicallyStable_def (f : C^∞⟮IM, M; IN, N⟯) :
    IsTopologicallyStable IM IN f ↔
      let _ := whitneyCInfTopology (IM := IM) (IN := IN) (M := M) (N := N)
      ∃ U : Set C^∞⟮IM, M; IN, N⟯,
        IsOpen U ∧ f ∈ U ∧ ∀ g ∈ U, AreTopologicallyEquivalent (f : M → N) g :=
  Iff.rfl

variable (IM IN) in
/-- A smooth map `f : C^∞⟮IM, M; IN, N⟯` is *smoothly stable* ($C^\infty$-stable) in the strong
Whitney $C^\infty$-topology if there is a Whitney-$C^\infty$ open neighborhood `U` of `f` such that
every `g ∈ U` is $C^\infty$-equivalent to `f`. -/
def IsSmoothlyStable (f : C^∞⟮IM, M; IN, N⟯) : Prop :=
  let _ := whitneyCInfTopology (IM := IM) (IN := IN) (M := M) (N := N)
  ∃ U : Set C^∞⟮IM, M; IN, N⟯,
    IsOpen U ∧ f ∈ U ∧ ∀ g ∈ U, AreSmoothlyEquivalent IM IN ∞ (f : M → N) g

variable (IM IN) in
/-- Defining formula for `Manifold.IsSmoothlyStable`. -/
theorem isSmoothlyStable_def (f : C^∞⟮IM, M; IN, N⟯) :
    IsSmoothlyStable IM IN f ↔
      let _ := whitneyCInfTopology (IM := IM) (IN := IN) (M := M) (N := N)
      ∃ U : Set C^∞⟮IM, M; IN, N⟯,
        IsOpen U ∧ f ∈ U ∧ ∀ g ∈ U, AreSmoothlyEquivalent IM IN ∞ (f : M → N) g :=
  Iff.rfl

/-- Every smoothly stable map is topologically stable. -/
theorem IsSmoothlyStable.isTopologicallyStable {f : C^∞⟮IM, M; IN, N⟯}
    (hf : IsSmoothlyStable IM IN f) : IsTopologicallyStable IM IN f := by
  obtain ⟨U, hU, hfU, hU_eq⟩ := hf
  exact ⟨U, hU, hfU, fun g hg ↦ (hU_eq g hg).areTopologicallyEquivalent⟩

end Defs

section StabilityAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]

attribute [local instance] whitneyCInfTopology

private theorem exists_open_nhds_forall_iff_exists_jetBasicOpen
    (P : C^∞⟮IM, M; IN, N⟯ → Prop) (f : C^∞⟮IM, M; IN, N⟯) :
    (∃ U : Set C^∞⟮IM, M; IN, N⟯, IsOpen U ∧ f ∈ U ∧ ∀ g ∈ U, P g) ↔
      ∃ (k : ℕ) (O : Set (JetSpace IM IN M N k)),
        IsOpen O ∧ f ∈ jetBasicOpen IM IN k O ∧ ∀ g ∈ jetBasicOpen IM IN k O, P g := by
  constructor
  · rintro ⟨U, hU, hfU, hP⟩
    obtain ⟨k, O, hO, hfO, hsub⟩ := mem_nhds_whitneyCInf_iff.mp (hU.mem_nhds hfU)
    exact ⟨k, O, hO, hfO, fun g hg ↦ hP g (hsub hg)⟩
  · rintro ⟨k, O, hO, hfO, hP⟩
    exact ⟨jetBasicOpen IM IN k O, isOpen_jetBasicOpen hO, hfO, hP⟩

private theorem exists_open_nhds_properSmoothMap_iff [SigmaCompactSpace N]
    (P : C^∞⟮IM, M; IN, N⟯ → Prop) (f : ProperSmoothMap IM IN M N) :
    (∃ U : Set C^∞⟮IM, M; IN, N⟯, IsOpen U ∧ f.val ∈ U ∧ ∀ g ∈ U, P g) ↔
      ∃ U : Set (ProperSmoothMap IM IN M N), IsOpen U ∧ f ∈ U ∧ ∀ g ∈ U, P g.val := by
  constructor
  · rintro ⟨U, hU, hfU, hP⟩
    exact ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtypeVal, hfU, fun g hg ↦ hP g.val hg⟩
  · rintro ⟨U, hU, hfU, hP⟩
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
    refine ⟨W ∩ { g : C^∞⟮IM, M; IN, N⟯ | IsProperMap g },
      hW.inter isOpen_setOf_isProperMap, ⟨hfU, f.property⟩, fun g ⟨hgW, hg_prop⟩ ↦ ?_⟩
    exact hP ⟨g, hg_prop⟩ hgW

/-- Basis characterization of `Manifold.IsTopologicallyStable`: `f` is topologically stable
if and only if some basic jet open set `jetBasicOpen IM IN k O` containing `f` consists solely of
maps topologically equivalent to `f`. -/
theorem isTopologicallyStable_iff_exists_jetBasicOpen {f : C^∞⟮IM, M; IN, N⟯} :
    IsTopologicallyStable IM IN f ↔
      ∃ (k : ℕ) (O : Set (JetSpace IM IN M N k)),
        IsOpen O ∧ f ∈ jetBasicOpen IM IN k O ∧
          ∀ g ∈ jetBasicOpen IM IN k O, AreTopologicallyEquivalent (f : M → N) g := by
  rw [isTopologicallyStable_def]
  exact exists_open_nhds_forall_iff_exists_jetBasicOpen _ f

/-- Basis characterization of `Manifold.IsSmoothlyStable`: `f` is smoothly stable if and only if
some basic jet open set `jetBasicOpen IM IN k O` containing `f` consists solely of maps
$C^\infty$-equivalent to `f`. -/
theorem isSmoothlyStable_iff_exists_jetBasicOpen {f : C^∞⟮IM, M; IN, N⟯} :
    IsSmoothlyStable IM IN f ↔
      ∃ (k : ℕ) (O : Set (JetSpace IM IN M N k)),
        IsOpen O ∧ f ∈ jetBasicOpen IM IN k O ∧
          ∀ g ∈ jetBasicOpen IM IN k O, AreSmoothlyEquivalent IM IN ∞ (f : M → N) g := by
  rw [isSmoothlyStable_def]
  exact exists_open_nhds_forall_iff_exists_jetBasicOpen _ f

/-- When `N` is $\sigma$-compact, a proper smooth map `f : ProperSmoothMap IM IN M N` is
topologically stable in `C^∞⟮IM, M; IN, N⟯` if and only if it is topologically stable inside the
subspace `ProperSmoothMap IM IN M N`. -/
theorem isTopologicallyStable_properSmoothMap_iff [SigmaCompactSpace N]
    (f : ProperSmoothMap IM IN M N) :
    IsTopologicallyStable IM IN f.val ↔
      ∃ U : Set (ProperSmoothMap IM IN M N),
        IsOpen U ∧ f ∈ U ∧ ∀ g ∈ U, AreTopologicallyEquivalent (f.val : M → N) g.val := by
  rw [isTopologicallyStable_def]
  exact exists_open_nhds_properSmoothMap_iff _ f

/-- When `N` is $\sigma$-compact, a proper smooth map `f : ProperSmoothMap IM IN M N` is smoothly
stable in `C^∞⟮IM, M; IN, N⟯` if and only if it is smoothly stable inside the subspace
`ProperSmoothMap IM IN M N`. -/
theorem isSmoothlyStable_properSmoothMap_iff [SigmaCompactSpace N]
    (f : ProperSmoothMap IM IN M N) :
    IsSmoothlyStable IM IN f.val ↔
      ∃ U : Set (ProperSmoothMap IM IN M N),
        IsOpen U ∧ f ∈ U ∧ ∀ g ∈ U, AreSmoothlyEquivalent IM IN ∞ (f.val : M → N) g.val := by
  rw [isSmoothlyStable_def]
  exact exists_open_nhds_properSmoothMap_iff _ f

end StabilityAPI

/-! ### Unconditional base cases -/

section BaseCases

section EmptySource

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsEmpty M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]

/-- Every smooth map from an empty source manifold is smoothly stable. -/
@[simp]
theorem isSmoothlyStable_of_isEmpty_source (f : C^∞⟮IM, M; IN, N⟯) :
    IsSmoothlyStable IM IN f := by
  let _ := whitneyCInfTopology (IM := IM) (IN := IN) (M := M) (N := N)
  rw [isSmoothlyStable_def]
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ f, fun g _ ↦ ?_⟩
  have hfg : (f : M → N) = g := funext fun x ↦ isEmptyElim x
  exact hfg ▸ AreSmoothlyEquivalent.refl IM IN ∞ (f : M → N)

/-- Every smooth map from an empty source manifold is topologically stable. -/
@[simp]
theorem isTopologicallyStable_of_isEmpty_source (f : C^∞⟮IM, M; IN, N⟯) :
    IsTopologicallyStable IM IN f :=
  (isSmoothlyStable_of_isEmpty_source f).isTopologicallyStable

end EmptySource

section DiscreteAndZeroDimTarget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N]

/-- When the target manifold `N` has the discrete topology, every smooth map `f : C^∞⟮IM, M; IN, N⟯`
is smoothly stable (since `whitneyCInfTopology` is discrete). -/
@[simp]
theorem isSmoothlyStable_of_discreteTopology_target [DiscreteTopology N]
    (f : C^∞⟮IM, M; IN, N⟯) : IsSmoothlyStable IM IN f := by
  let _ := whitneyCInfTopology (IM := IM) (IN := IN) (M := M) (N := N)
  have : DiscreteTopology C^∞⟮IM, M; IN, N⟯ :=
    discreteTopology_whitneyCInf_of_discreteTopology_target
  rw [isSmoothlyStable_def]
  refine ⟨{f}, isOpen_discrete {f}, Set.mem_singleton f, fun g hg ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hg]

/-- When the target manifold `N` has the discrete topology, every smooth map `f : C^∞⟮IM, M; IN, N⟯`
is topologically stable. -/
@[simp]
theorem isTopologicallyStable_of_discreteTopology_target [DiscreteTopology N]
    (f : C^∞⟮IM, M; IN, N⟯) : IsTopologicallyStable IM IN f :=
  (isSmoothlyStable_of_discreteTopology_target f).isTopologicallyStable

/-- When the target manifold `N` is modeled on a `0`-dimensional vector space `F`, every smooth
map `f : C^∞⟮IM, M; IN, N⟯` is smoothly stable. -/
theorem isSmoothlyStable_of_finrank_target_eq_zero [T2Space N]
    (hdim : Module.finrank ℝ F = 0) (f : C^∞⟮IM, M; IN, N⟯) : IsSmoothlyStable IM IN f := by
  let _ := whitneyCInfTopology (IM := IM) (IN := IN) (M := M) (N := N)
  have : DiscreteTopology C^∞⟮IM, M; IN, N⟯ :=
    discreteTopology_whitneyCInf_of_finrank_target_eq_zero hdim
  rw [isSmoothlyStable_def]
  refine ⟨{f}, isOpen_discrete {f}, Set.mem_singleton f, fun g hg ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hg]

/-- When the target manifold `N` is modeled on a `0`-dimensional vector space `F`, every smooth
map `f : C^∞⟮IM, M; IN, N⟯` is topologically stable. -/
theorem isTopologicallyStable_of_finrank_target_eq_zero [T2Space N]
    (hdim : Module.finrank ℝ F = 0) (f : C^∞⟮IM, M; IN, N⟯) : IsTopologicallyStable IM IN f :=
  (isSmoothlyStable_of_finrank_target_eq_zero hdim f).isTopologicallyStable

end DiscreteAndZeroDimTarget

end BaseCases

end Stability

/-! ### Concrete nontrivial witnesses on `ℝ → ℝ` -/

section Witnesses

/-- Positive stability witness: `ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯` is smoothly
stable in the strong Whitney $C^\infty$-topology. -/
theorem isSmoothlyStable_id_real :
    IsSmoothlyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) := by
  rw [isSmoothlyStable_iff_exists_jetBasicOpen]
  let e : OpenPartialHomeomorph ℝ ℝ := chartAt ℝ (0 : ℝ)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ ℝ := IsManifold.chart_mem_maximalAtlas _
  let eval0 : JetCoordSpace ℝ ℝ 1 → ℝ := fun p ↦ p.2 0 Fin.elim0
  let eval1 : JetCoordSpace ℝ ℝ 1 → ℝ := fun p ↦ p.2 1 (fun _ ↦ 1)
  have h_eval0 : Continuous eval0 :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ ℝ) ℝ Fin.elim0).continuous.comp
      ((continuous_apply (0 : Fin 2)).comp continuous_snd)
  have h_eval1 : Continuous eval1 :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ (fun _ ↦ 1)).continuous.comp
      ((continuous_apply (1 : Fin 2)).comp continuous_snd)
  let W : Set (JetCoordSpace ℝ ℝ 1) :=
    { p | |eval0 p - p.1| < 1 ∧ (1 / 2 : ℝ) < eval1 p }
  have hW : IsOpen W :=
    (isOpen_Iio.preimage (h_eval0.sub continuous_fst).abs).inter (isOpen_Ioi.preimage h_eval1)
  let O : Set (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) := jetChartOpen he he W
  have hO : IsOpen O := isOpen_jetChartOpen he he hW
  have hmem_iff (g : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
      g ∈ jetBasicOpen 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 O ↔
        ∀ x : ℝ, |g x - x| < 1 ∧ (1 / 2 : ℝ) < deriv (g : ℝ → ℝ) x := by
    have he_eq : e = OpenPartialHomeomorph.refl ℝ := chartAt_self_eq
    have he_ext : (e.extend 𝓘(ℝ, ℝ) : ℝ → ℝ) = id := by
      rw [he_eq]
      ext t
      simp
    have he_symm : ((e.extend 𝓘(ℝ, ℝ)).symm : ℝ → ℝ) = id := by
      rw [he_eq]
      ext t
      simp
    have he_src : e.source = Set.univ := by
      rw [he_eq]
      rfl
    simp only [mem_jetBasicOpen_iff, O, jetExt_mem_jetChartOpen_iff, he_src, Set.mem_univ,
      and_self, true_and, W, Set.mem_ofPred_eq, eval0, eval1, he_ext, he_symm, id_eq,
      Function.id_comp, Function.comp_id, Fin.val_zero, Fin.val_one, iteratedFDeriv_zero_apply,
      iteratedFDeriv_one_apply, fderiv_apply_one_eq_deriv]
  refine ⟨1, O, hO, (hmem_iff ContMDiffMap.id).mpr fun x ↦ ?_, fun g hg ↦ ?_⟩
  · change |x - x| < 1 ∧ (1 / 2 : ℝ) < deriv id x
    simp only [sub_self, abs_zero, zero_lt_one, deriv_id, true_and]
    norm_num
  · obtain ⟨hbound, hderiv⟩ := forall_and.mp ((hmem_iff g).mp hg)
    have hg_cd : ContDiff ℝ ∞ (g : ℝ → ℝ) := g.contMDiff.contDiff
    have hg_diff : Differentiable ℝ (g : ℝ → ℝ) := hg_cd.differentiable (by simp)
    have hg_mono : StrictMono (g : ℝ → ℝ) :=
      strictMono_of_deriv_pos fun x ↦ by linarith [hderiv x]
    have hg_surj : Surjective (g : ℝ → ℝ) := fun y ↦ by
      have hlo : g (y - 1) < y := by linarith [(abs_lt.mp (hbound (y - 1))).2]
      have hhi : y < g (y + 1) := by linarith [(abs_lt.mp (hbound (y + 1))).1]
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y + 1)
        hg_diff.continuous.continuousOn ⟨hlo.le, hhi.le⟩
      exact ⟨x, hx⟩
    let Ψ_homeo : ℝ ≃ₜ ℝ := (hg_mono.orderIsoOfSurjective (g : ℝ → ℝ) hg_surj).toHomeomorph
    have hΨ_cd : ContDiff ℝ ∞ (Ψ_homeo.symm : ℝ → ℝ) :=
      Ψ_homeo.contDiff_symm_deriv (fun x ↦ ne_of_gt (by linarith [hderiv x]))
        (fun x ↦ (hg_diff x).hasDerivAt) hg_cd
    let Ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
      { toEquiv := Ψ_homeo.toEquiv
        contMDiff_toFun := g.contMDiff
        contMDiff_invFun := hΨ_cd.contMDiff }
    exact ⟨Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞, Ψ, rfl⟩

/-- Positive stability witness: `ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯` is
topologically stable in the strong Whitney $C^\infty$-topology. -/
theorem isTopologicallyStable_id_real :
    IsTopologicallyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :=
  isSmoothlyStable_id_real.isTopologicallyStable

/-- Negative stability witness: the zero map `0 : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯` is not
topologically stable in the strong Whitney $C^\infty$-topology. -/
theorem not_isTopologicallyStable_zero_real :
    ¬ IsTopologicallyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (0 : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) := by
  intro hstable
  obtain ⟨k, O, hO, h0O, hO_eq⟩ := isTopologicallyStable_iff_exists_jetBasicOpen.mp hstable
  obtain ⟨ρ⟩ := (inferInstance : Nonempty (SmoothBumpFunction 𝓘(ℝ, ℝ) (0 : ℝ)))
  have hne_univ : tsupport ρ ≠ Set.univ := fun h ↦
    not_compactSpace_iff.mpr (by infer_instance : NoncompactSpace ℝ)
      (isCompact_univ_iff.mp (h ▸ ρ.hasCompactSupport))
  have hex : ∃ x₀ : ℝ, x₀ ∉ tsupport ρ := by
    by_contra h
    push Not at h
    exact hne_univ (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨x₀, hx₀⟩ := hex
  have hx₀_zero : ρ x₀ = 0 :=
    Function.notMem_support.mp fun hsup ↦ hx₀ (subset_closure hsup)
  let G : ℝ → C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := fun c ↦
    contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x ↦ c * ρ x) (contMDiff_const.mul ρ.contMDiff)
  have hG0 : G 0 = (0 : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) := by
    ext x
    simp [G]
  have hG_prod :
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ ↦ G p.1 p.2) :=
    contMDiff_fst.mul (ρ.contMDiff.comp contMDiff_snd)
  have heq : ∀ c : ℝ, Set.EqOn (G c) (G 0) (tsupport ρ)ᶜ := fun c x hx ↦ by
    have hρx : ρ x = 0 := Function.notMem_support.mp fun hsup ↦ hx (subset_closure hsup)
    change c * ρ x = 0 * ρ x
    simp [hρx]
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    exists_pos_forall_mem_jetBasicOpen_of_eqOn_compl_compact
      hG_prod ρ.hasCompactSupport heq hO (hG0 ▸ h0O)
  have hc_mem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
    linarith
  have hGc_eq : AreTopologicallyEquivalent
      ((0 : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) : ℝ → ℝ) (G (r / 2)) :=
    hO_eq (G (r / 2)) (hr_ball (r / 2) hc_mem)
  have hGc_const := (hGc_eq.const_iff).mp fun x y ↦ rfl
  have hval := hGc_const 0 x₀
  change (r / 2) * ρ 0 = (r / 2) * ρ x₀ at hval
  rw [ρ.eq_one, hx₀_zero, mul_one, mul_zero] at hval
  linarith

/-- Negative stability witness: the zero map `0 : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯` is not
smoothly stable in the strong Whitney $C^\infty$-topology. -/
theorem not_isSmoothlyStable_zero_real :
    ¬ IsSmoothlyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (0 : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :=
  fun h ↦ not_isTopologicallyStable_zero_real h.isTopologicallyStable

end Witnesses

end Manifold
