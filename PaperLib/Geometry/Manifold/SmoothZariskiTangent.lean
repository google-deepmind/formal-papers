module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Basic

import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Smooth Zariski Tangent Spaces and Local Submanifold Envelopes

Following Dall'Ara and Mongodi (*J. Éc. polytech. Math.* 10 (2023), Definition 2.5 and
Proposition 2.6), for an arbitrary subset `S` of a smooth real manifold `(M, I)` modeled on `E`,
the **smooth Zariski tangent subspace** `PaperLib.Manifold.smoothZariskiTangentSubspace I S x` at a
point `x : M` is the linear subspace of `TangentSpace I x` consisting of all tangent vectors
annihilated by the differentials `mfderiv I 𝓘(ℝ, ℝ) f x` of every global smooth function
`f : C^∞⟮I, M; ℝ⟯` that vanishes identically on `S`.

## Main definitions

- `PaperLib.Manifold.smoothZariskiTangentSubspace`: the fiberwise smooth Zariski tangent subspace
  of `S ⊆ M` at `x : M`.
- `PaperLib.Manifold.smoothZariskiTangentSet`: the total-space distribution in `TangentBundle I M`
  over points of `S`.

## Main results

- `PaperLib.Manifold.mem_smoothZariskiTangentSubspace_iff_smoothVanishingIdeal`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_eq_iInf_ker`: characterization via
  `TauCeti.smoothVanishingIdeal` and intersection of differential kernels.
- `PaperLib.Manifold.proj_image_smoothZariskiTangentSet`: surjectivity of the bundle projection
  onto `S`.
- `PaperLib.Manifold.smoothZariskiTangentSubspace_mono`,
  `PaperLib.Manifold.smoothZariskiTangentSet_mono`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_closure`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_eq_bot_of_notMem_closure`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_eq_bot_of_isClosed_notMem`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_empty`,
  `PaperLib.Manifold.isClosed_smoothZariskiTangentSet`: monotonicity, closure invariance,
  vanishing outside the closure, and closedness in `TangentBundle I M`.
- `PaperLib.Manifold.smoothZariskiTangentSubspace_eq_of_eventuallyEq`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_eq_of_inter_eq`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_inter_isOpen`: local germ dependence.
- `PaperLib.Manifold.submanifoldTangentSubspace_le_smoothZariskiTangentSubspace`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_eq_submanifoldTangentSubspace`,
  `PaperLib.Manifold.finrank_smoothZariskiTangentSubspace_of_isEmbeddedSubmanifold`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_of_isOpen`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_univ`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_singleton`: comparison with intrinsic contingent
  tangent spaces and agreement on `C^∞` embedded submanifolds.
- `PaperLib.Manifold.exists_isEmbeddedSubmanifold_superset_tangent_eq`: local submanifold envelope
  theorem of Dall'Ara and Mongodi.
- `PaperLib.Manifold.smoothZariskiTangentSubspace_singleton_zero_real`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_univ_zero_real`,
  `PaperLib.Manifold.smoothZariskiTangentSubspace_Ici_zero_real`: explicit witnesses on `ℝ`.

## References

- G. M. Dall'Ara and S. Mongodi, *The core of the Levi distribution*,
  *J. Éc. polytech. Math.* 10 (2023), 1047–1095 (Definition 2.5, Proposition 2.6).
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012,
  `doi:10.1007/978-1-4419-9982-5`.
- L. W. Tu, *An Introduction to Manifolds*, 2nd ed., Springer, 2010,
  `doi:10.1007/978-1-4419-7400-6`.
- J. Nestruev, *Smooth Manifolds and Observables*, Springer, 2003,
  `doi:10.1007/b98871`.
- H. Whitney, *Differentiable manifolds*, *Ann. of Math.* 37 (1936), 645–680,
  `doi:10.2307/1968482`.
* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace PaperLib.Manifold

/-! ### Core definitions: fiberwise subspace and total-space distribution -/

section Defs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- The smooth Zariski tangent subspace of a subset `S ⊆ M` at `x : M`: all tangent vectors
`v : TangentSpace I x` annihilated by `mfderiv I 𝓘(ℝ, ℝ) f x` for every global smooth function
`f : C^∞⟮I, M; ℝ⟯` vanishing identically on `S`. -/
@[expose]
def smoothZariskiTangentSubspace (I : ModelWithCorners ℝ E H) (S : Set M) (x : M) :
    Submodule ℝ (TangentSpace I x) where
  carrier := {v : TangentSpace I x |
    ∀ f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯, (∀ y ∈ S, f y = 0) → mfderiv I 𝓘(ℝ, ℝ) f x v = 0}
  zero_mem' f _ := map_zero (mfderiv I 𝓘(ℝ, ℝ) f x)
  add_mem' {u v} hu hv f hf := by
    rw [map_add, hu f hf, hv f hf, add_zero]
  smul_mem' c {v} hv f hf := by
    rw [map_smul, hv f hf, smul_zero]

/-- Membership in `PaperLib.Manifold.smoothZariskiTangentSubspace`. -/
theorem mem_smoothZariskiTangentSubspace_iff {I : ModelWithCorners ℝ E H} {S : Set M} {x : M}
    {v : TangentSpace I x} :
    v ∈ smoothZariskiTangentSubspace I S x ↔
      ∀ f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯, (∀ y ∈ S, f y = 0) → mfderiv I 𝓘(ℝ, ℝ) f x v = 0 :=
  Iff.rfl

/-- Elimination rule for `PaperLib.Manifold.smoothZariskiTangentSubspace`: any global smooth
function vanishing on `S` differentiates to zero on every vector in
`smoothZariskiTangentSubspace I S x`. -/
theorem mfderiv_eq_zero_of_mem_smoothZariskiTangentSubspace {I : ModelWithCorners ℝ E H}
    {S : Set M} {x : M} {v : TangentSpace I x} (hv : v ∈ smoothZariskiTangentSubspace I S x)
    {f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯} (hf : ∀ y ∈ S, f y = 0) :
    mfderiv I 𝓘(ℝ, ℝ) f x v = 0 :=
  hv f hf

/-- Unfolding characterization of `PaperLib.Manifold.smoothZariskiTangentSubspace`. -/
theorem smoothZariskiTangentSubspace_def (I : ModelWithCorners ℝ E H) (S : Set M) (x : M) :
    (smoothZariskiTangentSubspace I S x : Set (TangentSpace I x)) =
      {v : TangentSpace I x |
        ∀ f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯, (∀ y ∈ S, f y = 0) → mfderiv I 𝓘(ℝ, ℝ) f x v = 0} :=
  rfl

/-- Characterization of `PaperLib.Manifold.smoothZariskiTangentSubspace` via
`TauCeti.smoothVanishingIdeal`: a vector lies in `smoothZariskiTangentSubspace I S x` if and only
if it is annihilated by the differentials at `x` of all smooth functions belonging to the vanishing
ideal of every point of `S`. -/
theorem mem_smoothZariskiTangentSubspace_iff_smoothVanishingIdeal {I : ModelWithCorners ℝ E H}
    {S : Set M} {x : M} {v : TangentSpace I x} :
    v ∈ smoothZariskiTangentSubspace I S x ↔
      ∀ f : C^∞⟮I, M; ℝ⟯,
        (∀ y ∈ S, f ∈ TauCeti.smoothVanishingIdeal I y) → mfderiv I 𝓘(ℝ, ℝ) f x v = 0 := by
  simp only [mem_smoothZariskiTangentSubspace_iff, TauCeti.mem_smoothVanishingIdeal_iff]

/-- `PaperLib.Manifold.smoothZariskiTangentSubspace I S x` is the intersection of the kernels of
the differentials at `x` of all global smooth functions vanishing on `S`. -/
theorem smoothZariskiTangentSubspace_eq_iInf_ker (I : ModelWithCorners ℝ E H) (S : Set M) (x : M) :
    smoothZariskiTangentSubspace I S x =
      ⨅ (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (_ : ∀ y ∈ S, f y = 0),
        LinearMap.ker (mfderiv I 𝓘(ℝ, ℝ) f x).toLinearMap := by
  ext v
  simp only [mem_smoothZariskiTangentSubspace_iff, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- The total-space subset of `TangentBundle I M` formed by the smooth Zariski tangent subspaces
over points of `S`. -/
@[expose]
def smoothZariskiTangentSet (I : ModelWithCorners ℝ E H) (S : Set M) :
    Set (TangentBundle I M) :=
  {p : TangentBundle I M | p.proj ∈ S ∧ p.snd ∈ smoothZariskiTangentSubspace I S p.proj}

/-- Membership in `PaperLib.Manifold.smoothZariskiTangentSet`. -/
@[simp]
theorem mem_smoothZariskiTangentSet_iff {I : ModelWithCorners ℝ E H} {S : Set M}
    {p : TangentBundle I M} :
    p ∈ smoothZariskiTangentSet I S ↔
      p.proj ∈ S ∧ p.snd ∈ smoothZariskiTangentSubspace I S p.proj :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.Manifold.smoothZariskiTangentSet`. -/
theorem smoothZariskiTangentSet_def (I : ModelWithCorners ℝ E H) (S : Set M) :
    smoothZariskiTangentSet I S =
      {p : TangentBundle I M | p.proj ∈ S ∧ p.snd ∈ smoothZariskiTangentSubspace I S p.proj} :=
  rfl

/-- The zero tangent vector over `x` lies in `PaperLib.Manifold.smoothZariskiTangentSet I S`
if and only if `x ∈ S`. -/
theorem zero_mem_smoothZariskiTangentSet_iff (I : ModelWithCorners ℝ E H) (S : Set M) (x : M) :
    (⟨x, 0⟩ : TangentBundle I M) ∈ smoothZariskiTangentSet I S ↔ x ∈ S := by
  simp [(smoothZariskiTangentSubspace I S x).zero_mem]

/-- The total-space smooth Zariski tangent set of the empty set is empty. -/
@[simp]
theorem smoothZariskiTangentSet_empty (I : ModelWithCorners ℝ E H) :
    smoothZariskiTangentSet I (∅ : Set M) = ∅ := by
  ext p
  simp

/-- The bundle projection maps `PaperLib.Manifold.smoothZariskiTangentSet I S` onto `S`, because
the zero tangent vector lies in every fiber. -/
theorem proj_image_smoothZariskiTangentSet (I : ModelWithCorners ℝ E H) (S : Set M) :
    TotalSpace.proj '' smoothZariskiTangentSet I S = S := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨x, 0⟩, (zero_mem_smoothZariskiTangentSet_iff I S x).2 hx, rfl⟩⟩
  rintro ⟨p, hp, rfl⟩
  exact hp.1

end Defs

/-! ### Monotonicity, closure invariance, vanishing, and closedness in `TM` -/

section TopologyAndClosedness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Monotonicity of `PaperLib.Manifold.smoothZariskiTangentSubspace` with respect to set
inclusion. -/
@[gcongr]
theorem smoothZariskiTangentSubspace_mono {S₁ S₂ : Set M} (hS : S₁ ⊆ S₂) (x : M) :
    smoothZariskiTangentSubspace I S₁ x ≤ smoothZariskiTangentSubspace I S₂ x := by
  intro v hv f hf
  exact hv f fun y hy ↦ hf y (hS hy)

/-- Monotonicity of `PaperLib.Manifold.smoothZariskiTangentSet` with respect to set inclusion. -/
@[gcongr]
theorem smoothZariskiTangentSet_mono {S₁ S₂ : Set M} (hS : S₁ ⊆ S₂) :
    smoothZariskiTangentSet I S₁ ⊆ smoothZariskiTangentSet I S₂ := by
  intro p hp
  exact ⟨hS hp.1, smoothZariskiTangentSubspace_mono hS p.proj hp.2⟩

/-- Replacing `S` by its topological closure does not change
`PaperLib.Manifold.smoothZariskiTangentSubspace`, since every smooth function vanishing on `S` is
continuous and therefore vanishes on `closure S`. -/
@[simp]
theorem smoothZariskiTangentSubspace_closure (I : ModelWithCorners ℝ E H) (S : Set M) (x : M) :
    smoothZariskiTangentSubspace I (closure S) x = smoothZariskiTangentSubspace I S x := by
  refine le_antisymm ?_ (smoothZariskiTangentSubspace_mono subset_closure x)
  intro v hv f hf
  refine hv f fun y hy ↦ ?_
  have hsub : closure S ⊆ (f : M → ℝ) ⁻¹' ({0} : Set ℝ) :=
    closure_minimal (fun z hz ↦ hf z hz) (isClosed_singleton.preimage f.contMDiff.continuous)
  exact hsub hy

/-- Outside the closure of `S`, `PaperLib.Manifold.smoothZariskiTangentSubspace I S x` collapses
to `⊥`. -/
theorem smoothZariskiTangentSubspace_eq_bot_of_notMem_closure [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] {S : Set M} {x : M} (hx : x ∉ closure S) :
    smoothZariskiTangentSubspace I S x = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  by_contra hv0
  let vE : E := v
  have hvE : vE ≠ 0 := hv0
  obtain ⟨L, -, hLv⟩ := exists_dual_vector ℝ vE (norm_ne_zero_iff.2 hvE)
  have hnhds : (closure S)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
  obtain ⟨f, hf_smooth, -, hsupp, -, hfL⟩ :=
    TauCeti.exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I) x (0 : ℝ) L hnhds
  let fMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f, hf_smooth⟩
  have hf_zero : ∀ y ∈ S, fMap y = 0 := by
    intro y hy
    by_contra hfy
    exact hsupp (subset_closure hfy) (subset_closure hy)
  have hdv : mvfderiv I f x v = 0 := by
    have hfv : mfderiv I 𝓘(ℝ, ℝ) f x v = 0 := hv fMap hf_zero
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hfv, map_zero]
  rw [hfL] at hdv
  exact norm_ne_zero_iff.2 hvE (hLv.symm.trans hdv)

/-- At any point outside a closed subset `S`,
`PaperLib.Manifold.smoothZariskiTangentSubspace I S x` is `⊥`. -/
theorem smoothZariskiTangentSubspace_eq_bot_of_isClosed_notMem [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] {S : Set M} (hS : IsClosed S) {x : M} (hx : x ∉ S) :
    smoothZariskiTangentSubspace I S x = ⊥ :=
  smoothZariskiTangentSubspace_eq_bot_of_notMem_closure (by rwa [hS.closure_eq])

/-- The smooth Zariski tangent subspace of the empty set is `⊥` at every point. -/
@[simp]
theorem smoothZariskiTangentSubspace_empty [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] (x : M) :
    smoothZariskiTangentSubspace I (∅ : Set M) x = ⊥ :=
  smoothZariskiTangentSubspace_eq_bot_of_isClosed_notMem isClosed_empty (notMem_empty x)

/-- If `S ⊆ M` is closed on a `C¹` manifold, then the total-space subset
`PaperLib.Manifold.smoothZariskiTangentSet I S` is closed in `TangentBundle I M`. -/
theorem isClosed_smoothZariskiTangentSet [IsManifold I 1 M] {S : Set M} (hS : IsClosed S) :
    IsClosed (smoothZariskiTangentSet I S) := by
  have heq : smoothZariskiTangentSet I S =
      (TotalSpace.proj ⁻¹' S) ∩
        ⋂ (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (_ : ∀ y ∈ S, f y = 0),
          {p : TangentBundle I M | mfderiv I 𝓘(ℝ, ℝ) f p.proj p.snd = 0} := by
    ext p
    simp only [mem_smoothZariskiTangentSet_iff, mem_smoothZariskiTangentSubspace_iff,
      mem_inter_iff, mem_preimage, mem_iInter, mem_ofPred_eq]
  rw [heq]
  refine (hS.preimage (FiberBundle.continuous_proj E (TangentSpace I))).inter ?_
  refine isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦ ?_
  have hcont : Continuous fun p : TangentBundle I M ↦ mfderiv I 𝓘(ℝ, ℝ) f p.proj p.snd := by
    have htm : Continuous (tangentMap I 𝓘(ℝ, ℝ) f) :=
      (f.contMDiff.contMDiff_tangentMap (m := 0) (by simp)).continuous
    have hprod : Continuous (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)) :=
      (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℝ)) (n := 0)).continuous
    exact continuous_snd.comp (hprod.comp htm)
  exact (isClosed_singleton (x := (0 : ℝ))).preimage hcont

end TopologyAndClosedness

/-! ### Local dependence -/

section LocalDependence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem smoothZariskiTangentSubspace_le_of_eventuallyEq {S₁ S₂ : Set M} {x : M}
    (hS : (S₁ : Set M) =ᶠ[𝓝 x] S₂) :
    smoothZariskiTangentSubspace I S₁ x ≤ smoothZariskiTangentSubspace I S₂ x := by
  intro v hv f hf
  have hnhds : {y : M | y ∈ S₁ ↔ y ∈ S₂} ∈ 𝓝 x := eventuallyEqSet_iff.1 hS
  obtain ⟨b, -, hbU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hnhds
  let g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun y ↦ b y * f y, b.contMDiff.mul f.contMDiff⟩
  have hg_vanish : ∀ y ∈ S₁, g y = 0 := by
    intro y hy₁
    by_cases hyU : y ∈ {y : M | y ∈ S₁ ↔ y ∈ S₂}
    · simp [g, hf y (hyU.1 hy₁)]
    · have hby : b y = 0 :=
        Function.notMem_support.1 fun h ↦ hyU (hbU (subset_closure h))
      simp [g, hby]
  have hgf : (g : M → ℝ) =ᶠ[𝓝 x] f := by
    filter_upwards [b.eventuallyEq_one] with y hy
    simp [g, hy]
  have hmf : mfderiv I 𝓘(ℝ, ℝ) g x = mfderiv I 𝓘(ℝ, ℝ) f x := hgf.mfderiv_eq
  rw [← hmf]
  exact hv g hg_vanish

/-- If two subsets `S₁, S₂ ⊆ M` have the same germ at `x`, their smooth Zariski tangent subspaces
at `x` coincide. -/
theorem smoothZariskiTangentSubspace_eq_of_eventuallyEq {S₁ S₂ : Set M} {x : M}
    (hS : (S₁ : Set M) =ᶠ[𝓝 x] S₂) :
    smoothZariskiTangentSubspace I S₁ x = smoothZariskiTangentSubspace I S₂ x :=
  le_antisymm (smoothZariskiTangentSubspace_le_of_eventuallyEq hS)
    (smoothZariskiTangentSubspace_le_of_eventuallyEq hS.symm)

/-- Local dependence on open neighborhoods: if `U` is an open neighborhood of `x` and
`S₁ ∩ U = S₂ ∩ U`, then `smoothZariskiTangentSubspace I S₁ x = smoothZariskiTangentSubspace I S₂ x`.
-/
theorem smoothZariskiTangentSubspace_eq_of_inter_eq {S₁ S₂ U : Set M} (hU : IsOpen U) {x : M}
    (hxU : x ∈ U) (hS : S₁ ∩ U = S₂ ∩ U) :
    smoothZariskiTangentSubspace I S₁ x = smoothZariskiTangentSubspace I S₂ x := by
  refine smoothZariskiTangentSubspace_eq_of_eventuallyEq (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hU.mem_nhds hxU] with y hyU
  have hmem := Set.ext_iff.1 hS y
  simpa only [mem_inter_iff, hyU, and_true] using hmem

/-- Intersecting `S` with an open neighborhood of `x` does not change
`PaperLib.Manifold.smoothZariskiTangentSubspace I S x`. -/
theorem smoothZariskiTangentSubspace_inter_isOpen {S U : Set M} (hU : IsOpen U) {x : M}
    (hxU : x ∈ U) :
    smoothZariskiTangentSubspace I (S ∩ U) x = smoothZariskiTangentSubspace I S x :=
  smoothZariskiTangentSubspace_eq_of_inter_eq hU hxU (by rw [inter_assoc, inter_self])

end LocalDependence

/-! ### Comparison with intrinsic tangent subspaces and embedded submanifolds -/

section SubmanifoldComparison

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

private theorem hasFDerivAt_zero_tangentConeAt {A : Set E} {p v : E} {F : E → ℝ}
    {F' : E →L[ℝ] ℝ} (hF : HasFDerivAt F F' p) (hv : v ∈ tangentConeAt ℝ A p)
    (hFA : ∀ z ∈ A, F z = 0) :
    F' v = 0 := by
  obtain ⟨α, l, hl, c, w, hw0, hmem, hcw⟩ := exists_fun_of_mem_tangentConeAt hv
  have hpw : Tendsto (fun n ↦ p + w n) l (𝓝 p) := by
    simpa only [add_zero] using tendsto_const_nhds.add hw0
  have hFp : F p = 0 := by
    have h1 : Tendsto (fun n ↦ F (p + w n)) l (𝓝 (F p)) :=
      hF.continuousAt.tendsto.comp hpw
    have h2 : Tendsto (fun n ↦ F (p + w n)) l (𝓝 0) :=
      tendsto_const_nhds.congr' (hmem.mono fun n hn ↦ (hFA _ hn).symm)
    exact tendsto_nhds_unique h1 h2
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add (α := ℝ) fun ε hε ↦ ?_
  rw [zero_add]
  let δ : ℝ := ε / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have ho := hF.isLittleO.def hδ
  have ho_n : ∀ᶠ n in l, ‖F (p + w n) - F p - F' (w n)‖ ≤ δ * ‖w n‖ := by
    filter_upwards [hpw.eventually ho] with n hn
    have hsub : p + w n - p = w n := by abel
    rwa [hsub] at hn
  have hbound : ∀ᶠ n in l, ‖F' (c n • w n)‖ ≤ δ * ‖c n • w n‖ := by
    filter_upwards [hmem, ho_n] with n hwn hle
    have hFn : F (p + w n) = 0 := hFA _ hwn
    rw [hFn, hFp, sub_zero, zero_sub, norm_neg] at hle
    calc
      ‖F' (c n • w n)‖ = ‖c n‖ * ‖F' (w n)‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖c n‖ * (δ * ‖w n‖) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = δ * (‖c n‖ * ‖w n‖) := by ring
      _ = δ * ‖c n • w n‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hlimL : Tendsto (fun n ↦ ‖F' (c n • w n)‖) l (𝓝 ‖F' v‖) :=
    (F'.continuous.norm).continuousAt.tendsto.comp hcw
  have hlimR : Tendsto (fun n ↦ δ * ‖c n • w n‖) l (𝓝 (δ * ‖v‖)) :=
    tendsto_const_nhds.mul (continuous_norm.continuousAt.tendsto.comp hcw)
  calc
    ‖F' v‖ ≤ δ * ‖v‖ := le_of_tendsto_of_tendsto hlimL hlimR hbound
    _ ≤ δ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- On a boundaryless real manifold, the contingent intrinsic tangent subspace
`Manifold.submanifoldTangentSubspace I S x` is contained in
`PaperLib.Manifold.smoothZariskiTangentSubspace I S x` for every subset `S ⊆ M`. -/
theorem submanifoldTangentSubspace_le_smoothZariskiTangentSubspace
    (S : Set M) (x : M) :
    submanifoldTangentSubspace I S x ≤ smoothZariskiTangentSubspace I S x := by
  rw [submanifoldTangentSubspace_def]
  refine Submodule.span_le.2 fun v hv f hf ↦ ?_
  let F : E → ℝ := (f : M → ℝ) ∘ (extChartAt I x).symm
  let p : E := extChartAt I x x
  have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x :=
    (f.contMDiff.mdifferentiable (by simp)) x
  have hF_diff : DifferentiableAt ℝ F p := by
    have h1 := hmd.differentiableWithinAt_writtenInExtChartAt
    rw [I.range_eq_univ, differentiableWithinAt_univ] at h1
    exact h1
  have hmf_eq : mfderiv I 𝓘(ℝ, ℝ) f x v = fderiv ℝ F p v := by
    rw [hmd.mfderiv, I.range_eq_univ, fderivWithin_univ]
    rfl
  rw [hmf_eq]
  refine hasFDerivAt_zero_tangentConeAt hF_diff.hasFDerivAt hv ?_
  rintro z ⟨y, ⟨hyS, hysrc⟩, rfl⟩
  simp only [F, Function.comp_apply, (extChartAt I x).left_inv hysrc]
  exact hf y hyS

omit [I.Boundaryless] in
private theorem contMDiff_bump_mul_of_tsupport_subset [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] {x : M} (b : SmoothBumpFunction I x) {U : Set M}
    (hU : IsOpen U) (hbU : tsupport b ⊆ U) {g : M → ℝ} (hg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g U) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun z ↦ b z * g z := by
  refine contMDiff_of_tsupport fun z hz ↦ ?_
  have hzU : z ∈ U := hbU (tsupport_mul_subset_left (f := (b : M → ℝ)) (g := g) hz)
  exact b.contMDiffAt.mul (hg.contMDiffAt (hU.mem_nhds hzU))

/-- At every point `x ∈ Z` of a `C^∞` embedded submanifold `Z`, the smooth Zariski tangent
subspace coincides with the intrinsic tangent subspace
`Manifold.submanifoldTangentSubspace I Z x`. -/
theorem smoothZariskiTangentSubspace_eq_submanifoldTangentSubspace [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] {d : ℕ} {Z : Set M}
    (hZ : IsEmbeddedSubmanifold I ∞ d Z) {x : M} (hx : x ∈ Z) :
    smoothZariskiTangentSubspace I Z x = submanifoldTangentSubspace I Z x := by
  refine le_antisymm ?_ (submanifoldTangentSubspace_le_smoothZariskiTangentSubspace Z x)
  obtain ⟨U, g, hU, hxU, hg, hZU, -, hker⟩ :=
    hZ.exists_local_submersion (by simp : (1 : ℕ∞ω) ≤ ∞) hx
  intro v hv
  rw [← hker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  funext i
  obtain ⟨b, -, hbU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (hU.mem_nhds hxU)
  let proj : (Fin (Module.finrank ℝ E - d) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ E - d) ↦ ℝ) i
  have hgi_smoothOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun z ↦ g z i) U :=
    proj.contDiff.contMDiff.comp_contMDiffOn hg
  let h : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun z ↦ b z * g z i, contMDiff_bump_mul_of_tsupport_subset b hU hbU hgi_smoothOn⟩
  have hh_vanish : ∀ z ∈ Z, h z = 0 := by
    intro z hzZ
    by_cases hzU : z ∈ U
    · have hgz : g z = 0 := by
        have hmem := Set.ext_iff.1 hZU z
        simp only [mem_inter_iff, hzZ, hzU, true_and, mem_ofPred_eq] at hmem
        exact hmem.1 trivial
      simp [h, hgz]
    · have hbz : b z = 0 :=
        Function.notMem_support.1 fun hbz ↦ hzU (hbU (subset_closure hbz))
      simp [h, hbz]
  have hh_germ : (h : M → ℝ) =ᶠ[𝓝 x] fun z ↦ g z i := by
    filter_upwards [b.eventuallyEq_one] with z hz
    simp [h, hz]
  have hdg : MDifferentiableAt I 𝓘(ℝ, Fin (Module.finrank ℝ E - d) → ℝ) g x :=
    (hg.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  have h0 : mvfderiv I h x v = 0 := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hv h hh_vanish, map_zero]
  rw [hh_germ.mvfderiv_eq] at h0
  change mvfderiv I (proj ∘ g) x v = 0 at h0
  rw [proj.mvfderiv_comp_apply hdg v, ContinuousLinearMap.proj_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply] at h0
  exact h0

/-- At every point `x ∈ Z` of a `d`-dimensional `C^∞` embedded submanifold `Z`, the smooth Zariski
tangent subspace has dimension `d`. -/
theorem finrank_smoothZariskiTangentSubspace_of_isEmbeddedSubmanifold [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] {d : ℕ} {Z : Set M}
    (hZ : IsEmbeddedSubmanifold I ∞ d Z) {x : M} (hx : x ∈ Z) :
    Module.finrank ℝ (smoothZariskiTangentSubspace I Z x) = d := by
  rw [smoothZariskiTangentSubspace_eq_submanifoldTangentSubspace hZ hx]
  exact hZ.finrank_submanifoldTangentSubspace (by simp : (1 : ℕ∞ω) ≤ ∞) hx

/-- At every point `x ∈ U` of an open subset `U ⊆ M`, the smooth Zariski tangent subspace is the
whole tangent space `⊤`. -/
theorem smoothZariskiTangentSubspace_of_isOpen [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    smoothZariskiTangentSubspace I U x = ⊤ := by
  rw [smoothZariskiTangentSubspace_eq_submanifoldTangentSubspace
    (isEmbeddedSubmanifold_isOpen (I := I) (r := ∞) hU) hx]
  exact submanifoldTangentSubspace_of_isOpen hU hx

/-- At every point `x : M`, the smooth Zariski tangent subspace of `Set.univ` is `⊤`. -/
@[simp]
theorem smoothZariskiTangentSubspace_univ [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] (x : M) :
    smoothZariskiTangentSubspace I (Set.univ : Set M) x = ⊤ :=
  smoothZariskiTangentSubspace_of_isOpen isOpen_univ (mem_univ x)

/-- At every point `x : M`, the smooth Zariski tangent subspace of the singleton `{x}` is `⊥`. -/
@[simp]
theorem smoothZariskiTangentSubspace_singleton [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] (x : M) :
    smoothZariskiTangentSubspace I ({x} : Set M) x = ⊥ := by
  rw [smoothZariskiTangentSubspace_eq_submanifoldTangentSubspace
    (isEmbeddedSubmanifold_singleton (I := I) (r := ∞) x) (mem_singleton x)]
  exact submanifoldTangentSubspace_singleton (I := I) (by simp : (1 : ℕ∞ω) ≤ ∞) x

end SubmanifoldComparison

/-! ### Local submanifold envelope -/

section LocalEnvelope

private theorem surjective_of_linearIndependent_dual {V : Type*} [AddCommGroup V] [Module ℝ V]
    {r : ℕ} {φ : Fin r → (V →ₗ[ℝ] ℝ)} (hli : LinearIndependent ℝ φ) :
    Surjective (fun v : V ↦ (fun i : Fin r ↦ φ i v)) := by
  let L : V →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun v i ↦ φ i v
      map_add' := fun u v ↦ funext fun i ↦ map_add (φ i) u v
      map_smul' := fun c v ↦ funext fun i ↦ map_smul (φ i) c v }
  change Surjective L
  rw [← LinearMap.dualMap_injective_iff]
  intro α₁ α₂ hα
  have hsub : α₁ - α₂ = 0 := by
    have hker : L.dualMap (α₁ - α₂) = 0 := by
      rw [map_sub, hα, sub_self]
    have hcomb : (∑ i : Fin r, (α₁ - α₂) (Pi.single i 1) • φ i) = 0 := by
      ext v
      have hv0 : (α₁ - α₂) (L v) = 0 := DFunLike.congr_fun hker v
      have hdecomp : L v = ∑ i : Fin r, φ i v • Pi.single i (1 : ℝ) := by
        ext j
        simp [L, Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hv0
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_smul,
        mul_comm, LinearMap.zero_apply] using hv0
    have hcoeff : ∀ i : Fin r, (α₁ - α₂) (Pi.single i 1) = 0 :=
      Fintype.linearIndependent_iff.1 hli _ hcomb
    refine LinearMap.ext fun w ↦ ?_
    have hw : w = ∑ i : Fin r, w i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum]
    simp [hcoeff]
  exact sub_eq_zero.1 hsub

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Local submanifold envelope** (Dall'Ara--Mongodi 2023, Proposition 2.6(c)). For any subset
`S ⊆ M` and any point `x ∈ S`, there exist an open neighborhood `U` of `x` and a `C^∞` embedded
submanifold `F ⊆ U` of dimension `finrank ℝ (smoothZariskiTangentSubspace I S x)` such that
`S ∩ U ⊆ F` and `submanifoldTangentSubspace I F x = smoothZariskiTangentSubspace I S x`. -/
theorem exists_isEmbeddedSubmanifold_superset_tangent_eq {S : Set M} {x : M} (hx : x ∈ S) :
    ∃ (U F : Set M),
      IsOpen U ∧ x ∈ U ∧ F ⊆ U ∧
      IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ (smoothZariskiTangentSubspace I S x)) F ∧
      S ∩ U ⊆ F ∧
      submanifoldTangentSubspace I F x = smoothZariskiTangentSubspace I S x := by
  -- Step 1: Set up the differential map on the vanishing ideal of `S` and identify its range `R`
  -- with the dual annihilator of `T := smoothZariskiTangentSubspace I S x`.
  let V := TangentSpace I x
  let T : Submodule ℝ V := smoothZariskiTangentSubspace I S x
  let d : ℕ := Module.finrank ℝ T
  let r : ℕ := Module.finrank ℝ E - d
  let IS : Submodule ℝ C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    { carrier := {f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ | ∀ y ∈ S, f y = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {f₁ f₂} hf₁ hf₂ y hy ↦ by
        simp [hf₁ y hy, hf₂ y hy]
      smul_mem' := fun c {f} hf y hy ↦ by
        simp [hf y hy] }
  let D : IS →ₗ[ℝ] (V →L[ℝ] ℝ) :=
    { toFun := fun f ↦ mfderiv I 𝓘(ℝ, ℝ) f.val x
      map_add' := fun f₁ f₂ ↦ by
        have hd₁ : MDifferentiableAt I 𝓘(ℝ, ℝ) f₁.val x :=
          (f₁.val.contMDiff.mdifferentiable (by simp)) x
        have hd₂ : MDifferentiableAt I 𝓘(ℝ, ℝ) f₂.val x :=
          (f₂.val.contMDiff.mdifferentiable (by simp)) x
        exact mfderiv_add hd₁ hd₂
      map_smul' := fun c f ↦ by
        ext v
        rw [RingHom.id_apply]
        have h1 : mvfderiv I (c • (f.val : M → ℝ)) x v = c • mvfderiv I (f.val : M → ℝ) x v := by
          rw [TauCeti.mvfderiv_const_smul_field (f.val : M → ℝ) x c, smul_apply]
        rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
          mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
          NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply] at h1
        exact h1 }
  let R : Submodule ℝ (V →L[ℝ] ℝ) := LinearMap.range D
  let toDual : (V →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ V :=
    { toFun := ContinuousLinearMap.toLinearMap
      invFun := LinearMap.toContinuousLinearMap
      left_inv := fun L ↦ by ext v; rfl
      right_inv := fun φ ↦ by ext v; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let W : Submodule ℝ (Module.Dual ℝ V) := Submodule.map toDual.toLinearMap R
  have hW_coann : W.dualCoannihilator = T := by
    ext v
    rw [Submodule.mem_dualCoannihilator]
    dsimp only [W, R]
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearMap.mem_range]
    refine ⟨fun h f hf ↦ h (toDual (mfderiv I 𝓘(ℝ, ℝ) f x))
      ⟨mfderiv I 𝓘(ℝ, ℝ) f x, ⟨⟨f, hf⟩, rfl⟩, rfl⟩, ?_⟩
    rintro h _ ⟨L, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
    exact h f hf
  have hfinW : Module.finrank ℝ W + d = Module.finrank ℝ E := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [hW_coann] at h
    exact h
  have hfinR : Module.finrank ℝ R = r := by
    have hRW : Module.finrank ℝ R = Module.finrank ℝ W := (toDual.submoduleMap R).finrank_eq
    omega
  -- Step 2: Lift a basis of `R` to global smooth functions `f : Fin r → IS` and assemble
  -- `g : M → (Fin r → ℝ)`.
  let b : Module.Basis (Fin r) ℝ R := Module.finBasisOfFinrankEq ℝ R hfinR
  have hex_f : ∀ i : Fin r, ∃ f : IS, mfderiv I 𝓘(ℝ, ℝ) f.val x = (b i).val :=
      fun i ↦ (b i).property
  let f : Fin r → IS := fun i ↦ Classical.choose (hex_f i)
  have hf_spec : ∀ i : Fin r, mfderiv I 𝓘(ℝ, ℝ) (f i).val x = (b i).val :=
    fun i ↦ Classical.choose_spec (hex_f i)
  let g : M → (Fin r → ℝ) := fun y i ↦ (f i).val y
  have hg_smooth : ContMDiff I 𝓘(ℝ, Fin r → ℝ) ∞ g :=
    contMDiff_pi_module_iff.2 fun i ↦ (f i).val.contMDiff
  have hg_mfderiv : ∀ (v : V) (i : Fin r),
      (mfderiv I 𝓘(ℝ, Fin r → ℝ) g x v) i = (b i).val v := by
    intro v i
    have hgd : MDifferentiableAt I 𝓘(ℝ, Fin r → ℝ) g x :=
      (hg_smooth.mdifferentiable (by simp)) x
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i
    have h1 : mvfderiv I (proj ∘ g) x v = (b i).val v := by
      change mvfderiv I (f i).val x v = (b i).val v
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
        hf_spec i]
      rfl
    rw [proj.mvfderiv_comp_apply hgd v, ContinuousLinearMap.proj_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply] at h1
    exact h1
  -- Step 3: Show `ker (mfderiv g x) = T` and `mfderiv g x` is surjective.
  have hker : LinearMap.ker (mfderiv I 𝓘(ℝ, Fin r → ℝ) g x).toLinearMap = T := by
    ext v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    change (fun i ↦ (mfderiv I 𝓘(ℝ, Fin r → ℝ) g x v) i) = 0 ↔ v ∈ T
    rw [funext_iff]
    simp only [Pi.zero_apply, hg_mfderiv]
    refine ⟨fun hv ↦ ?_, fun hv i ↦ ?_⟩
    · rw [← hW_coann, Submodule.mem_dualCoannihilator]
      rintro _ ⟨L, hLR, rfl⟩
      let u : R := ⟨L, hLR⟩
      have hu_eq : L = (∑ i : Fin r, b.repr u i • b i).val :=
        congrArg Subtype.val (b.sum_repr u).symm
      rw [hu_eq, Submodule.coe_sum, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
        change b.repr u i * (b i).val v = 0
        rw [hv i, mul_zero]
    · rw [← hf_spec i]
      exact hv (f i).val (f i).property
  have hsurj : Surjective (mfderiv I 𝓘(ℝ, Fin r → ℝ) g x) := by
    let φ : Fin r → (V →ₗ[ℝ] ℝ) := fun i ↦ (b i).val.toLinearMap
    have hli : LinearIndependent ℝ φ := by
      have h1 : LinearIndependent ℝ (fun i : Fin r ↦ (b i).val) :=
        (R.subtype).linearIndependent_iff_of_injOn
          (Subtype.coe_injective.injOn) |>.2 b.linearIndependent
      exact (toDual.toLinearMap).linearIndependent_iff_of_injOn
        (toDual.injective.injOn) |>.2 h1
    have hsurj_φ := surjective_of_linearIndependent_dual hli
    intro c
    obtain ⟨v, hv⟩ := hsurj_φ c
    refine ⟨v, funext fun i ↦ ?_⟩
    rw [hg_mfderiv]
    exact congrFun hv i
  -- Step 4: Apply the local submersion normal form on `domChart.source` to build `F`.
  have hsub := hg_smooth.contMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv
    isOpen_univ (mem_univ x) (by simp : (1 : ℕ∞ω) ≤ ∞) hsurj
  let U : Set M := hsub.domChart.source
  let F : Set M := {z ∈ U | g z = 0}
  have hU_open : IsOpen U := hsub.domChart.open_source
  have hxU : x ∈ U := hsub.mem_domChart_source
  have hFU : F ⊆ U := fun _ hz ↦ hz.1
  have hSUF : S ∩ U ⊆ F := by
    intro y ⟨hyS, hyU⟩
    refine ⟨hyU, funext fun i ↦ ?_⟩
    exact (f i).property y hyS
  have hF_emb : IsEmbeddedSubmanifold I ∞ d F := by
    refine isEmbeddedSubmanifold_of_local_submersion (by simp : (1 : ℕ∞ω) ≤ ∞)
      (Submodule.finrank_le T) fun y hyF ↦ ?_
    refine ⟨U, g, hU_open, hyF.1, hg_smooth.contMDiffOn, ?_, ?_⟩
    · ext z
      simp only [F, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩
    · exact hsub.surjective_mfderiv_of_mem (by simp) hyF.1
  have hF_tan : submanifoldTangentSubspace I F x = T := by
    have hFU_eq : F ∩ U = {z ∈ U | g z = 0} := by
      ext z
      simp only [F, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩
    have hxF : x ∈ F := hSUF ⟨hx, hxU⟩
    rw [submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
      (by simp : (1 : ℕ∞ω) ≤ ∞) hU_open hxU hxF hg_smooth.contMDiffOn hFU_eq hsurj, hker]
  exact ⟨U, F, hU_open, hxU, hFU, hF_emb, hSUF, hF_tan⟩

end LocalEnvelope

/-! ### Explicit model computations on `ℝ` -/

section Witnesses

/-- On `ℝ`, the smooth Zariski tangent subspace of `{0}` at `0` is `⊥`. -/
theorem smoothZariskiTangentSubspace_singleton_zero_real :
    smoothZariskiTangentSubspace 𝓘(ℝ) ({0} : Set ℝ) 0 = ⊥ :=
  smoothZariskiTangentSubspace_singleton (I := 𝓘(ℝ)) (0 : ℝ)

/-- On `ℝ`, the smooth Zariski tangent subspace of `Set.univ` at `0` is `⊤`. -/
theorem smoothZariskiTangentSubspace_univ_zero_real :
    smoothZariskiTangentSubspace 𝓘(ℝ) (Set.univ : Set ℝ) 0 = ⊤ :=
  smoothZariskiTangentSubspace_univ (I := 𝓘(ℝ)) (0 : ℝ)

/-- On `ℝ`, the smooth Zariski tangent subspace of the closed half-line `[0, ∞)` at `0` is `⊤`,
even though `[0, ∞)` is not an embedded submanifold of `ℝ`
(`Manifold.not_isEmbeddedSubmanifold_Ici`). Accordingly, the local submanifold envelope of `[0, ∞)`
at `0` is an open neighborhood `F = U` of dimension `1`. -/
theorem smoothZariskiTangentSubspace_Ici_zero_real :
    smoothZariskiTangentSubspace 𝓘(ℝ) (Set.Ici (0 : ℝ)) 0 = ⊤ := by
  rw [eq_top_iff]
  intro v _ f hf
  have hf0 : f 0 = 0 := hf 0 le_rfl
  have hf_diff : DifferentiableAt ℝ (f : ℝ → ℝ) 0 :=
    ((contMDiff_iff_contDiff.1 f.contMDiff).differentiable (by simp)) 0
  have hd1 : HasDerivWithinAt (f : ℝ → ℝ) (deriv (f : ℝ → ℝ) 0) (Set.Ioi (0 : ℝ)) 0 :=
    hf_diff.hasDerivAt.hasDerivWithinAt
  have hd2 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Ioi (0 : ℝ)) 0 :=
    hasDerivWithinAt_const 0 (Set.Ioi (0 : ℝ)) 0
  have hev : (f : ℝ → ℝ) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hf t (le_of_lt ht)
  have huniq : ContinuousLinearMap.toSpanSingleton ℝ (deriv (f : ℝ → ℝ) 0) =
      ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) :=
    (uniqueDiffWithinAt_Ioi 0).eq
      (hd1.congr_of_eventuallyEq hev.symm (by simp [hf0])) hd2
  have hderiv0 : deriv (f : ℝ → ℝ) 0 = 0 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, mul_zero] using
      congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) huniq
  have h1 : mvfderiv 𝓘(ℝ) f 0 v = 0 := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hf_diff.hasDerivAt.hasFDerivAt.fderiv, hderiv0,
      ContinuousLinearMap.toSpanSingleton_zero]
    rfl
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply] at h1
  exact h1

end Witnesses

end PaperLib.Manifold
