/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.LocallyConvex.CompactInductiveLimit
import TauCeti.Analysis.LocallyConvex.FinalTopology
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Compactness, Factoring, and Sequential Convergence in Silva Spaces

Let $B_0 \xrightarrow{T_0} B_1 \xrightarrow{T_1} B_2 \to \cdots$ be a sequence of normed spaces
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with compact (or weakly compact) linear bonding
maps $T_n \colon B_n \to B_{n+1}$, and let $L$ be an inductive limit of the spectrum via
compatible continuous injective linear maps $\iota_n \colon B_n \to L$ ($\iota_{n+1} \circ T_n =
\iota_n$) covering $L$, with separating continuous dual and the final functional property (every
linear functional $\psi \colon L \to \mathbb{K}$ with all $\psi \circ \iota_n$ continuous is
continuous). Such spaces are known as *Silva spaces*, *DFS spaces*, or *$(LN^\ast)$ spaces*.

This module establishes the classical compactness, continuous-factoring, and weak-to-strong
sequential convergence theory of Silva spaces:

1. **Weak regularity**: applying Komatsu's regularity theorem directly to the weak space
   $(L, \sigma(L, L'))$ shows that for weakly compact bonding maps, a subset of $L$ is weakly
   von Neumann bounded if and only if it lies in the image of a closed ball of a single step $B_j$,
   hence if and only if it is strongly von Neumann bounded.
2. **Characterization of strong and weak compact sets**: when every $T_n$ is compact, a subset
   $K \subseteq L$ is weakly compact if and only if it is the image $\iota_j(K')$ of a compact
   subset $K' \subseteq B_j$ of a single step, and if and only if $K$ is strongly compact in $L$.
3. **Factoring of continuous maps from compact spaces**: every (strongly or weakly) continuous map
   from a compact set $s \subseteq X$ (or a compact space $X$) into $L$ factors through a single
   step $B_j$ as a norm-continuous map; in particular, weak and strong continuity coincide on
   compact domains.
4. **Sequential convergence and the Schur property**: a sequence in $L$ converges strongly if and
   only if it converges weakly, and if and only if it lifts to a norm-convergent sequence in a
   single step $B_j$.
5. **Non-vacuity and sharpness**: an infinite-dimensional exponentially weighted $\ell^2$ Silva
   space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ jointly satisfies all hypotheses, whereas
   the constant spectrum on $\ell^2(\mathbb{N}, \mathbb{K})$ with identity bonding maps shows that
   compactness of $T_n$ cannot be omitted for either weak-to-strong sequential convergence or
   weak-to-strong compactness.

## Main declarations

- `LocallyConvex.isVonNBounded_weakSpace_iff_exists_subset_image_closedBall`,
  `LocallyConvex.isVonNBounded_weakSpace_iff_isVonNBounded`: weak regularity of weakly compact
  inductive limits.
- `LocallyConvex.isCompact_weakSpace_iff_exists_isCompact_step`,
  `LocallyConvex.isCompact_iff_exists_isCompact_step`,
  `LocallyConvex.isCompact_weakSpace_iff_isCompact`: step characterization and weak/strong
  coincidence of compact sets in Silva spaces.
- `LocallyConvex.continuousOn_weakSpace_of_isCompact_factors`,
  `LocallyConvex.continuousOn_of_isCompact_factors`,
  `LocallyConvex.continuous_weakSpace_of_compact_factors`,
  `LocallyConvex.continuous_of_compact_factors`,
  `LocallyConvex.continuousOn_weakSpace_iff_continuousOn`,
  `LocallyConvex.continuous_weakSpace_iff_continuous`: factoring and weak/strong equivalence of
  continuous maps on compact domains.
- `LocallyConvex.tendsto_weakSpace_iff_exists_tendsto_step`,
  `LocallyConvex.tendsto_iff_exists_tendsto_step`,
  `LocallyConvex.tendsto_weakSpace_iff_tendsto`: step lifting and weak-to-strong equivalence of
  sequential convergence in Silva spaces.
- `LocallyConvex.exists_infiniteDimensional_compactInductiveLimit`,
  `LocallyConvex.sharpness_noncompact_lp_two`: infinite-dimensional non-vacuity and sharpness
  witnesses over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$.

## References

- J. Sebastião e Silva, *Su certe classi di spazi localmente convessi importanti per le
  applicazioni*, Rend. Mat. e Appl. (5) 14 (1955), 388–410.
- I. M. Gel'fand and G. E. Shilov, *Generalized Functions*, Vol. 2: *Spaces of Fundamental and
  Generalized Functions*, Academic Press, 1968.
- H. Komatsu, *Projective and injective limits of weakly compact sequences of locally convex
  spaces*, J. Math. Soc. Japan 19 (1967), 366–383.
* D. Alpay, P. Cerejeiras, U. Kähler, *Generalized Grassmann algebras and applications to
  stochastic processes*, arXiv:2103.11449 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace LocallyConvex

section InternalHelpers

/-- A continuous injection from a compact subset into a Hausdorff space restricts to a
homeomorphism onto its image. -/
private noncomputable def homeoImageOfCompact {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {φ : Y → Z} (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ)
    {K' : Set Y} (hK' : IsCompact K') : K' ≃ₜ (φ '' K') := by
  have : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
  let e : K' ≃ (φ '' K') :=
    Equiv.ofBijective (fun y : K' ↦ ⟨φ y.val, mem_image_of_mem φ y.property⟩)
      ⟨fun a b hab ↦ Subtype.ext (hφ_inj (congr_arg Subtype.val hab)),
       fun ⟨_, y, hy, rfl⟩ ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    ((hφ_cont.comp continuous_subtypeVal).subtype_mk _)

end InternalHelpers

section WeakRegularity

variable {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → Type*}
  [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)]
  {T : ∀ n, B n →L[𝕜] B (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L] [SeparatingDual 𝕜 L]
  {ι : ∀ n, B n →L[𝕜] L}

/-- **Weak regularity of weakly compact inductive limits.** In an inductive limit $L$ of normed
spaces $(B_n)$ with weakly compact bonding maps $T_n$, compatible injective maps $\iota_n$ covering
$L$, separating continuous dual, and final functional continuity, a subset $A \subseteq L$ is
von Neumann bounded in the weak topology $\sigma(L, L')$ if and only if $A$ lies in the image of a
closed ball of a single step $B_j$. -/
theorem isVonNBounded_weakSpace_iff_exists_subset_image_closedBall
    (hT : ∀ n, (T n).IsWeaklyCompact)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {A : Set L} :
    Bornology.IsVonNBounded 𝕜 (toWeakSpace 𝕜 L '' A) ↔
      ∃ j : ℕ, ∃ R : ℝ, A ⊆ ι j '' closedBall 0 R := by
  let ιw : ∀ n, B n →L[𝕜] WeakSpace 𝕜 L := fun n ↦ (toWeakSpaceCLM 𝕜 L).comp (ι n)
  have hιw : ∀ n, (ιw (n + 1)).comp (T n) = ιw n := fun n ↦ by
    ext x
    change toWeakSpaceCLM 𝕜 L (((ι (n + 1)).comp (T n)) x) = toWeakSpaceCLM 𝕜 L (ι n x)
    rw [hι n]
  have hinjw : ∀ n, Function.Injective (ιw n) := fun n ↦
    (toWeakSpaceCLM_bijective (𝕜 := 𝕜) (E := L)).1.comp (hinj n)
  have hcoverw : ∀ x : WeakSpace 𝕜 L, ∃ n, ∃ y, ιw n y = x := fun x ↦ by
    obtain ⟨n, y, hy⟩ := hcover ((toWeakSpace 𝕜 L).symm x)
    exact ⟨n, y, by simpa [ιw, toWeakSpaceCLM_apply] using congr_arg (toWeakSpace 𝕜 L) hy⟩
  have hfinalw : ∀ ψ : WeakSpace 𝕜 L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ιw n)) → Continuous ψ := by
    intro ψ hψ
    let ψ₀ : L →ₗ[𝕜] 𝕜 := ψ.comp (toWeakSpace 𝕜 L).toLinearMap
    have hψ₀ : Continuous ψ₀ := hfinal ψ₀ fun n ↦ by
      simpa [ψ₀, ιw, Function.comp_def, toWeakSpaceCLM_apply] using hψ n
    let φ : StrongDual 𝕜 L := ⟨ψ₀, hψ₀⟩
    have hEq : (ψ : WeakSpace 𝕜 L → 𝕜) = fun x : WeakSpace 𝕜 L ↦ WeakSpace.pairing 𝕜 L x φ := by
      ext x
      rw [← WeakSpace.pairing_apply_apply]
      exact (congrArg ψ ((toWeakSpace 𝕜 L).apply_symm_apply x)).symm
    rw [hEq]
    exact LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 L) φ
  rw [TauCeti.isVonNBounded_iff_exists_subset_image_closedBall hT hιw hinjw hcoverw hfinalw]
  refine exists_congr fun j ↦ exists_congr fun R ↦ ?_
  have himg : ιw j '' closedBall 0 R = toWeakSpace 𝕜 L '' (ι j '' closedBall 0 R) := by
    ext x
    simp [ιw, toWeakSpaceCLM_apply]
  rw [himg, image_subset_image_iff (toWeakSpace 𝕜 L).injective]

/-- In a weakly compact inductive limit $L$ with separating continuous dual and final functional
continuity, a subset $A \subseteq L$ is weakly von Neumann bounded if and only if it is strongly
von Neumann bounded. -/
theorem isVonNBounded_weakSpace_iff_isVonNBounded
    (hT : ∀ n, (T n).IsWeaklyCompact)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {A : Set L} :
    Bornology.IsVonNBounded 𝕜 (toWeakSpace 𝕜 L '' A) ↔ Bornology.IsVonNBounded 𝕜 A :=
  (isVonNBounded_weakSpace_iff_exists_subset_image_closedBall hT hι hinj hcover hfinal).trans
    (TauCeti.isVonNBounded_iff_exists_subset_image_closedBall hT hι hinj hcover hfinal).symm

end WeakRegularity

section CompactnessAndConvergence

variable {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → Type*}
  [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)]
  {T : ∀ n, B n →L[𝕜] B (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L] [SeparatingDual 𝕜 L]
  {ι : ∀ n, B n →L[𝕜] L}

/-- **Weak compactness in a Silva space.** A subset $K \subseteq L$ of a compact inductive limit
is compact in the weak topology $\sigma(L, L')$ if and only if $K = \iota_j(K')$ for some compact
subset $K' \subseteq B_j$ of a single step $B_j$. -/
theorem isCompact_weakSpace_iff_exists_isCompact_step
    (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {K : Set L} :
    IsCompact (toWeakSpace 𝕜 L '' K) ↔
      ∃ j : ℕ, ∃ K' : Set (B j), IsCompact K' ∧ ι j '' K' = K := by
  constructor
  · intro hK
    have hK_bdd : Bornology.IsVonNBounded 𝕜 (toWeakSpace 𝕜 L '' K) := hK.isVonNBounded 𝕜
    obtain ⟨j, R, hKR⟩ :=
      (isVonNBounded_weakSpace_iff_exists_subset_image_closedBall
        (fun n ↦ (hT n).isWeaklyCompact) hι hinj hcover hfinal).mp hK_bdd
    obtain ⟨C, hC_comp, hTC⟩ := (hT j).image_closedBall_subset_compact R
    have hKC : K ⊆ ι (j + 1) '' C := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hKR hx
      exact ⟨T j y, hTC (mem_image_of_mem (T j) hy),
        congr_arg (fun f : B j →L[𝕜] L ↦ f y) (hι j)⟩
    let ιw : B (j + 1) →L[𝕜] WeakSpace 𝕜 L := (toWeakSpaceCLM 𝕜 L).comp (ι (j + 1))
    have hpre_eq : ι (j + 1) ⁻¹' K = ιw ⁻¹' (toWeakSpace 𝕜 L '' K) := by
      ext z
      simp only [mem_preimage, ιw, ContinuousLinearMap.comp_apply, toWeakSpaceCLM_apply,
        mem_image, (toWeakSpace 𝕜 L).injective.eq_iff, exists_eq_right]
    have hpre_closed : IsClosed (ι (j + 1) ⁻¹' K) := by
      rw [hpre_eq]
      exact hK.isClosed.preimage ιw.continuous
    refine ⟨j + 1, C ∩ ι (j + 1) ⁻¹' K, hC_comp.inter_right hpre_closed, ?_⟩
    refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rcases hx with ⟨z, ⟨_, hz⟩, rfl⟩
      exact hz
    · obtain ⟨z, hzC, rfl⟩ := hKC hx
      exact ⟨z, ⟨hzC, hx⟩, rfl⟩
  · rintro ⟨j, K', hK', rfl⟩
    have himg : toWeakSpace 𝕜 L '' (ι j '' K') = ((toWeakSpaceCLM 𝕜 L).comp (ι j)) '' K' := by
      ext x
      simp [toWeakSpaceCLM_apply]
    rw [himg]
    exact hK'.image ((toWeakSpaceCLM 𝕜 L).comp (ι j)).continuous

/-- **Compactness in a Silva space.** A subset $K \subseteq L$ of a compact inductive limit is
compact if and only if $K = \iota_j(K')$ for some compact subset $K' \subseteq B_j$ of a single
step $B_j$. -/
theorem isCompact_iff_exists_isCompact_step
    (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {K : Set L} :
    IsCompact K ↔ ∃ j : ℕ, ∃ K' : Set (B j), IsCompact K' ∧ ι j '' K' = K := by
  refine ⟨fun hK ↦ ?_, fun ⟨j, K', hK', hK'_eq⟩ ↦ hK'_eq ▸ hK'.image (ι j).continuous⟩
  have hKw : IsCompact (toWeakSpace 𝕜 L '' K) := hK.image WeakSpace.continuous_toWeakSpace
  exact (isCompact_weakSpace_iff_exists_isCompact_step hT hι hinj hcover hfinal).mp hKw

/-- **Coincidence of weak and strong compactness in a Silva space.** A subset $K \subseteq L$ of a
compact inductive limit is compact in $(L, \sigma(L, L'))$ if and only if it is compact in $L$. -/
theorem isCompact_weakSpace_iff_isCompact
    (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {K : Set L} :
    IsCompact (toWeakSpace 𝕜 L '' K) ↔ IsCompact K :=
  (isCompact_weakSpace_iff_exists_isCompact_step hT hι hinj hcover hfinal).trans
    (isCompact_iff_exists_isCompact_step hT hι hinj hcover hfinal).symm

/-- **Factoring of weakly continuous maps on compact sets.** Every weakly continuous map
$f \colon X \to L$ on a compact subset $s \subseteq X$ factors through a single step $B_j$ as a
norm-continuous map on $s$. -/
theorem continuousOn_weakSpace_of_isCompact_factors
    (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {f : X → L} (hf : ContinuousOn (fun x ↦ toWeakSpace 𝕜 L (f x)) s) :
    ∃ j : ℕ, ∃ g : X → B j, ContinuousOn g s ∧ ∀ x ∈ s, ι j (g x) = f x := by
  classical
  have hK_w : IsCompact (toWeakSpace 𝕜 L '' (f '' s)) := by
    rw [image_image]
    exact hs.image_of_continuousOn hf
  obtain ⟨j, K', hK', hK'_eq⟩ :=
    (isCompact_weakSpace_iff_exists_isCompact_step hT hι hinj hcover hfinal).mp hK_w
  let φ : B j →L[𝕜] WeakSpace 𝕜 L := (toWeakSpaceCLM 𝕜 L).comp (ι j)
  have hφ_inj : Function.Injective φ :=
    (toWeakSpaceCLM_bijective (𝕜 := 𝕜) (E := L)).1.comp (hinj j)
  let h := homeoImageOfCompact φ.continuous hφ_inj hK'
  have hmem : ∀ x ∈ s, toWeakSpace 𝕜 L (f x) ∈ φ '' K' := fun x hx ↦ by
    have hfx : f x ∈ ι j '' K' := hK'_eq.symm ▸ mem_image_of_mem f hx
    rcases hfx with ⟨y, hy, hyx⟩
    exact ⟨y, hy, by simp [φ, toWeakSpaceCLM_apply, hyx]⟩
  let fsub : s → φ '' K' := fun x ↦ ⟨toWeakSpace 𝕜 L (f x.val), hmem x.val x.property⟩
  have hfsub : Continuous fsub := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  let g : X → B j := fun x ↦ if hx : x ∈ s then (h.symm (fsub ⟨x, hx⟩)).val else 0
  refine ⟨j, g, ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hres : s.domRestrict g = fun x : s ↦ (h.symm (fsub x)).val := by
      ext x
      simp [g]
    rw [hres]
    exact continuous_subtypeVal.comp (h.symm.continuous.comp hfsub)
  · apply (toWeakSpace 𝕜 L).injective
    have hval : φ (g x) = (h (h.symm (fsub ⟨x, hx⟩))).val := by
      simp only [g, hx, ↓reduceDIte]
      rfl
    simpa [φ, toWeakSpaceCLM_apply, fsub] using hval

/-- **Factoring of continuous maps on compact sets.** Every continuous map $f \colon X \to L$ on a
compact subset $s \subseteq X$ into a Silva space factors through a single step $B_j$ as a
norm-continuous map on $s$. -/
theorem continuousOn_of_isCompact_factors
    (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {f : X → L} (hf : ContinuousOn f s) :
    ∃ j : ℕ, ∃ g : X → B j, ContinuousOn g s ∧ ∀ x ∈ s, ι j (g x) = f x :=
  continuousOn_weakSpace_of_isCompact_factors hT hι hinj hcover hfinal hs
    ((toWeakSpaceCLM 𝕜 L).continuous.comp_continuousOn hf)

/-- **Factoring of weakly continuous maps from compact spaces.** Every weakly continuous map from a
compact topological space $X$ into a Silva space $L$ factors continuously through a single step
$B_j$. -/
theorem continuous_weakSpace_of_compact_factors
    (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → L} (hf : Continuous fun x ↦ toWeakSpace 𝕜 L (f x)) :
    ∃ j : ℕ, ∃ g : X → B j, Continuous g ∧ ∀ x, ι j (g x) = f x := by
  obtain ⟨j, g, hg_on, hgf⟩ :=
    continuousOn_weakSpace_of_isCompact_factors hT hι hinj hcover hfinal isCompact_univ
      hf.continuousOn
  exact ⟨j, g, continuousOn_univ.mp hg_on, fun x ↦ hgf x (mem_univ x)⟩

/-- **Factoring of continuous maps from compact spaces.** Every continuous map from a compact
topological space $X$ into a Silva space $L$ factors continuously through a single step $B_j$. -/
theorem continuous_of_compact_factors
    (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → L} (hf : Continuous f) :
    ∃ j : ℕ, ∃ g : X → B j, Continuous g ∧ ∀ x, ι j (g x) = f x :=
  continuous_weakSpace_of_compact_factors hT hι hinj hcover hfinal
    ((toWeakSpaceCLM 𝕜 L).continuous.comp hf)

/-- On any compact subset $s \subseteq X$, a map $f \colon X \to L$ into a Silva space is weakly
continuous on $s$ if and only if it is strongly continuous on $s$. -/
theorem continuousOn_weakSpace_iff_continuousOn
    (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s) {f : X → L} :
    ContinuousOn (fun x ↦ toWeakSpace 𝕜 L (f x)) s ↔ ContinuousOn f s := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ (toWeakSpaceCLM 𝕜 L).continuous.comp_continuousOn hf⟩
  obtain ⟨j, g, hg, hgf⟩ :=
    continuousOn_weakSpace_of_isCompact_factors hT hι hinj hcover hfinal hs hf
  exact ((ι j).continuous.comp_continuousOn hg).congr fun x hx ↦ (hgf x hx).symm

/-- On any compact space $X$, a map $f \colon X \to L$ into a Silva space is weakly continuous if
and only if it is strongly continuous. -/
theorem continuous_weakSpace_iff_continuous
    (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {f : X → L} :
    Continuous (fun x ↦ toWeakSpace 𝕜 L (f x)) ↔ Continuous f := by
  simpa only [continuousOn_univ] using
    continuousOn_weakSpace_iff_continuousOn hT hι hinj hcover hfinal isCompact_univ (f := f)

/-- **Step lifting of weakly convergent sequences in a Silva space.** A sequence $(u_k)$ in a
compact inductive limit $L$ converges weakly to $x \in L$ if and only if it lifts to a sequence
$(v_k)$ in a single step $B_j$ converging in norm to $y \in B_j$ with $\iota_j(y) = x$. -/
theorem tendsto_weakSpace_iff_exists_tendsto_step
    (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {u : ℕ → L} {x : L} :
    Tendsto (fun k ↦ toWeakSpace 𝕜 L (u k)) atTop (𝓝 (toWeakSpace 𝕜 L x)) ↔
      ∃ j : ℕ, ∃ v : ℕ → B j, ∃ y : B j,
        Tendsto v atTop (𝓝 y) ∧ (∀ k, ι j (v k) = u k) ∧ ι j y = x := by
  constructor
  · intro hu
    let K : Set L := insert x (range u)
    have hK_w : IsCompact (toWeakSpace 𝕜 L '' K) := by
      have himg : toWeakSpace 𝕜 L '' K =
          insert (toWeakSpace 𝕜 L x) (range fun k ↦ toWeakSpace 𝕜 L (u k)) := by
        rw [image_insert_eq, ← range_comp]
        rfl
      rw [himg]
      exact hu.isCompact_insert_range
    obtain ⟨j, K', hK', hK'_eq⟩ :=
      (isCompact_weakSpace_iff_exists_isCompact_step hT hι hinj hcover hfinal).mp hK_w
    let φ : B j →L[𝕜] WeakSpace 𝕜 L := (toWeakSpaceCLM 𝕜 L).comp (ι j)
    have hφ_inj : Function.Injective φ :=
      (toWeakSpaceCLM_bijective (𝕜 := 𝕜) (E := L)).1.comp (hinj j)
    let h := homeoImageOfCompact φ.continuous hφ_inj hK'
    have hmem : ∀ z ∈ K, toWeakSpace 𝕜 L z ∈ φ '' K' := fun z hz ↦ by
      rcases hK'_eq.symm.subset hz with ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
    let usub : ℕ → φ '' K' := fun k ↦
      ⟨toWeakSpace 𝕜 L (u k), hmem (u k) (mem_insert_of_mem x ⟨k, rfl⟩)⟩
    let xsub : φ '' K' := ⟨toWeakSpace 𝕜 L x, hmem x (mem_insert x _)⟩
    have husub : Tendsto usub atTop (𝓝 xsub) := tendsto_subtype_rng.mpr hu
    refine ⟨j, fun k ↦ (h.symm (usub k)).val, (h.symm xsub).val, ?_, fun k ↦ ?_, ?_⟩
    · exact ((continuous_subtypeVal.comp h.symm.continuous).tendsto xsub).comp husub
    · apply (toWeakSpace 𝕜 L).injective
      have hval : φ (h.symm (usub k)).val = (h (h.symm (usub k))).val := rfl
      simpa [φ, toWeakSpaceCLM_apply, usub] using hval
    · apply (toWeakSpace 𝕜 L).injective
      have hval : φ (h.symm xsub).val = (h (h.symm xsub)).val := rfl
      simpa [φ, toWeakSpaceCLM_apply, xsub] using hval
  · rintro ⟨j, v, y, hv, hvu, hy⟩
    have hcont := ((toWeakSpaceCLM 𝕜 L).comp (ι j)).continuous.tendsto y
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, toWeakSpaceCLM_apply,
      hvu, hy] using hcont.comp hv

/-- **Step lifting of convergent sequences in a Silva space.** A sequence $(u_k)$ in a compact
inductive limit $L$ converges to $x \in L$ if and only if it lifts to a sequence $(v_k)$ in a
single step $B_j$ converging in norm to $y \in B_j$ with $\iota_j(y) = x$. -/
theorem tendsto_iff_exists_tendsto_step
    (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {u : ℕ → L} {x : L} :
    Tendsto u atTop (𝓝 x) ↔
      ∃ j : ℕ, ∃ v : ℕ → B j, ∃ y : B j,
        Tendsto v atTop (𝓝 y) ∧ (∀ k, ι j (v k) = u k) ∧ ι j y = x := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · exact (tendsto_weakSpace_iff_exists_tendsto_step hT hι hinj hcover hfinal).mp
      (((toWeakSpaceCLM 𝕜 L).continuous.tendsto x).comp hu)
  · rintro ⟨j, v, y, hv, hvu, hy⟩
    simpa only [Function.comp_def, hvu, hy] using ((ι j).continuous.tendsto y).comp hv

/-- **Schur property of Silva spaces.** A sequence $(u_k)$ in a compact inductive limit $L$
converges weakly to $x \in L$ if and only if it converges strongly to $x \in L$. -/
theorem tendsto_weakSpace_iff_tendsto
    (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {u : ℕ → L} {x : L} :
    Tendsto (fun k ↦ toWeakSpace 𝕜 L (u k)) atTop (𝓝 (toWeakSpace 𝕜 L x)) ↔
      Tendsto u atTop (𝓝 x) :=
  (tendsto_weakSpace_iff_exists_tendsto_step hT hι hinj hcover hfinal).trans
    (tendsto_iff_exists_tendsto_step hT hι hinj hcover hfinal).symm

end CompactnessAndConvergence

section Witnesses

private noncomputable def halfPowCoeff (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  lp.ofAntitone 𝕜 (c := fun m ↦ ((1 / 2 : ℝ≥0) ^ m)) fun _ _ hmn ↦
    pow_le_pow_of_le_one zero_le (by norm_num) hmn

private lemma halfPowCoeff_apply (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    halfPowCoeff 𝕜 m = (((1 / 2 : ℝ) ^ m : ℝ) : 𝕜) :=
  (lp.ofAntitone_apply 𝕜 _ m).trans (by push_cast; rfl)

private noncomputable def halfPowDiagCLM (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  lp.diagonalCLM (p := 2) (halfPowCoeff 𝕜)

private lemma isCompactOperator_halfPowDiagCLM (𝕜 : Type*) [RCLike 𝕜] :
    IsCompactOperator (halfPowDiagCLM 𝕜) := by
  refine lp.isCompactOperator_diagonalCLM (halfPowCoeff 𝕜) ?_
  rw [Nat.cofinite_eq_atTop]
  have hnorm : (fun m : ℕ ↦ ‖halfPowCoeff 𝕜 m‖) = fun m : ℕ ↦ (1 / 2 : ℝ) ^ m := by
    ext m
    rw [halfPowCoeff_apply, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  rw [hnorm]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma halfPowDiagCLM_pow_apply (𝕜 : Type*) [RCLike 𝕜] (k : ℕ)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) (m : ℕ) :
    (((halfPowDiagCLM 𝕜) ^ k) x) m = (((1 / 2 : ℝ) ^ (k * m) : ℝ) : 𝕜) * x m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (lp.diagonalCLM (p := 2) (halfPowCoeff 𝕜) (((halfPowDiagCLM 𝕜) ^ k) x)) m = _
    rw [lp.diagonalCLM_apply, halfPowCoeff_apply, ih, ← mul_assoc]
    congr 1
    rw [← map_mul, ← pow_add, Nat.succ_mul, add_comm]

/-- **Infinite-dimensional non-vacuity witness.** Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
the exponentially weighted sequence inductive limit of $\ell^2(\mathbb{N}, \mathbb{K})$ with
compact diagonal bonding maps $(T_n x)_m = 2^{-m} x_m$ is an infinite-dimensional Hausdorff locally
convex space jointly satisfying all hypotheses of the compactness, continuous-factoring, and
sequential-convergence theorems of this module. -/
theorem exists_infiniteDimensional_compactInductiveLimit (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (T : ∀ _ : ℕ, lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)
      (L : Submodule 𝕜 (ℕ → 𝕜))
      (tL : TopologicalSpace L) (_ : @IsTopologicalAddGroup L tL _)
      (_ : @ContinuousSMul 𝕜 L _ _ tL) (_ : @LocallyConvexSpace ℝ L _ _ _ _ tL)
      (_ : @SeparatingDual 𝕜 L _ _ tL _ _)
      (ι : ∀ _ : ℕ, @ContinuousLinearMap 𝕜 𝕜 _ _ (RingHom.id 𝕜)
        (lp (fun _ : ℕ ↦ 𝕜) 2) _ _ L tL _ _ _),
      ¬ FiniteDimensional 𝕜 L ∧
      (∀ n, IsCompactOperator (T n)) ∧
      (∀ n, (ι (n + 1)).comp (T n) = ι n) ∧
      (∀ n, Function.Injective (ι n)) ∧
      (∀ x : L, ∃ n, ∃ y, ι n y = x) ∧
      (∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → @Continuous L 𝕜 tL _ ψ) := by
  let D : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 := halfPowDiagCLM 𝕜
  let L : Submodule 𝕜 (ℕ → 𝕜) :=
    { carrier := {f : ℕ → 𝕜 | ∃ n : ℕ, ∃ x : lp (fun _ : ℕ ↦ 𝕜) 2,
        ∀ m : ℕ, f m = (((2 : ℝ) ^ (n * m) : ℝ) : 𝕜) * x m}
      zero_mem' := ⟨0, 0, fun m ↦ by simp⟩
      add_mem' := by
        rintro f₁ f₂ ⟨n₁, x₁, hf₁⟩ ⟨n₂, x₂, hf₂⟩
        let N := max n₁ n₂
        refine ⟨N, (D ^ (N - n₁)) x₁ + (D ^ (N - n₂)) x₂, fun m ↦ ?_⟩
        simp only [Pi.add_apply, FunLike.coe_add, hf₁ m, hf₂ m, mul_add]
        have hstep (k n : ℕ) (hkn : n ≤ k) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
            (((2 : ℝ) ^ (k * m) : ℝ) : 𝕜) * ((D ^ (k - n)) x m) =
              (((2 : ℝ) ^ (n * m) : ℝ) : 𝕜) * x m := by
          rw [halfPowDiagCLM_pow_apply, ← mul_assoc, ← map_mul]
          congr 2
          have hpow : (2 : ℝ) ^ (k * m) * (1 / 2 : ℝ) ^ ((k - n) * m) = (2 : ℝ) ^ (n * m) := by
            rw [one_div, inv_pow, mul_inv_eq_iff_eq_mul₀ (by positivity), ← pow_add,
              ← add_mul, Nat.add_sub_of_le hkn]
          exact hpow
        rw [hstep N n₁ (le_max_left n₁ n₂) x₁, hstep N n₂ (le_max_right n₁ n₂) x₂]
      smul_mem' := by
        rintro c f ⟨n, x, hf⟩
        refine ⟨n, c • x, fun m ↦ ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, FunLike.coe_smul, hf m]
        ring }
  let j : ∀ _ : ℕ, lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] L := fun n ↦
    { toFun x := ⟨fun m ↦ (((2 : ℝ) ^ (n * m) : ℝ) : 𝕜) * x m, ⟨n, x, fun _ ↦ rfl⟩⟩
      map_add' x y := Subtype.ext (funext fun m ↦ by simp [mul_add])
      map_smul' c x := Subtype.ext (funext fun m ↦ by simp; ring) }
  let tL : TopologicalSpace L :=
    TauCeti.finalLocallyConvexTopology (fun n ↦ (j n).restrictScalars ℝ)
  let _ : TopologicalSpace L := tL
  have htadd : IsTopologicalAddGroup L := inferInstance
  have htsmul : ContinuousSMul 𝕜 L :=
    TauCeti.FinalLocallyConvexTopology.continuousSMul
      (fun n ↦ (j n).restrictScalars ℝ) fun n c x ↦ (j n).map_smul c x
  have htlc : LocallyConvexSpace ℝ L := inferInstance
  let ι : ∀ _ : ℕ, lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] L := fun n ↦
    { toLinearMap := j n
      cont := TauCeti.FinalLocallyConvexTopology.continuous (fun k ↦ (j k).restrictScalars ℝ) n }
  have hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ :=
    fun ψ hψ ↦ (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun k ↦ (j k).restrictScalars ℝ) ψ).mpr hψ
  have htsep : SeparatingDual 𝕜 L := by
    refine ⟨fun {f} hf ↦ ?_⟩
    have hex : ∃ m : ℕ, f.val m ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (Subtype.ext (funext h))
    obtain ⟨m, hm⟩ := hex
    let ev : L →ₗ[𝕜] 𝕜 :=
      { toFun g := g.val m
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hev_cont : Continuous ev := hfinal ev fun n ↦ by
      have hcomp : (ev ∘ ι n) = fun x : lp (fun _ : ℕ ↦ 𝕜) 2 ↦
          (((2 : ℝ) ^ (n * m) : ℝ) : 𝕜) * lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 m x := rfl
      rw [hcomp]
      exact continuous_const.mul (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 m).continuous
    exact ⟨⟨ev, hev_cont⟩, hm⟩
  have hinj : ∀ n, Function.Injective (ι n) := fun n x y hxy ↦ by
    ext m
    have hm : (((2 : ℝ) ^ (n * m) : ℝ) : 𝕜) * x m = (((2 : ℝ) ^ (n * m) : ℝ) : 𝕜) * y m :=
      congr_fun (congr_arg Subtype.val hxy) m
    have hne : (((2 : ℝ) ^ (n * m) : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast (pow_pos (by norm_num : (0 : ℝ) < 2) (n * m)).ne'
    exact mul_left_cancel₀ hne hm
  have hinf : ¬ FiniteDimensional 𝕜 L := by
    intro hfin
    have hli : LinearIndependent 𝕜 (fun m : ℕ ↦ j 0 (lp.single 2 m (1 : 𝕜))) :=
      (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := 𝕜) (p := 2)).map' (j 0)
        (LinearMap.ker_eq_bot.mpr (hinj 0))
    have hli_fin := hli.comp (Fin.val : Fin (Module.finrank 𝕜 L + 1) → ℕ) Fin.val_injective
    have hle := hli_fin.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    omega
  refine ⟨fun _ ↦ D, L, tL, htadd, htsmul, htlc, htsep, ι, hinf,
    fun _ ↦ isCompactOperator_halfPowDiagCLM 𝕜, fun n ↦ ?_, hinj, fun f ↦ ?_, hfinal⟩
  · ext x m
    change (((2 : ℝ) ^ ((n + 1) * m) : ℝ) : 𝕜) * (D x m) =
      (((2 : ℝ) ^ (n * m) : ℝ) : 𝕜) * x m
    rw [show D x m = (((1 / 2 : ℝ) ^ m : ℝ) : 𝕜) * x m by
      simp [D, halfPowDiagCLM, halfPowCoeff_apply],
      ← mul_assoc, ← map_mul]
    congr 2
    rw [one_div, inv_pow, mul_inv_eq_iff_eq_mul₀ (by positivity), ← pow_add,
      Nat.add_mul, one_mul, add_comm]
  · obtain ⟨n, x, hx⟩ := f.property
    exact ⟨n, x, Subtype.ext (funext fun m ↦ (hx m).symm)⟩

/-- **Sharpness witness without compact bonding maps.** On the constant inductive spectrum
$B_n = L = \ell^2(\mathbb{N}, \mathbb{K})$ with identity bonding maps $T_n = \mathrm{id}$
(which satisfies every standing hypothesis except compactness of $T_n$), the standard unit basis
$e_k = \delta_k$ converges weakly to $0$ without converging strongly to $0$, and
$\{0\} \cup \{e_k : k \in \mathbb{N}\}$ is weakly compact without being strongly compact. -/
theorem sharpness_noncompact_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    let E := lp (fun _ : ℕ ↦ 𝕜) 2
    let e : ℕ → E := fun k ↦ lp.single 2 k (1 : 𝕜)
    ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 E) ∧
      Tendsto (fun k ↦ toWeakSpace 𝕜 E (e k)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) ∧
      ¬ Tendsto e atTop (𝓝 0) ∧
      IsCompact (toWeakSpace 𝕜 E '' insert 0 (range e)) ∧
      ¬ IsCompact (insert 0 (range e)) := by
  let E := lp (fun _ : ℕ ↦ 𝕜) 2
  let e : ℕ → E := fun k ↦ lp.single 2 k (1 : 𝕜)
  have hnot_fin : ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
    intro hfin
    have hli := (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := 𝕜) (p := 2)).comp
      (Fin.val : Fin (Module.finrank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) + 1) → ℕ) Fin.val_injective
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    omega
  have hnot_comp : ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 E) := by
    intro hcomp
    have hid : IsCompactOperator (_root_.id : lp (fun _ : ℕ ↦ 𝕜) 2 → lp (fun _ : ℕ ↦ 𝕜) 2) := hcomp
    exact hnot_fin ((isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜)).mp hid)
  have hweak_tendsto : Tendsto (fun k ↦ toWeakSpace 𝕜 E (e k)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) := by
    refine (LinearMap.IsWeak.tendsto_iff_forall_eval_tendsto (B := WeakSpace.pairing 𝕜 E)
      fun x y h ↦ (toWeakSpace 𝕜 E).symm.injective <|
        (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun φ ↦ by
          simpa [WeakSpace.pairing_apply_apply] using DFunLike.congr_fun h φ).mpr fun φ ↦ ?_
    let y : E := (InnerProductSpace.toDual 𝕜 E).symm φ
    have hφ_eq (z : E) : φ z = @inner 𝕜 E _ y z := by
      simp [y]
    have hnorm_sq : Summable (fun k : ℕ ↦ ‖y k‖ ^ (2 : ℕ)) := by
      simpa using (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hy_zero : Tendsto (fun k : ℕ ↦ ‖y k‖) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k : ℕ ↦ ‖y k‖ ^ 2) atTop (𝓝 0) := hnorm_sq.tendsto_atTop_zero
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [WeakSpace.pairing_apply_toWeakSpace_apply, map_zero φ]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hy_zero
    rw [WeakSpace.pairing_apply_toWeakSpace_apply, hφ_eq (e k),
      lp.inner_single_right (𝕜 := 𝕜) k (1 : 𝕜) y]
    simp
  have hnot_tendsto : ¬ Tendsto e atTop (𝓝 0) := by
    intro h
    have hnorm : Tendsto (fun k ↦ ‖e k‖) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_norm.tendsto (0 : E)).comp h
    have h1 : (fun k ↦ ‖e k‖) = fun _ ↦ (1 : ℝ) :=
      funext fun k ↦ by rw [lp.norm_single (by norm_num), norm_one]
    rw [h1] at hnorm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)
  have hweak_comp : IsCompact (toWeakSpace 𝕜 E '' insert 0 (range e)) := by
    have himg : toWeakSpace 𝕜 E '' insert 0 (range e) =
        insert (toWeakSpace 𝕜 E 0) (range fun k ↦ toWeakSpace 𝕜 E (e k)) := by
      rw [image_insert_eq, ← range_comp]
      rfl
    rw [himg]
    exact hweak_tendsto.isCompact_insert_range
  have hnot_comp_set : ¬ IsCompact (insert (0 : E) (range e)) := by
    intro hcomp
    obtain ⟨z, _, σ, hσ_mono, hσ_tendsto⟩ :=
      hcomp.tendsto_subseq (fun k ↦ mem_insert_of_mem 0 ⟨k, rfl⟩)
    have hdiff : Tendsto (fun n ↦ dist (e (σ n)) (e (σ (n + 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ e (σ (n + 1))) atTop (𝓝 z) :=
        hσ_tendsto.comp (tendsto_add_atTop_nat 1)
      simpa [dist_self] using hσ_tendsto.dist h1
    obtain ⟨n, hn⟩ := (hdiff.eventually (gt_mem_nhds zero_lt_one)).exists
    have hne : σ n ≠ σ (n + 1) := (hσ_mono (Nat.lt_succ_self n)).ne
    have hge : (1 : ℝ) ≤ dist (e (σ n)) (e (σ (n + 1))) := by
      rw [dist_eq_norm]
      have hcoord := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (e (σ n) - e (σ (n + 1))) (σ n)
      simpa [e, lp.single_apply, hne.symm] using hcoord
    linarith
  exact ⟨hnot_comp, hweak_tendsto, hnot_tendsto, hweak_comp, hnot_comp_set⟩

end Witnesses

end LocallyConvex
