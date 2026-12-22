/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.ProjectiveLimit
public import PaperLib.Topology.TopologicalGroup.ProLieGroup.LieQuotient
public import TauCeti.Topology.Algebra.ContinuousMulEquiv

import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
import TauCeti.Geometry.Manifold.Algebra.TypeTags
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

/-!
# Proto-Lie Groups, Pro-Lie Groups, and Closed Lie Quotient Kernels

This module introduces closed normal Lie quotient kernels (`PaperLib.Subgroup.IsClosedLieKernel`),
proto-Lie topological groups (`PaperLib.TopologicalGroup.IsProtoLieGroup`), and pro-Lie topological
groups (`PaperLib.TopologicalGroup.IsProLieGroup`), following the Hofmann–Morris theory of pro-Lie
groups:

1. **Closed Lie quotient kernels (`PaperLib.Subgroup.IsClosedLieKernel`)**: closed normal subgroups
   `N ≤ G` whose quotient `G ⧸ N` is a Hausdorff finite-dimensional smooth real Lie group. Unlike
   the locally compact case (`Subgroup.IsLieQuotientKernel`), $N$ itself need not be compact (for
   example in $\mathbb{R}^{\mathbb{N}}$). We establish permanence under continuous topological group
   equivalences, quotients of commutative Lie quotients, and finite intersections on commutative
   proto-Lie groups (`PaperLib.Subgroup.IsClosedLieKernel.inf_of_isMulCommutative`).
2. **Proto-Lie groups (`PaperLib.TopologicalGroup.IsProtoLieGroup`)**: Hausdorff topological groups
   admitting a filter basis of closed Lie quotient kernels converging to the identity. Under
   commutativity, existence of arbitrarily small closed Lie quotient kernels already guarantees
   intersection stability (`PaperLib.TopologicalGroup.isProtoLieGroup_iff_of_isMulCommutative`).
   Proto-Lie groups are closed under arbitrary Cartesian products
   (`PaperLib.TopologicalGroup.IsProtoLieGroup.pi`) and binary products
   (`PaperLib.TopologicalGroup.IsProtoLieGroup.prod`).
3. **Pro-Lie groups (`PaperLib.TopologicalGroup.IsProLieGroup`)**: Raïkov-complete proto-Lie groups,
   including all finite-dimensional real Lie groups, discrete groups, `Circle`,
   `Multiplicative (EuclideanSpace ℝ (Fin d))`, `Multiplicative ℝ`, commutative locally profinite
   groups (`CantorGroup`), and arbitrary Cartesian products
   (`PaperLib.TopologicalGroup.IsProLieGroup.pi`), together with negative separation witnesses
   (`Multiplicative (ZMod 2)` with the indiscrete topology, `Multiplicative ℚ`, and `ℕ → Circle`
   not being a finite-dimensional Lie group).

## Main definitions

- `PaperLib.Subgroup.IsClosedLieKernel`: closed normal subgroup whose quotient is a
  finite-dimensional real Lie group.
- `PaperLib.TopologicalGroup.IsProtoLieGroup`: Hausdorff topological group with a filter basis of
  closed Lie quotient kernels converging to the identity.
- `PaperLib.TopologicalGroup.IsProLieGroup`: Raïkov-complete proto-Lie group.

## Main results

- `PaperLib.Subgroup.IsClosedLieKernel.of_continuousMulEquiv`,
  `PaperLib.Subgroup.IsClosedLieKernel.quotient_of_isMulCommutative_of_le`,
  `PaperLib.Subgroup.IsClosedLieKernel.inf_of_isMulCommutative`,
  `PaperLib.Subgroup.IsClosedLieKernel.finsetInf_of_isMulCommutative`
- `PaperLib.TopologicalGroup.isProtoLieGroup_iff_of_isMulCommutative`,
  `PaperLib.TopologicalGroup.IsProtoLieGroup.iInf_isClosedLieKernel_eq_bot`,
  `PaperLib.TopologicalGroup.IsProtoLieGroup.pi`,
  `PaperLib.TopologicalGroup.IsProtoLieGroup.prod`
- `PaperLib.TopologicalGroup.IsProLieGroup.of_isFiniteDimRealLieGroup`,
  `PaperLib.TopologicalGroup.isProLieGroup_of_isLocallyProfinite_of_isMulCommutative`,
  `PaperLib.TopologicalGroup.IsProLieGroup.pi`,
  `PaperLib.TopologicalGroup.IsProLieGroup.prod`

## References

- K. H. Hofmann and S. A. Morris, *The Lie Theory of Connected Pro-Lie Groups*, European
  Mathematical Society, 2007, doi:10.4171/032, ISBN 978-3-03719-032-6.
- K. H. Hofmann and S. A. Morris, *Projective Limits of Finite-Dimensional Lie Groups*, Proc.
  London Math. Soc. (3) **87** (2003), 647–676, doi:10.1112/s0024611503014254.
- A. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis Press,
  2008, doi:10.2991/978-94-91216-35-0, ISBN 978-94-91216-35-0.
- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley,
  1966.
* Wolfgang Herfort, Karl H. Hofmann, Francesco G. Russo, *A short note on coproducts of abelian
  pro-Lie groups*, arXiv:2304.11544 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology Uniformity

namespace PaperLib

section ClosedLieKernels

namespace Subgroup

/-- A subgroup $N \le G$ is a **closed Lie quotient kernel** (`PaperLib.Subgroup.IsClosedLieKernel`)
if $N$ is closed and normal in $G$ and the quotient $G / N$ is a Hausdorff finite-dimensional smooth
real Lie group. -/
def IsClosedLieKernel {G : Type*} [Group G] [TopologicalSpace G] (N : _root_.Subgroup G) : Prop :=
  IsClosed (N : Set G) ∧ ∃ (_ : N.Normal), _root_.TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ N)

/-- Definitional characterization of `PaperLib.Subgroup.IsClosedLieKernel`. -/
lemma isClosedLieKernel_def {G : Type*} [Group G] [TopologicalSpace G] (N : _root_.Subgroup G) :
    IsClosedLieKernel N =
      (IsClosed (N : Set G) ∧
        ∃ (_ : N.Normal), _root_.TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ N)) := by
  rfl

/-- Equivalent characterization of `PaperLib.Subgroup.IsClosedLieKernel`. -/
@[grind =]
theorem isClosedLieKernel_iff {G : Type*} [Group G] [TopologicalSpace G] (N : _root_.Subgroup G) :
    IsClosedLieKernel N ↔
      IsClosed (N : Set G) ∧
        ∃ (_ : N.Normal), _root_.TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ N) := by
  exact Iff.rfl

/-- Every `PaperLib.Subgroup.IsClosedLieKernel` subgroup is closed. -/
theorem IsClosedLieKernel.isClosed {G : Type*} [Group G] [TopologicalSpace G]
    {N : _root_.Subgroup G} (hN : IsClosedLieKernel N) : IsClosed (N : Set G) :=
  hN.1

/-- Every `PaperLib.Subgroup.IsClosedLieKernel` subgroup is normal. -/
theorem IsClosedLieKernel.normal {G : Type*} [Group G] [TopologicalSpace G]
    {N : _root_.Subgroup G} (hN : IsClosedLieKernel N) : N.Normal :=
  hN.2.choose

/-- For every `PaperLib.Subgroup.IsClosedLieKernel` subgroup $N \le G$, the quotient $G / N$ is a
Hausdorff finite-dimensional smooth real Lie group. -/
theorem IsClosedLieKernel.isFiniteDimRealLieGroup {G : Type*} [Group G] [TopologicalSpace G]
    {N : _root_.Subgroup G} (hN : IsClosedLieKernel N) :
    (let _ := hN.normal; _root_.TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ N)) :=
  hN.2.choose_spec

/-- Every compact Lie quotient kernel (`Subgroup.IsLieQuotientKernel`) is a closed Lie quotient
kernel (`PaperLib.Subgroup.IsClosedLieKernel`). -/
theorem IsLieQuotientKernel.isClosedLieKernel {G : Type*} [Group G] [TopologicalSpace G]
    {N : _root_.Subgroup G} (hN : _root_.Subgroup.IsLieQuotientKernel N) :
    IsClosedLieKernel N := by
  have _ : N.Normal := hN.normal
  have hLie : _root_.TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ N) := hN.isFiniteDimRealLieGroup
  have _ : T2Space (G ⧸ N) := hLie.t2Space
  have hclosed : IsClosed (N : Set G) := by
    have heq : (N : Set G) = (QuotientGroup.mk : G → G ⧸ N) ⁻¹' {1} := by
      ext g
      simp [QuotientGroup.eq_one_iff]
    exact heq ▸ isClosed_singleton.preimage QuotientGroup.continuous_mk
  exact ⟨hclosed, hN.normal, hLie⟩

/-- The trivial subgroup `⊥` of a Hausdorff finite-dimensional smooth real Lie group is a closed
Lie quotient kernel. -/
theorem isClosedLieKernel_bot {G : Type*} [Group G] [TopologicalSpace G]
    (hG : _root_.TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsClosedLieKernel (⊥ : _root_.Subgroup G) :=
  IsLieQuotientKernel.isClosedLieKernel (_root_.Subgroup.isLieQuotientKernel_bot hG)

/-- The whole group `⊤` is always a closed Lie quotient kernel. -/
theorem isClosedLieKernel_top (G : Type*) [Group G] [TopologicalSpace G] :
    IsClosedLieKernel (⊤ : _root_.Subgroup G) := by
  have hsub : Subsingleton (G ⧸ (⊤ : _root_.Subgroup G)) :=
    ⟨fun a b ↦ QuotientGroup.induction_on a fun _ ↦ QuotientGroup.induction_on b fun _ ↦
      QuotientGroup.eq.mpr trivial⟩
  have _ : DiscreteTopology (G ⧸ (⊤ : _root_.Subgroup G)) :=
    ⟨TopologicalSpace.ext (funext fun s ↦ propext (iff_of_true
      (@Subsingleton.set_cases _ hsub (fun s ↦ IsOpen s) isOpen_empty isOpen_univ s) trivial))⟩
  exact ⟨isClosed_univ, inferInstance,
    _root_.TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology
      (G ⧸ (⊤ : _root_.Subgroup G))⟩

/-- Pulling back a `PaperLib.Subgroup.IsClosedLieKernel` subgroup along a topological group
isomorphism `e : H ≃ₜ* G` preserves `PaperLib.Subgroup.IsClosedLieKernel`. -/
theorem IsClosedLieKernel.of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {N : _root_.Subgroup G} (hN : IsClosedLieKernel N)
    (e : H ≃ₜ* G) :
    IsClosedLieKernel (N.comap e.toMulEquiv.toMonoidHom) := by
  have _ : N.Normal := hN.normal
  have hclosed : IsClosed ((N.comap e.toMulEquiv.toMonoidHom : _root_.Subgroup H) : Set H) := by
    simpa [_root_.Subgroup.coe_comap] using hN.isClosed.preimage e.continuous_toFun
  have hnorm : (N.comap e.toMulEquiv.toMonoidHom).Normal :=
    _root_.Subgroup.normal_comap (f := e.toMulEquiv.toMonoidHom)
  let φ : (H ⧸ N.comap e.toMulEquiv.toMonoidHom) →* (G ⧸ N) :=
    QuotientGroup.map (N.comap e.toMulEquiv.toMonoidHom) N e.toMulEquiv.toMonoidHom le_rfl
  let ψ : (G ⧸ N) →* (H ⧸ N.comap e.toMulEquiv.toMonoidHom) :=
    QuotientGroup.map N (N.comap e.toMulEquiv.toMonoidHom) e.symm.toMulEquiv.toMonoidHom
      fun x hx ↦ by simp [hx]
  have hφ_cont : Continuous φ :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp e.continuous_toFun)
  have hψ_cont : Continuous ψ :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp e.continuous_invFun)
  let eqv : (H ⧸ N.comap e.toMulEquiv.toMonoidHom) ≃ₜ* (G ⧸ N) :=
    { toFun := φ
      invFun := ψ
      left_inv := fun x ↦ by
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
        change QuotientGroup.mk (e.symm (e h)) = QuotientGroup.mk h
        simp
      right_inv := fun y ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
        change QuotientGroup.mk (e (e.symm g)) = QuotientGroup.mk g
        simp
      map_mul' := φ.map_mul
      continuous_toFun := hφ_cont
      continuous_invFun := hψ_cont }
  exact ⟨hclosed, hnorm, hN.isFiniteDimRealLieGroup.of_continuousMulEquiv eqv⟩

/-- In a commutative topological group, any closed subgroup $K$ containing a closed Lie quotient
kernel $M \le K$ is itself a closed Lie quotient kernel. -/
theorem IsClosedLieKernel.quotient_of_isMulCommutative_of_le {G : Type*} [Group G]
    [TopologicalSpace G] [IsMulCommutative G] {M K : _root_.Subgroup G}
    (hM : IsClosedLieKernel M) (hK : IsClosed (K : Set G)) (hMK : M ≤ K) :
    IsClosedLieKernel K := by
  have _ : M.Normal := hM.normal
  have _ : K.Normal := _root_.Subgroup.normal_of_isMulCommutative K
  have _ : IsMulCommutative (G ⧸ M) :=
    ⟨⟨fun a b ↦ QuotientGroup.induction_on a fun x ↦ QuotientGroup.induction_on b fun y ↦
      congrArg QuotientGroup.mk (mul_comm' x y)⟩⟩
  have hLieM : _root_.TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ M) := hM.isFiniteDimRealLieGroup
  have _ : IsTopologicalGroup (G ⧸ M) := hLieM.isTopologicalGroup
  let q := QuotientGroup.mk' M
  let K' : _root_.Subgroup (G ⧸ M) := K.map q
  have hpre : q ⁻¹' (K' : Set (G ⧸ M)) = (K : Set G) := by
    ext x
    simp only [mem_preimage, SetLike.mem_coe, K', _root_.Subgroup.mem_map, q,
      QuotientGroup.mk'_apply]
    constructor
    · rintro ⟨y, hyK, hyx⟩
      have hdiv : y⁻¹ * x ∈ M := QuotientGroup.eq.mp hyx
      have hmem : y * (y⁻¹ * x) ∈ K := K.mul_mem hyK (hMK hdiv)
      simpa [mul_inv_cancel_left] using hmem
    · intro hxK
      exact ⟨x, hxK, rfl⟩
  have hK'_closed : IsClosed (K' : Set (G ⧸ M)) :=
    (QuotientGroup.isQuotientMap_mk M).isClosed_preimage.mp (hpre ▸ hK)
  have hLie_double : _root_.TopologicalGroup.IsFiniteDimRealLieGroup ((G ⧸ M) ⧸ K') :=
    PaperLib.TopologicalGroup.IsFiniteDimRealLieGroup.quotient_of_isClosed hLieM K' hK'_closed
  let f : G →* (G ⧸ M) ⧸ K' := (QuotientGroup.mk' K').comp q
  let φ : (G ⧸ K) →* ((G ⧸ M) ⧸ K') :=
    QuotientGroup.lift K f fun x hxK ↦ by
      change (QuotientGroup.mk' K') (QuotientGroup.mk x) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨x, hxK, rfl⟩
  let ψ : ((G ⧸ M) ⧸ K') →* (G ⧸ K) :=
    QuotientGroup.lift K' (QuotientGroup.map M K (MonoidHom.id G) hMK) <| by
      rintro y ⟨x, hxK, rfl⟩
      change QuotientGroup.mk x = (1 : G ⧸ K)
      exact (QuotientGroup.eq_one_iff _).mpr hxK
  have hφ_cont : Continuous φ :=
    (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk)
  have hψ_cont : Continuous ψ :=
    (QuotientGroup.isQuotientMap_mk K').continuous_iff.mpr
      ((QuotientGroup.isQuotientMap_mk M).continuous_iff.mpr QuotientGroup.continuous_mk)
  let eqv : (G ⧸ K) ≃ₜ* ((G ⧸ M) ⧸ K') :=
    { toFun := φ
      invFun := ψ
      left_inv := fun z ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
        rfl
      right_inv := fun w ↦ by
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective w
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
        rfl
      map_mul' := φ.map_mul
      continuous_toFun := hφ_cont
      continuous_invFun := hψ_cont }
  exact ⟨hK, _root_.Subgroup.normal_of_isMulCommutative K, hLie_double.of_continuousMulEquiv eqv⟩

/-- Negative witness: the trivial subgroup `⊥` of `TopologicalGroup.CantorGroup` is closed and
normal, yet fails `PaperLib.Subgroup.IsClosedLieKernel` because `CantorGroup` is not a Lie group. -/
theorem not_isClosedLieKernel_bot_cantorGroup :
    ¬ IsClosedLieKernel (⊥ : _root_.Subgroup _root_.TopologicalGroup.CantorGroup) := by
  intro hbot
  have hLieQ :
      _root_.TopologicalGroup.IsFiniteDimRealLieGroup
        (_root_.TopologicalGroup.CantorGroup ⧸ (⊥ : _root_.Subgroup _)) :=
    hbot.isFiniteDimRealLieGroup
  have hLie : _root_.TopologicalGroup.IsFiniteDimRealLieGroup _root_.TopologicalGroup.CantorGroup :=
    hLieQ.of_continuousMulEquiv
      (QuotientGroup.quotientBotContinuousMulEquiv (G := _root_.TopologicalGroup.CantorGroup)).symm
  exact _root_.TopologicalGroup.not_isFiniteDimRealLieGroup_cantorGroup hLie

end Subgroup

end ClosedLieKernels

section ProtoLieAndProLie

namespace TopologicalGroup

open _root_.TopologicalGroup

/-- A group $G$ equipped with a topology is a **proto-Lie group**
(`PaperLib.TopologicalGroup.IsProtoLieGroup`) if it is a Hausdorff topological group possessing a
nonempty downward-directed filter basis $\mathcal{N}$ of closed normal Lie quotient kernels
(`PaperLib.Subgroup.IsClosedLieKernel`) converging to the identity
($1 \in U \in \mathcal{N}(1) \implies \exists N \in \mathcal{N},\; N \subseteq U$). -/
def IsProtoLieGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧
    ∃ 𝒩 : Set (_root_.Subgroup G), 𝒩.Nonempty ∧
      (∀ N ∈ 𝒩, PaperLib.Subgroup.IsClosedLieKernel N) ∧
      (∀ N₁ ∈ 𝒩, ∀ N₂ ∈ 𝒩, ∃ N₃ ∈ 𝒩, N₃ ≤ N₁ ⊓ N₂) ∧
      ∀ U ∈ 𝓝 (1 : G), ∃ N ∈ 𝒩, (N : Set G) ⊆ U

/-- Definitional characterization of `PaperLib.TopologicalGroup.IsProtoLieGroup`. -/
lemma isProtoLieGroup_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsProtoLieGroup G =
      (IsTopologicalGroup G ∧ T2Space G ∧
        ∃ 𝒩 : Set (_root_.Subgroup G), 𝒩.Nonempty ∧
          (∀ N ∈ 𝒩, PaperLib.Subgroup.IsClosedLieKernel N) ∧
          (∀ N₁ ∈ 𝒩, ∀ N₂ ∈ 𝒩, ∃ N₃ ∈ 𝒩, N₃ ≤ N₁ ⊓ N₂) ∧
          ∀ U ∈ 𝓝 (1 : G), ∃ N ∈ 𝒩, (N : Set G) ⊆ U) := by
  rfl

/-- Equivalent characterization of `PaperLib.TopologicalGroup.IsProtoLieGroup`. -/
@[grind =]
theorem isProtoLieGroup_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsProtoLieGroup G ↔
      IsTopologicalGroup G ∧ T2Space G ∧
        ∃ 𝒩 : Set (_root_.Subgroup G), 𝒩.Nonempty ∧
          (∀ N ∈ 𝒩, PaperLib.Subgroup.IsClosedLieKernel N) ∧
          (∀ N₁ ∈ 𝒩, ∀ N₂ ∈ 𝒩, ∃ N₃ ∈ 𝒩, N₃ ≤ N₁ ⊓ N₂) ∧
          ∀ U ∈ 𝓝 (1 : G), ∃ N ∈ 𝒩, (N : Set G) ⊆ U := by
  exact Iff.rfl

/-- Every `IsProtoLieGroup` is a topological group. -/
theorem IsProtoLieGroup.isTopologicalGroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsProtoLieGroup G) : IsTopologicalGroup G :=
  hG.1

/-- Every `IsProtoLieGroup` is Hausdorff. -/
theorem IsProtoLieGroup.t2Space {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsProtoLieGroup G) : T2Space G :=
  hG.2.1

/-- Every identity neighborhood in a proto-Lie group contains a closed Lie quotient kernel. -/
theorem IsProtoLieGroup.exists_isClosedLieKernel_subset_nhds {G : Type*} [Group G]
    [TopologicalSpace G] (hG : IsProtoLieGroup G) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ N : _root_.Subgroup G, PaperLib.Subgroup.IsClosedLieKernel N ∧ (N : Set G) ⊆ U := by
  rcases hG.2.2 with ⟨𝒩, _, hker, _, hnhds⟩
  obtain ⟨N, hN_mem, hNU⟩ := hnhds U hU
  exact ⟨N, hker N hN_mem, hNU⟩

private theorem isClosedLieKernel_inf_of_small {G : Type*} [Group G] [TopologicalSpace G]
    [IsMulCommutative G]
    (hsmall : ∀ U ∈ 𝓝 (1 : G),
      ∃ M : _root_.Subgroup G, PaperLib.Subgroup.IsClosedLieKernel M ∧ (M : Set G) ⊆ U)
    {N₁ N₂ : _root_.Subgroup G} (h₁ : PaperLib.Subgroup.IsClosedLieKernel N₁)
    (h₂ : PaperLib.Subgroup.IsClosedLieKernel N₂) :
    PaperLib.Subgroup.IsClosedLieKernel (N₁ ⊓ N₂) := by
  have _ : N₁.Normal := h₁.normal
  have _ : N₂.Normal := h₂.normal
  obtain ⟨V₁, hV₁_nhds, hV₁_nss⟩ := h₁.isFiniteDimRealLieGroup.hasNoSmallSubgroups
  obtain ⟨V₂, hV₂_nhds, hV₂_nss⟩ := h₂.isFiniteDimRealLieGroup.hasNoSmallSubgroups
  have hU₁ : (QuotientGroup.mk' N₁) ⁻¹' V₁ ∈ 𝓝 (1 : G) :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by simpa using hV₁_nhds)
  have hU₂ : (QuotientGroup.mk' N₂) ⁻¹' V₂ ∈ 𝓝 (1 : G) :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by simpa using hV₂_nhds)
  obtain ⟨M, hM_ker, hMU⟩ := hsmall _ (Filter.inter_mem hU₁ hU₂)
  have hM₁ : M ≤ N₁ := by
    have hmap_sub :
        ((M.map (QuotientGroup.mk' N₁) : _root_.Subgroup (G ⧸ N₁)) : Set (G ⧸ N₁)) ⊆ V₁ := by
      rintro _ ⟨m, hmM, rfl⟩
      exact (hMU hmM).1
    have hbot := hV₁_nss _ hmap_sub
    intro m hmM
    have hmem : QuotientGroup.mk' N₁ m ∈ (⊥ : _root_.Subgroup (G ⧸ N₁)) :=
      hbot ▸ _root_.Subgroup.mem_map_of_mem _ hmM
    exact (QuotientGroup.eq_one_iff m).mp hmem
  have hM₂ : M ≤ N₂ := by
    have hmap_sub :
        ((M.map (QuotientGroup.mk' N₂) : _root_.Subgroup (G ⧸ N₂)) : Set (G ⧸ N₂)) ⊆ V₂ := by
      rintro _ ⟨m, hmM, rfl⟩
      exact (hMU hmM).2
    have hbot := hV₂_nss _ hmap_sub
    intro m hmM
    have hmem : QuotientGroup.mk' N₂ m ∈ (⊥ : _root_.Subgroup (G ⧸ N₂)) :=
      hbot ▸ _root_.Subgroup.mem_map_of_mem _ hmM
    exact (QuotientGroup.eq_one_iff m).mp hmem
  exact hM_ker.quotient_of_isMulCommutative_of_le (h₁.isClosed.inter h₂.isClosed) (le_inf hM₁ hM₂)

end TopologicalGroup

namespace Subgroup

/-- In a commutative proto-Lie group (and in particular every abelian pro-Lie group), the
intersection of any two closed Lie quotient kernels is again a closed Lie quotient kernel. -/
theorem IsClosedLieKernel.inf_of_isMulCommutative {G : Type*} [Group G]
    [TopologicalSpace G] [IsMulCommutative G] (hG : PaperLib.TopologicalGroup.IsProtoLieGroup G)
    {N₁ N₂ : _root_.Subgroup G} (h₁ : IsClosedLieKernel N₁) (h₂ : IsClosedLieKernel N₂) :
    IsClosedLieKernel (N₁ ⊓ N₂) :=
  PaperLib.TopologicalGroup.isClosedLieKernel_inf_of_small
    (fun _ hU ↦ hG.exists_isClosedLieKernel_subset_nhds hU) h₁ h₂

/-- Finite infima of closed Lie quotient kernels in a commutative proto-Lie group are again
closed Lie quotient kernels. -/
theorem IsClosedLieKernel.finsetInf_of_isMulCommutative {ι G : Type*}
    [Group G] [TopologicalSpace G] [IsMulCommutative G]
    (hG : PaperLib.TopologicalGroup.IsProtoLieGroup G)
    (s : Finset ι) (N : ι → _root_.Subgroup G) (hN : ∀ i ∈ s, IsClosedLieKernel (N i)) :
    IsClosedLieKernel (s.inf N) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isClosedLieKernel_top G
  | @insert a s _ ih =>
    rw [Finset.inf_insert]
    exact IsClosedLieKernel.inf_of_isMulCommutative hG
      (hN a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hN i (Finset.mem_insert_of_mem hi))

end Subgroup

namespace TopologicalGroup

open _root_.TopologicalGroup

/-- On any commutative Hausdorff topological group, `IsProtoLieGroup` is equivalent to every
identity neighborhood containing a closed Lie quotient kernel (the closed-Lie-kernel criterion for
commutative topological groups). -/
theorem isProtoLieGroup_iff_of_isMulCommutative {G : Type*} [Group G] [TopologicalSpace G]
    [IsMulCommutative G] :
    IsProtoLieGroup G ↔
      IsTopologicalGroup G ∧ T2Space G ∧
        ∀ U ∈ 𝓝 (1 : G),
          ∃ N : _root_.Subgroup G, PaperLib.Subgroup.IsClosedLieKernel N ∧ (N : Set G) ⊆ U := by
  refine ⟨fun hG ↦ ⟨hG.isTopologicalGroup, hG.t2Space,
    fun _ hU ↦ hG.exists_isClosedLieKernel_subset_nhds hU⟩, ?_⟩
  rintro ⟨htop, ht2, hsmall⟩
  refine ⟨htop, ht2, {N : _root_.Subgroup G | PaperLib.Subgroup.IsClosedLieKernel N},
    ⟨⊤, PaperLib.Subgroup.isClosedLieKernel_top G⟩, fun _ hN ↦ hN,
    fun _ h₁ _ h₂ ↦ ⟨_, isClosedLieKernel_inf_of_small hsmall h₁ h₂, le_rfl⟩, hsmall⟩

/-- The intersection of all closed Lie quotient kernels of a proto-Lie group is trivial. -/
theorem IsProtoLieGroup.iInf_isClosedLieKernel_eq_bot {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsProtoLieGroup G) :
    (⨅ N : {N : _root_.Subgroup G // PaperLib.Subgroup.IsClosedLieKernel N}, N.val) = ⊥ := by
  have _ : T2Space G := hG.t2Space
  refine eq_bot_iff.mpr fun g hg ↦ ?_
  by_contra hne
  have hU : ({g}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
    isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne)
  obtain ⟨N, hN, hNU⟩ := hG.exists_isClosedLieKernel_subset_nhds hU
  exact hNU (_root_.Subgroup.mem_iInf.mp hg ⟨N, hN⟩) rfl

/-- Transporting `IsProtoLieGroup` backwards along a continuous multiplicative equivalence
`e : H ≃ₜ* G`. -/
theorem IsProtoLieGroup.of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (hG : IsProtoLieGroup G) (e : H ≃ₜ* G) :
    IsProtoLieGroup H := by
  rcases hG with ⟨htopG, _, 𝒩, hne, hker, hdir, hnhds⟩
  let 𝒩' : Set (_root_.Subgroup H) :=
    (fun N : _root_.Subgroup G ↦ N.comap e.toMulEquiv.toMonoidHom) '' 𝒩
  have htopH : IsTopologicalGroup H :=
    { continuous_mul := by
        have h : (fun p : H × H ↦ p.1 * p.2) =
            e.symm ∘ (fun q : G × G ↦ q.1 * q.2) ∘ Prod.map e e := by
          ext ⟨x, y⟩; simp
        rw [h]
        exact e.continuous_invFun.comp
          (htopG.continuous_mul.comp (e.continuous_toFun.prodMap e.continuous_toFun))
      continuous_inv := by
        have h : (fun x : H ↦ x⁻¹) = e.symm ∘ (fun y : G ↦ y⁻¹) ∘ e := by
          ext x; simp
        rw [h]
        exact e.continuous_invFun.comp (htopG.continuous_inv.comp e.continuous_toFun) }
  have ht2H : T2Space H := e.toHomeomorph.symm.t2Space
  refine ⟨htopH, ht2H, 𝒩', hne.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨N, hN, rfl⟩
    exact (hker N hN).of_continuousMulEquiv e
  · rintro _ ⟨N₁, h₁, rfl⟩ _ ⟨N₂, h₂, rfl⟩
    obtain ⟨N₃, h₃, hle⟩ := hdir N₁ h₁ N₂ h₂
    refine ⟨N₃.comap e.toMulEquiv.toMonoidHom, ⟨N₃, h₃, rfl⟩, ?_⟩
    exact le_inf (_root_.Subgroup.comap_mono (hle.trans inf_le_left))
      (_root_.Subgroup.comap_mono (hle.trans inf_le_right))
  · intro U hU
    have hV : e.symm ⁻¹' U ∈ 𝓝 (1 : G) :=
      e.continuous_invFun.continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨N, hN_mem, hNV⟩ := hnhds _ hV
    refine ⟨N.comap e.toMulEquiv.toMonoidHom, ⟨N, hN_mem, rfl⟩, fun h hh ↦ ?_⟩
    simpa using hNV hh

/-- Invariance of `PaperLib.TopologicalGroup.IsProtoLieGroup` under topological group
isomorphisms. -/
theorem isProtoLieGroup_congr {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (e : H ≃ₜ* G) :
    IsProtoLieGroup H ↔ IsProtoLieGroup G :=
  ⟨fun h ↦ h.of_continuousMulEquiv e.symm, fun h ↦ h.of_continuousMulEquiv e⟩

/-- Every Hausdorff finite-dimensional smooth real Lie group is a proto-Lie group. -/
theorem IsProtoLieGroup.of_isFiniteDimRealLieGroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) :
    IsProtoLieGroup G :=
  ⟨hG.isTopologicalGroup, hG.t2Space, {(⊥ : _root_.Subgroup G)}, ⟨⊥, rfl⟩,
    fun N hN ↦ by rcases hN with rfl; exact PaperLib.Subgroup.isClosedLieKernel_bot hG,
    fun N₁ h₁ N₂ h₂ ↦ by rcases h₁ with rfl; rcases h₂ with rfl; exact ⟨⊥, rfl, by simp⟩,
    fun U hU ↦ ⟨⊥, rfl, fun g hg ↦ by rcases hg with rfl; exact mem_of_mem_nhds hU⟩⟩

/-- Every topological group admitting projective Lie approximation in the sense of
`TopologicalGroup.AdmitsLieApproximation` is a proto-Lie group. -/
theorem IsProtoLieGroup.of_admitsLieApproximation {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : AdmitsLieApproximation G) :
    IsProtoLieGroup G := by
  have ht2 : T2Space G := t2Space_of_admitsLieApproximation hG
  rcases hG with ⟨J, _, _, hne, N, hN⟩
  refine ⟨inferInstance, ht2, Set.range N, hne.elim fun j ↦ ⟨N j, ⟨j, rfl⟩⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact PaperLib.Subgroup.IsLieQuotientKernel.isClosedLieKernel (hN.isLieQuotientKernel j)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨N k, ⟨k, rfl⟩, le_inf (hN.antitone hik) (hN.antitone hjk)⟩
  · intro U hU
    obtain ⟨j, hjU⟩ := hN.exists_subset_nhds hU
    exact ⟨N j, ⟨j, rfl⟩, hjU⟩

private def piCylinderSubgroup {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    (s : Finset ι) (N : ∀ i, _root_.Subgroup (G i)) : _root_.Subgroup (∀ i, G i) where
  carrier := {f | ∀ i ∈ s, f i ∈ N i}
  one_mem' i _ := (N i).one_mem
  mul_mem' ha hb i hi := (N i).mul_mem (ha i hi) (hb i hi)
  inv_mem' ha i hi := (N i).inv_mem (ha i hi)

private theorem isClosedLieKernel_piCylinderSubgroup {ι : Type*} (G : ι → Type*)
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (s : Finset ι) (N : ∀ i, _root_.Subgroup (G i))
    (hN : ∀ i, PaperLib.Subgroup.IsClosedLieKernel (N i)) :
    PaperLib.Subgroup.IsClosedLieKernel (piCylinderSubgroup G s N) := by
  classical
  have _ : ∀ i, (N i).Normal := fun i ↦ (hN i).normal
  have hclosed :
      IsClosed ((piCylinderSubgroup G s N : _root_.Subgroup (∀ i, G i)) : Set (∀ i, G i)) := by
    have heq : ((piCylinderSubgroup G s N : _root_.Subgroup (∀ i, G i)) : Set (∀ i, G i)) =
        ⋂ i : ι, ⋂ (_ : i ∈ s),
          (Function.eval i) ⁻¹' ((N i : _root_.Subgroup (G i)) : Set (G i)) := by
      ext f
      simp [piCylinderSubgroup]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      (hN i).isClosed.preimage (continuous_apply i)
  have hnorm : (piCylinderSubgroup G s N).Normal :=
    ⟨fun f hf g i hi ↦ (hN i).normal.conj_mem _ (hf i hi) (g i)⟩
  let φ : (∀ i, G i) →* (∀ i : s, G i.val ⧸ N i.val) :=
    { toFun := fun f i ↦ QuotientGroup.mk (f i.val)
      map_one' := funext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ funext fun _ ↦ rfl }
  have hφ_cont : Continuous φ :=
    continuous_pi fun i ↦ QuotientGroup.continuous_mk.comp (continuous_apply i.val)
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    choose lift hlift using fun i : s ↦ QuotientGroup.mk_surjective (y i)
    refine ⟨fun i ↦ if hi : i ∈ s then lift ⟨i, hi⟩ else 1, funext fun ⟨i, hi⟩ ↦ ?_⟩
    simpa [φ, hi] using hlift ⟨i, hi⟩
  have hφ_ker : φ.ker = piCylinderSubgroup G s N := by
    ext f
    simp only [MonoidHom.mem_ker, funext_iff, φ, MonoidHom.coe_mk, OneHom.coe_mk,
      Pi.one_apply, QuotientGroup.eq_one_iff]
    exact ⟨fun hf i hi ↦ hf ⟨i, hi⟩, fun hf ⟨i, hi⟩ ↦ hf i hi⟩
  have hφ_open : IsOpenMap φ := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨f, hfU, rfl⟩
    obtain ⟨t, W, hW, htW⟩ := isOpen_pi_iff.mp hU f hfU
    let ts : Finset s := s.attach.filter fun i : s ↦ i.val ∈ t
    let V : Set (∀ i : s, G i.val ⧸ N i.val) :=
      (ts : Set s).pi fun i ↦ QuotientGroup.mk '' W i.val
    have hV_open : IsOpen V :=
      isOpen_set_pi ts.finite_toSet fun i hi ↦
        QuotientGroup.isOpenMap_coe _ (hW i.val (Finset.mem_filter.mp hi).2).1
    have hφfV : φ f ∈ V := fun i hi ↦
      ⟨f i.val, (hW i.val (Finset.mem_filter.mp hi).2).2, rfl⟩
    refine Filter.mem_of_superset (hV_open.mem_nhds hφfV) fun z hz ↦ ?_
    have hex_i : ∀ i : s, ∃ g : G i.val,
        (QuotientGroup.mk g : G i.val ⧸ N i.val) = z i ∧ (i.val ∈ t → g ∈ W i.val) := fun i ↦ by
      by_cases hit : i.val ∈ t
      · obtain ⟨g, hgW, hgz⟩ := hz i (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hit⟩)
        exact ⟨g, hgz, fun _ ↦ hgW⟩
      · obtain ⟨g, hgz⟩ := QuotientGroup.mk_surjective (z i)
        exact ⟨g, hgz, fun h ↦ absurd h hit⟩
    choose g hg_mk hg_W using hex_i
    let liftG : ∀ i, G i := fun i ↦ if hi : i ∈ s then g ⟨i, hi⟩ else f i
    refine ⟨liftG, htW fun i hit ↦ ?_, funext fun ⟨i, hi⟩ ↦ ?_⟩
    · by_cases his : i ∈ s
      · simpa [liftG, his] using hg_W ⟨i, his⟩ hit
      · simpa [liftG, his] using (hW i hit).2
    · simpa [φ, liftG, hi] using hg_mk ⟨i, hi⟩
  let eqvKer : ((∀ i, G i) ⧸ φ.ker) ≃ₜ* (∀ i : s, G i.val ⧸ N i.val) :=
    ContinuousMulEquiv.quotientKerEquivOfSurjective φ (hφ_open.isStrictMap hφ_cont) hφ_surj
  let eqvEq : ((∀ i, G i) ⧸ piCylinderSubgroup G s N) ≃ₜ* ((∀ i, G i) ⧸ φ.ker) :=
    { QuotientGroup.quotientMulEquivOfEq hφ_ker.symm with
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk
      continuous_invFun :=
        (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk }
  have hLie_fin : IsFiniteDimRealLieGroup (∀ i : s, G i.val ⧸ N i.val) :=
    PaperLib.TopologicalGroup.IsFiniteDimRealLieGroup.pi (fun i : s ↦ G i.val ⧸ N i.val) fun i ↦
      (hN i.val).isFiniteDimRealLieGroup
  exact ⟨hclosed, hnorm, hLie_fin.of_continuousMulEquiv (eqvEq.trans eqvKer)⟩

/-- Arbitrary Cartesian products of proto-Lie groups are proto-Lie groups. -/
theorem IsProtoLieGroup.pi {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (hG : ∀ i, IsProtoLieGroup (G i)) :
    IsProtoLieGroup (∀ i, G i) := by
  classical
  have _ : ∀ i, IsTopologicalGroup (G i) := fun i ↦ (hG i).isTopologicalGroup
  have _ : ∀ i, T2Space (G i) := fun i ↦ (hG i).t2Space
  choose 𝒩 h𝒩_ne h𝒩_ker h𝒩_dir h𝒩_nhds using fun i ↦ (hG i).2.2
  choose N₀ hN₀ using h𝒩_ne
  let 𝒩_prod : Set (_root_.Subgroup (∀ i, G i)) :=
    {M | ∃ (s : Finset ι) (N : ∀ i, _root_.Subgroup (G i)),
      (∀ i, N i ∈ 𝒩 i) ∧ M = piCylinderSubgroup G s N}
  refine ⟨inferInstance, inferInstance, 𝒩_prod,
    ⟨piCylinderSubgroup G ∅ N₀, ∅, N₀, hN₀, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨s, N, hN, rfl⟩
    exact isClosedLieKernel_piCylinderSubgroup G s N fun i ↦ h𝒩_ker i (N i) (hN i)
  · rintro _ ⟨s₁, N₁, hN₁, rfl⟩ _ ⟨s₂, N₂, hN₂, rfl⟩
    choose N₃ hN₃_mem hN₃_le using fun i ↦ h𝒩_dir i (N₁ i) (hN₁ i) (N₂ i) (hN₂ i)
    refine ⟨piCylinderSubgroup G (s₁ ∪ s₂) N₃, ⟨s₁ ∪ s₂, N₃, hN₃_mem, rfl⟩, ?_⟩
    refine le_inf (fun f hf i hi ↦ ?_) (fun f hf i hi ↦ ?_)
    · exact (hN₃_le i (hf i (Finset.mem_union_left s₂ hi))).1
    · exact (hN₃_le i (hf i (Finset.mem_union_right s₁ hi))).2
  · intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨s, t, ht_nhds, htsub⟩ := hU
    choose M hM_mem hMt using fun i ↦ h𝒩_nhds i (t i) (ht_nhds i)
    let N : ∀ i, _root_.Subgroup (G i) := fun i ↦ if i ∈ s then M i else N₀ i
    have hN_mem : ∀ i, N i ∈ 𝒩 i := fun i ↦ by
      by_cases hi : i ∈ s
      · simpa [N, hi] using hM_mem i
      · simpa [N, hi] using hN₀ i
    refine ⟨piCylinderSubgroup G s N, ⟨s, N, hN_mem, rfl⟩, fun f hf ↦ ?_⟩
    refine htsub fun i hi ↦ hMt i ?_
    have hfi : f i ∈ N i := hf i hi
    rwa [show N i = M i from ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hfi

/-- Binary products of proto-Lie groups are proto-Lie groups. -/
theorem IsProtoLieGroup.prod {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (hG : IsProtoLieGroup G) (hH : IsProtoLieGroup H) :
    IsProtoLieGroup (G × H) := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : IsTopologicalGroup H := hH.isTopologicalGroup
  have _ : T2Space G := hG.t2Space
  have _ : T2Space H := hH.t2Space
  rcases hG.2.2 with ⟨𝒩G, hG_ne, hG_ker, hG_dir, hG_nhds⟩
  rcases hH.2.2 with ⟨𝒩H, hH_ne, hH_ker, hH_dir, hH_nhds⟩
  obtain ⟨N₀G, hN₀G⟩ := hG_ne
  obtain ⟨N₀H, hN₀H⟩ := hH_ne
  let 𝒩_pair : Set (_root_.Subgroup (G × H)) :=
    {M | ∃ (NG : _root_.Subgroup G) (NH : _root_.Subgroup H),
      NG ∈ 𝒩G ∧ NH ∈ 𝒩H ∧ M = NG.prod NH}
  refine ⟨inferInstance, inferInstance, 𝒩_pair,
    ⟨N₀G.prod N₀H, N₀G, N₀H, hN₀G, hN₀H, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨NG, NH, hNG, hNH, rfl⟩
    have hkerG : PaperLib.Subgroup.IsClosedLieKernel NG := hG_ker NG hNG
    have hkerH : PaperLib.Subgroup.IsClosedLieKernel NH := hH_ker NH hNH
    have _ : NG.Normal := hkerG.normal
    have _ : NH.Normal := hkerH.normal
    have hclosed : IsClosed ((NG.prod NH : _root_.Subgroup (G × H)) : Set (G × H)) := by
      have heq : ((NG.prod NH : _root_.Subgroup (G × H)) : Set (G × H)) =
          (NG : Set G) ×ˢ (NH : Set H) := rfl
      rw [heq]
      exact hkerG.isClosed.prod hkerH.isClosed
    have hnorm : (NG.prod NH).Normal :=
      ⟨fun ⟨x, y⟩ ⟨hx, hy⟩ ⟨a, b⟩ ↦
        ⟨hkerG.normal.conj_mem _ hx a, hkerH.normal.conj_mem _ hy b⟩⟩
    let φ : (G × H) →* (G ⧸ NG) × (H ⧸ NH) :=
      (QuotientGroup.mk' NG).prodMap (QuotientGroup.mk' NH)
    have hφ_cont : Continuous φ :=
      (QuotientGroup.continuous_mk.comp continuous_fst).prodMk
        (QuotientGroup.continuous_mk.comp continuous_snd)
    have hφ_surj : Function.Surjective φ := fun ⟨qg, qh⟩ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective qg
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective qh
      exact ⟨(g, h), rfl⟩
    have hφ_open : IsOpenMap φ :=
      _root_.IsOpenMap.prodMap (QuotientGroup.isOpenMap_coe (N := NG))
        (QuotientGroup.isOpenMap_coe (N := NH))
    have hφ_ker : φ.ker = NG.prod NH := by
      ext ⟨x, y⟩
      simp [φ, Prod.ext_iff, QuotientGroup.eq_one_iff, _root_.Subgroup.mem_prod]
    let eqvKer : ((G × H) ⧸ φ.ker) ≃ₜ* ((G ⧸ NG) × (H ⧸ NH)) :=
      ContinuousMulEquiv.quotientKerEquivOfSurjective φ (hφ_open.isStrictMap hφ_cont) hφ_surj
    let eqvEq : ((G × H) ⧸ (NG.prod NH)) ≃ₜ* ((G × H) ⧸ φ.ker) :=
      { QuotientGroup.quotientMulEquivOfEq hφ_ker.symm with
        continuous_toFun :=
          (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk
        continuous_invFun :=
          (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk }
    have hLieProd : IsFiniteDimRealLieGroup ((G ⧸ NG) × (H ⧸ NH)) :=
      hkerG.isFiniteDimRealLieGroup.prod hkerH.isFiniteDimRealLieGroup
    exact ⟨hclosed, hnorm, hLieProd.of_continuousMulEquiv (eqvEq.trans eqvKer)⟩
  · rintro _ ⟨NG₁, NH₁, hG₁, hH₁, rfl⟩ _ ⟨NG₂, NH₂, hG₂, hH₂, rfl⟩
    obtain ⟨NG₃, hG₃, hG_le⟩ := hG_dir NG₁ hG₁ NG₂ hG₂
    obtain ⟨NH₃, hH₃, hH_le⟩ := hH_dir NH₁ hH₁ NH₂ hH₂
    refine ⟨NG₃.prod NH₃, ⟨NG₃, NH₃, hG₃, hH₃, rfl⟩, le_inf ?_ ?_⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨(hG_le hx).1, (hH_le hy).1⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨(hG_le hx).2, (hH_le hy).2⟩
  · intro U hU
    rw [show (1 : G × H) = (1, 1) from rfl, nhds_prod_eq, Filter.mem_prod_iff] at hU
    obtain ⟨UG, hUG, UH, hUH, hsub⟩ := hU
    obtain ⟨NG, hNG, hNG_sub⟩ := hG_nhds UG hUG
    obtain ⟨NH, hNH, hNH_sub⟩ := hH_nhds UH hUH
    refine ⟨NG.prod NH, ⟨NG, NH, hNG, hNH, rfl⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact hsub ⟨hNG_sub hx, hNH_sub hy⟩

/-- A group $G$ equipped with a topology is a **pro-Lie group**
(`PaperLib.TopologicalGroup.IsProLieGroup`) if it is a Raïkov-complete proto-Lie group
(equivalently, isomorphic as a topological group to a projective limit of Hausdorff
finite-dimensional smooth real Lie groups). -/
def IsProLieGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  IsProtoLieGroup G ∧ ∃ (_ : IsTopologicalGroup G), IsRaikovComplete G

/-- Definitional characterization of `PaperLib.TopologicalGroup.IsProLieGroup`. -/
lemma isProLieGroup_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsProLieGroup G =
      (IsProtoLieGroup G ∧ ∃ (_ : IsTopologicalGroup G), IsRaikovComplete G) := by
  rfl

/-- Equivalent characterization of `PaperLib.TopologicalGroup.IsProLieGroup`. -/
@[grind =]
theorem isProLieGroup_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsProLieGroup G ↔
      IsProtoLieGroup G ∧ ∃ (_ : IsTopologicalGroup G), IsRaikovComplete G := by
  exact Iff.rfl

/-- Every `IsProLieGroup` is a proto-Lie group. -/
theorem IsProLieGroup.isProtoLieGroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsProLieGroup G) : IsProtoLieGroup G :=
  hG.1

/-- Every `IsProLieGroup` is a topological group. -/
theorem IsProLieGroup.isTopologicalGroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsProLieGroup G) : IsTopologicalGroup G :=
  hG.1.isTopologicalGroup

/-- Every `IsProLieGroup` is Hausdorff. -/
theorem IsProLieGroup.t2Space {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsProLieGroup G) : T2Space G :=
  hG.1.t2Space

/-- Every `IsProLieGroup` is Raïkov-complete. -/
theorem IsProLieGroup.isRaikovComplete {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsProLieGroup G) :
    (let _ := hG.isTopologicalGroup; IsRaikovComplete G) :=
  hG.2.choose_spec

/-- Transporting `IsProLieGroup` backwards along a continuous multiplicative equivalence
`e : H ≃ₜ* G`. -/
theorem IsProLieGroup.of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (hG : IsProLieGroup G) (e : H ≃ₜ* G) :
    IsProLieGroup H := by
  have hproto : IsProtoLieGroup H := hG.isProtoLieGroup.of_continuousMulEquiv e
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : IsTopologicalGroup H := hproto.isTopologicalGroup
  have _ : IsRaikovComplete G := hG.isRaikovComplete
  exact ⟨hproto, inferInstance, (ContinuousMulEquiv.isRaikovComplete_iff e).mpr inferInstance⟩

/-- Invariance of `PaperLib.TopologicalGroup.IsProLieGroup` under topological group isomorphisms. -/
theorem isProLieGroup_congr {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (e : H ≃ₜ* G) :
    IsProLieGroup H ↔ IsProLieGroup G :=
  ⟨fun h ↦ h.of_continuousMulEquiv e.symm, fun h ↦ h.of_continuousMulEquiv e⟩

/-- Every Hausdorff finite-dimensional smooth real Lie group is a pro-Lie group. -/
theorem IsProLieGroup.of_isFiniteDimRealLieGroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) :
    IsProLieGroup G := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : LocallyCompactSpace G := hG.locallyCompactSpace
  exact ⟨IsProtoLieGroup.of_isFiniteDimRealLieGroup hG, inferInstance,
    PaperLib.TopologicalGroup.IsRaikovComplete.of_weaklyLocallyCompactSpace G⟩

/-- Every discrete topological group is a pro-Lie group. -/
theorem isProLieGroup_of_discreteTopology (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsProLieGroup G :=
  IsProLieGroup.of_isFiniteDimRealLieGroup (isFiniteDimRealLieGroup_of_discreteTopology G)

/-- Positive witness: `Circle` is a compact connected abelian pro-Lie group. -/
theorem isProLieGroup_circle : IsProLieGroup Circle :=
  IsProLieGroup.of_isFiniteDimRealLieGroup isFiniteDimRealLieGroup_circle

/-- Every finite-dimensional real Euclidean space `Multiplicative (EuclideanSpace ℝ (Fin d))` is
a pro-Lie group. -/
theorem isProLieGroup_multiplicative_euclideanSpace (d : ℕ) :
    IsProLieGroup (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  IsProLieGroup.of_isFiniteDimRealLieGroup
    (isFiniteDimRealLieGroup_multiplicative_euclideanSpace d)

/-- Positive witness: `Multiplicative ℝ` is a non-compact connected abelian pro-Lie group. -/
theorem isProLieGroup_multiplicative_real : IsProLieGroup (Multiplicative ℝ) :=
  IsProLieGroup.of_isFiniteDimRealLieGroup
    (isFiniteDimRealLieGroup_of_lieGroup (E := ℝ))

/-- Every commutative locally profinite topological group is a pro-Lie group. -/
theorem isProLieGroup_of_isLocallyProfinite_of_isMulCommutative {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [IsMulCommutative G]
    (hG : IsLocallyProfinite G) :
    IsProLieGroup G := by
  obtain ⟨ht2, hlc, hbase⟩ := hG
  have _ : T2Space G := ht2
  have _ : LocallyCompactSpace G := hlc
  have hproto : IsProtoLieGroup G := by
    refine (isProtoLieGroup_iff_of_isMulCommutative).mpr ⟨inferInstance, ht2, fun U hU ↦ ?_⟩
    obtain ⟨K, _, hKU⟩ := hbase U hU
    have _ : K.toSubgroup.Normal := _root_.Subgroup.normal_of_isMulCommutative K.toSubgroup
    have _ : DiscreteTopology (G ⧸ K.toSubgroup) :=
      discreteTopology_quotient_openNormalSubgroup ⟨K, ‹_›⟩
    exact ⟨K.toSubgroup, ⟨K.isClosed, ‹_›,
      isFiniteDimRealLieGroup_of_discreteTopology (G ⧸ K.toSubgroup)⟩, hKU⟩
  exact ⟨hproto, inferInstance,
    PaperLib.TopologicalGroup.IsRaikovComplete.of_weaklyLocallyCompactSpace G⟩

/-- Positive witness: the compact non-Lie profinite group `CantorGroup` is a pro-Lie group. -/
theorem isProLieGroup_cantorGroup : IsProLieGroup CantorGroup :=
  isProLieGroup_of_isLocallyProfinite_of_isMulCommutative isLocallyProfinite_cantorGroup

/-- Arbitrary Cartesian products of pro-Lie groups are pro-Lie groups. -/
theorem IsProLieGroup.pi {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (hG : ∀ i, IsProLieGroup (G i)) :
    IsProLieGroup (∀ i, G i) := by
  have _ : ∀ i, IsTopologicalGroup (G i) := fun i ↦ (hG i).isTopologicalGroup
  have _ : ∀ i, IsRaikovComplete (G i) := fun i ↦ (hG i).isRaikovComplete
  exact ⟨IsProtoLieGroup.pi G fun i ↦ (hG i).isProtoLieGroup, inferInstance,
    instIsRaikovCompletePi⟩

/-- Binary products of pro-Lie groups are pro-Lie groups. -/
theorem IsProLieGroup.prod {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (hG : IsProLieGroup G) (hH : IsProLieGroup H) :
    IsProLieGroup (G × H) := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : IsTopologicalGroup H := hH.isTopologicalGroup
  have _ : IsRaikovComplete G := hG.isRaikovComplete
  have _ : IsRaikovComplete H := hH.isRaikovComplete
  exact ⟨hG.isProtoLieGroup.prod hH.isProtoLieGroup, inferInstance, instIsRaikovCompleteProd⟩

/-- Negative witness: `Multiplicative (ZMod 2)` with the indiscrete topology fails Hausdorffness
and therefore is not a proto-Lie group (nor a pro-Lie group). -/
theorem not_isProtoLieGroup_zmod_two_top :
    ¬ @IsProtoLieGroup (Multiplicative (ZMod 2)) _
        (⊤ : TopologicalSpace (Multiplicative (ZMod 2))) := by
  let G := Multiplicative (ZMod 2)
  let topG : TopologicalSpace G := ⊤
  intro hproto
  have ht2 : @T2Space G topG := @IsProtoLieGroup.t2Space G _ topG hproto
  obtain ⟨x, y, hxy⟩ := exists_pair_ne G
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := @t2_separation G topG ht2 x y hxy
  rcases (@isOpen_top_iff G U).mp hUo with rfl | rfl
  · exact Set.notMem_empty x hxU
  · rcases (@isOpen_top_iff G V).mp hVo with rfl | rfl
    · exact Set.notMem_empty y hyV
    · exact Set.disjoint_iff.mp hdisj ⟨hxU, hyV⟩

/-- Negative witness: `Multiplicative ℚ` with the Euclidean subspace topology from `ℝ` is a
Hausdorff commutative topological group that is not Raïkov-complete and hence not a pro-Lie
group. -/
theorem not_isProLieGroup_multiplicative_rat :
    ¬ IsProLieGroup (Multiplicative ℚ) := by
  intro hQ
  have hrc : IsRaikovComplete (Multiplicative ℚ) := hQ.isRaikovComplete
  have hrc_add : TopologicalAddGroup.IsRaikovComplete ℚ := by
    let _ : UniformSpace ℚ := IsTopologicalAddGroup.twoSidedUniformSpace ℚ
    let _ : UniformSpace (Multiplicative ℚ) :=
      IsTopologicalGroup.twoSidedUniformSpace (Multiplicative ℚ)
    refine ⟨⟨fun {f} hf ↦ ?_⟩⟩
    have hf_mul : @Cauchy (Multiplicative ℚ)
        (IsTopologicalGroup.twoSidedUniformSpace (Multiplicative ℚ))
        (f.map Multiplicative.ofAdd) := by
      refine ⟨hf.1.map _, fun s hs ↦ ?_⟩
      rcases (IsTopologicalGroup.mem_uniformity_twoSided_iff
        (G := Multiplicative ℚ)).mp hs with ⟨U, hU, hUs⟩
      have hU_add : Multiplicative.ofAdd ⁻¹' U ∈ 𝓝 (0 : ℚ) :=
        continuous_ofAdd.continuousAt.preimage_mem_nhds (by simpa using hU)
      obtain ⟨t, ht_f, ht_sub⟩ := Filter.mem_prod_same_iff.mp <| hf.2
        ((IsTopologicalAddGroup.mem_uniformity_twoSided_iff (G := ℚ)).mpr
          ⟨_, hU_add, Subset.rfl⟩)
      refine Filter.mem_prod_same_iff.mpr
        ⟨Multiplicative.ofAdd '' t, Filter.image_mem_map ht_f, ?_⟩
      rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
      exact hUs (ht_sub (Set.mk_mem_prod ha hb))
    obtain ⟨x, hx⟩ := hrc.completeSpace_twoSided.complete hf_mul
    refine ⟨Multiplicative.toAdd x, ?_⟩
    simpa [Filter.Tendsto, Filter.map_map, Function.comp_def] using
      continuous_toAdd.continuousAt.tendsto.comp hx
  exact TopologicalAddGroup.not_isRaikovComplete_rat hrc_add

/-- Negative witness: the compact connected abelian pro-Lie group `ℕ → Circle` is not a
finite-dimensional real Lie group (`TopologicalGroup.IsFiniteDimRealLieGroup`). -/
theorem not_isFiniteDimRealLieGroup_nat_circle :
    ¬ IsFiniteDimRealLieGroup (ℕ → Circle) := by
  intro hLie
  obtain ⟨U, hU, htriv⟩ := hLie.hasNoSmallSubgroups
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨s, t, ht_nhds, htsub⟩ := hU
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
  let K : _root_.Subgroup (ℕ → Circle) :=
    { carrier := {f | ∀ i ∈ s, f i = 1}
      one_mem' := fun _ _ ↦ rfl
      mul_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      inv_mem' := fun ha i hi ↦ by simp [ha i hi] }
  have hKU : (K : Set (ℕ → Circle)) ⊆ U := fun f hf ↦ htsub fun i hi ↦ by
    have hfi : f i = 1 := hf i hi
    rw [hfi]
    exact mem_of_mem_nhds (ht_nhds i)
  have hbot := htriv K hKU
  classical
  let g : ℕ → Circle := Function.update 1 n (-1)
  have hgK : g ∈ K := fun i hi ↦ by
    have hin : i ≠ n := fun h ↦ hn (h ▸ hi)
    simp [g, hin]
  have hg1 : g = 1 := _root_.Subgroup.mem_bot.mp (hbot ▸ hgK)
  have hgn : (-1 : Circle) = 1 := by
    have hpt := congrFun hg1 n
    simpa [g] using hpt
  have hC : (-1 : ℂ) = 1 := congrArg (Subtype.val : Circle → ℂ) hgn
  norm_num at hC

end TopologicalGroup

end ProtoLieAndProLie

end PaperLib
