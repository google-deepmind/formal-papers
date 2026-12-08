/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.GroupTheory.Braid.GarsideTwist
public import PaperLib.GroupTheory.Braid.SurfaceBraid.EssentialDisk
public import PaperLib.GroupTheory.Braid.SurfaceBraid.TwoStrandTorsion
public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

import PaperLib.AlgebraicTopology.Cohomology.ElementaryAbelian

/-!
# Disk Braid Isomorphism, Subsurface Base Cases, and Sharpness Obstructions

This module establishes, under standard Lean axioms together with the canonical registered external
pillar `PaperLib.Topology.SurfaceBraidGroup.fox_neuwirth_disk_classifying_homotopyEquiv`, the
bridge between surface braid groups of the closed $2$-disk and Artin's classical braid groups,
together with unconditional base cases and sharpness obstructions on $S^2$ and
$\mathbb{R}\mathrm{P}^2$:

1. **Unconditional base cases and projection API (`IsEssentialSubsurface`, $n \le 1$,
   homeomorphisms)** under standard Lean axioms:
   - `PaperLib.Topology.IsEssentialSubsurface.isSurfaceWithBoundary_source`,
     `.connectedSpace_source`, `.isSurfaceWithBoundary_target`, `.isEmbedding`,
     `.hasNoDiskComplementComponent`.
   - `PaperLib.Topology.SurfaceBraidGroup.fox_neuwirth_disk_classifying_homotopyEquiv_of_le_one`,
     `PaperLib.Topology.SurfaceBraidGroup.diskBraidMulEquivExists_of_le_one`,
     `PaperLib.Topology.SurfaceBraidGroup.mapOfEmbedding_injective_of_le_one_disk`: exact base
     cases for $n \le 1$ strand without external pillars.
   - `PaperLib.Topology.SurfaceBraidGroup.mapOfEmbedding_injective_of_homeomorph`,
     `PaperLib.Topology.SurfacePureBraidGroup.mapOfEmbedding_injective_of_homeomorph`:
     homeomorphic embedding base cases.
2. **Unconditional sharpness obstructions on $S^2$ and $\mathbb{R}\mathrm{P}^2$** under standard
   Lean axioms:
   - `PaperLib.BraidGroup.infinite_of_two_le`,
     `PaperLib.BraidGroup.infinite_pureSubgroup_of_two_le`: infinitude of $B_n$ and $P_n$ for
     $n \ge 2$.
   - `PaperLib.Topology.SurfaceBraidGroup.not_injective_braidGroup_two_compactTwoSphere`,
     `not_injective_braidGroup_two_compactRealProjectivePlane`,
     `PaperLib.Topology.SurfacePureBraidGroup.not_injective_pureSubgroup_two_compactTwoSphere`,
     `not_injective_pureSubgroup_two_compactRealProjectivePlane`:
     impossibility of embedding $B_2$ or $P_2$ into the $2$-strand braid groups of $S^2$ or
     $\mathbb{R}\mathrm{P}^2$.
   - `PaperLib.Topology.isEmpty_homeomorph_compactRealProjectivePlane_compactTwoSphere` and
     `PaperLib.Topology.exists_essentialDiskEmbedding_compactRealProjectivePlane`:
     $\mathbb{R}\mathrm{P}^2 \not\cong S^2$ and existence of an essential closed disk in
     $\mathbb{R}\mathrm{P}^2$.
3. **Canonical external pillar and corollaries**:
   - `PaperLib.Topology.SurfaceBraidGroup.fox_neuwirth_disk_classifying_homotopyEquiv`
     (Fadell–Neuwirth / Fox–Neuwirth classifying-space homotopy equivalence
     $C_n(D^2) \simeq_h \mathrm{B}\mathcal{B}_n$ intertwining `permHom` on $\pi_1$) and derived
     corollaries `PaperLib.Topology.SurfaceBraidGroup.diskBraidMulEquivExists`,
     `diskBraidMulEquiv`, `permHom_comp_diskBraidMulEquiv`, `permHom_diskBraidMulEquiv`,
     `diskPureBraidMulEquiv`, `coe_diskPureBraidMulEquiv`, `subtype_comp_diskPureBraidMulEquiv`,
     and `not_injective_mapOfEmbedding_disk_compactRealProjectivePlane_two`.

## Main declarations

- `PaperLib.Topology.IsEssentialSubsurface.isSurfaceWithBoundary_source`,
  `.connectedSpace_source`, `.isSurfaceWithBoundary_target`, `.isEmbedding`,
  `.hasNoDiskComplementComponent`
- `PaperLib.BraidGroup.infinite_of_two_le`,
  `PaperLib.BraidGroup.infinite_pureSubgroup_of_two_le`
- `PaperLib.Topology.SurfaceBraidGroup.fox_neuwirth_disk_classifying_homotopyEquiv_of_le_one`,
  `PaperLib.Topology.SurfaceBraidGroup.diskBraidMulEquivExists_of_le_one`,
  `PaperLib.Topology.SurfaceBraidGroup.mapOfEmbedding_injective_of_le_one_disk`,
  `PaperLib.Topology.SurfaceBraidGroup.mapOfEmbedding_injective_of_homeomorph`,
  `PaperLib.Topology.SurfacePureBraidGroup.mapOfEmbedding_injective_of_homeomorph`
- `PaperLib.Topology.SurfaceBraidGroup.not_injective_braidGroup_two_compactTwoSphere`,
  `PaperLib.Topology.SurfaceBraidGroup.not_injective_braidGroup_two_compactRealProjectivePlane`,
  `PaperLib.Topology.SurfacePureBraidGroup.not_injective_pureSubgroup_two_compactTwoSphere`,
  `SurfacePureBraidGroup.not_injective_pureSubgroup_two_compactRealProjectivePlane`,
  `PaperLib.Topology.isEmpty_homeomorph_compactRealProjectivePlane_compactTwoSphere`,
  `PaperLib.Topology.exists_essentialDiskEmbedding_compactRealProjectivePlane`
- `PaperLib.Topology.SurfaceBraidGroup.fox_neuwirth_disk_classifying_homotopyEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.diskBraidMulEquivExists`,
  `PaperLib.Topology.SurfaceBraidGroup.diskBraidMulEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.permHom_comp_diskBraidMulEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.permHom_diskBraidMulEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.diskPureBraidMulEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.coe_diskPureBraidMulEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.subtype_comp_diskPureBraidMulEquiv`,
  `SurfaceBraidGroup.not_injective_mapOfEmbedding_disk_compactRealProjectivePlane_two`

## References

- E. Artin, "Theory of Braids", *Ann. of Math.* (2) **48** (1947), 101–126, Theorem 16
  (DOI: `10.2307/1969218`).
- E. Fadell and L. Neuwirth, "Configuration spaces", *Math. Scand.* **10** (1962), 111–118,
  Theorem 1 and Corollary 2.2 (DOI: `10.7146/math.scand.a-10517`).
- R. Fox and L. Neuwirth, "The braid groups", *Math. Scand.* **10** (1962), 119–126,
  Main Theorem (Section 2) (DOI: `10.7146/math.scand.a-10518`).
- J. Van Buskirk, "Braid Groups of Compact 2-Manifolds with Elements of Finite Order",
  *Trans. Amer. Math. Soc.* **122** (1966), 81–97 (DOI: `10.1090/s0002-9947-1966-0189013-x`).
- L. Paris and D. Rolfsen, "Geometric subgroups of surface braid groups", *Ann. Inst. Fourier*
  **49** (1999), no. 2, 417–472 (DOI: `10.5802/aif.1680`).
-/

public section

noncomputable section

namespace PaperLib

/-! ### 1. Projection API for `_root_.Topology.IsEssentialSubsurface` -/

namespace Topology.IsEssentialSubsurface

/-- The source space of an essential subsurface embedding is a topological $2$-manifold with
boundary. -/
theorem isSurfaceWithBoundary_source {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {e : N → M} (he : _root_.Topology.IsEssentialSubsurface e) :
    TopologicalSpace.IsSurfaceWithBoundary N :=
  he.1

/-- The source space of an essential subsurface embedding is connected. -/
theorem connectedSpace_source {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {e : N → M} (he : _root_.Topology.IsEssentialSubsurface e) : ConnectedSpace N :=
  he.2.1

/-- The target space of an essential subsurface embedding is a topological $2$-manifold with
boundary. -/
theorem isSurfaceWithBoundary_target {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {e : N → M} (he : _root_.Topology.IsEssentialSubsurface e) :
    TopologicalSpace.IsSurfaceWithBoundary M :=
  he.2.2.1

/-- An essential subsurface embedding is a topological embedding. -/
theorem isEmbedding {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {e : N → M} (he : _root_.Topology.IsEssentialSubsurface e) : _root_.Topology.IsEmbedding e :=
  he.2.2.2.1

/-- The image of an essential subsurface embedding has no closed-disk complementary components in
the ambient space `M`. -/
theorem hasNoDiskComplementComponent {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {e : N → M} (he : _root_.Topology.IsEssentialSubsurface e) :
    _root_.Topology.HasNoDiskComplementComponent M (Set.range e) :=
  he.2.2.2.2

end Topology.IsEssentialSubsurface

/-! ### 2. Infinitude of Artin Braid and Pure Braid Groups for $n \ge 2$ -/

namespace BraidGroup

open TauCeti.BraidGroup

/-- For every `n ≥ 2`, Artin's braid group `TauCeti.BraidGroup n` is infinite (witnessed by integer
powers of `sigma 0`). -/
theorem infinite_of_two_le {n : ℕ} (hn : 2 ≤ n) : Infinite (TauCeti.BraidGroup n) := by
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  refine Infinite.of_injective (fun k : ℤ ↦ sigma i₀ ^ k) fun a b hab ↦ ?_
  have h1 : sigma i₀ ^ (a - b) = 1 := by
    rw [zpow_sub, show sigma i₀ ^ a = sigma i₀ ^ b from hab, mul_inv_cancel]
  exact sub_eq_zero.mp ((sigma_zpow_eq_one_iff i₀ (a - b)).mp h1)

/-- For every `n ≥ 2`, the pure braid subgroup `TauCeti.BraidGroup.pureSubgroup n` is infinite
(witnessed by integer powers of `sigma 0 ^ 2`). -/
theorem infinite_pureSubgroup_of_two_le {n : ℕ} (hn : 2 ≤ n) : Infinite (pureSubgroup n) := by
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  refine Infinite.of_injective
      (fun k : ℤ ↦ (⟨sigma i₀ ^ (2 * k),
        (sigma_zpow_mem_pureSubgroup_iff i₀ (2 * k)).mpr ⟨k, two_mul k⟩⟩ : pureSubgroup n))
      fun a b hab ↦ ?_
  have hval : sigma i₀ ^ (2 * a) = sigma i₀ ^ (2 * b) := congrArg Subtype.val hab
  have h1 : sigma i₀ ^ (2 * a - 2 * b) = 1 := by
    rw [zpow_sub, hval, mul_inv_cancel]
  have hdiff : 2 * a - 2 * b = 0 := (sigma_zpow_eq_one_iff i₀ (2 * a - 2 * b)).mp h1
  omega

end BraidGroup

/-! ### 3. Base Cases ($n \le 1$ and Homeomorphisms) -/

namespace Topology

namespace SurfacePureBraidGroup

/-- For any homeomorphism `h : N ≃ₜ M`,
`_root_.Topology.SurfacePureBraidGroup.mapOfEmbedding h.isEmbedding p₀` is injective under
standard Lean axioms. -/
theorem mapOfEmbedding_injective_of_homeomorph {N M : Type*} [TopologicalSpace N]
    [TopologicalSpace M] (h : N ≃ₜ M) {n : ℕ} (p₀ : OrderedConfigurationSpace N (Fin n)) :
    Function.Injective (_root_.Topology.SurfacePureBraidGroup.mapOfEmbedding h.isEmbedding p₀) := by
  intro a b hab
  apply (_root_.Topology.SurfacePureBraidGroup.congrMulEquiv h p₀).injective
  rwa [_root_.Topology.SurfacePureBraidGroup.congrMulEquiv_apply,
    _root_.Topology.SurfacePureBraidGroup.congrMulEquiv_apply]

end SurfacePureBraidGroup

namespace SurfaceBraidGroup

/-- For `n ≤ 1`, both `_root_.Topology.SurfaceBraidGroup CompactClosedDisk2 p₀` and
`TauCeti.BraidGroup n` are trivial, giving a `permHom`-intertwining isomorphism under standard
Lean axioms. -/
theorem diskBraidMulEquivExists_of_le_one {n : ℕ} (hn : n ≤ 1)
    (p₀ : OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)) :
    ∃ e : _root_.Topology.SurfaceBraidGroup _root_.Topology.CompactClosedDisk2 p₀ ≃*
        TauCeti.BraidGroup n,
      (TauCeti.BraidGroup.permHom n).comp e.toMonoidHom =
        _root_.Topology.SurfaceBraidGroup.permHom p₀ := by
  have _ : Subsingleton (TauCeti.BraidGroup n) := TauCeti.BraidGroup.subsingleton_of_le_one hn
  have _ : Subsingleton
      (_root_.Topology.SurfaceBraidGroup _root_.Topology.CompactClosedDisk2 p₀) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · infer_instance
    · infer_instance
  have _ : Subsingleton (Equiv.Perm (Fin n)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · infer_instance
    · infer_instance
  refine ⟨MonoidHom.toMulEquiv 1 1
      (MonoidHom.ext fun _ ↦ Subsingleton.elim _ _)
      (MonoidHom.ext fun _ ↦ Subsingleton.elim _ _), ?_⟩
  exact MonoidHom.ext fun _ ↦ Subsingleton.elim _ _

/-- For `n ≤ 1`, `_root_.Topology.SurfaceBraidGroup.mapOfEmbedding hf p₀` out of
`CompactClosedDisk2` is injective for any topological embedding `f : CompactClosedDisk2 → M` under
standard Lean axioms. -/
theorem mapOfEmbedding_injective_of_le_one_disk {M : Type*} [TopologicalSpace M]
    {f : _root_.Topology.CompactClosedDisk2 → M} (hf : _root_.Topology.IsEmbedding f)
    {n : ℕ} (hn : n ≤ 1)
    (p₀ : OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)) :
    Function.Injective (_root_.Topology.SurfaceBraidGroup.mapOfEmbedding hf p₀) := by
  have _ : Subsingleton
      (_root_.Topology.SurfaceBraidGroup _root_.Topology.CompactClosedDisk2 p₀) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · infer_instance
    · infer_instance
  intro a b _
  exact Subsingleton.elim a b

/-- For any homeomorphism `h : N ≃ₜ M`,
`_root_.Topology.SurfaceBraidGroup.mapOfEmbedding h.isEmbedding p₀` is injective under standard
Lean axioms. -/
theorem mapOfEmbedding_injective_of_homeomorph {N M : Type*} [TopologicalSpace N]
    [TopologicalSpace M] (h : N ≃ₜ M) {n : ℕ} (p₀ : OrderedConfigurationSpace N (Fin n)) :
    Function.Injective (_root_.Topology.SurfaceBraidGroup.mapOfEmbedding h.isEmbedding p₀) := by
  intro a b hab
  apply (_root_.Topology.SurfaceBraidGroup.congrMulEquiv h p₀).injective
  rwa [_root_.Topology.SurfaceBraidGroup.congrMulEquiv_apply,
    _root_.Topology.SurfaceBraidGroup.congrMulEquiv_apply]

/-! ### 4. Sharpness Obstructions on $S^2$ and $\mathbb{R}\mathrm{P}^2$ -/

/-- No injective homomorphism exists from `TauCeti.BraidGroup 2` into
`_root_.Topology.SurfaceBraidGroup _root_.Topology.CompactTwoSphere q₀`. -/
theorem not_injective_braidGroup_two_compactTwoSphere
    (q₀ : OrderedConfigurationSpace _root_.Topology.CompactTwoSphere (Fin 2))
    (ψ : TauCeti.BraidGroup 2 →*
      _root_.Topology.SurfaceBraidGroup _root_.Topology.CompactTwoSphere q₀) :
    ¬ Function.Injective ψ := by
  intro hψ
  have _ : Infinite (TauCeti.BraidGroup 2) := PaperLib.BraidGroup.infinite_of_two_le le_rfl
  have _ : Finite (TauCeti.BraidGroup 2) := Finite.of_injective ψ hψ
  exact not_finite (TauCeti.BraidGroup 2)

/-- No injective homomorphism exists from `TauCeti.BraidGroup 2` into
`_root_.Topology.SurfaceBraidGroup _root_.Topology.CompactRealProjectivePlane q₀`. -/
theorem not_injective_braidGroup_two_compactRealProjectivePlane
    (q₀ : OrderedConfigurationSpace _root_.Topology.CompactRealProjectivePlane (Fin 2))
    (ψ : TauCeti.BraidGroup 2 →*
      _root_.Topology.SurfaceBraidGroup _root_.Topology.CompactRealProjectivePlane q₀) :
    ¬ Function.Injective ψ := by
  intro hψ
  have _ : Infinite (TauCeti.BraidGroup 2) := PaperLib.BraidGroup.infinite_of_two_le le_rfl
  have _ : Finite (TauCeti.BraidGroup 2) := Finite.of_injective ψ hψ
  exact not_finite (TauCeti.BraidGroup 2)

end SurfaceBraidGroup

namespace SurfacePureBraidGroup

/-- No injective homomorphism exists from `TauCeti.BraidGroup.pureSubgroup 2` into
`_root_.Topology.SurfacePureBraidGroup _root_.Topology.CompactTwoSphere q₀`. -/
theorem not_injective_pureSubgroup_two_compactTwoSphere
    (q₀ : OrderedConfigurationSpace _root_.Topology.CompactTwoSphere (Fin 2))
    (ψ : TauCeti.BraidGroup.pureSubgroup 2 →*
      _root_.Topology.SurfacePureBraidGroup _root_.Topology.CompactTwoSphere q₀) :
    ¬ Function.Injective ψ := by
  intro hψ
  have _ : Infinite (TauCeti.BraidGroup.pureSubgroup 2) :=
    PaperLib.BraidGroup.infinite_pureSubgroup_of_two_le le_rfl
  have _ : Finite (TauCeti.BraidGroup.pureSubgroup 2) := Finite.of_injective ψ hψ
  exact not_finite (TauCeti.BraidGroup.pureSubgroup 2)

/-- No injective homomorphism exists from `TauCeti.BraidGroup.pureSubgroup 2` into
`_root_.Topology.SurfacePureBraidGroup _root_.Topology.CompactRealProjectivePlane q₀`. -/
theorem not_injective_pureSubgroup_two_compactRealProjectivePlane
    (q₀ : OrderedConfigurationSpace _root_.Topology.CompactRealProjectivePlane (Fin 2))
    (ψ : TauCeti.BraidGroup.pureSubgroup 2 →*
      _root_.Topology.SurfacePureBraidGroup _root_.Topology.CompactRealProjectivePlane q₀) :
    ¬ Function.Injective ψ := by
  intro hψ
  have _ : Infinite (TauCeti.BraidGroup.pureSubgroup 2) :=
    PaperLib.BraidGroup.infinite_pureSubgroup_of_two_le le_rfl
  have _ : Finite (TauCeti.BraidGroup.pureSubgroup 2) := Finite.of_injective ψ hψ
  exact not_finite (TauCeti.BraidGroup.pureSubgroup 2)

end SurfacePureBraidGroup

/-- `CompactRealProjectivePlane` is not homeomorphic to `CompactTwoSphere` (distinguished by
$|P_2(\mathbb{R}\mathrm{P}^2)| = 8 \ne 1 = |P_2(S^2)|$). -/
theorem isEmpty_homeomorph_compactRealProjectivePlane_compactTwoSphere :
    IsEmpty (_root_.Topology.CompactRealProjectivePlane ≃ₜ _root_.Topology.CompactTwoSphere) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨p₀⟩ :=
    _root_.Topology.isSurfaceWithBoundary_compactRealProjectivePlane
      |>.nonempty_orderedConfigurationSpace (Fin 2)
  have hcard :=
    Nat.card_congr (_root_.Topology.SurfacePureBraidGroup.congrMulEquiv h p₀).toEquiv
  rw [_root_.Topology.SurfacePureBraidGroup.natCard_compactRealProjectivePlane_two,
    _root_.Topology.SurfacePureBraidGroup.natCard_compactTwoSphere_two] at hcard
  omega

/-- Because $\mathbb{R}\mathrm{P}^2$ is a connected topological $2$-manifold with boundary not
homeomorphic to $S^2$, it admits an interior essential closed-disk embedding. -/
theorem exists_essentialDiskEmbedding_compactRealProjectivePlane :
    ∃ e : _root_.Topology.CompactClosedDisk2 → _root_.Topology.CompactRealProjectivePlane,
      _root_.Topology.IsEssentialSubsurface e ∧
        Set.range e ⊆
          (TopologicalSpace.manifoldBoundary2 _root_.Topology.CompactRealProjectivePlane)ᶜ :=
  _root_.Topology.exists_essentialDiskEmbedding
    _root_.Topology.isSurfaceWithBoundary_compactRealProjectivePlane
    isEmpty_homeomorph_compactRealProjectivePlane_compactTwoSphere

/-! ### 5. Fox–Neuwirth Classifying-Space Theorem and Disk Braid Isomorphisms -/

namespace SurfaceBraidGroup

/-- **Fadell–Neuwirth / Fox–Neuwirth Disk Classifying-Space Theorem (1962)**: for every `n : ℕ`
and every base ordered configuration
`p₀ : PaperLib.Topology.OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)`,
there exist a homotopy equivalence
`e : ContinuousMap.HomotopyEquiv (PaperLib.Topology.UnorderedConfigurationSpace`
`_root_.Topology.CompactClosedDisk2 (Fin n)) (TauCeti.classifyingSpace (TauCeti.BraidGroup n))`
and a path `γ` from `e.toFun (PaperLib.Topology.UnorderedConfigurationSpace.mk p₀)` to
`TauCeti.classifyingSpaceBasepoint (TauCeti.BraidGroup n)` such that the induced fundamental-group
isomorphism `_root_.Topology.SurfaceBraidGroup _root_.Topology.CompactClosedDisk2 p₀ ≃*
TauCeti.BraidGroup n` intertwines `TauCeti.BraidGroup.permHom n` with
`_root_.Topology.SurfaceBraidGroup.permHom p₀`.

Citations:
- E. Artin, "Theory of Braids", *Ann. of Math.* (2) **48** (1947), 101–126, Theorem 16
  (DOI: `10.2307/1969218`).
- E. Fadell and L. Neuwirth, "Configuration spaces", *Math. Scand.* **10** (1962), 111–118,
  Theorem 1 and Corollary 2.2 (DOI: `10.7146/math.scand.a-10517`).
- R. Fox and L. Neuwirth, "The braid groups", *Math. Scand.* **10** (1962), 119–126,
  Main Theorem (Section 2) (DOI: `10.7146/math.scand.a-10518`).

Justification: A complete Lean 4 proof requires >5,000 LOC of missing algebraic-topology
infrastructure, including locally trivial fiber bundles and long exact sequences of homotopy groups
for iterated punctured-plane Fadell–Neuwirth fibrations, Fox–Neuwirth lexicographic cell
stratifications of planar configuration spaces yielding Artin's braid presentation on the
$2$-skeleton, and Whitehead's CW homotopy equivalence theorem for aspherical spaces. Unconditional
base cases for `n ≤ 1` and sharpness obstructions on `S²` and `ℝP²` are proved under standard Lean
axioms in this module. -/
megatheorem fox_neuwirth_disk_classifying_homotopyEquiv (n : ℕ)
    (p₀ : PaperLib.Topology.OrderedConfigurationSpace
      _root_.Topology.CompactClosedDisk2 (Fin n)) :
    ∃ (e : ContinuousMap.HomotopyEquiv
        (PaperLib.Topology.UnorderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n))
        (TauCeti.classifyingSpace (TauCeti.BraidGroup n)))
      (γ : Path (e.toFun (PaperLib.Topology.UnorderedConfigurationSpace.mk p₀))
        (TauCeti.classifyingSpaceBasepoint (TauCeti.BraidGroup n))),
      (TauCeti.BraidGroup.permHom n).comp
        ((e.fundamentalGroupMulEquiv (PaperLib.Topology.UnorderedConfigurationSpace.mk p₀)).trans
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).trans
            (TauCeti.classifyingSpaceFundamentalGroupMulEquiv
              (TauCeti.BraidGroup n)))).toMonoidHom =
        _root_.Topology.SurfaceBraidGroup.permHom p₀

/-- Unconditional $n \le 1$ base case of `fox_neuwirth_disk_classifying_homotopyEquiv` under
standard Lean axioms: both `UnorderedConfigurationSpace CompactClosedDisk2 (Fin n)` and
`classifyingSpace (TauCeti.BraidGroup n)` are contractible. -/
theorem fox_neuwirth_disk_classifying_homotopyEquiv_of_le_one {n : ℕ} (hn : n ≤ 1)
    (p₀ : PaperLib.Topology.OrderedConfigurationSpace
      _root_.Topology.CompactClosedDisk2 (Fin n)) :
    ∃ (e : ContinuousMap.HomotopyEquiv
        (PaperLib.Topology.UnorderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n))
        (TauCeti.classifyingSpace (TauCeti.BraidGroup n)))
      (γ : Path (e.toFun (PaperLib.Topology.UnorderedConfigurationSpace.mk p₀))
        (TauCeti.classifyingSpaceBasepoint (TauCeti.BraidGroup n))),
      (TauCeti.BraidGroup.permHom n).comp
        ((e.fundamentalGroupMulEquiv (PaperLib.Topology.UnorderedConfigurationSpace.mk p₀)).trans
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).trans
            (TauCeti.classifyingSpaceFundamentalGroupMulEquiv
              (TauCeti.BraidGroup n)))).toMonoidHom =
        _root_.Topology.SurfaceBraidGroup.permHom p₀ := by
  have _ : Subsingleton (TauCeti.BraidGroup n) := TauCeti.BraidGroup.subsingleton_of_le_one hn
  have _ : ContractibleSpace (TauCeti.classifyingSpace (TauCeti.BraidGroup n)) :=
    _root_.AlgebraicTopology.instContractibleSpaceClassifyingSpaceOfSubsingleton
      (TauCeti.BraidGroup n)
  have _ : ContractibleSpace _root_.Topology.CompactClosedDisk2 :=
    _root_.Topology.instContractibleSpaceCompactClosedDisk2
  have _ : Subsingleton (Equiv.Perm (Fin n)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · infer_instance
    · infer_instance
  obtain ⟨e1⟩ : Nonempty (ContinuousMap.HomotopyEquiv
      (PaperLib.Topology.UnorderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n))
      Unit) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact ContractibleSpace.hequiv_unit _
    · obtain ⟨hd⟩ := ContractibleSpace.hequiv_unit _root_.Topology.CompactClosedDisk2
      exact ⟨(PaperLib.Topology.UnorderedConfigurationSpace.uniqueHomeomorph
        (X := _root_.Topology.CompactClosedDisk2) (I := Fin 1)).toHomotopyEquiv.trans hd⟩
  obtain ⟨e2⟩ := ContractibleSpace.hequiv_unit
    (TauCeti.classifyingSpace (TauCeti.BraidGroup n))
  let e := e1.trans e2.symm
  let γ : Path (e.toFun (PaperLib.Topology.UnorderedConfigurationSpace.mk p₀))
      (TauCeti.classifyingSpaceBasepoint (TauCeti.BraidGroup n)) :=
    PathConnectedSpace.somePath _ _
  exact ⟨e, γ, MonoidHom.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- **Artin--Fox--Neuwirth disk braid isomorphism**: for every `n : ℕ` and every base ordered
configuration `p₀ : OrderedConfigurationSpace CompactClosedDisk2 (Fin n)`, there exists a group
isomorphism `_root_.Topology.SurfaceBraidGroup CompactClosedDisk2 p₀ ≃* TauCeti.BraidGroup n`
intertwining `permHom p₀` with `TauCeti.BraidGroup.permHom n`. -/
@[megatheorem_corollary]
theorem diskBraidMulEquivExists (n : ℕ)
    (p₀ : OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)) :
    ∃ e : _root_.Topology.SurfaceBraidGroup _root_.Topology.CompactClosedDisk2 p₀ ≃*
        TauCeti.BraidGroup n,
      (TauCeti.BraidGroup.permHom n).comp e.toMonoidHom =
        _root_.Topology.SurfaceBraidGroup.permHom p₀ := by
  obtain ⟨e, γ, hperm⟩ := fox_neuwirth_disk_classifying_homotopyEquiv n p₀
  exact ⟨(e.fundamentalGroupMulEquiv (UnorderedConfigurationSpace.mk p₀)).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).trans
      (TauCeti.classifyingSpaceFundamentalGroupMulEquiv (TauCeti.BraidGroup n))), hperm⟩

/-- Chosen Fox--Neuwirth group isomorphism
`_root_.Topology.SurfaceBraidGroup CompactClosedDisk2 p₀ ≃* TauCeti.BraidGroup n`. -/
@[megatheorem_corollary]
noncomputable def diskBraidMulEquiv (n : ℕ)
    (p₀ : OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)) :
    _root_.Topology.SurfaceBraidGroup _root_.Topology.CompactClosedDisk2 p₀ ≃*
      TauCeti.BraidGroup n :=
  (diskBraidMulEquivExists n p₀).choose

/-- `diskBraidMulEquiv n p₀` intertwines `TauCeti.BraidGroup.permHom n` with `permHom p₀` at the
homomorphism level. -/
@[megatheorem_corollary]
theorem permHom_comp_diskBraidMulEquiv (n : ℕ)
    (p₀ : OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)) :
    (TauCeti.BraidGroup.permHom n).comp (diskBraidMulEquiv n p₀).toMonoidHom =
      _root_.Topology.SurfaceBraidGroup.permHom p₀ :=
  (diskBraidMulEquivExists n p₀).choose_spec

/-- Pointwise permutation-intertwining identity for `diskBraidMulEquiv n p₀`. -/
@[megatheorem_corollary, simp, grind =]
theorem permHom_diskBraidMulEquiv (n : ℕ)
    (p₀ : OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n))
    (γ : _root_.Topology.SurfaceBraidGroup _root_.Topology.CompactClosedDisk2 p₀) :
    TauCeti.BraidGroup.permHom n (diskBraidMulEquiv n p₀ γ) =
      _root_.Topology.SurfaceBraidGroup.permHom p₀ γ :=
  DFunLike.congr_fun (permHom_comp_diskBraidMulEquiv n p₀) γ

/-- Restricted Fox--Neuwirth pure braid isomorphism
`_root_.Topology.SurfacePureBraidGroup CompactClosedDisk2 p₀ ≃* TauCeti.BraidGroup.pureSubgroup n`
intertwining `pureToFull p₀` with `(TauCeti.BraidGroup.pureSubgroup n).subtype`. -/
@[megatheorem_corollary]
noncomputable def diskPureBraidMulEquiv (n : ℕ)
    (p₀ : OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)) :
    _root_.Topology.SurfacePureBraidGroup _root_.Topology.CompactClosedDisk2 p₀ ≃*
      TauCeti.BraidGroup.pureSubgroup n :=
  let eq1 : (_root_.Topology.SurfaceBraidGroup.permHom p₀).ker ≃*
      (TauCeti.BraidGroup.pureSubgroup n).comap (diskBraidMulEquiv n p₀).toMonoidHom :=
    MulEquiv.subgroupCongr (by
      ext γ
      rw [MonoidHom.mem_ker, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
        TauCeti.BraidGroup.mem_pureSubgroup, permHom_diskBraidMulEquiv])
  let eq2 : (TauCeti.BraidGroup.pureSubgroup n).comap (diskBraidMulEquiv n p₀).toMonoidHom ≃*
      TauCeti.BraidGroup.pureSubgroup n :=
    { toFun := fun x ↦ ⟨diskBraidMulEquiv n p₀ x.1, x.2⟩
      invFun := fun y ↦ ⟨(diskBraidMulEquiv n p₀).symm y.1, by simp [Subgroup.mem_comap]⟩
      left_inv := fun x ↦ Subtype.ext ((diskBraidMulEquiv n p₀).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((diskBraidMulEquiv n p₀).apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  (_root_.Topology.SurfaceBraidGroup.pureMulEquivKerPermHom p₀).trans (eq1.trans eq2)

/-- Evaluation of `diskPureBraidMulEquiv` embeds into `TauCeti.BraidGroup n` via
`diskBraidMulEquiv` composed with `pureToFull`. -/
@[megatheorem_corollary, simp, grind =]
theorem coe_diskPureBraidMulEquiv (n : ℕ)
    (p₀ : OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n))
    (γ : _root_.Topology.SurfacePureBraidGroup _root_.Topology.CompactClosedDisk2 p₀) :
    (diskPureBraidMulEquiv n p₀ γ : TauCeti.BraidGroup n) =
      diskBraidMulEquiv n p₀ (_root_.Topology.SurfaceBraidGroup.pureToFull p₀ γ) := by
  rfl

/-- Homomorphism-level intertwining between `diskPureBraidMulEquiv` and `diskBraidMulEquiv`:
`(TauCeti.BraidGroup.pureSubgroup n).subtype.comp (diskPureBraidMulEquiv n p₀).toMonoidHom =
(diskBraidMulEquiv n p₀).toMonoidHom.comp (pureToFull p₀)`. -/
@[megatheorem_corollary]
theorem subtype_comp_diskPureBraidMulEquiv (n : ℕ)
    (p₀ : OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)) :
    (TauCeti.BraidGroup.pureSubgroup n).subtype.comp (diskPureBraidMulEquiv n p₀).toMonoidHom =
      (diskBraidMulEquiv n p₀).toMonoidHom.comp
        (_root_.Topology.SurfaceBraidGroup.pureToFull p₀) := by
  rfl

/-- **Sharpness obstruction on $\mathbb{R}\mathrm{P}^2$**: for the essential interior closed
disk `e : CompactClosedDisk2 → CompactRealProjectivePlane` given by
`exists_essentialDiskEmbedding_compactRealProjectivePlane`, the induced $2$-strand braid
homomorphism `mapOfEmbedding (IsEssentialSubsurface.isEmbedding he) p₀` is not injective. -/
@[megatheorem_corollary]
theorem not_injective_mapOfEmbedding_disk_compactRealProjectivePlane_two
    (p₀ : OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin 2)) :
    ¬ Function.Injective (_root_.Topology.SurfaceBraidGroup.mapOfEmbedding
      (IsEssentialSubsurface.isEmbedding
        exists_essentialDiskEmbedding_compactRealProjectivePlane.choose_spec.1) p₀) := by
  intro hinj
  let he := exists_essentialDiskEmbedding_compactRealProjectivePlane.choose_spec.1
  have hcomp : Function.Injective
      ((_root_.Topology.SurfaceBraidGroup.mapOfEmbedding
        (IsEssentialSubsurface.isEmbedding he) p₀).comp
        (diskBraidMulEquiv 2 p₀).symm.toMonoidHom) :=
    hinj.comp (diskBraidMulEquiv 2 p₀).symm.injective
  exact not_injective_braidGroup_two_compactRealProjectivePlane
    (OrderedConfigurationSpace.mapOfEmbedding (IsEssentialSubsurface.isEmbedding he) p₀) _ hcomp

end SurfaceBraidGroup

end Topology

end PaperLib

end
