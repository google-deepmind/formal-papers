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

import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Disk Braid Isomorphism, Paris–Rolfsen Subsurface Injection, and Goldberg's Theorem

This module establishes, under standard Lean axioms together with the canonical registered external
pillars `PaperLib.Topology.SurfaceBraidGroup.fox_neuwirth_disk_classifying_homotopyEquiv` and
`PaperLib.Topology.SurfaceBraidGroup.paris_rolfsen_mapOfEmbedding_injective`, the bridge between
surface braid groups of the closed $2$-disk and Artin's classical braid groups, the Paris–Rolfsen
subsurface braid group injection theorem, Goldberg's embedding theorem for Artin's braid group,
unconditional base cases, and sharpness obstructions on $S^2$ and $\mathbb{R}\mathrm{P}^2$:

1. **Unconditional base cases and projection API (`IsEssentialSubsurface`, $n \le 1$,
   homeomorphisms)** under standard Lean axioms:
   - `PaperLib.Topology.IsEssentialSubsurface.isSurfaceWithBoundary_source`,
     `.connectedSpace_source`, `.isSurfaceWithBoundary_target`, `.isEmbedding`,
     `.hasNoDiskComplementComponent`.
   - `PaperLib.Topology.SurfaceBraidGroup.fox_neuwirth_disk_classifying_homotopyEquiv_of_le_one`,
     `PaperLib.Topology.SurfaceBraidGroup.diskBraidMulEquivExists_of_le_one`,
     `PaperLib.Topology.SurfaceBraidGroup.mapOfEmbedding_injective_of_le_one_disk`,
     `PaperLib.Topology.SurfaceBraidGroup.mapOfEmbedding_injective_zero`,
     `PaperLib.Topology.SurfacePureBraidGroup.mapOfEmbedding_injective_zero`,
     `PaperLib.Topology.SurfaceBraidGroup.goldberg_exists_injective_braidGroup_of_le_one`,
     `PaperLib.Topology.SurfacePureBraidGroup.goldberg_exists_injective_pureSubgroup_of_le_one`:
     exact low-strand base cases without external pillars.
   - `PaperLib.Topology.SurfaceBraidGroup.mapOfEmbedding_injective_of_homeomorph`,
     `PaperLib.Topology.SurfacePureBraidGroup.mapOfEmbedding_injective_of_homeomorph`:
     homeomorphic embedding base cases.
2. **Unconditional sharpness obstructions and surface distinctions** under standard Lean axioms:
   - `PaperLib.BraidGroup.infinite_of_two_le`,
     `PaperLib.BraidGroup.infinite_pureSubgroup_of_two_le`: infinitude of $B_n$ and $P_n$ for
     $n \ge 2$.
   - `PaperLib.Topology.SurfaceBraidGroup.not_injective_braidGroup_two_compactTwoSphere`,
     `not_injective_braidGroup_two_compactRealProjectivePlane`,
     `PaperLib.Topology.SurfacePureBraidGroup.not_injective_pureSubgroup_two_compactTwoSphere`,
     `not_injective_pureSubgroup_two_compactRealProjectivePlane`:
     impossibility of embedding $B_2$ or $P_2$ into the $2$-strand braid groups of $S^2$ or
     $\mathbb{R}\mathrm{P}^2$.
   - `PaperLib.Topology.isEmpty_homeomorph_compactRealProjectivePlane_compactTwoSphere`,
     `PaperLib.Topology.exists_essentialDiskEmbedding_compactRealProjectivePlane`,
     `PaperLib.Topology.isEmpty_homeomorph_torus_compactTwoSphere`,
     `PaperLib.Topology.isEmpty_homeomorph_torus_compactRealProjectivePlane`,
     `PaperLib.Topology.isEmpty_homeomorph_compactClosedDisk2_compactTwoSphere`,
     `PaperLib.Topology.isEmpty_homeomorph_compactClosedDisk2_compactRealProjectivePlane`,
     `PaperLib.Topology.exists_essentialDiskEmbedding_torus`:
     concrete non-equivalence checks and essential closed-disk embeddings.
3. **Canonical external pillars and corollaries**:
   - `PaperLib.Topology.SurfaceBraidGroup.fox_neuwirth_disk_classifying_homotopyEquiv`
     (Fadell–Neuwirth / Fox–Neuwirth classifying-space homotopy equivalence
     $C_n(D^2) \simeq_h \mathrm{B}\mathcal{B}_n$ intertwining `permHom` on $\pi_1$) and derived
     corollaries `diskBraidMulEquivExists`, `diskBraidMulEquiv`, `permHom_comp_diskBraidMulEquiv`,
     `permHom_diskBraidMulEquiv`, `diskPureBraidMulEquiv`, `coe_diskPureBraidMulEquiv`,
     `subtype_comp_diskPureBraidMulEquiv`, and
     `not_injective_mapOfEmbedding_disk_compactRealProjectivePlane_two`.
   - `PaperLib.Topology.SurfaceBraidGroup.paris_rolfsen_mapOfEmbedding_injective`
     (Paris–Rolfsen subsurface braid group injection theorem, Proposition 2.2) and derived
     corollaries `paris_rolfsen_mapOfEmbedding_injective_of_noDiskComplement`,
     `SurfacePureBraidGroup.paris_rolfsen_mapOfEmbedding_injective`,
     `SurfacePureBraidGroup.paris_rolfsen_mapOfEmbedding_injective_of_noDiskComplement`,
     `PaperLib.Topology.SurfaceBraidGroup.goldberg_exists_injective_braidGroup`, and
     `PaperLib.Topology.SurfacePureBraidGroup.goldberg_exists_injective_pureSubgroup`
     (Goldberg 1973, Theorem 1).

## Main declarations

- `PaperLib.Topology.IsEssentialSubsurface.isSurfaceWithBoundary_source`,
  `.connectedSpace_source`, `.isSurfaceWithBoundary_target`, `.isEmbedding`,
  `.hasNoDiskComplementComponent`
- `PaperLib.BraidGroup.infinite_of_two_le`,
  `PaperLib.BraidGroup.infinite_pureSubgroup_of_two_le`
- `PaperLib.Topology.SurfaceBraidGroup.fox_neuwirth_disk_classifying_homotopyEquiv_of_le_one`,
  `PaperLib.Topology.SurfaceBraidGroup.diskBraidMulEquivExists_of_le_one`,
  `PaperLib.Topology.SurfaceBraidGroup.mapOfEmbedding_injective_of_le_one_disk`,
  `PaperLib.Topology.SurfaceBraidGroup.mapOfEmbedding_injective_zero`,
  `PaperLib.Topology.SurfacePureBraidGroup.mapOfEmbedding_injective_zero`,
  `PaperLib.Topology.SurfaceBraidGroup.goldberg_exists_injective_braidGroup_of_le_one`,
  `PaperLib.Topology.SurfacePureBraidGroup.goldberg_exists_injective_pureSubgroup_of_le_one`,
  `PaperLib.Topology.SurfaceBraidGroup.mapOfEmbedding_injective_of_homeomorph`,
  `PaperLib.Topology.SurfacePureBraidGroup.mapOfEmbedding_injective_of_homeomorph`
- `PaperLib.Topology.SurfaceBraidGroup.not_injective_braidGroup_two_compactTwoSphere`,
  `PaperLib.Topology.SurfaceBraidGroup.not_injective_braidGroup_two_compactRealProjectivePlane`,
  `PaperLib.Topology.SurfacePureBraidGroup.not_injective_pureSubgroup_two_compactTwoSphere`,
  `SurfacePureBraidGroup.not_injective_pureSubgroup_two_compactRealProjectivePlane`,
  `PaperLib.Topology.isEmpty_homeomorph_compactRealProjectivePlane_compactTwoSphere`,
  `PaperLib.Topology.exists_essentialDiskEmbedding_compactRealProjectivePlane`,
  `PaperLib.Topology.isEmpty_homeomorph_torus_compactTwoSphere`,
  `PaperLib.Topology.isEmpty_homeomorph_torus_compactRealProjectivePlane`,
  `PaperLib.Topology.isEmpty_homeomorph_compactClosedDisk2_compactTwoSphere`,
  `PaperLib.Topology.isEmpty_homeomorph_compactClosedDisk2_compactRealProjectivePlane`,
  `PaperLib.Topology.exists_essentialDiskEmbedding_torus`
- `PaperLib.Topology.SurfaceBraidGroup.fox_neuwirth_disk_classifying_homotopyEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.diskBraidMulEquivExists`,
  `PaperLib.Topology.SurfaceBraidGroup.diskBraidMulEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.permHom_comp_diskBraidMulEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.permHom_diskBraidMulEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.diskPureBraidMulEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.coe_diskPureBraidMulEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.subtype_comp_diskPureBraidMulEquiv`,
  `SurfaceBraidGroup.not_injective_mapOfEmbedding_disk_compactRealProjectivePlane_two`
- `PaperLib.Topology.SurfaceBraidGroup.paris_rolfsen_mapOfEmbedding_injective`,
  `PaperLib.Topology.SurfaceBraidGroup.paris_rolfsen_mapOfEmbedding_injective_of_noDiskComplement`,
  `PaperLib.Topology.SurfacePureBraidGroup.paris_rolfsen_mapOfEmbedding_injective`,
  `SurfacePureBraidGroup.paris_rolfsen_mapOfEmbedding_injective_of_noDiskComplement`,
  `PaperLib.Topology.SurfaceBraidGroup.goldberg_exists_injective_braidGroup`,
  `PaperLib.Topology.SurfacePureBraidGroup.goldberg_exists_injective_pureSubgroup`

## References

- E. Artin, "Theory of Braids", *Ann. of Math.* (2) **48** (1947), 101–126, Theorem 16
  (DOI: `10.2307/1969218`).
- E. Fadell and L. Neuwirth, "Configuration spaces", *Math. Scand.* **10** (1962), 111–118,
  Theorem 1 and Corollary 2.2 (DOI: `10.7146/math.scand.a-10517`).
- R. Fox and L. Neuwirth, "The braid groups", *Math. Scand.* **10** (1962), 119–126,
  Main Theorem (Section 2) (DOI: `10.7146/math.scand.a-10518`).
- J. Van Buskirk, "Braid Groups of Compact 2-Manifolds with Elements of Finite Order",
  *Trans. Amer. Math. Soc.* **122** (1966), 81–97 (DOI: `10.1090/s0002-9947-1966-0189013-x`).
- C. H. Goldberg, "An exact sequence of braid groups", *Math. Scand.* **33** (1973), 69–82,
  Theorem 1 (DOI: `10.7146/math.scand.a-11473`).
- L. Paris and D. Rolfsen, "Geometric subgroups of surface braid groups", *Ann. Inst. Fourier
  (Grenoble)* **49** (1999), no. 2, 417–472, Proposition 2.2 (DOI: `10.5802/aif.1680`).
* R. M. de A. Cruz, *Intermediate subgroups of braid groups are not bi-orderable*,
  arXiv:2510.24947 (2025) (source licensed under CC BY 4.0).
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
    TauCeti.instContractibleSpaceClassifyingSpace (TauCeti.BraidGroup n)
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
    { toFun := fun x ↦ ⟨diskBraidMulEquiv n p₀ x.val, x.property⟩
      invFun := fun y ↦ ⟨(diskBraidMulEquiv n p₀).symm y.val, by simp [Subgroup.mem_comap]⟩
      left_inv := fun x ↦ Subtype.ext ((diskBraidMulEquiv n p₀).symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext ((diskBraidMulEquiv n p₀).apply_symm_apply y.val)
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

/-! ### 6. Additional Unconditional Base Cases and Surface Distinctions -/

namespace SurfaceBraidGroup

/-- For `n = 0`, `_root_.Topology.SurfaceBraidGroup.mapOfEmbedding hf p₀` is unconditionally
injective for every topological embedding `f : N → M` under standard Lean axioms. -/
theorem mapOfEmbedding_injective_zero {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {f : N → M} (hf : _root_.Topology.IsEmbedding f)
    (p₀ : OrderedConfigurationSpace N (Fin 0)) :
    Function.Injective (_root_.Topology.SurfaceBraidGroup.mapOfEmbedding hf p₀) := by
  intro a b _
  exact Subsingleton.elim a b

/-- Unconditional `n ≤ 1` base case of Goldberg's braid embedding theorem under standard Lean
axioms (requiring only `[T2Space M]`, with no surface hypothesis or exclusion of $S^2$ or
$\mathbb{R}\mathrm{P}^2$). -/
theorem goldberg_exists_injective_braidGroup_of_le_one
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {n : ℕ} (hn : n ≤ 1) (p₀ : OrderedConfigurationSpace M (Fin n)) :
    ∃ φ : TauCeti.BraidGroup n →* _root_.Topology.SurfaceBraidGroup M p₀,
      Function.Injective φ ∧
        (_root_.Topology.SurfaceBraidGroup.permHom p₀).comp φ =
          TauCeti.BraidGroup.permHom n := by
  have _ : Subsingleton (TauCeti.BraidGroup n) := TauCeti.BraidGroup.subsingleton_of_le_one hn
  have _ : Subsingleton (Equiv.Perm (Fin n)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> infer_instance
  refine ⟨1, fun a b _ ↦ Subsingleton.elim a b, MonoidHom.ext fun _ ↦ Subsingleton.elim _ _⟩

end SurfaceBraidGroup

namespace SurfacePureBraidGroup

/-- For `n = 0`, `_root_.Topology.SurfacePureBraidGroup.mapOfEmbedding hf p₀` is unconditionally
injective for every topological embedding `f : N → M` under standard Lean axioms. -/
theorem mapOfEmbedding_injective_zero {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {f : N → M} (hf : _root_.Topology.IsEmbedding f)
    (p₀ : OrderedConfigurationSpace N (Fin 0)) :
    Function.Injective (_root_.Topology.SurfacePureBraidGroup.mapOfEmbedding hf p₀) := by
  intro a b _
  exact Subsingleton.elim a b

/-- Unconditional `n ≤ 1` base case of Goldberg's pure braid embedding theorem under standard Lean
axioms. -/
theorem goldberg_exists_injective_pureSubgroup_of_le_one
    {M : Type*} [TopologicalSpace M]
    {n : ℕ} (hn : n ≤ 1) (p₀ : OrderedConfigurationSpace M (Fin n)) :
    ∃ ψ : TauCeti.BraidGroup.pureSubgroup n →* _root_.Topology.SurfacePureBraidGroup M p₀,
      Function.Injective ψ := by
  have _ : Subsingleton (TauCeti.BraidGroup n) := TauCeti.BraidGroup.subsingleton_of_le_one hn
  have _ : Subsingleton (TauCeti.BraidGroup.pureSubgroup n) := inferInstance
  exact ⟨1, fun a b _ ↦ Subsingleton.elim a b⟩

end SurfacePureBraidGroup

private noncomputable def torusTwoBaseConfig :
    OrderedConfigurationSpace (Circle × Circle) (Fin 2) :=
  ⟨![((1 : Circle), (1 : Circle)), ((1 : Circle), (-1 : Circle))], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h := congrArg (fun p : Circle × Circle ↦ (p.2 : ℂ)) hij
      norm_num at h
    · exfalso
      have h := congrArg (fun p : Circle × Circle ↦ (p.2 : ℂ)) hij
      norm_num at h
    · rfl⟩

private lemma infinite_surfacePureBraidGroup_torus_two :
    Infinite (_root_.Topology.SurfacePureBraidGroup (Circle × Circle) torusTwoBaseConfig) := by
  let secMap : C(Circle, OrderedConfigurationSpace (Circle × Circle) (Fin 2)) :=
    ⟨fun z ↦ ⟨![(z, (1 : Circle)), (z, (-1 : Circle))], by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exfalso
          have h := congrArg (fun p : Circle × Circle ↦ (p.2 : ℂ)) hij
          norm_num at h
        · exfalso
          have h := congrArg (fun p : Circle × Circle ↦ (p.2 : ℂ)) hij
          norm_num at h
        · rfl⟩,
      PaperLib.Topology.OrderedConfigurationSpace.continuous_iff.mpr fun i ↦ by
        fin_cases i
        · exact continuous_id.prodMk continuous_const
        · exact continuous_id.prodMk continuous_const⟩
  let retMap : C(OrderedConfigurationSpace (Circle × Circle) (Fin 2), Circle) :=
    ⟨fun p ↦ (p 0).1,
      continuous_fst.comp (PaperLib.Topology.OrderedConfigurationSpace.continuous_eval 0)⟩
  have hcomp : retMap.comp secMap = ContinuousMap.id Circle := by
    ext z
    rfl
  have hinv : Function.Injective (FundamentalGroup.map secMap (1 : Circle)) := by
    intro a b hab
    have hret (γ : FundamentalGroup Circle (1 : Circle)) :
        FundamentalGroup.map retMap (secMap (1 : Circle))
          (FundamentalGroup.map secMap (1 : Circle) γ) = γ := by
      have h1 := FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq hcomp
        (rfl : secMap (1 : Circle) = secMap 1)
        (rfl : retMap (secMap (1 : Circle)) = retMap (secMap 1))
        (rfl : (ContinuousMap.id Circle) (1 : Circle) = retMap (secMap 1)) γ
      rw [FundamentalGroup.mapOfEq_rfl, FundamentalGroup.mapOfEq_rfl] at h1
      exact h1.trans
        (FundamentalGroup.mapOfEq_id (rfl : (ContinuousMap.id Circle) (1 : Circle) = 1) γ)
    rw [← hret a, ← hret b, hab]
  have _ : Infinite (FundamentalGroup Circle (1 : Circle)) :=
    (Equiv.infinite_iff
      ((Circle.fundamentalGroupMulEquiv (1 : Circle)).toEquiv.trans Multiplicative.toAdd)).mpr
      inferInstance
  exact Infinite.of_injective _ hinv

/-- The $2$-torus `Circle × Circle` is not homeomorphic to `CompactTwoSphere` (distinguished by
infinitude of `P₂(T²)` vs. finiteness of `P₂(S²)`). -/
theorem isEmpty_homeomorph_torus_compactTwoSphere :
    IsEmpty ((Circle × Circle) ≃ₜ _root_.Topology.CompactTwoSphere) := by
  refine ⟨fun h ↦ ?_⟩
  have _ := infinite_surfacePureBraidGroup_torus_two
  have hEquiv := _root_.Topology.SurfacePureBraidGroup.congrMulEquiv h torusTwoBaseConfig
  have _ : Finite (_root_.Topology.SurfacePureBraidGroup (Circle × Circle) torusTwoBaseConfig) :=
    Finite.of_equiv _ hEquiv.symm.toEquiv
  exact not_finite (_root_.Topology.SurfacePureBraidGroup (Circle × Circle) torusTwoBaseConfig)

/-- The $2$-torus `Circle × Circle` is not homeomorphic to `CompactRealProjectivePlane`
(distinguished by infinitude of `P₂(T²)` vs. finiteness of `P₂(ℝP²)`). -/
theorem isEmpty_homeomorph_torus_compactRealProjectivePlane :
    IsEmpty ((Circle × Circle) ≃ₜ _root_.Topology.CompactRealProjectivePlane) := by
  refine ⟨fun h ↦ ?_⟩
  have _ := infinite_surfacePureBraidGroup_torus_two
  have hEquiv := _root_.Topology.SurfacePureBraidGroup.congrMulEquiv h torusTwoBaseConfig
  have _ : Finite (_root_.Topology.SurfacePureBraidGroup (Circle × Circle) torusTwoBaseConfig) :=
    Finite.of_equiv _ hEquiv.symm.toEquiv
  exact not_finite (_root_.Topology.SurfacePureBraidGroup (Circle × Circle) torusTwoBaseConfig)

/-- The compact closed $2$-disk `CompactClosedDisk2` is not homeomorphic to `CompactTwoSphere`
(distinguished by nonempty vs. empty intrinsic $2$-manifold boundary). -/
theorem isEmpty_homeomorph_compactClosedDisk2_compactTwoSphere :
    IsEmpty (_root_.Topology.CompactClosedDisk2 ≃ₜ _root_.Topology.CompactTwoSphere) := by
  refine ⟨fun h ↦ ?_⟩
  let z₀ : _root_.Topology.CompactClosedDisk2 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [Metric.mem_closedBall, dist_zero_right]⟩
  have hz₀ : z₀ ∈ TopologicalSpace.manifoldBoundary2 _root_.Topology.CompactClosedDisk2 := by
    rw [_root_.Topology.manifoldBoundary2_compactClosedDisk2]
    simp [z₀]
  have himg := (h.mem_manifoldBoundary2_iff z₀).mpr hz₀
  rw [IsTopologicalSurface.manifoldBoundary2_eq_empty] at himg
  exact himg

/-- The compact closed $2$-disk `CompactClosedDisk2` is not homeomorphic to
`CompactRealProjectivePlane` (distinguished by nonempty vs. empty intrinsic $2$-manifold
boundary). -/
theorem isEmpty_homeomorph_compactClosedDisk2_compactRealProjectivePlane :
    IsEmpty (_root_.Topology.CompactClosedDisk2 ≃ₜ
      _root_.Topology.CompactRealProjectivePlane) := by
  refine ⟨fun h ↦ ?_⟩
  let z₀ : _root_.Topology.CompactClosedDisk2 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [Metric.mem_closedBall, dist_zero_right]⟩
  have hz₀ : z₀ ∈ TopologicalSpace.manifoldBoundary2 _root_.Topology.CompactClosedDisk2 := by
    rw [_root_.Topology.manifoldBoundary2_compactClosedDisk2]
    simp [z₀]
  have himg := (h.mem_manifoldBoundary2_iff z₀).mpr hz₀
  rw [IsTopologicalSurface.manifoldBoundary2_eq_empty] at himg
  exact himg

/-- Because the $2$-torus `Circle × Circle` is a connected topological $2$-manifold with boundary
not homeomorphic to $S^2$, it admits an interior essential closed-disk embedding. -/
theorem exists_essentialDiskEmbedding_torus :
    ∃ e : _root_.Topology.CompactClosedDisk2 → Circle × Circle,
      _root_.Topology.IsEssentialSubsurface e ∧
        Set.range e ⊆ (TopologicalSpace.manifoldBoundary2 (Circle × Circle))ᶜ :=
  _root_.Topology.exists_essentialDiskEmbedding
    (IsTopologicalSurface.isSurfaceWithBoundary (Circle × Circle))
    isEmpty_homeomorph_torus_compactTwoSphere

/-! ### 7. Paris–Rolfsen Subsurface Injection Theorem and Goldberg's Embedding Theorem -/

namespace SurfaceBraidGroup

/-- **Paris–Rolfsen Subsurface Braid Group Injection Theorem (1999, Proposition 2.2)**:
let `M` be a compact, connected topological $2$-manifold with boundary that is homeomorphic neither
to `CompactTwoSphere` nor to `CompactRealProjectivePlane`. Let `N` be a compact, connected
topological $2$-manifold with boundary, and let `e : N → M` be an essential subsurface embedding
(`IsEssentialSubsurface e`, i.e., a topological embedding such that no connected component of
`closure (Set.range e)ᶜ` is homeomorphic to `CompactClosedDisk2`). Then for every strand count
`n : ℕ` and every base ordered configuration `p₀ : OrderedConfigurationSpace N (Fin n)`, the
induced homomorphism
`_root_.Topology.SurfaceBraidGroup.mapOfEmbedding (IsEssentialSubsurface.isEmbedding he) p₀`
is injective.

Citation:
- L. Paris and D. Rolfsen, "Geometric subgroups of surface braid groups", *Ann. Inst. Fourier
  (Grenoble)* **49** (1999), no. 2, 417–472, Proposition 2.2 (DOI: `10.5802/aif.1680`).

Justification: A complete Lean 4 proof requires >10,000 LOC of missing low-dimensional and
algebraic-topology infrastructure, including the classification of arbitrary compact topological
$2$-manifolds with boundary (orientable and non-orientable), universal-cover asphericity
$\pi_2 = 0$ for compact surfaces distinct from $S^2$ and $\mathbb{R}\mathrm{P}^2$ and their
finite puncturings, the Fadell–Neuwirth locally trivial fiber bundle and homotopy-group long exact
sequence on collared manifolds with boundary, and $\pi_1$-injectivity of essential subsurfaces.
Unconditional base cases (`n = 0`, homeomorphisms, and low-strand disk embeddings), sharpness
counterexamples on $S^2$ and $\mathbb{R}\mathrm{P}^2$, and non-vacuity witnesses are proved under
standard Lean axioms in this module. -/
megatheorem paris_rolfsen_mapOfEmbedding_injective
    {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    [CompactSpace N] [CompactSpace M] [ConnectedSpace M]
    {e : N → M} (he : _root_.Topology.IsEssentialSubsurface e)
    (hS2 : IsEmpty (M ≃ₜ _root_.Topology.CompactTwoSphere))
    (hRP2 : IsEmpty (M ≃ₜ _root_.Topology.CompactRealProjectivePlane))
    (n : ℕ) (p₀ : PaperLib.Topology.OrderedConfigurationSpace N (Fin n)) :
    Function.Injective (_root_.Topology.SurfaceBraidGroup.mapOfEmbedding
      (IsEssentialSubsurface.isEmbedding he) p₀)

/- Unconditional standard-Lean-axioms joint hypothesis-inhabitation witnesses for
`paris_rolfsen_mapOfEmbedding_injective` covering (1) a proper interior essential disk embedding
`D² ↪ T²`, (2) the closed torus `T² ↪ T²` on `n = 2` strands, and (3) the compact disk with
nonempty boundary `D² ↪ D²` on `n = 2` strands. -/
example :
    ∃ (N M : Type) (_ : TopologicalSpace N) (_ : TopologicalSpace M)
      (_ : CompactSpace N) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (e : N → M) (he : _root_.Topology.IsEssentialSubsurface e),
      IsEmpty (M ≃ₜ _root_.Topology.CompactTwoSphere) ∧
      IsEmpty (M ≃ₜ _root_.Topology.CompactRealProjectivePlane) ∧
      ∃ p₀ : PaperLib.Topology.OrderedConfigurationSpace N (Fin 1),
        Function.Injective (_root_.Topology.SurfaceBraidGroup.mapOfEmbedding
          (IsEssentialSubsurface.isEmbedding he) p₀) := by
  let e := exists_essentialDiskEmbedding_torus.choose
  have he : _root_.Topology.IsEssentialSubsurface e :=
    exists_essentialDiskEmbedding_torus.choose_spec.1
  have _ : ConnectedSpace _root_.Topology.CompactClosedDisk2 :=
    _root_.Topology.connectedSpace_compactClosedDisk2
  have _ : PathConnectedSpace
      (OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin 1)) :=
    TopologicalSpace.IsSurfaceWithBoundary.pathConnectedSpace_orderedConfigurationSpace
      _root_.Topology.isSurfaceWithBoundary_compactClosedDisk2 (Fin 1)
  obtain ⟨p₀⟩ :=
    (inferInstance :
      Nonempty (OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin 1)))
  exact ⟨_root_.Topology.CompactClosedDisk2, Circle × Circle, inferInstance, inferInstance,
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
    inferInstance, inferInstance, e, he,
    isEmpty_homeomorph_torus_compactTwoSphere,
    isEmpty_homeomorph_torus_compactRealProjectivePlane, p₀,
    mapOfEmbedding_injective_of_le_one_disk (IsEssentialSubsurface.isEmbedding he) le_rfl p₀⟩

example :
    ∃ (p₀ : PaperLib.Topology.OrderedConfigurationSpace (Circle × Circle) (Fin 2)),
      _root_.Topology.IsEssentialSubsurface (id : Circle × Circle → Circle × Circle) ∧
      IsEmpty ((Circle × Circle) ≃ₜ _root_.Topology.CompactTwoSphere) ∧
      IsEmpty ((Circle × Circle) ≃ₜ _root_.Topology.CompactRealProjectivePlane) ∧
      Function.Injective (_root_.Topology.SurfaceBraidGroup.mapOfEmbedding
        (Homeomorph.refl (Circle × Circle)).isEmbedding p₀) := by
  have _ : PathConnectedSpace (OrderedConfigurationSpace (Circle × Circle) (Fin 2)) :=
    TopologicalSpace.IsSurfaceWithBoundary.pathConnectedSpace_orderedConfigurationSpace
      (IsTopologicalSurface.isSurfaceWithBoundary (Circle × Circle)) (Fin 2)
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (OrderedConfigurationSpace (Circle × Circle) (Fin 2)))
  have he : _root_.Topology.IsEssentialSubsurface (id : Circle × Circle → Circle × Circle) :=
    ⟨IsTopologicalSurface.isSurfaceWithBoundary (Circle × Circle), inferInstance,
      IsTopologicalSurface.isSurfaceWithBoundary (Circle × Circle),
      (Homeomorph.refl (Circle × Circle)).isEmbedding,
      (Homeomorph.refl (Circle × Circle)).hasNoDiskComplementComponent_range⟩
  exact ⟨p₀, he, isEmpty_homeomorph_torus_compactTwoSphere,
    isEmpty_homeomorph_torus_compactRealProjectivePlane,
    mapOfEmbedding_injective_of_homeomorph (Homeomorph.refl (Circle × Circle)) p₀⟩

example :
    ∃ (p₀ : PaperLib.Topology.OrderedConfigurationSpace
        _root_.Topology.CompactClosedDisk2 (Fin 2)),
      _root_.Topology.IsEssentialSubsurface
        (id : _root_.Topology.CompactClosedDisk2 → _root_.Topology.CompactClosedDisk2) ∧
      IsEmpty (_root_.Topology.CompactClosedDisk2 ≃ₜ _root_.Topology.CompactTwoSphere) ∧
      IsEmpty (_root_.Topology.CompactClosedDisk2 ≃ₜ
        _root_.Topology.CompactRealProjectivePlane) ∧
      Function.Injective (_root_.Topology.SurfaceBraidGroup.mapOfEmbedding
        (Homeomorph.refl _root_.Topology.CompactClosedDisk2).isEmbedding p₀) := by
  have _ : ConnectedSpace _root_.Topology.CompactClosedDisk2 :=
    _root_.Topology.connectedSpace_compactClosedDisk2
  have _ : PathConnectedSpace
      (OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin 2)) :=
    TopologicalSpace.IsSurfaceWithBoundary.pathConnectedSpace_orderedConfigurationSpace
      _root_.Topology.isSurfaceWithBoundary_compactClosedDisk2 (Fin 2)
  obtain ⟨p₀⟩ :=
    (inferInstance :
      Nonempty (OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin 2)))
  have he : _root_.Topology.IsEssentialSubsurface
      (id : _root_.Topology.CompactClosedDisk2 → _root_.Topology.CompactClosedDisk2) :=
    ⟨_root_.Topology.isSurfaceWithBoundary_compactClosedDisk2, inferInstance,
      _root_.Topology.isSurfaceWithBoundary_compactClosedDisk2,
      (Homeomorph.refl _root_.Topology.CompactClosedDisk2).isEmbedding,
      (Homeomorph.refl _root_.Topology.CompactClosedDisk2).hasNoDiskComplementComponent_range⟩
  exact ⟨p₀, he, isEmpty_homeomorph_compactClosedDisk2_compactTwoSphere,
    isEmpty_homeomorph_compactClosedDisk2_compactRealProjectivePlane,
    mapOfEmbedding_injective_of_homeomorph (Homeomorph.refl _root_.Topology.CompactClosedDisk2) p₀⟩

/-- Unbundled form of the Paris–Rolfsen Subsurface Braid Group Injection Theorem (1999,
Proposition 2.2) taking explicit manifold-with-boundary, embedding, and disk-free complementary
closure hypotheses. -/
@[megatheorem_corollary]
theorem paris_rolfsen_mapOfEmbedding_injective_of_noDiskComplement
    {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    [CompactSpace N] [ConnectedSpace N] [CompactSpace M] [ConnectedSpace M]
    (hN : TopologicalSpace.IsSurfaceWithBoundary N)
    (hM : TopologicalSpace.IsSurfaceWithBoundary M)
    (hS2 : IsEmpty (M ≃ₜ _root_.Topology.CompactTwoSphere))
    (hRP2 : IsEmpty (M ≃ₜ _root_.Topology.CompactRealProjectivePlane))
    {e : N → M} (he : _root_.Topology.IsEmbedding e)
    (hnd : _root_.Topology.HasNoDiskComplementComponent M (Set.range e))
    (n : ℕ) (p₀ : PaperLib.Topology.OrderedConfigurationSpace N (Fin n)) :
    Function.Injective (_root_.Topology.SurfaceBraidGroup.mapOfEmbedding he p₀) :=
  paris_rolfsen_mapOfEmbedding_injective ⟨hN, inferInstance, hM, he, hnd⟩ hS2 hRP2 n p₀

end SurfaceBraidGroup

namespace SurfacePureBraidGroup

/-- **Paris–Rolfsen Pure Subsurface Braid Group Injection Theorem (1999, Proposition 2.2)**:
for any essential subsurface embedding `e : N → M` between compact, connected topological
$2$-manifolds with boundary where `M` is homeomorphic neither to $S^2$ nor to
$\mathbb{R}\mathrm{P}^2$, the induced homomorphism
`_root_.Topology.SurfacePureBraidGroup.mapOfEmbedding (IsEssentialSubsurface.isEmbedding he) p₀` is
injective for every `n : ℕ` and every `p₀ : OrderedConfigurationSpace N (Fin n)`. -/
@[megatheorem_corollary]
theorem paris_rolfsen_mapOfEmbedding_injective
    {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    [CompactSpace N] [CompactSpace M] [ConnectedSpace M]
    {e : N → M} (he : _root_.Topology.IsEssentialSubsurface e)
    (hS2 : IsEmpty (M ≃ₜ _root_.Topology.CompactTwoSphere))
    (hRP2 : IsEmpty (M ≃ₜ _root_.Topology.CompactRealProjectivePlane))
    (n : ℕ) (p₀ : PaperLib.Topology.OrderedConfigurationSpace N (Fin n)) :
    Function.Injective (_root_.Topology.SurfacePureBraidGroup.mapOfEmbedding
      (IsEssentialSubsurface.isEmbedding he) p₀) := by
  have _ : T2Space N := (IsEssentialSubsurface.isSurfaceWithBoundary_source he).t2Space
  have _ : T2Space M := (IsEssentialSubsurface.isSurfaceWithBoundary_target he).t2Space
  exact (_root_.Topology.SurfaceBraidGroup.mapOfEmbedding_injective_iff_pure
    (IsEssentialSubsurface.isEmbedding he) p₀).mp
    (SurfaceBraidGroup.paris_rolfsen_mapOfEmbedding_injective he hS2 hRP2 n p₀)

/-- Unbundled form of the Paris–Rolfsen Pure Subsurface Braid Group Injection Theorem (1999,
Proposition 2.2). -/
@[megatheorem_corollary]
theorem paris_rolfsen_mapOfEmbedding_injective_of_noDiskComplement
    {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    [CompactSpace N] [ConnectedSpace N] [CompactSpace M] [ConnectedSpace M]
    (hN : TopologicalSpace.IsSurfaceWithBoundary N)
    (hM : TopologicalSpace.IsSurfaceWithBoundary M)
    (hS2 : IsEmpty (M ≃ₜ _root_.Topology.CompactTwoSphere))
    (hRP2 : IsEmpty (M ≃ₜ _root_.Topology.CompactRealProjectivePlane))
    {e : N → M} (he : _root_.Topology.IsEmbedding e)
    (hnd : _root_.Topology.HasNoDiskComplementComponent M (Set.range e))
    (n : ℕ) (p₀ : PaperLib.Topology.OrderedConfigurationSpace N (Fin n)) :
    Function.Injective (_root_.Topology.SurfacePureBraidGroup.mapOfEmbedding he p₀) :=
  paris_rolfsen_mapOfEmbedding_injective ⟨hN, inferInstance, hM, he, hnd⟩ hS2 hRP2 n p₀

end SurfacePureBraidGroup

namespace SurfaceBraidGroup

/-- **Goldberg's Braid Group Embedding Theorem (1973, Theorem 1)**: for any compact, connected
topological $2$-manifold with boundary `M` that is homeomorphic neither to `CompactTwoSphere` nor to
`CompactRealProjectivePlane`, any strand count `n : ℕ`, and any base ordered configuration
`p₀ : OrderedConfigurationSpace M (Fin n)`, Artin's braid group `TauCeti.BraidGroup n` embeds
injectively into `_root_.Topology.SurfaceBraidGroup M p₀` via a homomorphism intertwining
`permHom p₀` with `TauCeti.BraidGroup.permHom n`.

Citation:
- C. H. Goldberg, "An exact sequence of braid groups", *Math. Scand.* **33** (1973), 69–82,
  Theorem 1 (DOI: `10.7146/math.scand.a-11473`). -/
@[megatheorem_corollary]
theorem goldberg_exists_injective_braidGroup
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (hM : TopologicalSpace.IsSurfaceWithBoundary M)
    (hS2 : IsEmpty (M ≃ₜ _root_.Topology.CompactTwoSphere))
    (hRP2 : IsEmpty (M ≃ₜ _root_.Topology.CompactRealProjectivePlane))
    (n : ℕ) (p₀ : PaperLib.Topology.OrderedConfigurationSpace M (Fin n)) :
    ∃ φ : TauCeti.BraidGroup n →* _root_.Topology.SurfaceBraidGroup M p₀,
      Function.Injective φ ∧
        (@_root_.Topology.SurfaceBraidGroup.permHom M _ hM.t2Space n p₀).comp φ =
          TauCeti.BraidGroup.permHom n := by
  obtain ⟨e, he, _⟩ := _root_.Topology.exists_essentialDiskEmbedding hM hS2
  have _ : ConnectedSpace _root_.Topology.CompactClosedDisk2 :=
    _root_.Topology.connectedSpace_compactClosedDisk2
  have _ : CompactSpace _root_.Topology.CompactClosedDisk2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have _ : PathConnectedSpace
      (OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)) :=
    TopologicalSpace.IsSurfaceWithBoundary.pathConnectedSpace_orderedConfigurationSpace
      _root_.Topology.isSurfaceWithBoundary_compactClosedDisk2 (Fin n)
  obtain ⟨q₀⟩ :=
    (inferInstance :
      Nonempty (OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)))
  have _ : PathConnectedSpace (OrderedConfigurationSpace M (Fin n)) :=
    TopologicalSpace.IsSurfaceWithBoundary.pathConnectedSpace_orderedConfigurationSpace hM (Fin n)
  let p₁ := OrderedConfigurationSpace.mapOfEmbedding (IsEssentialSubsurface.isEmbedding he) q₀
  let Γ : Path p₁ p₀ := PathConnectedSpace.somePath p₁ p₀
  let Γbar : Path (UnorderedConfigurationSpace.mk p₁) (UnorderedConfigurationSpace.mk p₀) :=
    Γ.map UnorderedConfigurationSpace.continuous_mk
  let φ : TauCeti.BraidGroup n →* _root_.Topology.SurfaceBraidGroup M p₀ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath Γbar).toMonoidHom.comp
      ((_root_.Topology.SurfaceBraidGroup.mapOfEmbedding
        (IsEssentialSubsurface.isEmbedding he) q₀).comp
        (diskBraidMulEquiv n q₀).symm.toMonoidHom)
  refine ⟨φ, ?_, ?_⟩
  · exact (FundamentalGroup.fundamentalGroupMulEquivOfPath Γbar).injective.comp
      ((paris_rolfsen_mapOfEmbedding_injective he hS2 hRP2 n q₀).comp
        (diskBraidMulEquiv n q₀).symm.injective)
  · refine MonoidHom.ext fun β ↦ ?_
    have _ : T2Space _root_.Topology.CompactClosedDisk2 :=
      _root_.Topology.isSurfaceWithBoundary_compactClosedDisk2.t2Space
    have _ : T2Space M := hM.t2Space
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, φ]
    rw [_root_.Topology.SurfaceBraidGroup.permHom_fundamentalGroupMulEquivOfPath Γ,
      _root_.Topology.SurfaceBraidGroup.permHom_mapOfEmbedding,
      ← permHom_diskBraidMulEquiv n q₀ ((diskBraidMulEquiv n q₀).symm β),
      MulEquiv.apply_symm_apply]

end SurfaceBraidGroup

namespace SurfacePureBraidGroup

/-- **Goldberg's Pure Braid Group Embedding Corollary (1973, Theorem 1)**: under the hypotheses
of `goldberg_exists_injective_braidGroup`, Artin's pure braid subgroup
`TauCeti.BraidGroup.pureSubgroup n` embeds injectively into
`_root_.Topology.SurfacePureBraidGroup M p₀`. -/
@[megatheorem_corollary]
theorem goldberg_exists_injective_pureSubgroup
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (hM : TopologicalSpace.IsSurfaceWithBoundary M)
    (hS2 : IsEmpty (M ≃ₜ _root_.Topology.CompactTwoSphere))
    (hRP2 : IsEmpty (M ≃ₜ _root_.Topology.CompactRealProjectivePlane))
    (n : ℕ) (p₀ : PaperLib.Topology.OrderedConfigurationSpace M (Fin n)) :
    ∃ ψ : TauCeti.BraidGroup.pureSubgroup n →* _root_.Topology.SurfacePureBraidGroup M p₀,
      Function.Injective ψ := by
  obtain ⟨φ, hφ_inj, hφ_perm⟩ :=
    SurfaceBraidGroup.goldberg_exists_injective_braidGroup hM hS2 hRP2 n p₀
  have _ : T2Space M := hM.t2Space
  let kerEquiv := (_root_.Topology.SurfaceBraidGroup.pureMulEquivKerPermHom p₀).symm
  let toKer : TauCeti.BraidGroup.pureSubgroup n →*
      (@_root_.Topology.SurfaceBraidGroup.permHom M _ hM.t2Space n p₀).ker :=
    { toFun := fun β ↦ ⟨φ β.val, by
        rw [MonoidHom.mem_ker]
        have h1 := DFunLike.congr_fun hφ_perm β.val
        rw [MonoidHom.comp_apply] at h1
        rw [h1, (TauCeti.BraidGroup.mem_pureSubgroup).mp β.property]⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b ↦ Subtype.ext (map_mul φ a.val b.val) }
  refine ⟨kerEquiv.toMonoidHom.comp toKer, ?_⟩
  refine kerEquiv.injective.comp fun a b hab ↦ ?_
  exact Subtype.ext (hφ_inj (congrArg Subtype.val hab))

end SurfacePureBraidGroup

end Topology

end PaperLib

end

