module

public import PaperLib.GroupTheory.Braid.SurfaceBraid.SurfaceConfigurationConnected
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Path
public import TauCeti.Topology.Homotopy.Covering
public import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Surface Pure and Full Braid Groups and the Monodromy Short Exact Sequence

This module develops, under standard Lean axioms, the topological theory of pure and full braid
groups of Hausdorff spaces and connected $2$-manifolds with boundary via ordered and unordered
configuration spaces:

1. **Coordinate-forgetting map on ordered configuration spaces**:
   `Topology.OrderedConfigurationSpace.forgetCoord` and
   `Topology.OrderedConfigurationSpace.forgetCoord_apply`.
2. **Surface pure and full braid groups and functoriality**:
   `Topology.SurfacePureBraidGroup`, `Topology.SurfaceBraidGroup`,
   `Topology.SurfacePureBraidGroup.forgetStrand`, `Topology.SurfacePureBraidGroup.mapOfEmbedding`,
   `Topology.SurfacePureBraidGroup.congrMulEquiv`, `Topology.SurfaceBraidGroup.mapOfEmbedding`,
   `Topology.SurfaceBraidGroup.congrMulEquiv`, and $n = 0, 1$ strand base cases.
3. **Monodromy short exact sequence and basepoint/embedding invariance**:
   `Topology.SurfaceBraidGroup.pureToFull`, `Topology.SurfaceBraidGroup.pureToFull_injective`,
   `Topology.SurfaceBraidGroup.permHom`,
   `Topology.SurfaceBraidGroup.ker_permHom_eq_range_pureToFull`,
   `Topology.SurfaceBraidGroup.pureMulEquivKerPermHom`,
   `Topology.SurfaceBraidGroup.permHom_surjective`,
   `Topology.SurfaceBraidGroup.permHom_mapOfEmbedding`,
   `Topology.SurfaceBraidGroup.mapOfEmbedding_injective_iff_pure`,
   `Topology.SurfaceBraidGroup.permHom_fundamentalGroupMulEquivOfPath`,
   `Topology.SurfaceBraidGroup.permHom_surjective_of_isSurfaceWithBoundary`, and
   `Topology.SurfaceBraidGroup.index_range_pureToFull_of_isSurfaceWithBoundary`.

## Main declarations

- `Topology.OrderedConfigurationSpace.forgetCoord`,
  `Topology.OrderedConfigurationSpace.forgetCoord_apply`
- `Topology.SurfacePureBraidGroup`, `Topology.SurfacePureBraidGroup.forgetStrand`,
  `Topology.SurfacePureBraidGroup.mapOfEmbedding`, `Topology.SurfacePureBraidGroup.congrMulEquiv`,
  `Topology.SurfacePureBraidGroup.oneMulEquivFundamentalGroup`
- `Topology.SurfaceBraidGroup`, `Topology.SurfaceBraidGroup.pureToFull`,
  `Topology.SurfaceBraidGroup.pureToFull_injective`, `Topology.SurfaceBraidGroup.permHom`,
  `Topology.SurfaceBraidGroup.ker_permHom_eq_range_pureToFull`,
  `Topology.SurfaceBraidGroup.pureMulEquivKerPermHom`,
  `Topology.SurfaceBraidGroup.permHom_surjective`,
  `Topology.SurfaceBraidGroup.mapOfEmbedding`,
  `Topology.SurfaceBraidGroup.permHom_mapOfEmbedding`,
  `Topology.SurfaceBraidGroup.mapOfEmbedding_injective_iff_pure`,
  `Topology.SurfaceBraidGroup.permHom_fundamentalGroupMulEquivOfPath`,
  `Topology.SurfaceBraidGroup.permHom_surjective_of_isSurfaceWithBoundary`,
  `Topology.SurfaceBraidGroup.index_range_pureToFull_of_isSurfaceWithBoundary`

## References

* R. M. de A. Cruz, *Intermediate subgroups of braid groups are not bi-orderable*,
  arXiv:2510.24947 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function Set TopologicalSpace PaperLib.Topology

namespace Topology

/-! ### 1. Coordinate-Omitting Maps on Ordered Configuration Spaces -/

namespace OrderedConfigurationSpace

open PaperLib.Topology.OrderedConfigurationSpace

/-- Continuous coordinate-omitting projection $F_{n+1}(X) \to F_n(X)$ deleting the `i`-th strand
via `Fin.succAbove i`. -/
def forgetCoord {X : Type*} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 1)) :
    C(OrderedConfigurationSpace X (Fin (n + 1)), OrderedConfigurationSpace X (Fin n)) :=
  ⟨fun p ↦ ⟨fun k ↦ p (i.succAbove k),
      fun _ _ hab ↦ Fin.succAbove_right_injective (p.injective hab)⟩,
    continuous_iff.mpr fun k ↦ continuous_eval (i.succAbove k)⟩

/-- Definitional unfolding of `OrderedConfigurationSpace.forgetCoord`. -/
theorem forgetCoord_def {X : Type*} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 1)) :
    forgetCoord (X := X) i =
      ⟨fun p ↦ ⟨fun k ↦ p (i.succAbove k),
          fun _ _ hab ↦ Fin.succAbove_right_injective (p.injective hab)⟩,
        continuous_iff.mpr fun k ↦ continuous_eval (i.succAbove k)⟩ :=
  rfl

/-- Coordinate evaluation of `OrderedConfigurationSpace.forgetCoord`. -/
@[simp, grind =]
theorem forgetCoord_apply {X : Type*} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 1))
    (p : OrderedConfigurationSpace X (Fin (n + 1))) (k : Fin n) :
    forgetCoord i p k = p (i.succAbove k) :=
  rfl

end OrderedConfigurationSpace

/-! ### 2. Surface Pure and Full Braid Groups and the Monodromy Short Exact Sequence -/

/-- The *$n$-strand surface pure braid group* $P_n(X, p_0) = \pi_1(F_n(X), p_0)$ of a topological
space `X` based at an ordered configuration `p₀ : OrderedConfigurationSpace X (Fin n)`. -/
abbrev SurfacePureBraidGroup (X : Type*) [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) : Type _ :=
  FundamentalGroup (OrderedConfigurationSpace X (Fin n)) p₀

/-- The *$n$-strand surface braid group* $B_n(X, p_0) = \pi_1(C_n(X), [p_0])$ of a topological
space `X` based at the unordered image of `p₀ : OrderedConfigurationSpace X (Fin n)`. -/
abbrev SurfaceBraidGroup (X : Type*) [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) : Type _ :=
  FundamentalGroup (UnorderedConfigurationSpace X (Fin n))
    (UnorderedConfigurationSpace.mk p₀)

namespace SurfacePureBraidGroup

/-- Strand-omitting homomorphism $P_{n+1}(X, p_0) \to P_n(X, \mathrm{forget}_i(p_0))$ induced by
`OrderedConfigurationSpace.forgetCoord i`. -/
def forgetStrand {X : Type*} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 1))
    (p₀ : OrderedConfigurationSpace X (Fin (n + 1))) :
    SurfacePureBraidGroup X p₀ →*
      SurfacePureBraidGroup X (OrderedConfigurationSpace.forgetCoord i p₀) :=
  FundamentalGroup.map (OrderedConfigurationSpace.forgetCoord i) p₀

/-- Definitional unfolding of `SurfacePureBraidGroup.forgetStrand`. -/
theorem forgetStrand_def {X : Type*} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 1))
    (p₀ : OrderedConfigurationSpace X (Fin (n + 1))) :
    forgetStrand i p₀ =
      FundamentalGroup.map (OrderedConfigurationSpace.forgetCoord i) p₀ :=
  rfl

/-- Functorial homomorphism $f_*^{\mathrm{pure}} : P_n(Y, p_0) \to P_n(X, f \circ p_0)$ induced by
a topological embedding `f : Y → X`. -/
def mapOfEmbedding {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {f : Y → X}
    (hf : IsEmbedding f) {n : ℕ} (p₀ : OrderedConfigurationSpace Y (Fin n)) :
    SurfacePureBraidGroup Y p₀ →*
      SurfacePureBraidGroup X (OrderedConfigurationSpace.mapOfEmbedding hf p₀) :=
  FundamentalGroup.map (OrderedConfigurationSpace.mapOfEmbedding hf) p₀

/-- Definitional unfolding of `SurfacePureBraidGroup.mapOfEmbedding`. -/
theorem mapOfEmbedding_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {f : Y → X}
    (hf : IsEmbedding f) {n : ℕ} (p₀ : OrderedConfigurationSpace Y (Fin n)) :
    mapOfEmbedding hf p₀ =
      FundamentalGroup.map (OrderedConfigurationSpace.mapOfEmbedding hf) p₀ :=
  rfl

/-- Group isomorphism $P_n(Y, p_0) \simeq* P_n(X, h \circ p_0)$ induced by a homeomorphism
`h : Y ≃ₜ X`. -/
def congrMulEquiv {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (h : Y ≃ₜ X)
    {n : ℕ} (p₀ : OrderedConfigurationSpace Y (Fin n)) :
    SurfacePureBraidGroup Y p₀ ≃*
      SurfacePureBraidGroup X (OrderedConfigurationSpace.mapOfEmbedding h.isEmbedding p₀) :=
  FundamentalGroup.homeomorphMulEquivOfEq (OrderedConfigurationSpace.congrHomeomorph h)
    (by ext i; simp)

/-- Forward evaluation of `SurfacePureBraidGroup.congrMulEquiv` agrees with
`mapOfEmbedding h.isEmbedding p₀`. -/
@[simp, grind =]
theorem congrMulEquiv_apply {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (h : Y ≃ₜ X)
    {n : ℕ} (p₀ : OrderedConfigurationSpace Y (Fin n)) (γ : SurfacePureBraidGroup Y p₀) :
    congrMulEquiv h p₀ γ = mapOfEmbedding h.isEmbedding p₀ γ := by
  rw [congrMulEquiv, FundamentalGroup.homeomorphMulEquivOfEq_apply, mapOfEmbedding_def,
    ← FundamentalGroup.mapOfEq_rfl (OrderedConfigurationSpace.mapOfEmbedding h.isEmbedding)]
  exact FundamentalGroup.mapOfEq_congr (ContinuousMap.ext fun p ↦ by ext i; simp) _ _ γ

/-- On `0` strands, `SurfacePureBraidGroup X p₀` is trivial (`Subsingleton`). -/
instance instSubsingletonZero {X : Type*} [TopologicalSpace X]
    (p₀ : OrderedConfigurationSpace X (Fin 0)) :
    Subsingleton (SurfacePureBraidGroup X p₀) := by
  have _ : Nonempty (OrderedConfigurationSpace X (Fin 0)) := ⟨p₀⟩
  have _ : ContractibleSpace (OrderedConfigurationSpace X (Fin 0)) := inferInstance
  infer_instance

/-- On `1` strand, `SurfacePureBraidGroup X p₀` is canonically isomorphic to
`FundamentalGroup X (p₀ 0)`. -/
def oneMulEquivFundamentalGroup (X : Type*) [TopologicalSpace X]
    (p₀ : OrderedConfigurationSpace X (Fin 1)) :
    SurfacePureBraidGroup X p₀ ≃* FundamentalGroup X (p₀ 0) :=
  FundamentalGroup.homeomorphMulEquivOfEq OrderedConfigurationSpace.uniqueHomeomorph
    (OrderedConfigurationSpace.uniqueHomeomorph_apply p₀)

/-- On `1` strand in `CompactClosedDisk2`, `SurfacePureBraidGroup` is trivial (`Subsingleton`). -/
instance instSubsingletonCompactClosedDisk2One
    (p₀ : OrderedConfigurationSpace CompactClosedDisk2 (Fin 1)) :
    Subsingleton (SurfacePureBraidGroup CompactClosedDisk2 p₀) :=
  (oneMulEquivFundamentalGroup CompactClosedDisk2 p₀).injective.subsingleton

end SurfacePureBraidGroup

namespace SurfaceBraidGroup

/-- Canonical pure-to-full homomorphism $\iota_n : P_n(X, p_0) \to B_n(X, p_0)$ induced by the
orbit projection `UnorderedConfigurationSpace.mk`. -/
def pureToFull {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) :
    SurfacePureBraidGroup X p₀ →* SurfaceBraidGroup X p₀ :=
  FundamentalGroup.map ⟨UnorderedConfigurationSpace.mk, UnorderedConfigurationSpace.continuous_mk⟩
    p₀

/-- Definitional unfolding of `SurfaceBraidGroup.pureToFull`. -/
theorem pureToFull_def {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) :
    pureToFull p₀ =
      FundamentalGroup.map
        ⟨UnorderedConfigurationSpace.mk, UnorderedConfigurationSpace.continuous_mk⟩ p₀ :=
  rfl

/-- Over any Hausdorff space `X`, `SurfaceBraidGroup.pureToFull` is injective because
`UnorderedConfigurationSpace.mk` is a covering map. -/
theorem pureToFull_injective {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) :
    Function.Injective (pureToFull p₀) :=
  IsCoveringMap.map_injective UnorderedConfigurationSpace.isCoveringMap_mk p₀

/-- Group isomorphism `(Equiv.Perm (Fin n))ᵐᵒᵖ ≃* Equiv.Perm (Fin n)` sending `g ↦ g.unop⁻¹`. -/
def mulOppositeInvEquiv (n : ℕ) : (Equiv.Perm (Fin n))ᵐᵒᵖ ≃* Equiv.Perm (Fin n) where
  toFun g := g.unop⁻¹
  invFun σ := MulOpposite.op σ⁻¹
  left_inv g := MulOpposite.unop_injective (inv_inv g.unop)
  right_inv σ := inv_inv σ
  map_mul' a b := by simp [mul_inv_rev]

/-- The *permutation monodromy homomorphism* $\pi_n : B_n(X, p_0) \to \mathfrak{S}_n$ of a
Hausdorff space `X`, characterized by `(permHom p₀ γ)⁻¹ • p₀ = monodromy γ p₀`, i.e., if a loop
representing `γ` lifts at `p₀` to a path ending at `p₁`, then `p₁ i = p₀ (permHom p₀ γ i)` for all
`i : Fin n`. -/
def permHom {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) :
    SurfaceBraidGroup X p₀ →* Equiv.Perm (Fin n) :=
  (mulOppositeInvEquiv n).toMonoidHom.comp
    (UnorderedConfigurationSpace.isQuotientCoveringMap_mk.fundamentalGroupToMulOpposite ⟨p₀, rfl⟩)

/-- Definitional unfolding of `SurfaceBraidGroup.permHom`. -/
theorem permHom_def {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) :
    permHom p₀ =
      (mulOppositeInvEquiv n).toMonoidHom.comp
        (UnorderedConfigurationSpace.isQuotientCoveringMap_mk.fundamentalGroupToMulOpposite
          ⟨p₀, rfl⟩) :=
  rfl

/-- Characterization of `SurfaceBraidGroup.permHom` via covering monodromy on the fiber over
`UnorderedConfigurationSpace.mk p₀`: `permHom p₀ γ = τ` iff
`τ⁻¹ • p₀ = (monodromy γ.asHom ⟨p₀, rfl⟩).1`. -/
theorem permHom_apply_eq_iff {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {p₀ : OrderedConfigurationSpace X (Fin n)} (γ : SurfaceBraidGroup X p₀)
    (τ : Equiv.Perm (Fin n)) :
    permHom p₀ γ = τ ↔
      τ⁻¹ • p₀ =
        (UnorderedConfigurationSpace.isCoveringMap_mk.monodromy γ.asHom ⟨p₀, rfl⟩).val := by
  let hcov := UnorderedConfigurationSpace.isQuotientCoveringMap_mk (X := X) (I := Fin n)
  rw [permHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← (mulOppositeInvEquiv n).eq_symm_apply]
  exact hcov.fundamentalGroupToMulOpposite_apply_eq_iff

/-- Pointwise strand-endpoint formula for `SurfaceBraidGroup.permHom`: at every index `i : Fin n`,
`(monodromy γ.asHom ⟨p₀, rfl⟩).1 i = p₀ (permHom p₀ γ i)`. -/
theorem monodromy_eval_eq_permHom {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) (γ : SurfaceBraidGroup X p₀) (i : Fin n) :
    (UnorderedConfigurationSpace.isCoveringMap_mk.monodromy γ.asHom ⟨p₀, rfl⟩).val i =
      p₀ (permHom p₀ γ i) := by
  have h := (permHom_apply_eq_iff γ (permHom p₀ γ)).mp rfl
  rw [← h, OrderedConfigurationSpace.perm_smul_apply, inv_inv]

/-- Explicit path-lift evaluation of `SurfaceBraidGroup.permHom`: if
`Γ : C(unitInterval, F_n(X))` lifts a loop `γ : Path [p₀] [p₀]` with `Γ 0 = p₀` and
`Γ 1 = τ⁻¹ • p₀` (i.e. `Γ 1 i = p₀ (τ i)`), then `permHom p₀ (.of ⟦γ⟧) = τ`. -/
theorem permHom_of_mk_eq {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {p₀ : OrderedConfigurationSpace X (Fin n)} {γ : Path (UnorderedConfigurationSpace.mk p₀)
      (UnorderedConfigurationSpace.mk p₀)} {τ : Equiv.Perm (Fin n)}
    {Γ : C(unitInterval, OrderedConfigurationSpace X (Fin n))}
    (hpΓ : UnorderedConfigurationSpace.mk ∘ Γ = γ) (hΓ0 : Γ 0 = p₀) (hΓ1 : Γ 1 = τ⁻¹ • p₀) :
    permHom p₀ (.of (.mk γ)) = τ := by
  rw [permHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    UnorderedConfigurationSpace.isQuotientCoveringMap_mk.fundamentalGroupToMulOpposite_apply_mk_eq
      (e := ⟨p₀, rfl⟩) hpΓ hΓ0 hΓ1]
  simp [mulOppositeInvEquiv]

/-- **Exactness of the surface braid sequence at $B_n(X, p_0)$**: the kernel of `permHom p₀`
equals the image of `pureToFull p₀`. -/
theorem ker_permHom_eq_range_pureToFull {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) :
    (permHom p₀).ker = (pureToFull p₀).range := by
  have hcov : IsQuotientCoveringMap
      (UnorderedConfigurationSpace.mk (X := X) (I := Fin n)) (Equiv.Perm (Fin n)) :=
    UnorderedConfigurationSpace.isQuotientCoveringMap_mk
  have hker : (permHom p₀).ker =
      (hcov.fundamentalGroupToMulOpposite ⟨p₀, rfl⟩).ker := by
    ext γ
    simp only [MonoidHom.mem_ker, permHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      EmbeddingLike.map_eq_one_iff]
  rw [hker, hcov.ker_fundamentalGroupToMulOpposite, hcov.ker_monodromyPerm ⟨p₀, rfl⟩,
    pureToFull_def, ← FundamentalGroup.mapOfEq_rfl]

/-- Pure braids embed isomorphically onto the kernel of `permHom p₀`:
$P_n(X, p_0) \simeq* \ker(\pi_n)$. -/
def pureMulEquivKerPermHom {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) :
    SurfacePureBraidGroup X p₀ ≃* (permHom p₀).ker :=
  (MonoidHom.ofInjective (pureToFull_injective p₀)).trans
    (MulEquiv.subgroupCongr (ker_permHom_eq_range_pureToFull p₀).symm)

/-- Coercion of `pureMulEquivKerPermHom p₀ γ` into `SurfaceBraidGroup X p₀` is
`pureToFull p₀ γ`. -/
@[simp, grind =]
theorem coe_pureMulEquivKerPermHom_apply {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) (γ : SurfacePureBraidGroup X p₀) :
    (pureMulEquivKerPermHom p₀ γ : SurfaceBraidGroup X p₀) = pureToFull p₀ γ :=
  rfl

/-- Whenever `OrderedConfigurationSpace X (Fin n)` is path-connected, `permHom p₀` is surjective
onto `Equiv.Perm (Fin n)`. -/
theorem permHom_surjective {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    [PathConnectedSpace (OrderedConfigurationSpace X (Fin n))]
    (p₀ : OrderedConfigurationSpace X (Fin n)) :
    Function.Surjective (permHom p₀) := by
  rw [permHom_def, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact (mulOppositeInvEquiv n).surjective.comp
    (UnorderedConfigurationSpace.isQuotientCoveringMap_mk.fundamentalGroupToMulOpposite_surjective
      ⟨p₀, rfl⟩)

/-- Functorial homomorphism $f_* : B_n(Y, p_0) \to B_n(X, f \circ p_0)$ induced by a topological
embedding `f : Y → X`. -/
def mapOfEmbedding {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {f : Y → X}
    (hf : IsEmbedding f) {n : ℕ} (p₀ : OrderedConfigurationSpace Y (Fin n)) :
    SurfaceBraidGroup Y p₀ →*
      SurfaceBraidGroup X (OrderedConfigurationSpace.mapOfEmbedding hf p₀) :=
  FundamentalGroup.mapOfEq (UnorderedConfigurationSpace.mapOfEmbedding hf)
    (UnorderedConfigurationSpace.mapOfEmbedding_mk hf p₀)

/-- Definitional unfolding of `SurfaceBraidGroup.mapOfEmbedding`. -/
theorem mapOfEmbedding_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {f : Y → X}
    (hf : IsEmbedding f) {n : ℕ} (p₀ : OrderedConfigurationSpace Y (Fin n)) :
    mapOfEmbedding hf p₀ =
      FundamentalGroup.mapOfEq (UnorderedConfigurationSpace.mapOfEmbedding hf)
        (UnorderedConfigurationSpace.mapOfEmbedding_mk hf p₀) :=
  rfl

/-- `mapOfEmbedding` commutes with `pureToFull`:
$f_* \circ \iota_n = \iota_n \circ f_*^{\mathrm{pure}}$. -/
theorem mapOfEmbedding_comp_pureToFull {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {f : Y → X} (hf : IsEmbedding f) {n : ℕ} (p₀ : OrderedConfigurationSpace Y (Fin n)) :
    (mapOfEmbedding hf p₀).comp (pureToFull p₀) =
      (pureToFull (OrderedConfigurationSpace.mapOfEmbedding hf p₀)).comp
        (SurfacePureBraidGroup.mapOfEmbedding hf p₀) := by
  ext γ
  simp only [MonoidHom.comp_apply, mapOfEmbedding_def, pureToFull_def,
    SurfacePureBraidGroup.mapOfEmbedding_def,
    ← FundamentalGroup.mapOfEq_rfl
      (⟨UnorderedConfigurationSpace.mk, UnorderedConfigurationSpace.continuous_mk⟩ :
        C(OrderedConfigurationSpace Y (Fin n), UnorderedConfigurationSpace Y (Fin n))),
    ← FundamentalGroup.mapOfEq_rfl
      (⟨UnorderedConfigurationSpace.mk, UnorderedConfigurationSpace.continuous_mk⟩ :
        C(OrderedConfigurationSpace X (Fin n), UnorderedConfigurationSpace X (Fin n))),
    ← FundamentalGroup.mapOfEq_rfl (OrderedConfigurationSpace.mapOfEmbedding hf)]
  rw [FundamentalGroup.mapOfEq_comp, FundamentalGroup.mapOfEq_comp]
  have hcomp :
      (UnorderedConfigurationSpace.mapOfEmbedding (I := Fin n) hf).comp
          ⟨UnorderedConfigurationSpace.mk, UnorderedConfigurationSpace.continuous_mk⟩ =
        (⟨UnorderedConfigurationSpace.mk, UnorderedConfigurationSpace.continuous_mk⟩ :
          C(OrderedConfigurationSpace X (Fin n), UnorderedConfigurationSpace X (Fin n))).comp
            (OrderedConfigurationSpace.mapOfEmbedding hf) :=
    ContinuousMap.ext fun p ↦ UnorderedConfigurationSpace.mapOfEmbedding_mk hf p
  exact congrArg CategoryTheory.End.asHom (FundamentalGroup.mapOfEq_congr hcomp _ _ γ)

/-- Pointwise form of `mapOfEmbedding_comp_pureToFull`. -/
@[simp, grind =]
theorem mapOfEmbedding_pureToFull {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {f : Y → X} (hf : IsEmbedding f) {n : ℕ} (p₀ : OrderedConfigurationSpace Y (Fin n))
    (γ : SurfacePureBraidGroup Y p₀) :
    mapOfEmbedding hf p₀ (pureToFull p₀ γ) =
      pureToFull (OrderedConfigurationSpace.mapOfEmbedding hf p₀)
        (SurfacePureBraidGroup.mapOfEmbedding hf p₀ γ) :=
  DFunLike.congr_fun (mapOfEmbedding_comp_pureToFull hf p₀) γ

/-- **Monodromy invariance under topological embeddings**: for Hausdorff spaces `Y` and `X` and
any embedding `f : Y → X`, `permHom` commutes with `mapOfEmbedding hf p₀`. -/
@[simp, grind =]
theorem permHom_mapOfEmbedding {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [T2Space Y] [T2Space X] {f : Y → X} (hf : IsEmbedding f) {n : ℕ}
    (p₀ : OrderedConfigurationSpace Y (Fin n)) (γ : SurfaceBraidGroup Y p₀) :
    permHom (OrderedConfigurationSpace.mapOfEmbedding hf p₀) (mapOfEmbedding hf p₀ γ) =
      permHom p₀ γ := by
  let qY : IsCoveringMap (UnorderedConfigurationSpace.mk (X := Y) (I := Fin n)) :=
    UnorderedConfigurationSpace.isCoveringMap_mk
  let qX : IsCoveringMap (UnorderedConfigurationSpace.mk (X := X) (I := Fin n)) :=
    UnorderedConfigurationSpace.isCoveringMap_mk
  set τ := permHom p₀ γ
  set p₁ := OrderedConfigurationSpace.mapOfEmbedding hf p₀
  have hτ : τ⁻¹ • p₀ = (qY.monodromy γ.asHom ⟨p₀, rfl⟩).val :=
    (permHom_apply_eq_iff γ τ).mp rfl
  have hsmul : τ⁻¹ • p₁ = OrderedConfigurationSpace.mapOfEmbedding hf (τ⁻¹ • p₀) := by
    ext i; simp [p₁]
  rw [permHom_apply_eq_iff]
  have hgoal : τ⁻¹ • p₁ = (qX.monodromy (mapOfEmbedding hf p₀ γ).asHom ⟨p₁, rfl⟩).val := by
    rw [hsmul, hτ]
    obtain ⟨γq⟩ := γ
    induction γq using Path.Homotopic.Quotient.ind with | _ γp =>
    let F : C(OrderedConfigurationSpace Y (Fin n), OrderedConfigurationSpace X (Fin n)) :=
      OrderedConfigurationSpace.mapOfEmbedding hf
    let G : C(UnorderedConfigurationSpace Y (Fin n), UnorderedConfigurationSpace X (Fin n)) :=
      UnorderedConfigurationSpace.mapOfEmbedding hf
    have hmap :
        (mapOfEmbedding hf p₀ (CategoryTheory.End.of (Path.Homotopic.Quotient.mk γp))).asHom =
          Path.Homotopic.Quotient.mk
            ((γp.map G.continuous).cast (UnorderedConfigurationSpace.mapOfEmbedding_mk hf p₀).symm
              (UnorderedConfigurationSpace.mapOfEmbedding_mk hf p₀).symm) := by
      rw [mapOfEmbedding_def, FundamentalGroup.mapOfEq_apply]; rfl
    change F (qY.monodromy (Path.Homotopic.Quotient.mk γp) ⟨p₀, rfl⟩).val =
      (qX.monodromy
        (mapOfEmbedding hf p₀ (CategoryTheory.End.of (Path.Homotopic.Quotient.mk γp))).asHom
        ⟨p₁, rfl⟩).val
    rw [hmap, qY.coe_monodromy_mk, qX.coe_monodromy_mk]
    let ΓY : C(unitInterval, OrderedConfigurationSpace Y (Fin n)) :=
      qY.liftPath γp.toContinuousMap p₀ (γp.source.trans rfl)
    have hΓY0 : ΓY 0 = p₀ := qY.liftPath_zero _ _ _
    have hΓYlifts : UnorderedConfigurationSpace.mk ∘ ΓY = γp := qY.liftPath_lifts _ _ _
    have hΓX : F.comp ΓY =
        qX.liftPath
          ((γp.map G.continuous).cast (UnorderedConfigurationSpace.mapOfEmbedding_mk hf p₀).symm
            (UnorderedConfigurationSpace.mapOfEmbedding_mk hf p₀).symm).toContinuousMap
          p₁ (by simp [p₁]) := by
      refine (qX.eq_liftPath_iff' _).mpr ⟨?_, ?_⟩
      · funext t
        change UnorderedConfigurationSpace.mk (F (ΓY t)) = G (γp t)
        rw [← UnorderedConfigurationSpace.mapOfEmbedding_mk hf]
        exact congrArg G (congrFun hΓYlifts t)
      · exact congrArg F hΓY0
    exact congrArg (fun c : C(unitInterval, OrderedConfigurationSpace X (Fin n)) ↦ c 1) hΓX
  exact hgoal

/-- Five-lemma / kernel-reduction criterion for subsurface braid injectivity: over Hausdorff
spaces `Y` and `X`, `SurfaceBraidGroup.mapOfEmbedding hf p₀` is injective if and only if
`SurfacePureBraidGroup.mapOfEmbedding hf p₀` is injective. -/
theorem mapOfEmbedding_injective_iff_pure {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [T2Space Y] [T2Space X] {f : Y → X} (hf : IsEmbedding f) {n : ℕ}
    (p₀ : OrderedConfigurationSpace Y (Fin n)) :
    Function.Injective (mapOfEmbedding hf p₀) ↔
      Function.Injective (SurfacePureBraidGroup.mapOfEmbedding hf p₀) := by
  constructor
  · intro hfull a b hab
    apply pureToFull_injective p₀
    apply hfull
    rw [mapOfEmbedding_pureToFull, mapOfEmbedding_pureToFull, hab]
  · intro hpure
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro γ hγ
    rw [MonoidHom.mem_ker] at hγ
    have hperm : γ ∈ (permHom p₀).ker := by
      rw [MonoidHom.mem_ker, ← permHom_mapOfEmbedding hf p₀ γ, hγ, map_one]
    rw [ker_permHom_eq_range_pureToFull] at hperm
    obtain ⟨δ, rfl⟩ := hperm
    rw [mapOfEmbedding_pureToFull] at hγ
    have hδ1 : SurfacePureBraidGroup.mapOfEmbedding hf p₀ δ = 1 :=
      pureToFull_injective _ (hγ.trans (map_one _).symm)
    rw [hpure (hδ1.trans (map_one _).symm), map_one]
    exact Subgroup.one_mem ⊥

/-- **Monodromy invariance under ordered basepoint paths**: if `Γ : Path p₀ p₁` is a path in
`OrderedConfigurationSpace X (Fin n)` with projected path `Γ̄ = Γ.map continuous_mk` in
`UnorderedConfigurationSpace X (Fin n)`, then `FundamentalGroup.fundamentalGroupMulEquivOfPath Γ̄`
commutes with `permHom`. -/
theorem permHom_fundamentalGroupMulEquivOfPath {X : Type*} [TopologicalSpace X] [T2Space X]
    {n : ℕ} {p₀ p₁ : OrderedConfigurationSpace X (Fin n)} (Γ : Path p₀ p₁)
    (γ : SurfaceBraidGroup X p₀) :
    permHom p₁
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (Γ.map UnorderedConfigurationSpace.continuous_mk) γ) =
      permHom p₀ γ := by
  let qX : IsCoveringMap (UnorderedConfigurationSpace.mk (X := X) (I := Fin n)) :=
    UnorderedConfigurationSpace.isCoveringMap_mk
  set τ := permHom p₀ γ
  have hτ : τ⁻¹ • p₀ = (qX.monodromy γ.asHom ⟨p₀, rfl⟩).val :=
    (permHom_apply_eq_iff γ τ).mp rfl
  rw [permHom_apply_eq_iff]
  have hgoal : τ⁻¹ • p₁ =
      (qX.monodromy
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (Γ.map UnorderedConfigurationSpace.continuous_mk) γ).asHom ⟨p₁, rfl⟩).val := by
    set Γq : Path.Homotopic.Quotient p₀ p₁ := .mk Γ
    let mkC : C(OrderedConfigurationSpace X (Fin n), UnorderedConfigurationSpace X (Fin n)) :=
      ⟨UnorderedConfigurationSpace.mk, qX.continuous⟩
    set Γbar : Path.Homotopic.Quotient (mkC p₀) (mkC p₁) := Γq.map mkC
    have hconj : (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (Γ.map UnorderedConfigurationSpace.continuous_mk) γ).asHom =
        Γbar.symm.trans (γ.asHom.trans Γbar) := by
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
      rfl
    rw [hconj, qX.monodromy_trans_apply, qX.monodromy_trans_apply]
    have h1 : qX.monodromy Γbar.symm ⟨p₁, rfl⟩ = ⟨p₀, rfl⟩ :=
      qX.monodromy_eq_of_map_eq Γq.symm rfl
    have he2 : qX.monodromy γ.asHom ⟨p₀, rfl⟩ =
        ⟨τ⁻¹ • p₀, UnorderedConfigurationSpace.mk_smul τ⁻¹ p₀⟩ :=
      Subtype.ext hτ.symm
    rw [h1, he2]
    let smulC : C(OrderedConfigurationSpace X (Fin n), OrderedConfigurationSpace X (Fin n)) :=
      ⟨fun p ↦ τ⁻¹ • p, continuous_const_smul τ⁻¹⟩
    have h3 : qX.monodromy Γbar ⟨τ⁻¹ • p₀, UnorderedConfigurationSpace.mk_smul τ⁻¹ p₀⟩ =
        ⟨τ⁻¹ • p₁, UnorderedConfigurationSpace.mk_smul τ⁻¹ p₁⟩ := by
      refine qX.monodromy_eq_of_map_eq (Γq.map smulC) ?_
      refine eq_of_heq ?_
      rw [← Path.Homotopic.Quotient.map_comp]
      have hcomp : mkC.comp smulC = mkC :=
        ContinuousMap.ext fun p ↦ UnorderedConfigurationSpace.mk_smul τ⁻¹ p
      exact HEq.trans (show HEq (Γq.map (mkC.comp smulC)) (Γq.map mkC) by rw [hcomp])
        (Path.Homotopic.Quotient.cast_heq _ _).symm
    rw [h3]
  exact hgoal

/-- Group isomorphism $B_n(Y, p_0) \simeq* B_n(X, h \circ p_0)$ induced by a homeomorphism
`h : Y ≃ₜ X`. -/
def congrMulEquiv {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (h : Y ≃ₜ X)
    {n : ℕ} (p₀ : OrderedConfigurationSpace Y (Fin n)) :
    SurfaceBraidGroup Y p₀ ≃*
      SurfaceBraidGroup X (OrderedConfigurationSpace.mapOfEmbedding h.isEmbedding p₀) :=
  FundamentalGroup.homeomorphMulEquivOfEq (UnorderedConfigurationSpace.congrHomeomorph h)
    (by
      rw [UnorderedConfigurationSpace.congrHomeomorph_mk]
      congr 1; ext i; simp)

/-- Forward evaluation of `SurfaceBraidGroup.congrMulEquiv` agrees with
`mapOfEmbedding h.isEmbedding p₀`. -/
@[simp, grind =]
theorem congrMulEquiv_apply {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (h : Y ≃ₜ X)
    {n : ℕ} (p₀ : OrderedConfigurationSpace Y (Fin n)) (γ : SurfaceBraidGroup Y p₀) :
    congrMulEquiv h p₀ γ = mapOfEmbedding h.isEmbedding p₀ γ := by
  rw [congrMulEquiv, FundamentalGroup.homeomorphMulEquivOfEq_apply, mapOfEmbedding_def]
  refine FundamentalGroup.mapOfEq_congr (ContinuousMap.ext fun c ↦ ?_) _ _ γ
  induction c using UnorderedConfigurationSpace.inductionOn with | h p =>
  change (UnorderedConfigurationSpace.congrHomeomorph h) (UnorderedConfigurationSpace.mk p) =
    (UnorderedConfigurationSpace.mapOfEmbedding h.isEmbedding) (UnorderedConfigurationSpace.mk p)
  rw [UnorderedConfigurationSpace.congrHomeomorph_mk,
    UnorderedConfigurationSpace.mapOfEmbedding_mk]
  congr 1; ext i; simp

/-- On `0` strands, `SurfaceBraidGroup X p₀` is trivial (`Subsingleton`). -/
instance instSubsingletonZero {X : Type*} [TopologicalSpace X]
    (p₀ : OrderedConfigurationSpace X (Fin 0)) :
    Subsingleton (SurfaceBraidGroup X p₀) := by
  have _ : Nonempty (UnorderedConfigurationSpace X (Fin 0)) := ⟨UnorderedConfigurationSpace.mk p₀⟩
  have _ : ContractibleSpace (UnorderedConfigurationSpace X (Fin 0)) := inferInstance
  infer_instance

/-- On `1` strand, `SurfaceBraidGroup X p₀` is canonically isomorphic to
`FundamentalGroup X (p₀ 0)`. -/
def oneMulEquivFundamentalGroup (X : Type*) [TopologicalSpace X]
    (p₀ : OrderedConfigurationSpace X (Fin 1)) :
    SurfaceBraidGroup X p₀ ≃* FundamentalGroup X (p₀ 0) :=
  FundamentalGroup.homeomorphMulEquivOfEq UnorderedConfigurationSpace.uniqueHomeomorph
    (UnorderedConfigurationSpace.uniqueHomeomorph_mk p₀)

/-- On `1` strand in `CompactClosedDisk2`, `SurfaceBraidGroup` is trivial (`Subsingleton`). -/
instance instSubsingletonCompactClosedDisk2One
    (p₀ : OrderedConfigurationSpace CompactClosedDisk2 (Fin 1)) :
    Subsingleton (SurfaceBraidGroup CompactClosedDisk2 p₀) :=
  (oneMulEquivFundamentalGroup CompactClosedDisk2 p₀).injective.subsingleton

/-- For any connected topological $2$-manifold with boundary `X`, any `n : ℕ`, and any base
configuration `p₀ : OrderedConfigurationSpace X (Fin n)`, the monodromy homomorphism
`permHom p₀ : SurfaceBraidGroup X p₀ →* Equiv.Perm (Fin n)` is surjective. -/
theorem permHom_surjective_of_isSurfaceWithBoundary {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (hX : TopologicalSpace.IsSurfaceWithBoundary X) {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) :
    Function.Surjective (@permHom X _ hX.t2Space n p₀) :=
  @permHom_surjective X _ hX.t2Space n
    (hX.pathConnectedSpace_orderedConfigurationSpace (Fin n)) p₀

/-- On a connected topological $2$-manifold with boundary `X`, the pure braid subgroup
`(pureToFull p₀).range` has finite index `n!` in `SurfaceBraidGroup X p₀`. -/
theorem index_range_pureToFull_of_isSurfaceWithBoundary {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (hX : TopologicalSpace.IsSurfaceWithBoundary X) {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) :
    (pureToFull p₀).range.index = n.factorial := by
  have _ : T2Space X := hX.t2Space
  have hsurj : Function.Surjective (permHom p₀) :=
    permHom_surjective_of_isSurfaceWithBoundary hX p₀
  have hcard : Nat.card ↥(permHom p₀).range = n.factorial := by
    rw [MonoidHom.range_eq_top.mpr hsurj]
    have huniv : (⊤ : Subgroup (Equiv.Perm (Fin n))) ≃ Equiv.Perm (Fin n) :=
      Equiv.Set.univ (Equiv.Perm (Fin n))
    rw [Nat.card_congr huniv, Nat.card_perm, Nat.card_fin]
  rw [← ker_permHom_eq_range_pureToFull, Subgroup.index_ker, hcard]

end SurfaceBraidGroup
end Topology

end
