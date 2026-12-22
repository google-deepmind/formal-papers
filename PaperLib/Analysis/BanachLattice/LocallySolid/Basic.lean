module

public import PaperLib.Analysis.BanachLattice.LocallySolid.Sublattice
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import PaperLib.Analysis.SequenceSpace.Order
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Locally Solid Vector Lattices, Solid Seminorms, and Convergence Properties

Foundational theory of locally solid vector lattices (locally solid Riesz spaces) on top of
`PaperLib.Analysis.BanachLattice.LocallySolid.Sublattice` and Mathlib's
`LatticeOrderedAddCommGroup.IsSolid`, `HasSolidNorm`, `WithSeminorms`, and
`Bornology.IsVonNBounded`, proved under standard Lean axioms:

1. **Solid seminorms (`PaperLib.Seminorm.IsSolid`)**: monotonicity under modulus
   (`|x| ≤ |y| → p x ≤ p y`), invariance under `|·|`, solidity of zero-balls, finite-supremum
   closure, pullback along vector lattice homomorphisms, and compatibility with `HasSolidNorm`.
2. **Locally solid vector lattices (`PaperLib.IsLocallySolid`)**: neighborhood basis of solid sets
   at `0`, uniform continuity and continuity of `⊔`, `⊓`, `|·|`, `(·)⁺`, `(·)⁻`
   (`TopologicalLattice`), solidity of closures, closed solid neighborhood basis at `0`,
   closedness of the positive cone and order (`OrderClosedTopology`), and the Archimedean property
   in Hausdorff spaces.
3. **Seminorm generation & permanence**: locally solid topologies from `HasSolidNorm`, solid
   `SeminormFamily` (`WithSeminorms`), Hausdorff characterization via point separation, binary and
   indexed products, induced topologies under vector lattice homomorphisms, vector sublattices,
   and instances for `ZeroAtInftyContinuousMap` (`C₀(X, E)`) and `SequenceSpace.ConvergentSeq ℝ`.
4. **Lebesgue, pre-Lebesgue, `(B, i)`, `(A, 0)`, and generalized `(A, 0)` properties**:
   `PaperLib.IsSigmaLebesgue`, `PaperLib.IsLebesgue` (with universe-polymorphic lift),
   `PaperLib.IsPreLebesgue`, `PaperLib.HasPropertyBi`, `PaperLib.HasPropertyA0`,
   `PaperLib.HasGeneralizedA0` (with universe-polymorphic lift), topological Cauchy sequence/net
   characterizations, order-boundedness implies von Neumann boundedness, and implications among
   the convergence properties.
5. **Non-vacuity and separation witnesses**: positive and negative witnesses on `ℝ`, `ℝ × ℝ`,
   and `ℝ ×ₗ ℝ`.

## Main declarations

- `PaperLib.Seminorm.IsSolid`, `PaperLib.Seminorm.isSolid_def`, `PaperLib.Seminorm.isSolid_iff`,
  `PaperLib.Seminorm.IsSolid.finset_sup`, `PaperLib.Seminorm.IsSolid.isSolid_ball`,
  `PaperLib.normSeminorm_isSolid`
- `PaperLib.IsLocallySolid`, `PaperLib.isLocallySolid_def`, `PaperLib.isLocallySolid_iff`,
  `PaperLib.IsLocallySolid.uniformContinuous_sup`, `PaperLib.IsLocallySolid.toTopologicalLattice`,
  `PaperLib.IsLocallySolid.isSolid_closure`,
  `PaperLib.IsLocallySolid.exists_isClosed_isSolid_nhds_zero`,
  `PaperLib.IsLocallySolid.isClosed_nonneg`, `PaperLib.IsLocallySolid.orderClosedTopology`,
  `PaperLib.IsLocallySolid.isArchimedeanLatticeGroup`
- `PaperLib.IsLocallySolid.of_hasSolidNorm`, `PaperLib.SeminormFamily.isLocallySolid`,
  `PaperLib.WithSeminorms.t2Space_iff_separating`, `PaperLib.IsLocallySolid.prod`,
  `PaperLib.IsLocallySolid.pi`, `PaperLib.IsLocallySolid.of_isInducing_latticeHom`,
  `PaperLib.IsLocallySolid.subtype_of_isVectorSublattice`,
  `PaperLib.ZeroAtInftyContinuousMap.instIsLocallySolid`,
  `PaperLib.SequenceSpace.ConvergentSeq.instIsLocallySolid`
- `PaperLib.IsTopCauchySeq`, `PaperLib.IsTopCauchyNet`, `PaperLib.isTopCauchySeq_iff_cauchySeq`,
  `PaperLib.isTopCauchyNet_iff_cauchy`
- `PaperLib.IsSigmaLebesgue`, `PaperLib.IsLebesgue`, `PaperLib.IsPreLebesgue`,
  `PaperLib.HasPropertyBi`, `PaperLib.HasPropertyA0`, `PaperLib.HasGeneralizedA0`,
  `PaperLib.Bornology.IsVonNBounded.of_abs_le`, `PaperLib.IsLebesgue.isPreLebesgue`,
  `PaperLib.IsLebesgue.isSigmaLebesgue`, `PaperLib.IsLebesgue.hasGeneralizedA0`,
  `PaperLib.HasGeneralizedA0.hasPropertyA0`, `PaperLib.HasPropertyBi.isPreLebesgue`

## References

* David Muñoz-Lahoz, Mitchell A. Taylor, Pedro Tradacete, *Aliprantis's questions on locally
  solid topologies*, arXiv:2609.29498 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2609.29498):
  https://github.com/davidmunozlahoz/Aliprantis/blob/526881fef804/Aliprantis/Q1.lean.
-/

public section

open Bornology Filter Set Topology Uniformity
open scoped Pointwise Uniformity ZeroAtInfty

universe u

namespace PaperLib

/-! ### Solid Seminorms -/

section SolidSeminorms

namespace Seminorm

section Basic

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- A real seminorm `p : Seminorm ℝ E` on a lattice-ordered real vector space is *solid* (a
*lattice seminorm*) if `|x| ≤ |y|` implies `p x ≤ p y`. -/
@[expose] def IsSolid (p : Seminorm ℝ E) : Prop := ∀ ⦃x y : E⦄, |x| ≤ |y| → p x ≤ p y

theorem isSolid_def (p : Seminorm ℝ E) :
    IsSolid p = ∀ ⦃x y : E⦄, |x| ≤ |y| → p x ≤ p y := rfl

@[grind =]
theorem isSolid_iff {p : Seminorm ℝ E} :
    IsSolid p ↔ ∀ ⦃x y : E⦄, |x| ≤ |y| → p x ≤ p y := Iff.rfl

/-- Monotonicity of a solid seminorm under `|x| ≤ |y|`. -/
theorem IsSolid.mono {p : Seminorm ℝ E} (hp : IsSolid p) {x y : E} (h : |x| ≤ |y|) :
    p x ≤ p y := hp h

/-- Every solid seminorm satisfies `p |x| = p x`. -/
theorem IsSolid.map_abs [IsOrderedAddMonoid E] {p : Seminorm ℝ E} (hp : IsSolid p) (x : E) :
    p |x| = p x :=
  le_antisymm (hp (by rw [abs_abs])) (hp (by rw [abs_abs]))

/-- On the nonnegative cone, a solid seminorm is monotone: `0 ≤ x → x ≤ y → p x ≤ p y`. -/
theorem IsSolid.map_le_of_nonneg_le [IsOrderedAddMonoid E] {p : Seminorm ℝ E} (hp : IsSolid p)
    {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) : p x ≤ p y :=
  hp (by rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]; exact hxy)

/-- Open balls centered at `0` of a solid seminorm are solid sets. -/
theorem IsSolid.isSolid_ball {p : Seminorm ℝ E} (hp : IsSolid p) (r : ℝ) :
    LatticeOrderedAddCommGroup.IsSolid (p.ball 0 r) := fun _ hx _ hyx ↦ by
  rw [Seminorm.mem_ball_zero] at hx ⊢
  exact (hp hyx).trans_lt hx

/-- A finite supremum of solid seminorms is solid. -/
theorem IsSolid.finset_sup {ι : Type*} (s : Finset ι) {p : ι → Seminorm ℝ E}
    (hp : ∀ i ∈ s, IsSolid (p i)) : IsSolid (s.sup p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x y _
    simp
  | insert a s _ ih =>
    intro x y hxy
    rw [Finset.sup_insert, Seminorm.sup_apply, Seminorm.sup_apply]
    exact max_le_max ((hp a (Finset.mem_insert_self a s)).mono hxy)
      (ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)) hxy)

end Basic

/-- Pulling back a solid seminorm along a vector lattice homomorphism yields a solid seminorm. -/
theorem IsSolid.comp_latticeHom {E F : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →ₗ[ℝ] F}
    (hT : VectorLattice.IsLatticeHom T) {p : Seminorm ℝ F} (hp : IsSolid p) :
    IsSolid (p.comp T) := by
  intro x y hxy
  simp only [Seminorm.comp_apply]
  refine hp ?_
  rw [← hT.map_abs x, ← hT.map_abs y]
  exact hT.monotone hxy

end Seminorm

/-- The norm seminorm of any normed lattice with a solid norm is solid. -/
theorem normSeminorm_isSolid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [HasSolidNorm E] : Seminorm.IsSolid (normSeminorm ℝ E) := fun _ _ hxy ↦ by
  simpa only [coe_normSeminorm] using HasSolidNorm.solid hxy

end SolidSeminorms

/-! ### Locally Solid Vector Lattices and Topological Lattice Structure -/

section LocallySolidClass

/-- A topological additive group with a lattice order is *locally solid* if every neighborhood of
`0` contains a solid neighborhood of `0`. -/
class IsLocallySolid (E : Type*) [AddCommGroup E] [Lattice E] [TopologicalSpace E] : Prop where
  /-- Every neighborhood of `0` contains a solid neighborhood of `0`. -/
  exists_isSolid_nhds_zero : ∀ ⦃U : Set E⦄, U ∈ 𝓝 (0 : E) →
    ∃ V ∈ 𝓝 (0 : E), LatticeOrderedAddCommGroup.IsSolid V ∧ V ⊆ U

theorem isLocallySolid_def (E : Type*) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    IsLocallySolid E =
      ∀ ⦃U : Set E⦄, U ∈ 𝓝 (0 : E) →
        ∃ V ∈ 𝓝 (0 : E), LatticeOrderedAddCommGroup.IsSolid V ∧ V ⊆ U :=
  propext ⟨fun h ↦ h.exists_isSolid_nhds_zero, fun h ↦ ⟨h⟩⟩

@[grind =]
theorem isLocallySolid_iff (E : Type*) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    IsLocallySolid E ↔
      ∀ ⦃U : Set E⦄, U ∈ 𝓝 (0 : E) →
        ∃ V ∈ 𝓝 (0 : E), LatticeOrderedAddCommGroup.IsSolid V ∧ V ⊆ U :=
  ⟨fun h ↦ h.exists_isSolid_nhds_zero, fun h ↦ ⟨h⟩⟩

/-- Every locally solid space admits a neighborhood basis of solid sets at `0`. -/
theorem IsLocallySolid.hasBasis_nhds_zero (E : Type*) [AddCommGroup E] [Lattice E]
    [TopologicalSpace E] [h : IsLocallySolid E] :
    (𝓝 (0 : E)).HasBasis
      (fun V : Set E ↦ V ∈ 𝓝 (0 : E) ∧ LatticeOrderedAddCommGroup.IsSolid V) id where
  mem_iff' _ :=
    ⟨fun hU ↦ let ⟨V, hV, hVs, hVU⟩ := h.exists_isSolid_nhds_zero hU; ⟨V, ⟨hV, hVs⟩, hVU⟩,
      fun ⟨_, ⟨hV, _⟩, hVU⟩ ↦ Filter.mem_of_superset hV hVU⟩

end LocallySolidClass

section UniformContinuity

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [UniformSpace E] [IsUniformAddGroup E] [hLS : IsLocallySolid E]

/-- In a locally solid uniform additive group, binary join `⊔ : E × E → E` is uniformly
continuous. -/
theorem IsLocallySolid.uniformContinuous_sup :
    UniformContinuous (fun p : E × E ↦ p.1 ⊔ p.2) := by
  rw [UniformContinuous]
  nth_rw 2 [uniformity_eq_comap_nhds_zero_swapped]
  rw [Filter.tendsto_comap_iff, Filter.tendsto_def]
  intro U hU
  obtain ⟨V, hV, hVs, hVU⟩ := hLS.exists_isSolid_nhds_zero hU
  obtain ⟨W', hW', hW'sum⟩ := exists_nhds_zero_half hV
  obtain ⟨W, hW, hWs, hWW'⟩ := hLS.exists_isSolid_nhds_zero hW'
  have hEnt : {q : E × E | q.1 - q.2 ∈ W} ∈ 𝓤 E := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    exact Filter.mem_comap.mpr ⟨W, hW, Subset.rfl⟩
  have hMem : {p : (E × E) × (E × E) | p.1.1 - p.2.1 ∈ W ∧ p.1.2 - p.2.2 ∈ W} ∈ 𝓤 (E × E) := by
    rw [uniformity_prod_eq_comap_prod, Filter.mem_comap]
    exact ⟨{q : E × E | q.1 - q.2 ∈ W} ×ˢ {q : E × E | q.1 - q.2 ∈ W},
      Filter.prod_mem_prod hEnt hEnt, fun _ hq ↦ hq⟩
  refine Filter.mem_of_superset hMem ?_
  rintro p ⟨hp1, hp2⟩
  have h1 : |p.1.1 - p.2.1| ∈ W := hWs hp1 (by rw [abs_abs])
  have h2 : |p.1.2 - p.2.2| ∈ W := hWs hp2 (by rw [abs_abs])
  have hsum : |p.1.1 - p.2.1| + |p.1.2 - p.2.2| ∈ V :=
    hW'sum _ (hWW' h1) _ (hWW' h2)
  have hle : |(p.1.1 ⊔ p.1.2) - (p.2.1 ⊔ p.2.2)| ≤
      |(|p.1.1 - p.2.1| + |p.1.2 - p.2.2|)| := by
    calc |(p.1.1 ⊔ p.1.2) - (p.2.1 ⊔ p.2.2)|
        = |((p.1.1 ⊔ p.1.2) - (p.2.1 ⊔ p.1.2)) + ((p.2.1 ⊔ p.1.2) - (p.2.1 ⊔ p.2.2))| := by
          congr 1; abel
      _ ≤ |(p.1.1 ⊔ p.1.2) - (p.2.1 ⊔ p.1.2)| + |(p.2.1 ⊔ p.1.2) - (p.2.1 ⊔ p.2.2)| :=
          abs_add_le _ _
      _ ≤ |p.1.1 - p.2.1| + |p.1.2 - p.2.2| := by
          refine add_le_add (abs_sup_sub_sup_le_abs _ _ _) ?_
          simpa only [sup_comm] using abs_sup_sub_sup_le_abs p.1.2 p.2.2 p.2.1
      _ ≤ |(|p.1.1 - p.2.1| + |p.1.2 - p.2.2|)| := le_abs_self _
  exact hVU (hVs hsum hle)

/-- In a locally solid uniform additive group, binary meet `⊓ : E × E → E` is uniformly
continuous. -/
theorem IsLocallySolid.uniformContinuous_inf :
    UniformContinuous (fun p : E × E ↦ p.1 ⊓ p.2) := by
  have heq : (fun p : E × E ↦ p.1 ⊓ p.2) = fun p : E × E ↦ -((-p.1) ⊔ (-p.2)) := by
    ext p
    rw [← neg_inf, neg_neg]
  rw [heq]
  exact uniformContinuous_neg.comp <|
    IsLocallySolid.uniformContinuous_sup.comp
      ((uniformContinuous_neg.comp uniformContinuous_fst).prodMk
        (uniformContinuous_neg.comp uniformContinuous_snd))

/-- In a locally solid uniform additive group, modulus `|·| : E → E` is uniformly continuous. -/
theorem IsLocallySolid.uniformContinuous_abs : UniformContinuous (abs : E → E) := by
  have heq : (abs : E → E) = fun x ↦ x ⊔ (-x) := funext fun _ ↦ rfl
  rw [heq]
  exact IsLocallySolid.uniformContinuous_sup.comp
    (uniformContinuous_id.prodMk uniformContinuous_neg)

/-- In a locally solid uniform additive group, `posPart` is uniformly continuous. -/
theorem IsLocallySolid.uniformContinuous_posPart :
    UniformContinuous (posPart : E → E) := by
  have heq : (posPart : E → E) = fun x ↦ x ⊔ 0 := funext fun _ ↦ rfl
  rw [heq]
  exact IsLocallySolid.uniformContinuous_sup.comp
    (uniformContinuous_id.prodMk uniformContinuous_const)

/-- In a locally solid uniform additive group, `negPart` is uniformly continuous. -/
theorem IsLocallySolid.uniformContinuous_negPart :
    UniformContinuous (negPart : E → E) := by
  have heq : (negPart : E → E) = fun x ↦ (-x) ⊔ 0 := funext fun _ ↦ rfl
  rw [heq]
  exact IsLocallySolid.uniformContinuous_sup.comp
    (uniformContinuous_neg.prodMk uniformContinuous_const)

end UniformContinuity

section TopologicalLatticeConsequences

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [IsLocallySolid E]

/-- In a locally solid topological vector lattice, binary join is jointly continuous. -/
theorem IsLocallySolid.continuousSup : ContinuousSup E := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact ⟨IsLocallySolid.uniformContinuous_sup.continuous⟩

/-- In a locally solid topological vector lattice, binary meet is jointly continuous. -/
theorem IsLocallySolid.continuousInf : ContinuousInf E := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact ⟨IsLocallySolid.uniformContinuous_inf.continuous⟩

/-- Every locally solid topological vector lattice is a topological lattice. -/
theorem IsLocallySolid.toTopologicalLattice : TopologicalLattice E :=
  let _ : ContinuousSup E := IsLocallySolid.continuousSup
  let _ : ContinuousInf E := IsLocallySolid.continuousInf
  TopologicalLattice.mk

/-- Modulus `|·|` is continuous in any locally solid topological vector lattice. -/
theorem IsLocallySolid.continuous_abs : Continuous (abs : E → E) := by
  let _ : TopologicalLattice E := IsLocallySolid.toTopologicalLattice
  exact continuous_id.sup continuous_neg

/-- Positive part `x ↦ x⁺` is continuous in any locally solid topological vector lattice. -/
theorem IsLocallySolid.continuous_posPart : Continuous (posPart : E → E) := by
  let _ : TopologicalLattice E := IsLocallySolid.toTopologicalLattice
  exact continuous_id.sup continuous_const

/-- Negative part `x ↦ x⁻` is continuous in any locally solid topological vector lattice. -/
theorem IsLocallySolid.continuous_negPart : Continuous (negPart : E → E) := by
  let _ : TopologicalLattice E := IsLocallySolid.toTopologicalLattice
  exact continuous_neg.sup continuous_const

/-- The topological closure of any solid subset in a locally solid topological vector lattice is
solid. -/
theorem IsLocallySolid.isSolid_closure {s : Set E}
    (hs : LatticeOrderedAddCommGroup.IsSolid s) :
    LatticeOrderedAddCommGroup.IsSolid (closure s) := by
  let _ : TopologicalLattice E := IsLocallySolid.toTopologicalLattice
  intro y hy x hxy
  let φ : E → E := fun z ↦ (x ⊓ |z|) ⊔ -|z|
  have hcont : Continuous φ :=
    (continuous_const.inf IsLocallySolid.continuous_abs).sup
      IsLocallySolid.continuous_abs.neg
  have hφy : φ y = x := by
    dsimp [φ]
    rw [inf_eq_left.mpr ((le_abs_self x).trans hxy),
      sup_eq_left.mpr (neg_le.mp ((neg_le_abs x).trans hxy))]
  have hmaps : MapsTo φ s s := fun w hw ↦ hs hw <| by
    dsimp [φ]
    refine sup_le
      (sup_le inf_le_right ((neg_nonpos.mpr (abs_nonneg w)).trans (abs_nonneg w))) ?_
    rw [neg_sup, neg_neg]
    exact inf_le_right
  exact hφy ▸ hmaps.closure hcont hy

/-- Every neighborhood of `0` in a locally solid topological vector lattice contains a closed solid
neighborhood of `0`. -/
theorem IsLocallySolid.exists_isClosed_isSolid_nhds_zero {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ V ∈ 𝓝 (0 : E), IsClosed V ∧ LatticeOrderedAddCommGroup.IsSolid V ∧ V ⊆ U := by
  obtain ⟨W, ⟨hW_nhds, hW_closed⟩, hWU⟩ := (closed_nhds_basis (0 : E)).mem_iff.mp hU
  obtain ⟨V, hV_nhds, hV_solid, hVW⟩ := IsLocallySolid.exists_isSolid_nhds_zero hW_nhds
  refine ⟨closure V, Filter.mem_of_superset hV_nhds subset_closure, isClosed_closure,
    IsLocallySolid.isSolid_closure hV_solid, ?_⟩
  exact (closure_minimal hVW hW_closed).trans hWU

/-- In a Hausdorff locally solid topological vector lattice, the positive cone `{x : E | 0 ≤ x}`
is closed. -/
theorem IsLocallySolid.isClosed_nonneg [T2Space E] : IsClosed {x : E | 0 ≤ x} := by
  have heq : {x : E | 0 ≤ x} = negPart ⁻¹' {0} := by
    ext x
    simp [negPart_eq_zero]
  rw [heq]
  exact isClosed_singleton.preimage IsLocallySolid.continuous_negPart

/-- Every Hausdorff locally solid topological vector lattice has an order-closed topology. -/
theorem IsLocallySolid.orderClosedTopology [T2Space E] : OrderClosedTopology E :=
  ⟨isClosed_le_of_isClosed_nonneg IsLocallySolid.isClosed_nonneg⟩

/-- Every Hausdorff locally solid real topological vector lattice is Archimedean. -/
theorem IsLocallySolid.isArchimedeanLatticeGroup [Module ℝ E] [PosSMulMono ℝ E]
    [ContinuousSMul ℝ E] [T2Space E] : IsArchimedeanLatticeGroup E := by
  refine isArchimedeanLatticeGroup_iff.mpr fun {x y} hx hy hbound ↦ ?_
  have hmem : ∀ n : ℕ, 0 < n → ((n : ℝ)⁻¹ • y - x) ∈ {z : E | 0 ≤ z} := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnx : (n : ℝ) • x ≤ y := by simpa [Nat.cast_smul_eq_nsmul] using hbound n
    have hle : x ≤ (n : ℝ)⁻¹ • y := (le_inv_smul_iff_of_pos hn_pos).mpr hnx
    exact sub_nonneg.mpr hle
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • y - x) atTop (𝓝 (-x)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsmul : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • y) atTop (𝓝 ((0 : ℝ) • y)) :=
      h0.smul_const y
    simpa [zero_smul] using hsmul.sub tendsto_const_nhds
  have hneg : -x ∈ {z : E | 0 ≤ z} :=
    IsLocallySolid.isClosed_nonneg.mem_of_tendsto hlim
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hmem n hn⟩)
  exact le_antisymm (neg_nonneg.mp hneg) hx

end TopologicalLatticeConsequences

/-! ### Constructions and Permanence of Locally Solid Topologies -/

section Constructions

/-- Every normed lattice with a solid norm (`HasSolidNorm`) is locally solid. -/
theorem IsLocallySolid.of_hasSolidNorm (E : Type*) [NormedAddCommGroup E] [Lattice E]
    [HasSolidNorm E] : IsLocallySolid E where
  exists_isSolid_nhds_zero U hU := by
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨Metric.ball (0 : E) r, Metric.ball_mem_nhds 0 hr,
      LatticeOrderedAddCommGroup.isSolid_ball r, hrU⟩

/-- A locally convex space whose topology is generated by a family of solid seminorms is locally
solid. -/
theorem SeminormFamily.isLocallySolid {E ι : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    [TopologicalSpace E] {p : SeminormFamily ℝ E ι} (hp : WithSeminorms p)
    (hsolid : ∀ i, Seminorm.IsSolid (p i)) : IsLocallySolid E where
  exists_isSolid_nhds_zero U hU := by
    obtain ⟨⟨s, r⟩, hr, hsrU⟩ := hp.hasBasis_zero_ball.mem_iff.mp hU
    refine ⟨(s.sup p).ball 0 r, hp.hasBasis_zero_ball.mem_of_mem hr, ?_, hsrU⟩
    exact (Seminorm.IsSolid.finset_sup s fun i _ ↦ hsolid i).isSolid_ball r

/-- The topology generated by a seminorm family is Hausdorff (`T2Space`) if and only if the family
separates nonzero points. -/
theorem WithSeminorms.t2Space_iff_separating {𝕜 E ι : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) :
    T2Space E ↔ ∀ x : E, x ≠ 0 → ∃ i, p i x ≠ 0 := by
  have := hp.isTopologicalAddGroup
  constructor
  · intro _ x hx
    exact (hp.separating_iff_T1).mpr inferInstance x hx
  · intro hsep
    have : T1Space E := (hp.separating_iff_T1).mp hsep
    let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
    exact inferInstance

/-- Binary products of locally solid vector lattices are locally solid. -/
instance IsLocallySolid.prod {E F : Type*} [AddCommGroup E] [Lattice E] [TopologicalSpace E]
    [AddCommGroup F] [Lattice F] [TopologicalSpace F]
    [hE : IsLocallySolid E] [hF : IsLocallySolid F] :
    IsLocallySolid (E × F) where
  exists_isSolid_nhds_zero U hU := by
    change U ∈ 𝓝 ((0 : E), (0 : F)) at hU
    rw [nhds_prod_eq] at hU
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.mem_prod_iff.mp hU
    obtain ⟨V₁, hV₁, hV₁s, hV₁U₁⟩ := hE.exists_isSolid_nhds_zero hU₁
    obtain ⟨V₂, hV₂, hV₂s, hV₂U₂⟩ := hF.exists_isSolid_nhds_zero hU₂
    refine ⟨V₁ ×ˢ V₂, ?_, ?_, (Set.prod_mono hV₁U₁ hV₂U₂).trans hU₁₂⟩
    · change V₁ ×ˢ V₂ ∈ 𝓝 ((0 : E), (0 : F))
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod hV₁ hV₂
    intro x hx y hyx
    exact ⟨hV₁s hx.1 hyx.1, hV₂s hx.2 hyx.2⟩

/-- Arbitrary `Pi` products of locally solid vector lattices are locally solid. -/
instance IsLocallySolid.pi {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Lattice (E i)] [∀ i, TopologicalSpace (E i)]
    [hE : ∀ i, IsLocallySolid (E i)] :
    IsLocallySolid (∀ i, E i) where
  exists_isSolid_nhds_zero U hU := by
    rw [nhds_pi] at hU
    obtain ⟨I, t, ht, htU⟩ := Filter.mem_pi'.mp hU
    have hchoose : ∀ i : ι, ∃ V : Set (E i), V ∈ 𝓝 (0 : E i) ∧
        LatticeOrderedAddCommGroup.IsSolid V ∧ V ⊆ t i := fun i ↦
      (hE i).exists_isSolid_nhds_zero (ht i)
    choose V hV_nhds hV_solid hVt using hchoose
    refine ⟨Set.pi (↑I) V, ?_, ?_, (Set.pi_mono fun i _ ↦ hVt i).trans htU⟩
    · rw [nhds_pi]
      exact Filter.mem_pi'.mpr ⟨I, V, hV_nhds, Subset.rfl⟩
    · intro x hx y hyx i hi
      exact hV_solid i (hx i hi) (hyx i)

/-- Pulling back a locally solid topology along a vector lattice homomorphism yields a locally
solid topology. -/
theorem IsLocallySolid.of_isInducing_latticeHom {E F : Type*}
    [AddCommGroup E] [Lattice E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] [TopologicalSpace F]
    [hF : IsLocallySolid F] {J : E →ₗ[ℝ] F} (hJ : VectorLattice.IsLatticeHom J)
    (hind : Topology.IsInducing J) : IsLocallySolid E where
  exists_isSolid_nhds_zero U hU := by
    have hnhds : 𝓝 (0 : E) = Filter.comap J (𝓝 (0 : F)) := by
      simpa only [map_zero] using hind.nhds_eq_comap 0
    rw [hnhds, Filter.mem_comap] at hU
    obtain ⟨W, hW, hWU⟩ := hU
    obtain ⟨V, hV, hVs, hVW⟩ := hF.exists_isSolid_nhds_zero hW
    refine ⟨J ⁻¹' V, hnhds ▸ Filter.mem_comap.mpr ⟨V, hV, Subset.rfl⟩, ?_,
      (Set.preimage_mono hVW).trans hWU⟩
    intro x hx y hyx
    change J y ∈ V
    refine hVs hx ?_
    rw [← hJ.map_abs y, ← hJ.map_abs x]
    exact hJ.monotone hyx

/-- Any vector sublattice of a locally solid vector lattice is locally solid in the subspace
topology. -/
instance IsLocallySolid.subtype_of_isVectorSublattice {E : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [TopologicalSpace E] [IsLocallySolid E] (L : Submodule ℝ E)
    [VectorLattice.IsVectorSublattice L] : IsLocallySolid L :=
  IsLocallySolid.of_isInducing_latticeHom (J := L.subtype)
    (fun _ _ ↦ rfl) Topology.IsInducing.subtypeVal

/-- Any `C₀(X, E)` with a solid norm on `E` is a locally solid topological vector lattice. -/
instance ZeroAtInftyContinuousMap.instIsLocallySolid {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] :
    IsLocallySolid C₀(X, E) :=
  IsLocallySolid.of_hasSolidNorm C₀(X, E)

/-- The space `ConvergentSeq ℝ` (`c`) equipped with the supremum norm is locally solid. -/
instance SequenceSpace.ConvergentSeq.instIsLocallySolid :
    IsLocallySolid (SequenceSpace.ConvergentSeq ℝ) :=
  IsLocallySolid.of_hasSolidNorm (SequenceSpace.ConvergentSeq ℝ)

end Constructions

/-! ### Lebesgue, Pre-Lebesgue, (B, i), (A, 0), and Generalized (A, 0) Properties -/

section ConvergenceProperties

section TopCauchy

variable {E : Type*}

/-- A sequence `x : ℕ → E` in a topological additive group is *topologically Cauchy* if for every
neighborhood `U` of `0`, `x m - x n ∈ U` for all sufficiently large `m, n`. -/
@[expose] def IsTopCauchySeq [AddGroup E] [TopologicalSpace E] (x : ℕ → E) : Prop :=
  ∀ ⦃U : Set E⦄, U ∈ 𝓝 (0 : E) → ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → N ≤ n → x m - x n ∈ U

theorem isTopCauchySeq_def [AddGroup E] [TopologicalSpace E] (x : ℕ → E) :
    IsTopCauchySeq x =
      ∀ ⦃U : Set E⦄, U ∈ 𝓝 (0 : E) → ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → N ≤ n → x m - x n ∈ U := rfl

@[grind =]
theorem isTopCauchySeq_iff [AddGroup E] [TopologicalSpace E] {x : ℕ → E} :
    IsTopCauchySeq x ↔
      ∀ ⦃U : Set E⦄, U ∈ 𝓝 (0 : E) → ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → N ≤ n → x m - x n ∈ U :=
  Iff.rfl

/-- A net `x : Γ → E` indexed by a preorder `Γ` in a topological additive group is *topologically
Cauchy* if for every neighborhood `U` of `0`, there exists `α₀ : Γ` such that `x α - x β ∈ U` for
all `α, β ≥ α₀`. -/
@[expose] def IsTopCauchyNet [AddGroup E] [TopologicalSpace E] {Γ : Type*} [Preorder Γ]
    (x : Γ → E) : Prop :=
  ∀ ⦃U : Set E⦄, U ∈ 𝓝 (0 : E) → ∃ α₀ : Γ, ∀ ⦃α β : Γ⦄, α₀ ≤ α → α₀ ≤ β → x α - x β ∈ U

theorem isTopCauchyNet_def [AddGroup E] [TopologicalSpace E] {Γ : Type*} [Preorder Γ]
    (x : Γ → E) :
    IsTopCauchyNet x =
      ∀ ⦃U : Set E⦄, U ∈ 𝓝 (0 : E) → ∃ α₀ : Γ, ∀ ⦃α β : Γ⦄, α₀ ≤ α → α₀ ≤ β → x α - x β ∈ U :=
  rfl

@[grind =]
theorem isTopCauchyNet_iff [AddGroup E] [TopologicalSpace E] {Γ : Type*} [Preorder Γ]
    {x : Γ → E} :
    IsTopCauchyNet x ↔
      ∀ ⦃U : Set E⦄, U ∈ 𝓝 (0 : E) → ∃ α₀ : Γ, ∀ ⦃α β : Γ⦄, α₀ ≤ α → α₀ ≤ β → x α - x β ∈ U :=
  Iff.rfl

/-- A convergent sequence in a topological additive group is topologically Cauchy. -/
theorem isTopCauchySeq_of_tendsto [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {x : ℕ → E} {a : E} (hx : Tendsto x atTop (𝓝 a)) : IsTopCauchySeq x := by
  intro U hU
  obtain ⟨V, hV, hVsum⟩ := exists_nhds_zero_half hU
  have h1 : ∀ᶠ m in atTop, x m - a ∈ V :=
    (hx.sub tendsto_const_nhds).eventually_mem (by rwa [sub_self])
  have h2 : ∀ᶠ n in atTop, a - x n ∈ V :=
    (tendsto_const_nhds.sub hx).eventually_mem (by rwa [sub_self])
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1.and h2)
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  rw [← sub_add_sub_cancel (x m) a (x n)]
  exact hVsum _ (hN m hm).1 _ (hN n hn).2

/-- A convergent net in a topological additive group is topologically Cauchy. -/
theorem isTopCauchyNet_of_tendsto [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {Γ : Type*} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] {x : Γ → E} {a : E}
    (hx : Tendsto x atTop (𝓝 a)) : IsTopCauchyNet x := by
  intro U hU
  obtain ⟨V, hV, hVsum⟩ := exists_nhds_zero_half hU
  have h1 : ∀ᶠ α in atTop, x α - a ∈ V :=
    (hx.sub tendsto_const_nhds).eventually_mem (by rwa [sub_self])
  have h2 : ∀ᶠ β in atTop, a - x β ∈ V :=
    (tendsto_const_nhds.sub hx).eventually_mem (by rwa [sub_self])
  obtain ⟨α₀, hα₀⟩ := Filter.eventually_atTop.mp (h1.and h2)
  refine ⟨α₀, fun α β hα hβ ↦ ?_⟩
  rw [← sub_add_sub_cancel (x α) a (x β)]
  exact hVsum _ (hα₀ α hα).1 _ (hα₀ β hβ).2

/-- In a uniform additive group, `IsTopCauchySeq x` coincides with `CauchySeq x`. -/
theorem isTopCauchySeq_iff_cauchySeq [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    {x : ℕ → E} : IsTopCauchySeq x ↔ CauchySeq x := by
  rw [cauchySeq_iff]
  constructor
  · intro hx U hU
    rw [uniformity_eq_comap_nhds_zero_swapped, Filter.mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨N, hN⟩ := hx hV
    exact ⟨N, fun m hm n hn ↦ hVU (hN hm hn)⟩
  · intro hx U hU
    have hU' : {p : E × E | p.1 - p.2 ∈ U} ∈ 𝓤 E := by
      rw [uniformity_eq_comap_nhds_zero_swapped]
      exact Filter.mem_comap.mpr ⟨U, hU, Subset.rfl⟩
    obtain ⟨N, hN⟩ := hx _ hU'
    exact ⟨N, fun m n hm hn ↦ hN m hm n hn⟩

/-- In a uniform additive group, `IsTopCauchyNet x` coincides with `Cauchy (Filter.map x atTop)`.
-/
theorem isTopCauchyNet_iff_cauchy [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    {Γ : Type*} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] {x : Γ → E} :
    IsTopCauchyNet x ↔ Cauchy (Filter.map x atTop) := by
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto, Filter.tendsto_def]
  constructor
  · intro hx
    refine ⟨Filter.atTop_neBot, fun U hU ↦ ?_⟩
    obtain ⟨α₀, hα₀⟩ := hx hU
    rw [Filter.mem_prod_iff]
    exact ⟨Set.Ici α₀, Filter.Ici_mem_atTop α₀, Set.Ici α₀, Filter.Ici_mem_atTop α₀,
      fun q hq ↦ hα₀ hq.1 hq.2⟩
  · rintro ⟨_, hT⟩ U hU
    have hmem := hT U hU
    rw [Filter.mem_prod_iff] at hmem
    obtain ⟨s₁, hs₁, s₂, hs₂, hs⟩ := hmem
    obtain ⟨α₁, hα₁⟩ := Filter.mem_atTop_sets.mp hs₁
    obtain ⟨α₂, hα₂⟩ := Filter.mem_atTop_sets.mp hs₂
    obtain ⟨α₀, h₁, h₂⟩ := exists_ge_ge α₁ α₂
    exact ⟨α₀, fun α β hα hβ ↦ hs (Set.mk_mem_prod (hα₁ α (h₁.trans hα))
      (hα₂ β (h₂.trans hβ)))⟩

end TopCauchy

section Definitions

/-- A locally solid vector lattice `E` has the *$\sigma$-Lebesgue property* if every nonnegative
sequence decreasing to `0` (`x_n ↓ 0`) converges to `0` topologically. -/
@[expose] def IsSigmaLebesgue (E : Type*) [AddCommGroup E] [Lattice E]
    [TopologicalSpace E] : Prop :=
  ∀ ⦃x : ℕ → E⦄, (∀ n, 0 ≤ x n) → VectorLattice.TendstoDown x 0 → Tendsto x atTop (𝓝 0)

theorem isSigmaLebesgue_def (E : Type*) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    IsSigmaLebesgue E =
      ∀ ⦃x : ℕ → E⦄, (∀ n, 0 ≤ x n) → VectorLattice.TendstoDown x 0 → Tendsto x atTop (𝓝 0) :=
  rfl

@[grind =]
theorem isSigmaLebesgue_iff (E : Type*) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    IsSigmaLebesgue E ↔
      ∀ ⦃x : ℕ → E⦄, (∀ n, 0 ≤ x n) → VectorLattice.TendstoDown x 0 → Tendsto x atTop (𝓝 0) :=
  Iff.rfl

/-- A locally solid vector lattice `E` has the *Lebesgue property* if every nonnegative net
decreasing to `0` (`x_α ↓ 0`) converges to `0` topologically. -/
@[expose] def IsLebesgue (E : Type u) [AddCommGroup E] [Lattice E] [TopologicalSpace E] : Prop :=
  ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] ⦃x : Γ → E⦄,
    (∀ α, 0 ≤ x α) → VectorLattice.TendstoDown x 0 → Tendsto x atTop (𝓝 0)

theorem isLebesgue_def (E : Type u) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    IsLebesgue E =
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] ⦃x : Γ → E⦄,
        (∀ α, 0 ≤ x α) → VectorLattice.TendstoDown x 0 → Tendsto x atTop (𝓝 0) := rfl

@[grind =]
theorem isLebesgue_iff (E : Type u) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    IsLebesgue E ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] ⦃x : Γ → E⦄,
        (∀ α, 0 ≤ x α) → VectorLattice.TendstoDown x 0 → Tendsto x atTop (𝓝 0) := Iff.rfl

/-- A locally solid vector lattice `E` is *pre-Lebesgue* if every order-bounded increasing sequence
in `E_+` is topologically Cauchy. -/
@[expose] def IsPreLebesgue (E : Type*) [AddCommGroup E] [Lattice E]
    [TopologicalSpace E] : Prop :=
  ∀ ⦃x : ℕ → E⦄ ⦃u : E⦄, (∀ n, 0 ≤ x n) → Monotone x → (∀ n, x n ≤ u) → IsTopCauchySeq x

theorem isPreLebesgue_def (E : Type*) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    IsPreLebesgue E =
      ∀ ⦃x : ℕ → E⦄ ⦃u : E⦄, (∀ n, 0 ≤ x n) → Monotone x → (∀ n, x n ≤ u) → IsTopCauchySeq x :=
  rfl

@[grind =]
theorem isPreLebesgue_iff (E : Type*) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    IsPreLebesgue E ↔
      ∀ ⦃x : ℕ → E⦄ ⦃u : E⦄, (∀ n, 0 ≤ x n) → Monotone x → (∀ n, x n ≤ u) → IsTopCauchySeq x :=
  Iff.rfl

/-- A locally solid real vector lattice `E` satisfies *property `(B, i)`* if every topologically
bounded (von Neumann bounded) increasing sequence in `E_+` is topologically Cauchy. -/
@[expose] def HasPropertyBi (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    [TopologicalSpace E] : Prop :=
  ∀ ⦃x : ℕ → E⦄, (∀ n, 0 ≤ x n) → Bornology.IsVonNBounded ℝ (Set.range x) → Monotone x →
    IsTopCauchySeq x

theorem hasPropertyBi_def (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    [TopologicalSpace E] :
    HasPropertyBi E =
      ∀ ⦃x : ℕ → E⦄, (∀ n, 0 ≤ x n) → Bornology.IsVonNBounded ℝ (Set.range x) → Monotone x →
        IsTopCauchySeq x := rfl

@[grind =]
theorem hasPropertyBi_iff (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    [TopologicalSpace E] :
    HasPropertyBi E ↔
      ∀ ⦃x : ℕ → E⦄, (∀ n, 0 ≤ x n) → Bornology.IsVonNBounded ℝ (Set.range x) → Monotone x →
        IsTopCauchySeq x := Iff.rfl

/-- A locally solid vector lattice `E` satisfies *property `(A, 0)`* if every topologically Cauchy
sequence in `E_+` decreasing to `0` (`x_n ↓ 0`) converges to `0` topologically. -/
@[expose] def HasPropertyA0 (E : Type*) [AddCommGroup E] [Lattice E]
    [TopologicalSpace E] : Prop :=
  ∀ ⦃x : ℕ → E⦄, (∀ n, 0 ≤ x n) → IsTopCauchySeq x → VectorLattice.TendstoDown x 0 →
    Tendsto x atTop (𝓝 0)

theorem hasPropertyA0_def (E : Type*) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    HasPropertyA0 E =
      ∀ ⦃x : ℕ → E⦄, (∀ n, 0 ≤ x n) → IsTopCauchySeq x → VectorLattice.TendstoDown x 0 →
        Tendsto x atTop (𝓝 0) := rfl

@[grind =]
theorem hasPropertyA0_iff (E : Type*) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    HasPropertyA0 E ↔
      ∀ ⦃x : ℕ → E⦄, (∀ n, 0 ≤ x n) → IsTopCauchySeq x → VectorLattice.TendstoDown x 0 →
        Tendsto x atTop (𝓝 0) := Iff.rfl

/-- A locally solid vector lattice `E` satisfies the *generalized `(A, 0)` property* if every
topologically Cauchy net in `E_+` decreasing to `0` (`x_α ↓ 0`) converges to `0` topologically. -/
@[expose] def HasGeneralizedA0 (E : Type u) [AddCommGroup E] [Lattice E]
    [TopologicalSpace E] : Prop :=
  ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] ⦃x : Γ → E⦄,
    (∀ α, 0 ≤ x α) → IsTopCauchyNet x → VectorLattice.TendstoDown x 0 → Tendsto x atTop (𝓝 0)

theorem hasGeneralizedA0_def (E : Type u) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    HasGeneralizedA0 E =
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] ⦃x : Γ → E⦄,
        (∀ α, 0 ≤ x α) → IsTopCauchyNet x → VectorLattice.TendstoDown x 0 →
          Tendsto x atTop (𝓝 0) := rfl

@[grind =]
theorem hasGeneralizedA0_iff (E : Type u) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    HasGeneralizedA0 E ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] ⦃x : Γ → E⦄,
        (∀ α, 0 ≤ x α) → IsTopCauchyNet x → VectorLattice.TendstoDown x 0 →
          Tendsto x atTop (𝓝 0) := Iff.rfl

end Definitions

section UniverseLiftAndSets

/-- Set characterization of `IsLebesgue E`: every nonempty downward-directed subset `S ⊆ E_+` with
`IsGLB S 0` converges to `0` along its downward filter. -/
theorem isLebesgue_iff_set (E : Type u) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    IsLebesgue E ↔
      ∀ ⦃S : Set E⦄, S.Nonempty → (∀ s ∈ S, 0 ≤ s) → DirectedOn (· ≥ ·) S → IsGLB S 0 →
        ∀ U ∈ 𝓝 (0 : E), ∃ s ∈ S, ∀ t ∈ S, t ≤ s → t ∈ U := by
  constructor
  · intro hL S hSne hS0 hSdir hSglb U hU
    let Γ : Type u := (↥S)ᵒᵈ
    have hne : Nonempty Γ := ⟨OrderDual.toDual ⟨hSne.some, hSne.some_mem⟩⟩
    have hdir : IsDirectedOrder Γ := ⟨fun a b ↦ by
      obtain ⟨c, hc, hac, hbc⟩ :=
          hSdir _ (OrderDual.ofDual a).property _ (OrderDual.ofDual b).property
      exact ⟨OrderDual.toDual ⟨c, hc⟩, hac, hbc⟩⟩
    let x : Γ → E := fun α ↦ (OrderDual.ofDual α).val
    have hrange : Set.range x = S := by
      ext y
      exact ⟨fun ⟨α, hα⟩ ↦ hα ▸ (OrderDual.ofDual α).property,
        fun hy ↦ ⟨OrderDual.toDual ⟨y, hy⟩, rfl⟩⟩
    have htd : VectorLattice.TendstoDown x 0 := ⟨fun _ _ h ↦ h, hrange ▸ hSglb⟩
    have hconv := hL (fun α ↦ hS0 _ (OrderDual.ofDual α).property) htd
    obtain ⟨α₀, hα₀⟩ := Filter.eventually_atTop.mp (hconv.eventually_mem hU)
    refine ⟨x α₀, (OrderDual.ofDual α₀).property, fun t ht hle ↦ ?_⟩
    exact hα₀ (OrderDual.toDual ⟨t, ht⟩) hle
  · intro hset Γ _ _ _ x hx0 htd
    rw [Filter.tendsto_iff_eventually]
    intro p hp
    rw [Filter.eventually_atTop]
    let S := Set.range x
    have hSne : S.Nonempty := Set.range_nonempty x
    have hS0 : ∀ s ∈ S, 0 ≤ s := by rintro _ ⟨α, rfl⟩; exact hx0 α
    have hSdir : DirectedOn (· ≥ ·) S := by
      rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩
      obtain ⟨α₃, h₁, h₂⟩ := exists_ge_ge α₁ α₂
      exact ⟨x α₃, ⟨α₃, rfl⟩, htd.1 h₁, htd.1 h₂⟩
    obtain ⟨_, ⟨α₀, rfl⟩, hU⟩ := hset hSne hS0 hSdir htd.2 {y : E | p y} hp
    exact ⟨α₀, fun α hα ↦ hU (x α) ⟨α, rfl⟩ (htd.1 hα)⟩

/-- Universe-polymorphic lift of `IsLebesgue`: any nonnegative net `x : Γ → E` in any universe `w`
decreasing to `0` converges to `0` topologically. -/
theorem IsLebesgue.tendsto.{u', w} {E : Type u'} [AddCommGroup E] [Lattice E] [TopologicalSpace E]
    (hL : IsLebesgue E) {Γ : Type w} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    {x : Γ → E} (htd : VectorLattice.TendstoDown x 0) : Tendsto x atTop (𝓝 0) := by
  rw [Filter.tendsto_iff_eventually]
  intro p hp
  rw [Filter.eventually_atTop]
  let S := Set.range x
  have hSne : S.Nonempty := Set.range_nonempty x
  have hS0 : ∀ s ∈ S, 0 ≤ s := by rintro _ ⟨α, rfl⟩; exact htd.nonneg α
  have hSdir : DirectedOn (· ≥ ·) S := by
    rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩
    obtain ⟨α₃, h₁, h₂⟩ := exists_ge_ge α₁ α₂
    exact ⟨x α₃, ⟨α₃, rfl⟩, htd.1 h₁, htd.1 h₂⟩
  obtain ⟨_, ⟨α₀, rfl⟩, hU⟩ :=
    (isLebesgue_iff_set E).mp hL hSne hS0 hSdir htd.2 {y : E | p y} hp
  exact ⟨α₀, fun α hα ↦ hU (x α) ⟨α, rfl⟩ (htd.1 hα)⟩

/-- Universe-polymorphic lift of `HasGeneralizedA0`: in a locally solid space, every topologically
Cauchy net `x : Γ → E` in any universe `w` decreasing to `0` converges to `0` topologically. -/
theorem HasGeneralizedA0.tendsto.{u', w} {E : Type u'} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [TopologicalSpace E] [hLS : IsLocallySolid E]
    (hA : HasGeneralizedA0 E) {Γ : Type w} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    {x : Γ → E} (hcauchy : IsTopCauchyNet x) (htd : VectorLattice.TendstoDown x 0) :
    Tendsto x atTop (𝓝 0) := by
  let S := Set.range x
  let Λ : Type u' := (↥S)ᵒᵈ
  have hne : Nonempty Λ := ⟨OrderDual.toDual ⟨x (Classical.arbitrary Γ), ⟨_, rfl⟩⟩⟩
  have hdir : IsDirectedOrder Λ := ⟨fun a b ↦ by
    obtain ⟨α₁, hα₁⟩ := (OrderDual.ofDual a).property
    obtain ⟨α₂, hα₂⟩ := (OrderDual.ofDual b).property
    obtain ⟨α₃, h₁, h₂⟩ := exists_ge_ge α₁ α₂
    refine ⟨OrderDual.toDual ⟨x α₃, ⟨α₃, rfl⟩⟩, ?_, ?_⟩
    · change x α₃ ≤ (OrderDual.ofDual a).val
      rw [← hα₁]
      exact htd.1 h₁
    · change x α₃ ≤ (OrderDual.ofDual b).val
      rw [← hα₂]
      exact htd.1 h₂⟩
  let y : Λ → E := fun β ↦ (OrderDual.ofDual β).val
  have hrange : Set.range y = S := by
    ext z
    exact ⟨fun ⟨β, hβ⟩ ↦ hβ ▸ (OrderDual.ofDual β).property,
      fun hz ↦ ⟨OrderDual.toDual ⟨z, hz⟩, rfl⟩⟩
  have hy_nonneg : ∀ β : Λ, 0 ≤ y β := fun β ↦ by
    obtain ⟨α, hα⟩ := (OrderDual.ofDual β).property
    change 0 ≤ (OrderDual.ofDual β).val
    rw [← hα]
    exact htd.nonneg α
  have hy_td : VectorLattice.TendstoDown y 0 := ⟨fun _ _ h ↦ h, hrange ▸ htd.2⟩
  have hy_cauchy : IsTopCauchyNet y := by
    intro U hU
    obtain ⟨V, hV, hVs, hVU⟩ := hLS.exists_isSolid_nhds_zero hU
    obtain ⟨α₀, hα₀⟩ := hcauchy hV
    refine ⟨OrderDual.toDual ⟨x α₀, ⟨α₀, rfl⟩⟩, fun β₁ β₂ hβ₁ hβ₂ ↦ ?_⟩
    obtain ⟨α₁, hα₁⟩ := (OrderDual.ofDual β₁).property
    obtain ⟨α₂, hα₂⟩ := (OrderDual.ofDual β₂).property
    obtain ⟨γ₀, hγ₀, hγ₁⟩ := exists_ge_ge α₀ α₁
    obtain ⟨γ, hγ, hγ₂⟩ := exists_ge_ge γ₀ α₂
    have h1 : y β₁ ≤ x α₀ := hβ₁
    have h2 : y β₂ ≤ x α₀ := hβ₂
    have hlow1 : x γ ≤ y β₁ := by
      change x γ ≤ (OrderDual.ofDual β₁).val
      rw [← hα₁]
      exact htd.1 (hγ₁.trans hγ)
    have hlow2 : x γ ≤ y β₂ := by
      change x γ ≤ (OrderDual.ofDual β₂).val
      rw [← hα₂]
      exact htd.1 hγ₂
    have hle : |y β₁ - y β₂| ≤ |x α₀ - x γ| := by
      have hsub1 : y β₁ - y β₂ ≤ x α₀ - x γ := sub_le_sub h1 hlow2
      have hsub2 : -(y β₁ - y β₂) ≤ x α₀ - x γ := by
        rw [neg_sub]
        exact sub_le_sub h2 hlow1
      have h0 : 0 ≤ x α₀ - x γ := sub_nonneg.mpr (htd.1 (hγ₀.trans hγ))
      rw [abs_of_nonneg h0]
      exact abs_le'.mpr ⟨hsub1, hsub2⟩
    exact hVU (hVs (hα₀ le_rfl (hγ₀.trans hγ)) hle)
  have hy_conv := hA hy_nonneg hy_cauchy hy_td
  rw [Filter.tendsto_iff_eventually]
  intro p hp
  rw [Filter.eventually_atTop]
  obtain ⟨β₀, hβ₀⟩ := Filter.eventually_atTop.mp (hy_conv.eventually_mem hp)
  obtain ⟨α₀, hα₀⟩ := (OrderDual.ofDual β₀).property
  refine ⟨α₀, fun α hα ↦ ?_⟩
  exact hβ₀ (OrderDual.toDual ⟨x α, ⟨α, rfl⟩⟩) (by
    change x α ≤ (OrderDual.ofDual β₀).val
    rw [← hα₀]
    exact htd.1 hα)

end UniverseLiftAndSets

section Implications

/-- In a locally solid real topological vector lattice, every set bounded in modulus by an element
`u ≥ 0` is von Neumann bounded. -/
theorem Bornology.IsVonNBounded.of_abs_le {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [hLS : IsLocallySolid E] {s : Set E} {u : E}
    (hbound : ∀ x ∈ s, |x| ≤ u) : Bornology.IsVonNBounded ℝ s := by
  intro U hU
  obtain ⟨V, hV, hVs, hVU⟩ := hLS.exists_isSolid_nhds_zero hU
  have hsmul : Tendsto (fun c : ℝ ↦ c • u) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun c : ℝ ↦ c • u) := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto (0 : ℝ)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hsmul.eventually_mem hV)
  change ∀ᶠ c : ℝ in cobounded ℝ, s ⊆ c • U
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (r⁻¹ + 1)] with c hc
  have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by positivity) hc
  have hinv_lt : dist (c⁻¹) 0 < r := by
    rw [dist_zero_right, norm_inv, Real.norm_eq_abs]
    rw [Real.norm_eq_abs] at hc
    exact inv_lt_of_inv_lt₀ hr (lt_of_lt_of_le (lt_add_one r⁻¹) hc)
  have hcuV : c⁻¹ • u ∈ V := hrV hinv_lt
  intro x hx
  have hinv_x : c⁻¹ • x ∈ V := by
    refine hVs hcuV ?_
    rw [VectorLattice.abs_smul, VectorLattice.abs_smul]
    have h0 : 0 ≤ u := (abs_nonneg x).trans (hbound x hx)
    rw [abs_of_nonneg h0]
    exact smul_le_smul_of_nonneg_left (hbound x hx) (abs_nonneg _)
  have hcne : c ≠ 0 := norm_pos_iff.mp hc_pos
  refine ⟨c⁻¹ • x, hVU hinv_x, ?_⟩
  simp [smul_smul, hcne]

/-- Every order interval `[a, b]` in a locally solid topological vector lattice is von Neumann
bounded. -/
theorem Bornology.isVonNBounded_Icc {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [IsLocallySolid E] (a b : E) :
    Bornology.IsVonNBounded ℝ (Set.Icc a b) :=
  Bornology.IsVonNBounded.of_abs_le (u := |a| ⊔ |b|) fun _ hx ↦
    abs_le'.mpr ⟨hx.2.trans ((le_abs_self b).trans le_sup_right),
      (neg_le_neg hx.1).trans ((neg_le_abs a).trans le_sup_left)⟩

/-- Property `(B, i)` implies the pre-Lebesgue property. -/
theorem HasPropertyBi.isPreLebesgue {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [IsLocallySolid E] (hBi : HasPropertyBi E) : IsPreLebesgue E := by
  intro x u hx0 hxmono hxu
  refine hBi hx0 (Bornology.IsVonNBounded.of_abs_le (u := |u|) ?_) hxmono
  rintro _ ⟨n, rfl⟩
  rw [abs_of_nonneg (hx0 n)]
  exact (hxu n).trans (le_abs_self u)

/-- Every Lebesgue locally solid vector lattice is pre-Lebesgue. -/
theorem IsLebesgue.isPreLebesgue {E : Type u} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [IsLocallySolid E] [T2Space E]
    (hL : IsLebesgue E) : IsPreLebesgue E := by
  have : IsArchimedeanLatticeGroup E := IsLocallySolid.isArchimedeanLatticeGroup
  intro x u hx0 hxmono hxu
  let D : Set E := {z : E | ∃ y : E, (∀ k : ℕ, x k ≤ y) ∧ ∃ n : ℕ, z = y - x n}
  have hDne : D.Nonempty := ⟨u - x 0, u, hxu, 0, rfl⟩
  have hD0 : ∀ d ∈ D, 0 ≤ d := by
    rintro _ ⟨y, hy, n, rfl⟩
    exact sub_nonneg.mpr (hy n)
  have hDdir : DirectedOn (· ≥ ·) D := by
    rintro _ ⟨y₁, hy₁, n₁, rfl⟩ _ ⟨y₂, hy₂, n₂, rfl⟩
    refine ⟨(y₁ ⊓ y₂) - x (max n₁ n₂), ⟨y₁ ⊓ y₂, fun k ↦ le_inf (hy₁ k) (hy₂ k),
      max n₁ n₂, rfl⟩, ?_, ?_⟩
    · exact sub_le_sub inf_le_left (hxmono (le_max_left n₁ n₂))
    · exact sub_le_sub inf_le_right (hxmono (le_max_right n₁ n₂))
  have hDglb : IsGLB D 0 := by
    refine ⟨fun d hd ↦ hD0 d hd, fun w hw ↦ ?_⟩
    have hwpos_ub : ∀ y : E, (∀ k : ℕ, x k ≤ y) → ∀ k : ℕ, x k ≤ y - w⁺ := fun y hy k ↦ by
      have hwk : w ≤ y - x k := hw ⟨y, hy, k, rfl⟩
      have h0k : 0 ≤ y - x k := sub_nonneg.mpr (hy k)
      have hwpos : w⁺ ≤ y - x k := sup_le hwk h0k
      exact le_sub_comm.mp hwpos
    have hstep : ∀ m : ℕ, ∀ k : ℕ, x k ≤ u - m • w⁺ := by
      intro m
      induction m with
      | zero => simpa using hxu
      | succ m ih =>
        intro k
        simpa [succ_nsmul, sub_sub] using hwpos_ub (u - m • w⁺) ih k
    have hnsmul : ∀ m : ℕ, m • w⁺ ≤ u := fun m ↦ by
      have h0u : 0 ≤ u - m • w⁺ := (hx0 0).trans (hstep m 0)
      simpa using sub_nonneg.mp h0u
    have hw0 : w⁺ = 0 :=
      IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (posPart_nonneg w)
        ((hx0 0).trans (hxu 0)) hnsmul
    exact (le_posPart w).trans_eq hw0
  intro U hU
  obtain ⟨V, hV, hVs, hVU⟩ := IsLocallySolid.exists_isSolid_nhds_zero hU
  obtain ⟨d₀, ⟨y₀, hy₀, n₀, rfl⟩, hd₀⟩ :=
    (isLebesgue_iff_set E).mp hL hDne hD0 hDdir hDglb V hV
  refine ⟨n₀, fun m n hm hn ↦ ?_⟩
  have hmem : y₀ - x n₀ ∈ D := ⟨y₀, hy₀, n₀, rfl⟩
  have hbound : |x m - x n| ≤ |y₀ - x n₀| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hy₀ n₀))]
    refine abs_le'.mpr ⟨?_, ?_⟩
    · calc x m - x n ≤ y₀ - x n := sub_le_sub_right (hy₀ m) (x n)
        _ ≤ y₀ - x n₀ := sub_le_sub_left (hxmono hn) y₀
    · rw [neg_sub]
      calc x n - x m ≤ y₀ - x m := sub_le_sub_right (hy₀ n) (x m)
        _ ≤ y₀ - x n₀ := sub_le_sub_left (hxmono hm) y₀
  exact hVU (hVs (hd₀ (y₀ - x n₀) hmem le_rfl) hbound)

/-- Every Lebesgue locally solid vector lattice is `σ`-Lebesgue. -/
theorem IsLebesgue.isSigmaLebesgue {E : Type u} [AddCommGroup E] [Lattice E] [TopologicalSpace E]
    (hL : IsLebesgue E) : IsSigmaLebesgue E :=
  fun _ _ htd ↦ hL.tendsto htd

/-- Every Lebesgue locally solid vector lattice has the generalized `(A, 0)` property. -/
theorem IsLebesgue.hasGeneralizedA0 {E : Type u} [AddCommGroup E] [Lattice E]
    [TopologicalSpace E] (hL : IsLebesgue E) : HasGeneralizedA0 E :=
  fun _ _ _ _ _ hx0 _ htd ↦ hL hx0 htd

/-- The generalized `(A, 0)` property implies property `(A, 0)`. -/
theorem HasGeneralizedA0.hasPropertyA0 {E : Type u} [AddCommGroup E] [Lattice E]
    [TopologicalSpace E] [IsLocallySolid E] [IsOrderedAddMonoid E] (hA : HasGeneralizedA0 E) :
    HasPropertyA0 E :=
  fun _ _ hcauchy htd ↦ hA.tendsto hcauchy htd

/-- The `σ`-Lebesgue property implies property `(A, 0)`. -/
theorem IsSigmaLebesgue.hasPropertyA0 {E : Type*} [AddCommGroup E] [Lattice E]
    [TopologicalSpace E] (hS : IsSigmaLebesgue E) : HasPropertyA0 E :=
  fun _ hx0 _ htd ↦ hS hx0 htd

end Implications

end ConvergenceProperties

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `ℝ` is locally solid. -/
instance Real.instIsLocallySolid : IsLocallySolid ℝ :=
  IsLocallySolid.of_hasSolidNorm ℝ

/-- Positive witness: `ℝ` has the Lebesgue property (and hence `σ`-Lebesgue, pre-Lebesgue,
`(A, 0)`, and generalized `(A, 0)`). -/
theorem isLebesgue_real : IsLebesgue ℝ := by
  intro Γ _ _ _ x hx0 htd
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atTop]
  by_contra hnot
  push Not at hnot
  have hle : ∀ α : Γ, ε ≤ x α := fun α ↦ by
    obtain ⟨β, hαβ, hdist⟩ := hnot α
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx0 β)] at hdist
    exact hdist.trans (htd.1 hαβ)
  have hε0 : ε ≤ (0 : ℝ) := htd.2.2 (Set.forall_mem_range.mpr hle)
  linarith

/-- Positive witness: `ℝ` satisfies property `(B, i)`. -/
theorem hasPropertyBi_real : HasPropertyBi ℝ := by
  intro x hx0 hbdd hxmono
  rw [isTopCauchySeq_iff_cauchySeq]
  obtain ⟨C, hC⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp hbdd
  exact (tendsto_atTop_ciSup hxmono ⟨C, fun y hy ↦
    (le_abs_self y).trans (by simpa [Real.norm_eq_abs] using hC y hy)⟩).cauchySeq

/-- Positive witness: `normSeminorm ℝ ℝ` is solid. -/
theorem isSolid_normSeminorm_real : Seminorm.IsSolid (normSeminorm ℝ ℝ) :=
  normSeminorm_isSolid ℝ

/-- Negative witness: the seminorm `p (x, y) = |2x + y| + |y|` on `ℝ × ℝ` is not solid. -/
theorem not_isSolid_twistedSeminorm_realProd :
    ¬ Seminorm.IsSolid (Seminorm.of (fun p : ℝ × ℝ ↦ |2 * p.1 + p.2| + |p.2|)
      (fun a b ↦ by
        calc |2 * (a.1 + b.1) + (a.2 + b.2)| + |a.2 + b.2|
            = |(2 * a.1 + a.2) + (2 * b.1 + b.2)| + |a.2 + b.2| := by ring_nf
          _ ≤ (|2 * a.1 + a.2| + |2 * b.1 + b.2|) + (|a.2| + |b.2|) :=
              add_le_add (abs_add_le _ _) (abs_add_le _ _)
          _ = (|2 * a.1 + a.2| + |a.2|) + (|2 * b.1 + b.2| + |b.2|) := by ring)
      (fun c a ↦ by
        rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
        calc |2 * (c * a.1) + (c * a.2)| + |c * a.2|
            = |c * (2 * a.1 + a.2)| + |c * a.2| := by ring_nf
          _ = |c| * |2 * a.1 + a.2| + |c| * |a.2| := by rw [abs_mul, abs_mul]
          _ = ‖c‖ * (|2 * a.1 + a.2| + |a.2|) := by rw [Real.norm_eq_abs]; ring)) := by
  intro h
  have hle : |((1 : ℝ), (1 : ℝ))| ≤ |((1 : ℝ), (-1 : ℝ))| := by
    refine ⟨?_, ?_⟩ <;>
      simp only [abs, Prod.fst_sup, Prod.snd_sup, Prod.fst_neg, Prod.snd_neg] <;> norm_num
  have hp := h hle
  change |2 * (1 : ℝ) + 1| + |1| ≤ |2 * (1 : ℝ) + (-1)| + |-1| at hp
  norm_num at hp

/-- Negative witness: `ℝ ×ₗ ℝ` with the Euclidean topology pulled back via `OrderLex.ofLex` is
not locally solid. -/
theorem not_isLocallySolid_realLexProd :
    ¬ @IsLocallySolid (ℝ ×ₗ ℝ) _ _ (TopologicalSpace.induced ofLex inferInstance) := by
  let _ : TopologicalSpace (ℝ ×ₗ ℝ) := TopologicalSpace.induced ofLex inferInstance
  intro hLS
  have hball : ofLex ⁻¹' Metric.ball (0 : ℝ × ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ ×ₗ ℝ) := by
    rw [nhds_induced]
    exact Filter.mem_comap.mpr ⟨Metric.ball 0 (1 / 2), Metric.ball_mem_nhds 0 (by norm_num),
      Subset.rfl⟩
  obtain ⟨V, hV, hVs, hVsub⟩ := hLS.exists_isSolid_nhds_zero hball
  rw [nhds_induced, Filter.mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  let n : ℕ := Nat.floor (2 / r) + 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hinv_lt : (n : ℝ)⁻¹ < r := by
    have hgt : 2 / r < (n : ℝ) := by dsimp only [n]; push_cast; exact Nat.lt_floor_add_one (2 / r)
    have hr1 : r⁻¹ < (n : ℝ) := lt_trans (by
      rw [← one_div]
      exact div_lt_div_of_pos_right one_lt_two hr) hgt
    exact inv_lt_of_inv_lt₀ hr hr1
  have hmemW : ((n : ℝ)⁻¹, (0 : ℝ)) ∈ W := hrW (by
    rw [Metric.mem_ball]
    change dist ((n : ℝ)⁻¹, (0 : ℝ)) (0 : ℝ × ℝ) < r
    rw [dist_zero_right, Prod.norm_def]
    simp [hinv_lt])
  have hmemV : toLex ((n : ℝ)⁻¹, (0 : ℝ)) ∈ V := hWV hmemW
  have hle : |(toLex ((0 : ℝ), (1 : ℝ)))| ≤ |(toLex ((n : ℝ)⁻¹, (0 : ℝ)))| := by
    have h01 : (0 : ℝ ×ₗ ℝ) ≤ toLex ((0 : ℝ), (1 : ℝ)) :=
      Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, zero_le_one⟩)
    have hn0 : (0 : ℝ ×ₗ ℝ) ≤ toLex ((n : ℝ)⁻¹, (0 : ℝ)) :=
      Prod.Lex.toLex_le_toLex.mpr (Or.inl (inv_pos.mpr hn_pos))
    rw [abs_of_nonneg h01, abs_of_nonneg hn0]
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (inv_pos.mpr hn_pos))
  have h01_ball : ((0 : ℝ), (1 : ℝ)) ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2) :=
    hVsub (hVs hmemV hle)
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at h01_ball
  norm_num at h01_ball

end Witnesses

end PaperLib
