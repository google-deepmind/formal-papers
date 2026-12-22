module

public import PaperLib.GroupTheory.SemidirectProduct.MappingTorus
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.Topology.MappingTorus.Basic

import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import TauCeti.Topology.MappingTorus.Covering
import TauCeti.Topology.MappingTorus.LocalProduct

/-!
# Topology, Structural Homeomorphisms, and Fundamental Group of Mapping Tori

This module develops the topological permanence, canonical structural homeomorphisms, and
fundamental-group semidirect-product structure of `TauCeti.MappingTorus`:

1. **Topological permanence on `TauCeti.MappingTorus φ`**:
   - Permanence of `Nonempty`, `Nontrivial` (whenever `F` is nonempty), `PathConnectedSpace`,
     `ConnectedSpace`, `CompactSpace`, and `T2Space` on `TauCeti.MappingTorus φ` from the fiber
     `F`.

2. **Canonical structural homeomorphisms**:
   - `PaperLib.MappingTorus.invHomeomorph`: identifies `TauCeti.MappingTorus φ⁻¹` with
     `TauCeti.MappingTorus φ` by negating the height coordinate while fixing `incl` pointwise.
   - `PaperLib.MappingTorus.conjHomeomorph`: identifies
     `TauCeti.MappingTorus (ψ.symm.trans (φ.trans ψ))` with `TauCeti.MappingTorus φ` along a
     conjugating homeomorphism `ψ : F ≃ₜ G`.

3. **Fundamental group exactness and cyclic semidirect presentation**:
   - Split short exactness of `PaperLib.MappingTorus.inclHom` and
     `PaperLib.MappingTorus.projHom` on `FundamentalGroup` via the infinite cyclic covering
     `F × ℝ → TauCeti.MappingTorus φ` and the section loop `PaperLib.MappingTorus.sectionLoop`.
   - The explicit group isomorphism `PaperLib.MappingTorus.fundamentalGroupMulEquiv` identifying
     `π₁(TauCeti.MappingTorus φ, incl φ x₀)` with
     `FreeByCyclic (FundamentalGroup F x₀) (monodromyAut φ η)`.

## Main definitions

- `PaperLib.MappingTorus.invHomeomorph`, `PaperLib.MappingTorus.conjHomeomorph`: canonical
  structural homeomorphisms of mapping tori.
- `PaperLib.MappingTorus.inclHom`, `PaperLib.MappingTorus.projHom`,
  `PaperLib.MappingTorus.monodromyAut`, `PaperLib.MappingTorus.sectionLoop`,
  `PaperLib.MappingTorus.sectionClass`: induced fiber and circle homomorphisms, basepoint-adjusted
  monodromy automorphism, and section loop class.
- `PaperLib.MappingTorus.freeByCyclicToFundamentalGroup`,
  `PaperLib.MappingTorus.fundamentalGroupMulEquiv`: cyclic semidirect-product homomorphism and
  isomorphism for `π₁(TauCeti.MappingTorus φ, incl φ x₀)`.

## Main results

- `PaperLib.MappingTorus.instNonempty`, `PaperLib.MappingTorus.instNontrivial`,
  `PaperLib.MappingTorus.instPathConnectedSpace`, `PaperLib.MappingTorus.instConnectedSpace`,
  `PaperLib.MappingTorus.instCompactSpace`, `PaperLib.MappingTorus.instT2Space`: topological
  permanence instances on `TauCeti.MappingTorus φ`.
- `PaperLib.MappingTorus.inclHom_injective`, `PaperLib.MappingTorus.projHom_sectionLoop`,
  `PaperLib.MappingTorus.projHom_sectionClass`, `PaperLib.MappingTorus.projHom_surjective`,
  `PaperLib.MappingTorus.projHom_inclHom`, `PaperLib.MappingTorus.ker_projHom`,
  `PaperLib.MappingTorus.conj_sectionLoop_inclHom`,
  `PaperLib.MappingTorus.fundamentalGroupMulEquiv_inl`,
  `PaperLib.MappingTorus.fundamentalGroupMulEquiv_t`,
  `PaperLib.MappingTorus.projHom_fundamentalGroupMulEquiv`: exact sequence and cyclic
  semidirect-product presentation for `π₁(TauCeti.MappingTorus φ, incl φ x₀)`.

## References

- Allen Hatcher, *Algebraic Topology*, Cambridge Univ. Press, 2002, ISBN `0-521-79540-0`.
- John Hempel, *3-Manifolds*, AMS Chelsea Publishing, 2004, `doi:10.1090/chel/349`.
-/

public section

open Set Topology

namespace PaperLib.MappingTorus

open TauCeti
open TauCeti.MappingTorus

/-! ### Topological Permanence -/

section Permanence

variable {F : Type*} [TopologicalSpace F] (φ : F ≃ₜ F)

/-- The mapping torus of a homeomorphism of a nonempty space is nonempty. -/
scoped instance instNonempty [Nonempty F] : Nonempty (MappingTorus φ) :=
  let ⟨x₀⟩ := ‹Nonempty F›
  ⟨incl φ x₀⟩

/-- The mapping torus of a homeomorphism of a nonempty space is nontrivial, since for any `x₀ : F`
the points `mk φ x₀ 0` and `mk φ x₀ (1 / 2)` project to distinct points `0` and `↑(1 / 2 : ℝ)` of
`UnitAddCircle`. -/
scoped instance instNontrivial [Nonempty F] : Nontrivial (MappingTorus φ) := by
  obtain ⟨x₀⟩ := ‹Nonempty F›
  refine ⟨⟨mk φ x₀ 0, mk φ x₀ (1 / 2), fun h ↦ ?_⟩⟩
  have hproj : ((0 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    simpa only [proj_mk] using congrArg (proj φ) h
  have h01 : (0 : ℝ) = 1 / 2 :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show (0 : ℝ) ∈ Ico 0 (0 + 1) by norm_num)
      (show (1 / 2 : ℝ) ∈ Ico 0 (0 + 1) by norm_num)).mp hproj
  norm_num at h01

/-- The mapping torus of a homeomorphism of a path-connected space is path-connected. -/
scoped instance instPathConnectedSpace [PathConnectedSpace F] :
    PathConnectedSpace (MappingTorus φ) :=
  TauCeti.MappingTorus.pathConnectedSpace φ

/-- The mapping torus of a homeomorphism of a connected space is connected. -/
scoped instance instConnectedSpace [ConnectedSpace F] : ConnectedSpace (MappingTorus φ) :=
  (mk_surjective φ).connectedSpace (continuous_mk φ)

/-- The mapping torus of a homeomorphism of a compact space is compact, as the continuous image of
`F × [0, 1]` under the cylinder quotient map via fractional parts `Int.fract`. -/
scoped instance instCompactSpace [CompactSpace F] : CompactSpace (MappingTorus φ) := by
  have hcov : (univ : Set (MappingTorus φ)) =
      (fun p : F × ℝ ↦ mk φ p.1 p.2) '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    refine Subset.antisymm (fun z _ ↦ ?_) (subset_univ _)
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
    refine ⟨((φ ^ (-⌊t⌋)) x, Int.fract t),
      ⟨trivial, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have h1 := mk_vadd φ ⌊t⌋ ((φ ^ (-⌊t⌋)) x) (Int.fract t)
    have hpow : (φ ^ ⌊t⌋) ((φ ^ (-⌊t⌋)) x) = x := by
      rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
    have hfract : Int.fract t + (⌊t⌋ : ℝ) = t := Int.fract_add_floor t
    rw [hpow, hfract] at h1
    exact h1.symm
  exact ⟨hcov ▸ (isCompact_univ.prod isCompact_Icc).image (continuous_mk φ)⟩

/-- The mapping torus of a homeomorphism of a Hausdorff space is Hausdorff, proved by choosing a
circle point `[a]` distinct from the projections of two given points and pulling back separation
along the open local-product chart `MappingTorus.localProduct φ a`. -/
scoped instance instT2Space [T2Space F] : T2Space (MappingTorus φ) := by
  refine ⟨fun z₁ z₂ hz ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := Infinite.exists_notMem_finset ({proj φ z₁, proj φ z₂} : Finset UnitAddCircle)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hθ
  let U : Set (MappingTorus φ) := ((proj φ) ⁻¹' {(a : UnitAddCircle)})ᶜ
  have hU : IsOpen U := (isClosed_singleton.preimage (continuous_proj φ)).isOpen_compl
  have hz₁ : z₁ ∈ U := Ne.symm hθ.1
  have hz₂ : z₂ ∈ U := Ne.symm hθ.2
  have hne : (⟨z₁, hz₁⟩ : U) ≠ ⟨z₂, hz₂⟩ := fun h ↦ hz (congrArg Subtype.val h)
  have : T2Space U := (localProduct φ a).symm.t2Space
  obtain ⟨V₁, V₂, hV₁, hV₂, hx₁, hx₂, hdisj⟩ := t2_separation hne
  refine ⟨Subtype.val '' V₁, Subtype.val '' V₂, hU.isOpenMap_subtypeVal _ hV₁,
    hU.isOpenMap_subtypeVal _ hV₂, ⟨⟨z₁, hz₁⟩, hx₁, rfl⟩, ⟨⟨z₂, hz₂⟩, hx₂, rfl⟩, ?_⟩
  rw [Set.disjoint_iff] at hdisj ⊢
  rintro _ ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, heq⟩⟩
  exact hdisj ⟨hu₁, Subtype.ext heq ▸ hu₂⟩

end Permanence

/-! ### Canonical Structural Homeomorphisms -/

section InvAndConjHomeomorph

variable {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]

private lemma inv_orbit_eq (φ : F ≃ₜ F) (n : ℤ) (x : F) (t : ℝ) :
    mk φ (((φ⁻¹) ^ n) x) (-(t + n)) = mk φ x (-t) := by
  have h1 : -(t + (n : ℝ)) = (-t) + ((-n : ℤ) : ℝ) := by push_cast; ring
  have h2 : ((φ⁻¹) ^ n) x = (φ ^ (-n)) x := by rw [inv_zpow, ← zpow_neg]
  rw [h1, h2, mk_vadd]

private lemma inv_orbit_symm_eq (φ : F ≃ₜ F) (n : ℤ) (x : F) (t : ℝ) :
    mk φ⁻¹ ((φ ^ n) x) (-(t + n)) = mk φ⁻¹ x (-t) := by
  have h1 : -(t + (n : ℝ)) = (-t) + ((-n : ℤ) : ℝ) := by push_cast; ring
  have h2 : (φ ^ n) x = ((φ⁻¹) ^ (-n)) x := by rw [inv_zpow, zpow_neg, inv_inv]
  rw [h1, h2, mk_vadd]

/-- Reversing the circle coordinate identifies `MappingTorus φ⁻¹` homeomorphically with
`MappingTorus φ`. -/
def invHomeomorph (φ : F ≃ₜ F) : MappingTorus φ⁻¹ ≃ₜ MappingTorus φ where
  toFun := lift φ⁻¹ (fun p ↦ mk φ p.1 (-p.2)) (inv_orbit_eq φ)
  invFun := lift φ (fun p ↦ mk φ⁻¹ p.1 (-p.2)) (inv_orbit_symm_eq φ)
  left_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ⁻¹ z
    change lift φ _ _ (lift φ⁻¹ _ _ (mk φ⁻¹ x t)) = mk φ⁻¹ x t
    rw [lift_mk, lift_mk, neg_neg]
  right_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
    change lift φ⁻¹ _ _ (lift φ _ _ (mk φ x t)) = mk φ x t
    rw [lift_mk, lift_mk, neg_neg]
  continuous_toFun := continuous_lift φ⁻¹ _
    ((continuous_mk φ).comp (continuous_fst.prodMk continuous_snd.neg))
  continuous_invFun := continuous_lift φ _
    ((continuous_mk φ⁻¹).comp (continuous_fst.prodMk continuous_snd.neg))

/-- Definitional characterization of the forward map of `MappingTorus.invHomeomorph` via
`MappingTorus.lift`. -/
theorem invHomeomorph_def (φ : F ≃ₜ F) :
    ⇑(invHomeomorph φ) =
      lift φ⁻¹ (fun p ↦ mk φ p.1 (-p.2)) (fun n x t ↦ by
        have h1 : -(t + (n : ℝ)) = (-t) + ((-n : ℤ) : ℝ) := by push_cast; ring
        have h2 : ((φ⁻¹) ^ n) x = (φ ^ (-n)) x := by rw [inv_zpow, ← zpow_neg]
        rw [h1, h2, mk_vadd]) := (rfl)

/-- `invHomeomorph` acts on cylinder classes by negating the real height coordinate. -/
@[simp, grind =]
theorem invHomeomorph_apply_mk (φ : F ≃ₜ F) (x : F) (t : ℝ) :
    invHomeomorph φ (mk φ⁻¹ x t) = mk φ x (-t) := by
  rw [invHomeomorph_def, lift_mk]

/-- `(invHomeomorph φ).symm` acts on cylinder classes by negating the real height coordinate. -/
@[simp, grind =]
theorem invHomeomorph_symm_apply_mk (φ : F ≃ₜ F) (x : F) (t : ℝ) :
    (invHomeomorph φ).symm (mk φ x t) = mk φ⁻¹ x (-t) := by
  change lift φ (fun p ↦ mk φ⁻¹ p.1 (-p.2)) (inv_orbit_symm_eq φ) (mk φ x t) = mk φ⁻¹ x (-t)
  rw [lift_mk]

/-- `invHomeomorph` fixes the zero-height fiber inclusion pointwise. -/
@[grind =]
theorem invHomeomorph_incl (φ : F ≃ₜ F) (x : F) :
    invHomeomorph φ (incl φ⁻¹ x) = incl φ x := by
  rw [incl_apply, incl_apply, invHomeomorph_apply_mk, neg_zero]

/-- `invHomeomorph` intertwines the circle projection `proj` with negation on `UnitAddCircle`. -/
@[simp, grind =]
theorem proj_invHomeomorph (φ : F ≃ₜ F) (z : MappingTorus φ⁻¹) :
    proj φ (invHomeomorph φ z) = -proj φ⁻¹ z := by
  obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ⁻¹ z
  rw [invHomeomorph_apply_mk, proj_mk, proj_mk, AddCircle.coe_neg]

private lemma semiconj_conj_symm (φ : F ≃ₜ F) (ψ : F ≃ₜ G) :
    Function.Semiconj ψ.symm (ψ.symm.trans (φ.trans ψ)) φ := fun y ↦ by
  simp

private lemma semiconj_conj (φ : F ≃ₜ F) (ψ : F ≃ₜ G) :
    Function.Semiconj ψ φ (ψ.symm.trans (φ.trans ψ)) := fun x ↦ by
  simp

/-- Conjugating a monodromy `φ : F ≃ₜ F` by a homeomorphism `ψ : F ≃ₜ G` induces a canonical
homeomorphism `MappingTorus (ψ.symm.trans (φ.trans ψ)) ≃ₜ MappingTorus φ`. -/
def conjHomeomorph (φ : F ≃ₜ F) (ψ : F ≃ₜ G) :
    MappingTorus (ψ.symm.trans (φ.trans ψ)) ≃ₜ MappingTorus φ where
  toFun := map (ψ.symm.trans (φ.trans ψ)) φ ⟨ψ.symm, ψ.symm.continuous⟩ (semiconj_conj_symm φ ψ)
  invFun := map φ (ψ.symm.trans (φ.trans ψ)) ⟨ψ, ψ.continuous⟩ (semiconj_conj φ ψ)
  left_inv z := by
    obtain ⟨⟨y, t⟩, rfl⟩ := mk_surjective (ψ.symm.trans (φ.trans ψ)) z
    change map φ _ _ _ (map _ φ _ _ (mk _ y t)) = mk _ y t
    rw [map_mk, map_mk]
    simp
  right_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
    change map _ φ _ _ (map φ _ _ _ (mk φ x t)) = mk φ x t
    rw [map_mk, map_mk]
    simp
  continuous_toFun := (map _ _ _ _).continuous
  continuous_invFun := (map _ _ _ _).continuous

/-- Definitional characterization of the forward map of `MappingTorus.conjHomeomorph` via
`MappingTorus.map`. -/
theorem conjHomeomorph_def (φ : F ≃ₜ F) (ψ : F ≃ₜ G) :
    ⇑(conjHomeomorph φ ψ) =
      ⇑(map (ψ.symm.trans (φ.trans ψ)) φ ⟨ψ.symm, ψ.symm.continuous⟩
        (show Function.Semiconj (⟨ψ.symm, ψ.symm.continuous⟩ : C(G, F))
          (ψ.symm.trans (φ.trans ψ)) φ from fun y ↦ by simp)) := (rfl)

/-- `conjHomeomorph` acts on cylinder classes by applying `ψ.symm` to the fiber coordinate. -/
@[simp, grind =]
theorem conjHomeomorph_apply_mk (φ : F ≃ₜ F) (ψ : F ≃ₜ G) (y : G) (t : ℝ) :
    conjHomeomorph φ ψ (mk (ψ.symm.trans (φ.trans ψ)) y t) = mk φ (ψ.symm y) t := by
  change map (ψ.symm.trans (φ.trans ψ)) φ ⟨ψ.symm, ψ.symm.continuous⟩ (semiconj_conj_symm φ ψ)
    (mk (ψ.symm.trans (φ.trans ψ)) y t) = mk φ (ψ.symm y) t
  rw [map_mk]
  rfl

/-- `(conjHomeomorph φ ψ).symm` acts on cylinder classes by applying `ψ` to the fiber
coordinate. -/
@[simp, grind =]
theorem conjHomeomorph_symm_apply_mk (φ : F ≃ₜ F) (ψ : F ≃ₜ G) (x : F) (t : ℝ) :
    (conjHomeomorph φ ψ).symm (mk φ x t) = mk (ψ.symm.trans (φ.trans ψ)) (ψ x) t := by
  change map φ (ψ.symm.trans (φ.trans ψ)) ⟨ψ, ψ.continuous⟩ (semiconj_conj φ ψ) (mk φ x t) =
    mk (ψ.symm.trans (φ.trans ψ)) (ψ x) t
  rw [map_mk]
  rfl

/-- `conjHomeomorph` intertwines the zero-height fiber inclusions via `ψ.symm`. -/
@[grind =]
theorem conjHomeomorph_incl (φ : F ≃ₜ F) (ψ : F ≃ₜ G) (y : G) :
    conjHomeomorph φ ψ (incl (ψ.symm.trans (φ.trans ψ)) y) = incl φ (ψ.symm y) := by
  rw [incl_apply, incl_apply, conjHomeomorph_apply_mk]

/-- `conjHomeomorph` preserves the circle projection `proj`. -/
@[simp, grind =]
theorem proj_conjHomeomorph (φ : F ≃ₜ F) (ψ : F ≃ₜ G)
    (z : MappingTorus (ψ.symm.trans (φ.trans ψ))) :
    proj φ (conjHomeomorph φ ψ z) = proj (ψ.symm.trans (φ.trans ψ)) z := by
  obtain ⟨⟨y, t⟩, rfl⟩ := mk_surjective (ψ.symm.trans (φ.trans ψ)) z
  simp

end InvAndConjHomeomorph

/-! ### Fundamental Group Exactness and Cyclic Semidirect Presentation -/

section FundamentalGroup

noncomputable section

variable {F : Type*} [TopologicalSpace F]

/-- The homomorphism on fundamental groups induced by the zero-height fiber inclusion
`MappingTorus.incl φ`. -/
def inclHom (φ : F ≃ₜ F) (x₀ : F) :
    FundamentalGroup F x₀ →* FundamentalGroup (MappingTorus φ) (incl φ x₀) :=
  FundamentalGroup.map (incl φ) x₀

/-- Definitional unfolding of `MappingTorus.inclHom` as `FundamentalGroup.map (incl φ) x₀`. -/
theorem inclHom_def (φ : F ≃ₜ F) (x₀ : F) :
    inclHom φ x₀ = FundamentalGroup.map (incl φ) x₀ := (rfl)

/-- The winding homomorphism from `π₁(MappingTorus φ, incl φ x₀)` to `Multiplicative ℤ` obtained by
composing the map induced by `MappingTorus.proj φ` with `AddCircle.fundamentalGroupMulEquivZero`. -/
def projHom (φ : F ≃ₜ F) (x₀ : F) :
    FundamentalGroup (MappingTorus φ) (incl φ x₀) →* Multiplicative ℤ :=
  (AddCircle.fundamentalGroupMulEquivZero 1 one_ne_zero).toMonoidHom.comp
    (FundamentalGroup.mapOfEq ⟨proj φ, continuous_proj φ⟩
      ((mem_fiber_iff φ).mp (incl_mem_fiber φ x₀)))

/-- Definitional unfolding of `MappingTorus.projHom`. -/
theorem projHom_def (φ : F ≃ₜ F) (x₀ : F) :
    projHom φ x₀ =
      (AddCircle.fundamentalGroupMulEquivZero 1 one_ne_zero).toMonoidHom.comp
        (FundamentalGroup.mapOfEq ⟨proj φ, continuous_proj φ⟩
          ((mem_fiber_iff φ).mp (incl_mem_fiber φ x₀))) := (rfl)

/-- The basepoint-adjusted monodromy automorphism of `π₁(F, x₀)` along a path `η` from `φ x₀` to
`x₀`, sending `[α]` to `[η.symm ⬝ (φ ∘ α) ⬝ η]`. -/
def monodromyAut (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    FundamentalGroup F x₀ ≃* FundamentalGroup F x₀ :=
  (FundamentalGroup.homeomorphMulEquiv φ x₀).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath η)

/-- Definitional unfolding of `MappingTorus.monodromyAut`. -/
theorem monodromyAut_def (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    monodromyAut φ η =
      (FundamentalGroup.homeomorphMulEquiv φ x₀).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath η) := (rfl)

/-- Evaluating `MappingTorus.monodromyAut` transports along `φ` and changes basepoints along `η`. -/
@[simp, grind =]
theorem monodromyAut_apply (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀)
    (γ : FundamentalGroup F x₀) :
    monodromyAut φ η γ =
      FundamentalGroup.fundamentalGroupMulEquivOfPath η
        (FundamentalGroup.homeomorphMulEquiv φ x₀ γ) := (rfl)

/-- The section loop in `MappingTorus φ` based at `incl φ x₀` associated to a path `η` from `φ x₀`
to `x₀`, following `(incl φ ∘ η).symm` from `incl φ x₀` to `incl φ (φ x₀)` and then the monodromy
trace `s ↦ mk φ (φ x₀) s` back to `mk φ (φ x₀) 1 = incl φ x₀`. -/
def sectionLoop (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    Path (incl φ x₀) (incl φ x₀) :=
  ((η.map (incl φ).continuous).symm).trans ((monodromyHomotopy φ).evalAt x₀)

/-- Definitional unfolding of `MappingTorus.sectionLoop`. -/
theorem sectionLoop_def (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    sectionLoop φ η =
      ((η.map (incl φ).continuous).symm).trans ((monodromyHomotopy φ).evalAt x₀) := (rfl)

/-- The homotopy class of `MappingTorus.sectionLoop φ η` in `π₁(MappingTorus φ, incl φ x₀)`. -/
def sectionClass (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    FundamentalGroup (MappingTorus φ) (incl φ x₀) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (sectionLoop φ η))

/-- Definitional unfolding of `MappingTorus.sectionClass`. -/
theorem sectionClass_def (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    sectionClass φ η =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (sectionLoop φ η)) := (rfl)

private lemma coverMap_comp_prodZeroSection (φ : F ≃ₜ F) :
    (coverMap φ).comp (ContinuousMap.HomotopyEquiv.prodZeroSection F ℝ).toFun = incl φ := by
  ext x
  change coverMap φ (ContinuousMap.HomotopyEquiv.prodZeroSection F ℝ x) = incl φ x
  rw [ContinuousMap.HomotopyEquiv.prodZeroSection_apply, coverMap_apply, incl_apply]

/-- The fiber inclusion homomorphism `inclHom φ x₀ : π₁(F, x₀) →* π₁(MappingTorus φ, incl φ x₀)`
is injective, proved by factoring `incl φ` through the homotopy equivalence `F ≃ₕ F × ℝ` and the
infinite cyclic quotient covering `F × ℝ → MappingTorus φ`. -/
theorem inclHom_injective (φ : F ≃ₜ F) (x₀ : F) : Function.Injective (inclHom φ x₀) := by
  let _ : AddAction ℤ (F × ℝ) := action φ
  have hcov : IsCoveringMap (coverMap φ) := (isAddQuotientCoveringMap_coverMap φ).isCoveringMap
  have hcov_inj : Function.Injective (FundamentalGroup.map (coverMap φ)
      ((ContinuousMap.HomotopyEquiv.prodZeroSection F ℝ).toFun x₀)) := fun a b hab ↦
    CategoryTheory.End.ext
      (hcov.injective_path_homotopic_map _ _ (congrArg CategoryTheory.End.asHom hab))
  have hcyl_bij : Function.Bijective
      (FundamentalGroup.map (ContinuousMap.HomotopyEquiv.prodZeroSection F ℝ).toFun x₀) :=
    (ContinuousMap.HomotopyEquiv.prodZeroSection F ℝ).fundamentalGroup_map_bijective x₀
  rw [inclHom_def, ← coverMap_comp_prodZeroSection φ, FundamentalGroup.map_comp]
  exact hcov_inj.comp hcyl_bij.injective

/-- The winding homomorphism `projHom φ x₀` sends the class of `sectionLoop φ η` to the positive
generator `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem projHom_sectionLoop (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    projHom φ x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (sectionLoop φ η))) =
      Multiplicative.ofAdd 1 := by
  let hbase : (⟨proj φ, continuous_proj φ⟩ : C(MappingTorus φ, UnitAddCircle)) (incl φ x₀) = 0 :=
    (mem_fiber_iff φ).mp (incl_mem_fiber φ x₀)
  let liftReal : Path (0 : ℝ) 1 :=
    (Path.refl (0 : ℝ)).trans
      ⟨⟨fun s : unitInterval ↦ (s : ℝ), continuous_subtypeVal⟩, rfl, rfl⟩
  rw [projHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AddCircle.fundamentalGroupMulEquivZero_apply_eq_iff]
  simp only [toAdd_ofAdd, one_smul]
  have hpath : (FundamentalGroup.mapOfEq ⟨proj φ, continuous_proj φ⟩ hbase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (sectionLoop φ η)))).toPath =
    Path.Homotopic.Quotient.mk (((sectionLoop φ η).map (continuous_proj φ)).cast
      hbase.symm hbase.symm) := by
    rw [FundamentalGroup.mapOfEq_apply]
    change ((Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk (sectionLoop φ η))
        ⟨proj φ, continuous_proj φ⟩).cast _ _) = _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rw [hpath]
  refine ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy_eq_apply_one
    (Γ := liftReal.toContinuousMap) ?_ liftReal.source).trans liftReal.target
  ext t
  simp only [Function.comp_apply, Path.coe_toContinuousMap, Path.cast_coe, Path.map_coe,
    liftReal, sectionLoop_def, Path.trans_apply]
  split_ifs with ht
  · simp [Path.symm_apply]
  · simp

/-- `projHom φ x₀` sends `sectionClass φ η` to `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem projHom_sectionClass (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    projHom φ x₀ (sectionClass φ η) = Multiplicative.ofAdd 1 := by
  rw [sectionClass_def, projHom_sectionLoop]

/-- Whenever a path `η` connects `φ x₀` to `x₀`, `projHom φ x₀` is split surjective onto
`Multiplicative ℤ` via powers of `sectionClass φ η`. -/
theorem projHom_surjective (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    Function.Surjective (projHom φ x₀) := fun g ↦
  ⟨(sectionClass φ η) ^ (Multiplicative.toAdd g), by
    rw [map_zpow, projHom_sectionClass, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩

/-- `projHom φ x₀` vanishes on every class in the image of `inclHom φ x₀`. -/
@[simp, grind =]
theorem projHom_inclHom (φ : F ≃ₜ F) (x₀ : F) (γ : FundamentalGroup F x₀) :
    projHom φ x₀ (inclHom φ x₀ γ) = 1 := by
  rw [projHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff]
  obtain ⟨p, hp⟩ := Quotient.exists_rep γ.toPath
  have hγ : γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
    CategoryTheory.End.ext hp.symm
  rw [hγ, inclHom_def, TauCeti.FundamentalGroup.map_fromPath]
  refine (FundamentalGroup.mapOfEq_fromPath_eq_one_iff _ _ _).mpr ?_
  have hconst : (p.map (incl φ).continuous).map
      (⟨proj φ, continuous_proj φ⟩ : C(MappingTorus φ, UnitAddCircle)).continuous =
      Path.refl ((⟨proj φ, continuous_proj φ⟩ : C(MappingTorus φ, UnitAddCircle))
        (incl φ x₀)) := by
    ext t
    simp
  rw [hconst]

/-- Exactness at `π₁(MappingTorus φ, incl φ x₀)`: the kernel of the winding homomorphism
`projHom φ x₀` equals the image of the fiber inclusion homomorphism `inclHom φ x₀`. -/
theorem ker_projHom (φ : F ≃ₜ F) (x₀ : F) :
    (projHom φ x₀).ker = (inclHom φ x₀).range := by
  let _ : AddAction ℤ (F × ℝ) := action φ
  let hbase : (⟨proj φ, continuous_proj φ⟩ : C(MappingTorus φ, UnitAddCircle)) (incl φ x₀) = 0 :=
    (mem_fiber_iff φ).mp (incl_mem_fiber φ x₀)
  have hqcov : IsAddQuotientCoveringMap (coverMap φ) ℤ := isAddQuotientCoveringMap_coverMap φ
  ext g
  constructor
  · intro hg
    rw [MonoidHom.mem_ker, projHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      AddCircle.fundamentalGroupMulEquivZero_eq_one_iff] at hg
    have hg0 : ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy
        ((FundamentalGroup.mapOfEq ⟨proj φ, continuous_proj φ⟩ hbase g).toPath)
        ⟨0, by simp⟩ : ℝ) = 0 := congrArg Subtype.val hg
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep g.toPath
    have he₀ : coverMap φ (x₀, (0 : ℝ)) = incl φ x₀ := by simp
    let Γ := hqcov.isCoveringMap.liftPath γ.toContinuousMap (x₀, 0) (γ.source.trans he₀.symm)
    have hΓ_lifts : (coverMap φ) ∘ Γ = γ := hqcov.isCoveringMap.liftPath_lifts _ _ _
    have hΓ_zero : Γ 0 = (x₀, 0) := hqcov.isCoveringMap.liftPath_zero _ _ _
    have hR_zero : ContinuousMap.snd.comp Γ 0 = (0 : ℝ) := congrArg Prod.snd hΓ_zero
    have hmon_R : ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy
        ((FundamentalGroup.mapOfEq ⟨proj φ, continuous_proj φ⟩ hbase g).toPath)
        ⟨0, by simp⟩ : ℝ) = (Γ 1).2 := by
      have hpath : (FundamentalGroup.mapOfEq ⟨proj φ, continuous_proj φ⟩ hbase g).toPath =
        Path.Homotopic.Quotient.mk (((γ.map (continuous_proj φ)).cast hbase.symm hbase.symm)) := by
        have hg' : g = .of (Path.Homotopic.Quotient.mk γ) := CategoryTheory.End.ext hγ.symm
        rw [hg', FundamentalGroup.mapOfEq_apply]
        change ((Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk γ)
            ⟨proj φ, continuous_proj φ⟩).cast _ _) = _
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      rw [hpath]
      refine (AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy_eq_apply_one
        (Γ := ContinuousMap.snd.comp Γ) ?_ hR_zero
      ext t
      change ((Γ t).2 : UnitAddCircle) = proj φ (γ t)
      rw [← congr_fun hΓ_lifts t, Function.comp_apply, coverMap_apply]
      exact (proj_mk φ (Γ t).1 (Γ t).2).symm
    have hΓ1_snd : (Γ 1).2 = 0 := by rw [← hmon_R, hg0]
    have hΓ1_cov : mk φ (Γ 1).1 (Γ 1).2 = mk φ x₀ 0 := by
      rw [← coverMap_apply, ← incl_apply]
      exact (congr_fun hΓ_lifts 1).trans γ.target
    rw [hΓ1_snd] at hΓ1_cov
    obtain ⟨n, hn1, hn2⟩ := (mk_eq_iff φ).mp hΓ1_cov
    have hn0 : n = 0 := by exact_mod_cast (show (n : ℝ) = 0 by linarith)
    subst hn0
    simp only [zpow_zero, Homeomorph.one_apply] at hn1
    let eCyl := ContinuousMap.HomotopyEquiv.prodZeroSection F ℝ
    have hbase_cyl : eCyl.toFun x₀ = (x₀, (0 : ℝ)) :=
      ContinuousMap.HomotopyEquiv.prodZeroSection_apply F ℝ x₀
    have hΓ1 : Γ 1 = (x₀, 0) := Prod.ext hn1.symm hΓ1_snd
    let loopCyl : Path (eCyl.toFun x₀) (eCyl.toFun x₀) :=
      ⟨Γ, hΓ_zero.trans hbase_cyl.symm, hΓ1.trans hbase_cyl.symm⟩
    have hg_cyl : FundamentalGroup.mapOfEq (coverMap φ)
        (congrFun (congrArg DFunLike.coe (coverMap_comp_prodZeroSection φ)) x₀)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loopCyl)) = g := by
      have hmap : ((loopCyl.map (coverMap φ).continuous).cast
          (congrFun (congrArg DFunLike.coe (coverMap_comp_prodZeroSection φ)) x₀).symm
          (congrFun (congrArg DFunLike.coe (coverMap_comp_prodZeroSection φ)) x₀).symm) =
          γ :=
        Path.ext (funext fun t ↦ congr_fun hΓ_lifts t)
      apply CategoryTheory.End.ext
      rw [FundamentalGroup.mapOfEq_apply]
      change ((Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk loopCyl)
          (coverMap φ)).cast _ _) = g.toPath
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast, hmap]
      exact hγ
    obtain ⟨k, hk⟩ := (eCyl.fundamentalGroup_map_bijective x₀).2
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loopCyl))
    refine ⟨k, ?_⟩
    rw [inclHom_def, ← FundamentalGroup.mapOfEq_rfl (incl φ)]
    have hcomp := FundamentalGroup.mapOfEq_comp (coverMap φ)
      eCyl.toFun rfl
      (congrFun (congrArg DFunLike.coe (coverMap_comp_prodZeroSection φ)) x₀) k
    rw [FundamentalGroup.mapOfEq_rfl, hk, hg_cyl] at hcomp
    exact (FundamentalGroup.mapOfEq_congr
      (coverMap_comp_prodZeroSection φ).symm _ _ k).trans hcomp.symm
  · rintro ⟨k, rfl⟩
    exact projHom_inclHom φ x₀ k

/-- Right conjugation by `sectionClass φ η` in `π₁(MappingTorus φ, incl φ x₀)` implements the
basepoint-adjusted monodromy automorphism `monodromyAut φ η` on `inclHom φ x₀`. -/
@[simp, grind =]
theorem conj_sectionLoop_inclHom (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀)
    (γ : FundamentalGroup F x₀) :
    (sectionClass φ η)⁻¹ * inclHom φ x₀ γ * sectionClass φ η =
      inclHom φ x₀ (monodromyAut φ η γ) := by
  have h_trace := (monodromyHomotopy φ).fundamentalGroupMulEquivOfPath_evalAt_map x₀ γ
  rw [FundamentalGroup.map_comp, MonoidHom.comp_apply] at h_trace
  have h_symm : FundamentalGroup.fundamentalGroupMulEquivOfPath
      ((monodromyHomotopy φ).evalAt x₀).symm (inclHom φ x₀ γ) =
        FundamentalGroup.map (incl φ) (φ x₀) (FundamentalGroup.homeomorphMulEquiv φ x₀ γ) := by
    rw [inclHom_def, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm,
      MulEquiv.symm_apply_eq, FundamentalGroup.homeomorphMulEquiv_apply,
      FundamentalGroup.mapOfEq_rfl]
    exact h_trace.symm
  have h_inv : (FundamentalGroup.fundamentalGroupMulEquivOfPath (sectionLoop φ η)).symm
      (inclHom φ x₀ γ) = inclHom φ x₀ (monodromyAut φ η γ) := by
    rw [sectionLoop_def, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      MulEquiv.symm_trans_apply, ← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm,
      ← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm, Path.symm_symm,
      h_symm, ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      inclHom_def, monodromyAut_apply]
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_conj, ← sectionClass_def,
    MulAut.conj_symm_apply] at h_inv
  exact h_inv

private lemma inclHom_monodromyAut_inv_zpow (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀)
    (n : ℤ) (γ : FundamentalGroup F x₀) :
    inclHom φ x₀ ((((monodromyAut φ η)⁻¹) ^ n) γ) =
      (sectionClass φ η) ^ n * inclHom φ x₀ γ * ((sectionClass φ η) ^ n)⁻¹ := by
  have hconj_inv : ∀ δ : FundamentalGroup F x₀,
      inclHom φ x₀ ((monodromyAut φ η)⁻¹ δ) =
        sectionClass φ η * inclHom φ x₀ δ * (sectionClass φ η)⁻¹ := fun δ ↦ by
    have h1 := conj_sectionLoop_inclHom φ η ((monodromyAut φ η)⁻¹ δ)
    have h2 : monodromyAut φ η ((monodromyAut φ η)⁻¹ δ) = δ :=
      (monodromyAut φ η).apply_symm_apply δ
    rw [h2] at h1
    rw [← h1]
    group
  induction n using Int.induction_on generalizing γ with
  | zero => rw [zpow_zero, zpow_zero, inv_one, one_mul, mul_one, MulAut.one_apply]
  | succ k ih =>
    rw [zpow_add_one, MulAut.mul_apply, ih ((monodromyAut φ η)⁻¹ γ), hconj_inv, zpow_add_one]
    group
  | pred k ih =>
    have h1 : inclHom φ x₀ (monodromyAut φ η γ) =
        (sectionClass φ η)⁻¹ * inclHom φ x₀ γ * sectionClass φ η :=
      (conj_sectionLoop_inclHom φ η γ).symm
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, inv_inv, MulAut.mul_apply,
      ih (monodromyAut φ η γ), h1, zpow_add, zpow_neg_one]
    group

/-- The canonical group homomorphism from the cyclic semidirect product
`FreeByCyclic (FundamentalGroup F x₀) (monodromyAut φ η)` to `π₁(MappingTorus φ, incl φ x₀)`
sending `(γ, n)` to `inclHom φ x₀ γ * (sectionClass φ η) ^ n`. -/
def freeByCyclicToFundamentalGroup (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    FreeByCyclic (FundamentalGroup F x₀) (monodromyAut φ η) →*
      FundamentalGroup (MappingTorus φ) (incl φ x₀) :=
  SemidirectProduct.lift (inclHom φ x₀)
    (zpowersHom _ (sectionClass φ η)) fun g ↦ by
      obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
      refine MonoidHom.ext fun γ ↦ ?_
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        zpowersHom_apply]
      exact inclHom_monodromyAut_inv_zpow φ η n γ

@[simp, grind =]
theorem freeByCyclicToFundamentalGroup_inl (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀)
    (γ : FundamentalGroup F x₀) :
    freeByCyclicToFundamentalGroup φ η (SemidirectProduct.inl γ) = inclHom φ x₀ γ :=
  SemidirectProduct.lift_inl _ _ _ γ

@[simp, grind =]
theorem freeByCyclicToFundamentalGroup_inr_ofAdd (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀)
    (n : ℤ) :
    freeByCyclicToFundamentalGroup φ η (SemidirectProduct.inr (Multiplicative.ofAdd n)) =
      (sectionClass φ η) ^ n := by
  rw [freeByCyclicToFundamentalGroup, SemidirectProduct.lift_inr, zpowersHom_apply, toAdd_ofAdd]

@[simp, grind =]
theorem freeByCyclicToFundamentalGroup_t (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    freeByCyclicToFundamentalGroup φ η (FreeByCyclic.t (monodromyAut φ η)) = sectionClass φ η := by
  rw [FreeByCyclic.t_def, freeByCyclicToFundamentalGroup_inr_ofAdd, zpow_one]

/-- **Semidirect presentation of the fundamental group of a mapping torus.** Given `x₀ : F` and a
path `η : Path (φ x₀) x₀` in `F`, `π₁(MappingTorus φ, incl φ x₀)` is canonically isomorphic to
`FreeByCyclic (FundamentalGroup F x₀) (monodromyAut φ η)` via `(γ, n) ↦ inclHom φ x₀ γ * τ_η ^ n`.
-/
def fundamentalGroupMulEquiv (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    FreeByCyclic (FundamentalGroup F x₀) (monodromyAut φ η) ≃*
      FundamentalGroup (MappingTorus φ) (incl φ x₀) :=
  MulEquiv.ofBijective (freeByCyclicToFundamentalGroup φ η) <| by
    constructor
    · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro w hw
      rw [MonoidHom.mem_ker] at hw
      have hw' : inclHom φ x₀ w.left *
          (sectionClass φ η) ^ (Multiplicative.toAdd w.right) = 1 := by
        calc inclHom φ x₀ w.left * (sectionClass φ η) ^ (Multiplicative.toAdd w.right)
            = freeByCyclicToFundamentalGroup φ η (SemidirectProduct.inl w.left *
                (FreeByCyclic.t (monodromyAut φ η)) ^ (Multiplicative.toAdd w.right)) := by
              rw [map_mul, freeByCyclicToFundamentalGroup_inl, map_zpow,
                freeByCyclicToFundamentalGroup_t]
          _ = freeByCyclicToFundamentalGroup φ η w := by
              rw [FreeByCyclic.eq_inl_mul_t_zpow]
          _ = 1 := hw
      have hproj : projHom φ x₀
          (inclHom φ x₀ w.left * (sectionClass φ η) ^ (Multiplicative.toAdd w.right)) = 1 := by
        rw [hw', map_one]
      rw [map_mul, projHom_inclHom, one_mul, map_zpow, projHom_sectionClass,
        ← ofAdd_zsmul, smul_eq_mul, mul_one] at hproj
      have hright : w.right = 1 := by rw [← ofAdd_toAdd w.right, hproj]
      have hright0 : Multiplicative.toAdd w.right = 0 := by rw [hright, toAdd_one]
      rw [hright0, zpow_zero, mul_one] at hw'
      have hleft : w.left = 1 :=
        inclHom_injective φ x₀ (hw'.trans (map_one (inclHom φ x₀)).symm)
      exact SemidirectProduct.ext (hleft.trans SemidirectProduct.one_left.symm)
        (hright.trans SemidirectProduct.one_right.symm)
    · intro g
      let n : ℤ := Multiplicative.toAdd (projHom φ x₀ g)
      have hg_ker : g * ((sectionClass φ η) ^ n)⁻¹ ∈ (projHom φ x₀).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, projHom_sectionClass,
          ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd, mul_inv_cancel]
      rw [ker_projHom] at hg_ker
      obtain ⟨γ, hγ⟩ := hg_ker
      refine ⟨SemidirectProduct.inl γ * (FreeByCyclic.t (monodromyAut φ η)) ^ n, ?_⟩
      rw [map_mul, freeByCyclicToFundamentalGroup_inl, map_zpow,
        freeByCyclicToFundamentalGroup_t, hγ, inv_mul_cancel_right]

/-- `fundamentalGroupMulEquiv` maps embedded fiber elements `SemidirectProduct.inl γ` to
`inclHom φ x₀ γ`. -/
@[simp, grind =]
theorem fundamentalGroupMulEquiv_inl (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀)
    (γ : FundamentalGroup F x₀) :
    fundamentalGroupMulEquiv φ η (SemidirectProduct.inl γ) = inclHom φ x₀ γ :=
  freeByCyclicToFundamentalGroup_inl φ η γ

/-- `fundamentalGroupMulEquiv` maps the stable letter `FreeByCyclic.t` to `sectionClass φ η`. -/
@[simp, grind =]
theorem fundamentalGroupMulEquiv_t (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    fundamentalGroupMulEquiv φ η (FreeByCyclic.t (monodromyAut φ η)) = sectionClass φ η :=
  freeByCyclicToFundamentalGroup_t φ η

/-- `(fundamentalGroupMulEquiv φ η).symm` maps `inclHom φ x₀ γ` back to `SemidirectProduct.inl γ`.
-/
@[simp, grind =]
theorem fundamentalGroupMulEquiv_symm_inclHom (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀)
    (γ : FundamentalGroup F x₀) :
    (fundamentalGroupMulEquiv φ η).symm (inclHom φ x₀ γ) = SemidirectProduct.inl γ :=
  (fundamentalGroupMulEquiv φ η).symm_apply_eq.mpr (fundamentalGroupMulEquiv_inl φ η γ).symm

/-- `(fundamentalGroupMulEquiv φ η).symm` maps `sectionClass φ η` back to `FreeByCyclic.t`. -/
@[simp, grind =]
theorem fundamentalGroupMulEquiv_symm_sectionClass (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀) :
    (fundamentalGroupMulEquiv φ η).symm (sectionClass φ η) = FreeByCyclic.t (monodromyAut φ η) :=
  (fundamentalGroupMulEquiv φ η).symm_apply_eq.mpr (fundamentalGroupMulEquiv_t φ η).symm

/-- `projHom φ x₀` composed with `fundamentalGroupMulEquiv φ η` recovers
`SemidirectProduct.rightHom`. -/
@[simp, grind =]
theorem projHom_fundamentalGroupMulEquiv (φ : F ≃ₜ F) {x₀ : F} (η : Path (φ x₀) x₀)
    (w : FreeByCyclic (FundamentalGroup F x₀) (monodromyAut φ η)) :
    projHom φ x₀ (fundamentalGroupMulEquiv φ η w) = SemidirectProduct.rightHom w := by
  conv_lhs => rw [← FreeByCyclic.eq_inl_mul_t_zpow (monodromyAut φ η) w]
  rw [map_mul, fundamentalGroupMulEquiv_inl, map_zpow, fundamentalGroupMulEquiv_t,
    map_mul, projHom_inclHom, one_mul, map_zpow, projHom_sectionClass, ← ofAdd_zsmul,
    smul_eq_mul, mul_one, ofAdd_toAdd]
  rfl

end

end FundamentalGroup

end PaperLib.MappingTorus
