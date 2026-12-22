module

public import PaperLib.Topology.FiberBundle.PrincipalEquiv.Basic

/-!
# The Gauge Group of a Principal Bundle and Conjugation-Equivariant Maps

Building on `PaperLib.Topology.FiberBundle.PrincipalEquiv.Basic`, this module develops the gauge
automorphism group `GaugeGroup G P` (`Equiv G P P`) of a topological principal `G`-bundle `P → B`,
its canonical group isomorphism `gaugeGroupMulEquivConjEquivariant` with the subgroup
`conjEquivariantSubgroup G P ≤ C(TotalSpace G P, G)` of conjugation-equivariant continuous maps
`P → G`, its specializations to abelian structure groups (`𝒢(P) ≃* C(B, G)`) and trivial or
globally trivialized principal bundles (`𝒢(B × G) ≃* C(B, G)`), and domain-authentic witnesses over
`ℝ` with discrete structure group `ℤˣ`.

## Main declarations

* `Bundle.PrincipalBundle.GaugeGroup`, `Bundle.PrincipalBundle.instGroupGaugeGroup`,
  `Bundle.PrincipalBundle.GaugeGroup.pullbackMonoidHom`,
  `Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv`: the gauge automorphism group `𝒢(P)` under
  composition, functorial pullbacks along continuous base maps, and conjugation isomorphisms
  induced by principal-bundle equivalences.
* `Bundle.PrincipalBundle.conjEquivariantSubgroup`,
  `Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant`,
  `Bundle.PrincipalBundle.conjEquivariantSubgroupMulEquivContinuousMapOfComm`,
  `Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm`,
  `Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv`,
  `Bundle.PrincipalBundle.GlobalTrivialization.gaugeGroupMulEquiv`: the subgroup
  `C_Ad(P, G) ≤ C(TotalSpace G P, G)`, the canonical group isomorphism `𝒢(P) ≃* C_Ad(P, G)`, the
  abelian specialization `𝒢(P) ≃* C(B, G)`, and the trivial-bundle identification
  `𝒢(B × G) ≃* C(B, G)` for arbitrary topological groups.
* `Bundle.PrincipalBundle.realIntUnitsFlipGauge`,
  `Bundle.PrincipalBundle.instNontrivialGaugeGroupRealIntUnits`,
  `Bundle.PrincipalBundle.instNontrivialConjEquivariantSubgroupRealIntUnits`,
  `Bundle.PrincipalBundle.realIntUnitsConstOneMap`,
  `Bundle.PrincipalBundle.not_equivariant_realIntUnitsConstOneMap`,
  `Bundle.PrincipalBundle.not_bijective_realIntUnitsConstOneMap`: nontrivial order-`2` gauge
  witnesses and non-equivariant sharpness witnesses on `ℝ × ℤˣ → ℝ`.
-/

public section

open Bundle MulOpposite Set Topology
open TauCeti (PrincipalBundle)
open TauCeti.PrincipalBundle (Equiv GlobalTrivialization division division_self
  division_smul_left division_smul_right smul_division globalTrivializationEquiv
  globalTrivializationEquiv_def)

namespace Bundle.PrincipalBundle

/-! ### The gauge group and conjugation-equivariant maps -/

section GaugeGroupCore

/-- The gauge group `𝒢(P)` of a principal `G`-bundle `P` over `B`, consisting of all right
`G`-equivariant bundle automorphisms `Equiv G P P` covering `id_B`, with group multiplication given
by composition `(Ψ * Φ)(p) = Ψ(Φ(p))`. -/
abbrev GaugeGroup (G : Type*) [Group G] [TopologicalSpace G] {B : Type*}
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)] :=
  Equiv G P P

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*}
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [TopologicalSpace (TotalSpace G Q)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Gᵐᵒᵖ (Q b)]

/-- Group structure on `GaugeGroup G P` under composition `(Ψ * Φ)(p) = Ψ(Φ(p))`, identity
`Equiv.refl G P`, and inverse `Equiv.symm`. -/
instance instGroupGaugeGroup : Group (GaugeGroup G P) where
  mul Ψ Φ := Φ.trans Ψ
  one := TauCeti.PrincipalBundle.Equiv.refl G P
  inv Φ := Φ.symm
  mul_assoc Θ Ψ Φ := (TauCeti.PrincipalBundle.Equiv.trans_assoc Φ Ψ Θ).symm
  one_mul Φ := TauCeti.PrincipalBundle.Equiv.trans_refl Φ
  mul_one Φ := TauCeti.PrincipalBundle.Equiv.refl_trans Φ
  inv_mul_cancel Φ := TauCeti.PrincipalBundle.Equiv.self_trans_symm Φ

namespace GaugeGroup

/-- Definitional unfolding of the identity element `1 : GaugeGroup G P`. -/
theorem one_def : (1 : GaugeGroup G P) = TauCeti.PrincipalBundle.Equiv.refl G P :=
  (rfl)

/-- Definitional unfolding of multiplication in `GaugeGroup G P`. -/
theorem mul_def (Ψ Φ : GaugeGroup G P) : Ψ * Φ = Φ.trans Ψ :=
  (rfl)

/-- Definitional unfolding of inversion in `GaugeGroup G P`. -/
theorem inv_def (Φ : GaugeGroup G P) : Φ⁻¹ = Φ.symm :=
  (rfl)

/-- Fiberwise action of the identity gauge transformation. -/
@[simp, grind =]
theorem one_equivAt (b : B) (p : P b) :
    (1 : GaugeGroup G P).toEquiv b p = p :=
  (rfl)

/-- Fiberwise action of a product of gauge transformations. -/
@[simp, grind =]
theorem mul_equivAt (Ψ Φ : GaugeGroup G P) (b : B) (p : P b) :
    (Ψ * Φ).toEquiv b p = Ψ.toEquiv b (Φ.toEquiv b p) :=
  (rfl)

/-- Fiberwise action of the inverse of a gauge transformation. -/
@[simp, grind =]
theorem inv_equivAt (Φ : GaugeGroup G P) (b : B) (p : P b) :
    (Φ⁻¹).toEquiv b p = (Φ.toEquiv b).symm p :=
  (rfl)

/-- Total-space homeomorphism of the identity gauge transformation. -/
@[simp]
theorem toHomeomorph_one :
    (1 : GaugeGroup G P).toHomeomorph = Homeomorph.refl (TotalSpace G P) :=
  TauCeti.PrincipalBundle.Equiv.toHomeomorph_refl

/-- Total-space homeomorphism of a product of gauge transformations. -/
@[simp]
theorem toHomeomorph_mul (Ψ Φ : GaugeGroup G P) :
    (Ψ * Φ).toHomeomorph = Φ.toHomeomorph.trans Ψ.toHomeomorph :=
  TauCeti.PrincipalBundle.Equiv.toHomeomorph_trans Φ Ψ

/-- Total-space homeomorphism of the inverse of a gauge transformation. -/
@[simp]
theorem toHomeomorph_inv (Φ : GaugeGroup G P) :
    (Φ⁻¹).toHomeomorph = Φ.toHomeomorph.symm :=
  TauCeti.PrincipalBundle.Equiv.toHomeomorph_symm Φ

/-- Pullback of gauge automorphisms along a continuous base map `f : C(B', B)` as a group
homomorphism `GaugeGroup G P →* GaugeGroup G ((⇑f) *ᵖ P)`. -/
def pullbackMonoidHom {B' : Type*} [TopologicalSpace B] [TopologicalSpace B'] (f : C(B', B)) :
    GaugeGroup G P →* GaugeGroup G ((⇑f) *ᵖ P) where
  toFun Φ := Φ.pullback f
  map_one' := TauCeti.PrincipalBundle.Equiv.pullback_refl f
  map_mul' Ψ Φ := TauCeti.PrincipalBundle.Equiv.pullback_trans Φ Ψ f

/-- Definitional unfolding of `GaugeGroup.pullbackMonoidHom`. -/
theorem pullbackMonoidHom_def {B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
    (f : C(B', B)) :
    (pullbackMonoidHom f : GaugeGroup G P →* GaugeGroup G ((⇑f) *ᵖ P)) =
      { toFun := fun Φ ↦ Φ.pullback f
        map_one' := TauCeti.PrincipalBundle.Equiv.pullback_refl f
        map_mul' := fun Ψ Φ ↦ TauCeti.PrincipalBundle.Equiv.pullback_trans Φ Ψ f } :=
  (rfl)

/-- Evaluation formula for `GaugeGroup.pullbackMonoidHom`. -/
@[simp, grind =]
theorem pullbackMonoidHom_apply {B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
    (f : C(B', B)) (Φ : GaugeGroup G P) :
    pullbackMonoidHom f Φ = Φ.pullback f :=
  (rfl)

end GaugeGroup

/-- Any principal bundle isomorphism `Φ : Equiv G P Q` induces a group isomorphism
`GaugeGroup G P ≃* GaugeGroup G Q` by conjugation `α ↦ (Φ.symm.trans α).trans Φ`. -/
def Equiv.gaugeGroupMulEquiv (Φ : Equiv G P Q) : GaugeGroup G P ≃* GaugeGroup G Q where
  toFun α := (Φ.symm.trans α).trans Φ
  invFun β := (Φ.trans β).trans Φ.symm
  left_inv α := by
    ext b p
    simp
  right_inv β := by
    ext b q
    simp
  map_mul' α₁ α₂ := by
    ext b q
    simp

/-- Definitional unfolding of `Equiv.gaugeGroupMulEquiv`. -/
theorem Equiv.gaugeGroupMulEquiv_def (Φ : Equiv G P Q) :
    Equiv.gaugeGroupMulEquiv Φ =
      { toFun := fun α ↦ (Φ.symm.trans α).trans Φ
        invFun := fun β ↦ (Φ.trans β).trans Φ.symm
        left_inv := fun α ↦ by ext b p; simp
        right_inv := fun β ↦ by ext b q; simp
        map_mul' := fun α₁ α₂ ↦ by ext b q; simp } :=
  (rfl)

/-- Fiberwise evaluation of `Equiv.gaugeGroupMulEquiv`. -/
@[simp, grind =]
theorem Equiv.gaugeGroupMulEquiv_apply_equivAt (Φ : Equiv G P Q) (α : GaugeGroup G P)
    (b : B) (q : Q b) :
    (Equiv.gaugeGroupMulEquiv Φ α).toEquiv b q =
      Φ.toEquiv b (α.toEquiv b ((Φ.toEquiv b).symm q)) := by
  change ((Φ.symm.trans α).trans Φ).toEquiv b q = _
  simp

/-- Fiberwise evaluation of the inverse of `Equiv.gaugeGroupMulEquiv`. -/
@[simp, grind =]
theorem Equiv.gaugeGroupMulEquiv_symm_apply_equivAt (Φ : Equiv G P Q) (β : GaugeGroup G Q)
    (b : B) (p : P b) :
    ((Equiv.gaugeGroupMulEquiv Φ).symm β).toEquiv b p =
      (Φ.toEquiv b).symm (β.toEquiv b (Φ.toEquiv b p)) := by
  change ((Φ.trans β).trans Φ.symm).toEquiv b p = _
  simp

/-- Conjugation by `Equiv.refl` induces the identity automorphism of `GaugeGroup G P`. -/
@[simp]
theorem Equiv.gaugeGroupMulEquiv_refl :
    Equiv.gaugeGroupMulEquiv (TauCeti.PrincipalBundle.Equiv.refl G P) =
      MulEquiv.refl (GaugeGroup G P) := by
  ext α b p
  simp

/-- Conjugation by `Φ.symm` is the inverse of `Equiv.gaugeGroupMulEquiv Φ`. -/
@[simp]
theorem Equiv.gaugeGroupMulEquiv_symm (Φ : Equiv G P Q) :
    Equiv.gaugeGroupMulEquiv Φ.symm = (Equiv.gaugeGroupMulEquiv Φ).symm := by
  ext β b p
  simp

/-- Functoriality of `Equiv.gaugeGroupMulEquiv` under composition `Equiv.trans`. -/
@[simp]
theorem Equiv.gaugeGroupMulEquiv_trans {R : B → Type*}
    [TopologicalSpace (TotalSpace G R)] [∀ b, MulAction Gᵐᵒᵖ (R b)]
    (Φ : Equiv G P Q) (Ψ : Equiv G Q R) :
    Equiv.gaugeGroupMulEquiv (Φ.trans Ψ) =
      (Equiv.gaugeGroupMulEquiv Φ).trans (Equiv.gaugeGroupMulEquiv Ψ) := by
  ext α b r
  simp

end GaugeGroupCore

section ConjEquivariantSubgroup

/-- The subgroup `C_Ad(P, G) ≤ C(TotalSpace G P, G)` of continuous conjugation-equivariant maps
`τ : TotalSpace G P → G` satisfying `τ ⟨b, op g • p⟩ = g⁻¹ * τ ⟨b, p⟩ * g` for all `b`, `p`, and
`g`. -/
def conjEquivariantSubgroup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B : Type*} (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] : Subgroup C(TotalSpace G P, G) where
  carrier := {τ : C(TotalSpace G P, G) |
    ∀ (b : B) (p : P b) (g : G), τ ⟨b, op g • p⟩ = g⁻¹ * τ ⟨b, p⟩ * g}
  mul_mem' {τ₁ τ₂} h₁ h₂ b p g := by
    rw [mul_apply, h₁ b p g, h₂ b p g, mul_apply]
    simp only [mul_assoc, mul_inv_cancel_left]
  one_mem' _ _ g := by
    simp
  inv_mem' {τ} hτ b p g := by
    simp only [inv_apply, hτ b p g, mul_inv_rev, inv_inv, mul_assoc]

/-- Definitional unfolding of `conjEquivariantSubgroup`. -/
theorem conjEquivariantSubgroup_def (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {B : Type*} (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] :
    (conjEquivariantSubgroup G P).carrier =
      {τ : C(TotalSpace G P, G) |
        ∀ (b : B) (p : P b) (g : G), τ ⟨b, op g • p⟩ = g⁻¹ * τ ⟨b, p⟩ * g} :=
  (rfl)

/-- Membership characterization of `conjEquivariantSubgroup G P`. -/
@[simp, grind =]
theorem mem_conjEquivariantSubgroup_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {B : Type*} {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] {τ : C(TotalSpace G P, G)} :
    τ ∈ conjEquivariantSubgroup G P ↔
      ∀ (b : B) (p : P b) (g : G), τ ⟨b, op g • p⟩ = g⁻¹ * τ ⟨b, p⟩ * g :=
  Iff.rfl

end ConjEquivariantSubgroup

section GaugeGroupConjIsomorphism

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- Private construction of the principal bundle automorphism `p ↦ op (τ p) • p` associated to a
conjugation-equivariant continuous map `τ ∈ conjEquivariantSubgroup G P`, with explicit inverse
`p ↦ op (τ p)⁻¹ • p`. -/
private def gaugeOfConjEquivariant (τ : conjEquivariantSubgroup G P) : GaugeGroup G P where
  toEquiv b :=
    { toFun := fun p ↦ op ((τ : C(TotalSpace G P, G)) ⟨b, p⟩) • p
      invFun := fun p ↦ op (((τ : C(TotalSpace G P, G)) ⟨b, p⟩)⁻¹) • p
      left_inv := fun p ↦ by
        dsimp only
        have hτ := mem_conjEquivariantSubgroup_iff.mp τ.property b p
          ((τ : C(TotalSpace G P, G)) ⟨b, p⟩)
        rw [inv_mul_cancel, one_mul] at hτ
        rw [hτ, ← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
      right_inv := fun p ↦ by
        dsimp only
        have hτ := mem_conjEquivariantSubgroup_iff.mp τ.property b p
          (((τ : C(TotalSpace G P, G)) ⟨b, p⟩)⁻¹)
        rw [inv_inv, mul_inv_cancel_right] at hτ
        rw [hτ, ← mul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul] }
  continuous_toFun :=
    Continuous.totalSpaceMk_smul (f := π G P) (p := fun x ↦ x.snd)
      continuous_id (τ : C(TotalSpace G P, G)).continuous
  continuous_invFun :=
    Continuous.totalSpaceMk_smul (f := π G P) (p := fun x ↦ x.snd)
      continuous_id (τ : C(TotalSpace G P, G)).continuous.inv
  map_smul b p g := by
    have hτ := mem_conjEquivariantSubgroup_iff.mp τ.property b p g
    change op ((τ : C(TotalSpace G P, G)) ⟨b, op g • p⟩) • (op g • p) =
      op g • (op ((τ : C(TotalSpace G P, G)) ⟨b, p⟩) • p)
    rw [hτ, ← mul_smul, ← op_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, op_mul,
      mul_smul]

/-- Canonical group isomorphism `Δ_P : GaugeGroup G P ≃* conjEquivariantSubgroup G P` sending each
gauge automorphism `Φ` to the continuous division map `⟨b, p⟩ ↦ division G p (Φ.toEquiv b p)` and
inverting `τ ∈ C_Ad(P, G)` via `⟨b, p⟩ ↦ ⟨b, op (τ ⟨b, p⟩) • p⟩`. -/
noncomputable def gaugeGroupMulEquivConjEquivariant :
    GaugeGroup G P ≃* conjEquivariantSubgroup G P where
  toFun Φ :=
    ⟨⟨fun x ↦ division G x.snd (Φ.toEquiv x.proj x.snd),
        Continuous.division (f := π G P) (p := fun x ↦ x.snd)
          (q := fun x ↦ Φ.toEquiv x.proj x.snd) continuous_id Φ.continuous_toFun⟩,
      fun b p g ↦ by
        change division G (op g • p) (Φ.toEquiv b (op g • p)) =
          g⁻¹ * division G p (Φ.toEquiv b p) * g
        rw [Φ.map_smul, division_smul_right, division_smul_left, mul_assoc]⟩
  invFun := gaugeOfConjEquivariant
  left_inv Φ := by
    ext b p
    exact smul_division p (Φ.toEquiv b p)
  right_inv τ := by
    ext x
    rcases x with ⟨b, p⟩
    change division G p (op ((τ : C(TotalSpace G P, G)) ⟨b, p⟩) • p) =
      (τ : C(TotalSpace G P, G)) ⟨b, p⟩
    rw [division_smul_right, division_self, one_mul]
  map_mul' Ψ Φ := by
    ext x
    rcases x with ⟨b, p⟩
    change division G p ((Ψ * Φ).toEquiv b p) =
      division G p (Ψ.toEquiv b p) * division G p (Φ.toEquiv b p)
    rw [GaugeGroup.mul_equivAt]
    conv_lhs => rw [← smul_division (G := G) p (Φ.toEquiv b p), Ψ.map_smul,
      division_smul_right]

/-- Definitional unfolding of `gaugeGroupMulEquivConjEquivariant` on elements. -/
theorem gaugeGroupMulEquivConjEquivariant_def (Φ : GaugeGroup G P) :
    (gaugeGroupMulEquivConjEquivariant Φ : C(TotalSpace G P, G)) =
      ⟨fun x ↦ division G x.snd (Φ.toEquiv x.proj x.snd),
        Continuous.division (f := π G P) (p := fun x ↦ x.snd)
          (q := fun x ↦ Φ.toEquiv x.proj x.snd) continuous_id Φ.continuous_toFun⟩ :=
  (rfl)

/-- Forward evaluation formula for `gaugeGroupMulEquivConjEquivariant`. -/
@[simp, grind =]
theorem gaugeGroupMulEquivConjEquivariant_apply (Φ : GaugeGroup G P) (x : TotalSpace G P) :
    (gaugeGroupMulEquivConjEquivariant Φ : C(TotalSpace G P, G)) x =
      division G x.snd (Φ.toEquiv x.proj x.snd) :=
  (rfl)

/-- Fiberwise evaluation of the inverse of `gaugeGroupMulEquivConjEquivariant`. -/
@[simp, grind =]
theorem gaugeGroupMulEquivConjEquivariant_symm_apply
    (τ : conjEquivariantSubgroup G P) (b : B) (p : P b) :
    (gaugeGroupMulEquivConjEquivariant.symm τ).toEquiv b p =
      op ((τ : C(TotalSpace G P, G)) ⟨b, p⟩) • p :=
  (rfl)

/-- Fiberwise inverse action of `gaugeGroupMulEquivConjEquivariant.symm τ`. -/
@[simp, grind =]
theorem gaugeGroupMulEquivConjEquivariant_symm_symm_apply
    (τ : conjEquivariantSubgroup G P) (b : B) (p : P b) :
    ((gaugeGroupMulEquivConjEquivariant.symm τ).toEquiv b).symm p =
      op (((τ : C(TotalSpace G P, G)) ⟨b, p⟩)⁻¹) • p :=
  (rfl)

end GaugeGroupConjIsomorphism

/-! ### Abelian structure groups and trivial principal bundles -/

section AbelianGaugeGroup

variable {B G : Type*} [TopologicalSpace B] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- When `G` is commutative, every conjugation-equivariant map `τ ∈ conjEquivariantSubgroup G P` is
constant on each fiber `P b`. -/
theorem conjEquivariant_apply_eq_of_comm (τ : conjEquivariantSubgroup G P)
    (b : B) (p q : P b) :
    (τ : C(TotalSpace G P, G)) ⟨b, p⟩ = (τ : C(TotalSpace G P, G)) ⟨b, q⟩ := by
  have hτ := mem_conjEquivariantSubgroup_iff.mp τ.property b p (division G p q)
  rw [← smul_division (G := G) p q, hτ, mul_comm (division G p q)⁻¹, mul_assoc, inv_mul_cancel,
    mul_one]

/-- When `G` is a topological abelian group, descending along the open quotient map `π G P`
identifies `conjEquivariantSubgroup G P` canonically with `C(B, G)`. -/
noncomputable def conjEquivariantSubgroupMulEquivContinuousMapOfComm :
    conjEquivariantSubgroup G P ≃* C(B, G) where
  toFun τ :=
    { toFun := fun b ↦
        (τ : C(TotalSpace G P, G)) ⟨b, (FiberBundle.homeomorphAt G P b).symm 1⟩
      continuous_toFun := by
        rw [(FiberBundle.isQuotientMap_proj G P).continuous_iff]
        have heq : (fun x : TotalSpace G P ↦
            (τ : C(TotalSpace G P, G)) ⟨x.proj, (FiberBundle.homeomorphAt G P x.proj).symm 1⟩) =
              (τ : C(TotalSpace G P, G)) := by
          funext x
          exact conjEquivariant_apply_eq_of_comm τ x.proj
            ((FiberBundle.homeomorphAt G P x.proj).symm 1) x.snd
        exact heq ▸ (τ : C(TotalSpace G P, G)).continuous }
  invFun f :=
    ⟨f.comp ⟨π G P, FiberBundle.continuous_proj G P⟩, fun b p g ↦ by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [mul_comm g⁻¹, mul_assoc, inv_mul_cancel, mul_one]⟩
  left_inv τ := by
    ext x
    exact conjEquivariant_apply_eq_of_comm τ x.proj
      ((FiberBundle.homeomorphAt G P x.proj).symm 1) x.snd
  right_inv f := by
    ext b
    rfl
  map_mul' τ₁ τ₂ := by
    ext b
    rfl

/-- Evaluation of `conjEquivariantSubgroupMulEquivContinuousMapOfComm` at `b : B` agrees with `τ`
at any chosen point `p : P b` in the fiber over `b`. -/
theorem conjEquivariantSubgroupMulEquivContinuousMapOfComm_apply
    (τ : conjEquivariantSubgroup G P) (b : B) (p : P b) :
    conjEquivariantSubgroupMulEquivContinuousMapOfComm τ b =
      (τ : C(TotalSpace G P, G)) ⟨b, p⟩ :=
  conjEquivariant_apply_eq_of_comm τ b ((FiberBundle.homeomorphAt G P b).symm 1) p

/-- Inverse evaluation formula for `conjEquivariantSubgroupMulEquivContinuousMapOfComm`. -/
@[simp, grind =]
theorem conjEquivariantSubgroupMulEquivContinuousMapOfComm_symm_apply
    (f : C(B, G)) (x : TotalSpace G P) :
    ((conjEquivariantSubgroupMulEquivContinuousMapOfComm (P := P).symm f :
        conjEquivariantSubgroup G P) : C(TotalSpace G P, G)) x = f x.proj :=
  (rfl)

/-- For a topological abelian structure group `G`, the gauge group `GaugeGroup G P` of any
principal `G`-bundle `P` over `B` is canonically isomorphic to `C(B, G)`, with inverse sending
`f : C(B, G)` to the fiberwise translation `⟨b, p⟩ ↦ ⟨b, op (f b) • p⟩`. -/
noncomputable def gaugeGroupMulEquivContinuousMapOfComm :
    GaugeGroup G P ≃* C(B, G) :=
  gaugeGroupMulEquivConjEquivariant.trans conjEquivariantSubgroupMulEquivContinuousMapOfComm

/-- Definitional unfolding of `gaugeGroupMulEquivContinuousMapOfComm`. -/
theorem gaugeGroupMulEquivContinuousMapOfComm_def :
    (gaugeGroupMulEquivContinuousMapOfComm (G := G) (P := P)) =
      gaugeGroupMulEquivConjEquivariant.trans
        conjEquivariantSubgroupMulEquivContinuousMapOfComm :=
  (rfl)

/-- For an abelian topological group `G`, `gaugeGroupMulEquivContinuousMapOfComm Φ b` equals the
division `division G p (Φ.toEquiv b p)` for any point `p : P b` in the fiber over `b`. -/
theorem gaugeGroupMulEquivContinuousMapOfComm_apply
    (Φ : GaugeGroup G P) (b : B) (p : P b) :
    gaugeGroupMulEquivContinuousMapOfComm Φ b = division G p (Φ.toEquiv b p) :=
  conjEquivariantSubgroupMulEquivContinuousMapOfComm_apply
    (gaugeGroupMulEquivConjEquivariant Φ) b p

/-- Inverse fiberwise evaluation formula for `gaugeGroupMulEquivContinuousMapOfComm`. -/
@[simp, grind =]
theorem gaugeGroupMulEquivContinuousMapOfComm_symm_apply
    (f : C(B, G)) (b : B) (p : P b) :
    (gaugeGroupMulEquivContinuousMapOfComm (P := P).symm f).toEquiv b p = op (f b) • p :=
  (rfl)

end AbelianGaugeGroup

section TrivialBundleGaugeGroup

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For an arbitrary (possibly nonabelian) topological group `G`, evaluating along the identity
section `b ↦ (b, 1)` identifies the gauge group `GaugeGroup G (Bundle.Trivial B G)` of the trivial
principal bundle with `C(B, G)`, with inverse acting by left multiplication `(b, g) ↦ (b, a b * g)`.
-/
def gaugeGroupTrivialMulEquiv : GaugeGroup G (Bundle.Trivial B G) ≃* C(B, G) where
  toFun Φ :=
    { toFun := fun b ↦ Φ.toEquiv b 1
      continuous_toFun := by
        have hsec : Continuous fun b : B ↦
            (⟨b, (1 : G)⟩ : TotalSpace G (Bundle.Trivial B G)) :=
          (Bundle.Trivial.homeomorphProd B G).symm.continuous.comp
            (continuous_id.prodMk continuous_const)
        exact continuous_snd.comp
          ((Bundle.Trivial.homeomorphProd B G).continuous.comp (Φ.continuous_toFun.comp hsec)) }
  invFun a :=
    { toEquiv := fun b ↦ _root_.Equiv.mulLeft (a b)
      continuous_toFun := by
        let hp := (Bundle.Trivial.homeomorphProd B G).continuous
        exact (Bundle.Trivial.homeomorphProd B G).symm.continuous.comp
          ((continuous_fst.comp hp).prodMk
            ((a.continuous.comp (continuous_fst.comp hp)).mul (continuous_snd.comp hp)))
      continuous_invFun := by
        let hp := (Bundle.Trivial.homeomorphProd B G).continuous
        exact (Bundle.Trivial.homeomorphProd B G).symm.continuous.comp
          ((continuous_fst.comp hp).prodMk
            ((a.continuous.comp (continuous_fst.comp hp)).inv.mul (continuous_snd.comp hp)))
      map_smul := fun b p g ↦ by
        change a b * (p * g) = a b * p * g
        exact (mul_assoc (a b) p g).symm }
  left_inv Φ := by
    ext b g
    change Φ.toEquiv b 1 * g = Φ.toEquiv b g
    have h := Φ.map_smul b (1 : G) g
    rw [op_smul_eq_mul, op_smul_eq_mul, one_mul] at h
    exact h.symm
  right_inv a := by
    ext b
    exact mul_one (a b)
  map_mul' Ψ Φ := by
    ext b
    change (Ψ * Φ).toEquiv b 1 = Ψ.toEquiv b 1 * Φ.toEquiv b 1
    rw [GaugeGroup.mul_equivAt]
    have h := Ψ.map_smul b (1 : G) (Φ.toEquiv b 1)
    rw [op_smul_eq_mul, op_smul_eq_mul, one_mul] at h
    exact h

/-- Evaluation of `gaugeGroupTrivialMulEquiv` on a gauge automorphism at a base point. -/
@[simp, grind =]
theorem gaugeGroupTrivialMulEquiv_apply (Φ : GaugeGroup G (Bundle.Trivial B G)) (b : B) :
    gaugeGroupTrivialMulEquiv Φ b = Φ.toEquiv b 1 :=
  (rfl)

/-- Inverse fiberwise evaluation formula for `gaugeGroupTrivialMulEquiv`. -/
@[simp, grind =]
theorem gaugeGroupTrivialMulEquiv_symm_apply (a : C(B, G)) (b : B)
    (g : Bundle.Trivial B G b) :
    (gaugeGroupTrivialMulEquiv.symm a).toEquiv b g = a b * g :=
  (rfl)

/-- Relative to any global equivariant trivialization `τ : GlobalTrivialization G P` of a bundle
`P`, conjugation by `globalTrivializationEquiv τ` followed by `gaugeGroupTrivialMulEquiv`
identifies `GaugeGroup G P` with `C(B, G)`. -/
noncomputable def GlobalTrivialization.gaugeGroupMulEquiv
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    (τ : GlobalTrivialization G P) : GaugeGroup G P ≃* C(B, G) :=
  (Equiv.gaugeGroupMulEquiv (globalTrivializationEquiv τ)).trans gaugeGroupTrivialMulEquiv

/-- Definitional unfolding of `GlobalTrivialization.gaugeGroupMulEquiv`. -/
theorem GlobalTrivialization.gaugeGroupMulEquiv_def
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    (τ : GlobalTrivialization G P) :
    GlobalTrivialization.gaugeGroupMulEquiv τ =
      (Equiv.gaugeGroupMulEquiv (globalTrivializationEquiv τ)).trans gaugeGroupTrivialMulEquiv :=
  (rfl)

/-- Forward evaluation formula for `GlobalTrivialization.gaugeGroupMulEquiv`. -/
@[simp, grind =]
theorem GlobalTrivialization.gaugeGroupMulEquiv_apply
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    (τ : GlobalTrivialization G P) (Φ : GaugeGroup G P) (b : B) :
    GlobalTrivialization.gaugeGroupMulEquiv τ Φ b =
      τ.equivAt b (Φ.toEquiv b (τ.sectionValue b)) := by
  rw [gaugeGroupMulEquiv_def, MulEquiv.trans_apply, gaugeGroupTrivialMulEquiv_apply,
    Equiv.gaugeGroupMulEquiv_apply_equivAt, globalTrivializationEquiv_def]
  change τ.toPrincipalEquiv.toEquiv b (Φ.toEquiv b ((τ.toPrincipalEquiv.toEquiv b).symm 1)) =
    τ.equivAt b (Φ.toEquiv b (τ.sectionValue b))
  rw [GlobalTrivialization.toPrincipalEquiv_toEquiv, τ.equivAt_symm_apply b 1, op_one, one_smul]

/-- Inverse fiberwise evaluation formula for `GlobalTrivialization.gaugeGroupMulEquiv`. -/
@[simp, grind =]
theorem GlobalTrivialization.gaugeGroupMulEquiv_symm_apply
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    (τ : GlobalTrivialization G P) (a : C(B, G)) (b : B) (p : P b) :
    ((GlobalTrivialization.gaugeGroupMulEquiv τ).symm a).toEquiv b p =
      (τ.equivAt b).symm (a b * τ.equivAt b p) := by
  rw [gaugeGroupMulEquiv_def, MulEquiv.symm_trans_apply,
    Equiv.gaugeGroupMulEquiv_symm_apply_equivAt, gaugeGroupTrivialMulEquiv_symm_apply,
    globalTrivializationEquiv_def]
  change (τ.toPrincipalEquiv.toEquiv b).symm (a b * τ.toPrincipalEquiv.toEquiv b p) =
    (τ.equivAt b).symm (a b * τ.equivAt b p)
  rw [GlobalTrivialization.toPrincipalEquiv_toEquiv]

end TrivialBundleGaugeGroup

/-! ### Non-vacuity and sharpness witnesses on `ℝ × ℤˣ` -/

section Witnesses

/-- The non-identity gauge automorphism of order `2` on the trivial principal `ℤˣ`-bundle over `ℝ`
acting on fibers by left multiplication by `-1 : ℤˣ`. -/
def realIntUnitsFlipGauge : GaugeGroup ℤˣ (Bundle.Trivial ℝ ℤˣ) :=
  gaugeGroupTrivialMulEquiv.symm (ContinuousMap.const ℝ (-1 : ℤˣ))

/-- Definitional unfolding of `realIntUnitsFlipGauge`. -/
theorem realIntUnitsFlipGauge_def :
    realIntUnitsFlipGauge =
      gaugeGroupTrivialMulEquiv.symm (ContinuousMap.const ℝ (-1 : ℤˣ)) :=
  (rfl)

/-- Fiberwise action of `realIntUnitsFlipGauge`. -/
@[simp, grind =]
theorem realIntUnitsFlipGauge_equivAt (x : ℝ) (g : Bundle.Trivial ℝ ℤˣ x) :
    realIntUnitsFlipGauge.toEquiv x g = (-1 : ℤˣ) * g :=
  (rfl)

/-- `realIntUnitsFlipGauge` is distinct from the identity gauge automorphism `1`. -/
theorem realIntUnitsFlipGauge_ne_one : realIntUnitsFlipGauge ≠ 1 := by
  intro h
  have h0 : realIntUnitsFlipGauge.toEquiv (0 : ℝ) (1 : ℤˣ) =
      (1 : GaugeGroup ℤˣ (Bundle.Trivial ℝ ℤˣ)).toEquiv (0 : ℝ) (1 : ℤˣ) :=
    congrArg (fun Φ ↦ Φ.toEquiv (0 : ℝ) (1 : ℤˣ)) h
  rw [realIntUnitsFlipGauge_equivAt, GaugeGroup.one_equivAt, mul_one] at h0
  exact absurd (congrArg Units.val h0) (by decide)

/-- `realIntUnitsFlipGauge` is an involution in `GaugeGroup ℤˣ (Bundle.Trivial ℝ ℤˣ)`. -/
@[simp]
theorem realIntUnitsFlipGauge_mul_self :
    realIntUnitsFlipGauge * realIntUnitsFlipGauge = 1 := by
  ext x g
  rw [GaugeGroup.mul_equivAt, realIntUnitsFlipGauge_equivAt, realIntUnitsFlipGauge_equivAt,
    ← mul_assoc, GaugeGroup.one_equivAt]
  have hneg : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by decide
  rw [hneg, one_mul]

/-- Non-vacuity witness: the gauge group `GaugeGroup ℤˣ (Bundle.Trivial ℝ ℤˣ)` is nontrivial. -/
instance instNontrivialGaugeGroupRealIntUnits :
    Nontrivial (GaugeGroup ℤˣ (Bundle.Trivial ℝ ℤˣ)) :=
  ⟨⟨realIntUnitsFlipGauge, 1, realIntUnitsFlipGauge_ne_one⟩⟩

/-- Non-vacuity witness: the conjugation-equivariant map group
`conjEquivariantSubgroup ℤˣ (Bundle.Trivial ℝ ℤˣ)` is nontrivial. -/
noncomputable instance instNontrivialConjEquivariantSubgroupRealIntUnits :
    Nontrivial (conjEquivariantSubgroup ℤˣ (Bundle.Trivial ℝ ℤˣ)) :=
  gaugeGroupMulEquivConjEquivariant.toEquiv.symm.nontrivial

/-- The constant fiber map `(x, g) ↦ (x, 1)` on the trivial principal bundle `ℝ × ℤˣ → ℝ`,
used as a sharpness witness for the equivariance hypothesis in `bijective_of_equivariant`. -/
def realIntUnitsConstOneMap (x : ℝ) : Bundle.Trivial ℝ ℤˣ x → Bundle.Trivial ℝ ℤˣ x :=
  Function.const (Bundle.Trivial ℝ ℤˣ x) (1 : ℤˣ)

/-- Definitional unfolding of `realIntUnitsConstOneMap`. -/
theorem realIntUnitsConstOneMap_def (x : ℝ) :
    realIntUnitsConstOneMap x = Function.const (Bundle.Trivial ℝ ℤˣ x) (1 : ℤˣ) :=
  (rfl)

/-- Evaluation formula for `realIntUnitsConstOneMap`. -/
@[simp, grind =]
theorem realIntUnitsConstOneMap_apply (x : ℝ) (g : Bundle.Trivial ℝ ℤˣ x) :
    realIntUnitsConstOneMap x g = (1 : ℤˣ) :=
  (rfl)

/-- The induced total-space map `z ↦ ⟨z.proj, realIntUnitsConstOneMap z.proj z.2⟩` on
`TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ)` is continuous and covers `id_ℝ`. -/
theorem continuous_totalSpace_realIntUnitsConstOneMap :
    Continuous fun z : TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ) ↦
      (⟨z.proj, realIntUnitsConstOneMap z.proj z.snd⟩ : TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ)) := by
  have hp : Continuous fun z : TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ) ↦ z.proj :=
    continuous_fst.comp (Bundle.Trivial.homeomorphProd ℝ ℤˣ).continuous
  exact (Bundle.Trivial.homeomorphProd ℝ ℤˣ).symm.continuous.comp (hp.prodMk continuous_const)

/-- Sharpness witness: `realIntUnitsConstOneMap` fails fiberwise right `ℤˣ`-equivariance. -/
theorem not_equivariant_realIntUnitsConstOneMap :
    ¬ ∀ (x : ℝ) (p : Bundle.Trivial ℝ ℤˣ x) (g : ℤˣ),
      realIntUnitsConstOneMap x (op g • p) = op g • realIntUnitsConstOneMap x p := by
  intro h
  have h0 := h 0 (1 : ℤˣ) (-1 : ℤˣ)
  rw [realIntUnitsConstOneMap_apply, realIntUnitsConstOneMap_apply, op_smul_eq_mul, one_mul] at h0
  exact absurd (congrArg Units.val h0) (by decide)

/-- Sharpness witness: `realIntUnitsConstOneMap` fails to be bijective on every fiber over `ℝ`,
showing that fiberwise right `G`-equivariance cannot be dropped in `bijective_of_equivariant`. -/
theorem not_bijective_realIntUnitsConstOneMap (x : ℝ) :
    ¬ Function.Bijective (realIntUnitsConstOneMap x) := by
  rintro ⟨hinj, _⟩
  have heq : (1 : ℤˣ) = (-1 : ℤˣ) := hinj rfl
  exact absurd (congrArg Units.val heq) (by decide)

end Witnesses

end Bundle.PrincipalBundle

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.PrincipalBundle

@[reducible] alias GaugeGroup := Bundle.PrincipalBundle.GaugeGroup

@[reducible] alias instGroupGaugeGroup := Bundle.PrincipalBundle.instGroupGaugeGroup

alias GaugeGroup.one_def := Bundle.PrincipalBundle.GaugeGroup.one_def

alias GaugeGroup.mul_def := Bundle.PrincipalBundle.GaugeGroup.mul_def

alias GaugeGroup.inv_def := Bundle.PrincipalBundle.GaugeGroup.inv_def

alias GaugeGroup.one_equivAt := Bundle.PrincipalBundle.GaugeGroup.one_equivAt

alias GaugeGroup.mul_equivAt := Bundle.PrincipalBundle.GaugeGroup.mul_equivAt

alias GaugeGroup.inv_equivAt := Bundle.PrincipalBundle.GaugeGroup.inv_equivAt

alias GaugeGroup.toHomeomorph_one := Bundle.PrincipalBundle.GaugeGroup.toHomeomorph_one

alias GaugeGroup.toHomeomorph_mul := Bundle.PrincipalBundle.GaugeGroup.toHomeomorph_mul

alias GaugeGroup.toHomeomorph_inv := Bundle.PrincipalBundle.GaugeGroup.toHomeomorph_inv

@[reducible] alias GaugeGroup.pullbackMonoidHom :=
  Bundle.PrincipalBundle.GaugeGroup.pullbackMonoidHom

alias GaugeGroup.pullbackMonoidHom_def :=
  Bundle.PrincipalBundle.GaugeGroup.pullbackMonoidHom_def

alias GaugeGroup.pullbackMonoidHom_apply :=
  Bundle.PrincipalBundle.GaugeGroup.pullbackMonoidHom_apply

@[reducible] alias Equiv.gaugeGroupMulEquiv :=
  Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv

alias Equiv.gaugeGroupMulEquiv_def := Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv_def

alias Equiv.gaugeGroupMulEquiv_apply_equivAt :=
  Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv_apply_equivAt

alias Equiv.gaugeGroupMulEquiv_symm_apply_equivAt :=
  Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv_symm_apply_equivAt

alias Equiv.gaugeGroupMulEquiv_refl := Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv_refl

alias Equiv.gaugeGroupMulEquiv_symm := Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv_symm

alias Equiv.gaugeGroupMulEquiv_trans := Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv_trans

@[reducible] alias conjEquivariantSubgroup :=
  Bundle.PrincipalBundle.conjEquivariantSubgroup

alias conjEquivariantSubgroup_def := Bundle.PrincipalBundle.conjEquivariantSubgroup_def

alias mem_conjEquivariantSubgroup_iff :=
  Bundle.PrincipalBundle.mem_conjEquivariantSubgroup_iff

@[reducible] alias gaugeGroupMulEquivConjEquivariant :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant

alias gaugeGroupMulEquivConjEquivariant_def :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_def

alias gaugeGroupMulEquivConjEquivariant_apply :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_apply

alias gaugeGroupMulEquivConjEquivariant_symm_apply :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_symm_apply

alias gaugeGroupMulEquivConjEquivariant_symm_symm_apply :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_symm_symm_apply

alias conjEquivariant_apply_eq_of_comm :=
  Bundle.PrincipalBundle.conjEquivariant_apply_eq_of_comm

@[reducible] alias conjEquivariantSubgroupMulEquivContinuousMapOfComm :=
  Bundle.PrincipalBundle.conjEquivariantSubgroupMulEquivContinuousMapOfComm

alias conjEquivariantSubgroupMulEquivContinuousMapOfComm_apply :=
  Bundle.PrincipalBundle.conjEquivariantSubgroupMulEquivContinuousMapOfComm_apply

alias conjEquivariantSubgroupMulEquivContinuousMapOfComm_symm_apply :=
  Bundle.PrincipalBundle.conjEquivariantSubgroupMulEquivContinuousMapOfComm_symm_apply

@[reducible] alias gaugeGroupMulEquivContinuousMapOfComm :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm

alias gaugeGroupMulEquivContinuousMapOfComm_def :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_def

alias gaugeGroupMulEquivContinuousMapOfComm_apply :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_apply

alias gaugeGroupMulEquivContinuousMapOfComm_symm_apply :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_symm_apply

@[reducible] alias gaugeGroupTrivialMulEquiv :=
  Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv

alias gaugeGroupTrivialMulEquiv_apply :=
  Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv_apply

alias gaugeGroupTrivialMulEquiv_symm_apply :=
  Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv_symm_apply

@[reducible] alias GlobalTrivialization.gaugeGroupMulEquiv :=
  Bundle.PrincipalBundle.GlobalTrivialization.gaugeGroupMulEquiv

alias GlobalTrivialization.gaugeGroupMulEquiv_def :=
  Bundle.PrincipalBundle.GlobalTrivialization.gaugeGroupMulEquiv_def

alias GlobalTrivialization.gaugeGroupMulEquiv_apply :=
  Bundle.PrincipalBundle.GlobalTrivialization.gaugeGroupMulEquiv_apply

alias GlobalTrivialization.gaugeGroupMulEquiv_symm_apply :=
  Bundle.PrincipalBundle.GlobalTrivialization.gaugeGroupMulEquiv_symm_apply

@[reducible] alias realIntUnitsFlipGauge :=
  Bundle.PrincipalBundle.realIntUnitsFlipGauge

alias realIntUnitsFlipGauge_def := Bundle.PrincipalBundle.realIntUnitsFlipGauge_def

alias realIntUnitsFlipGauge_equivAt := Bundle.PrincipalBundle.realIntUnitsFlipGauge_equivAt

alias realIntUnitsFlipGauge_ne_one := Bundle.PrincipalBundle.realIntUnitsFlipGauge_ne_one

alias realIntUnitsFlipGauge_mul_self := Bundle.PrincipalBundle.realIntUnitsFlipGauge_mul_self

alias instNontrivialGaugeGroupRealIntUnits :=
  Bundle.PrincipalBundle.instNontrivialGaugeGroupRealIntUnits

alias instNontrivialConjEquivariantSubgroupRealIntUnits :=
  Bundle.PrincipalBundle.instNontrivialConjEquivariantSubgroupRealIntUnits

@[reducible] alias realIntUnitsConstOneMap :=
  Bundle.PrincipalBundle.realIntUnitsConstOneMap

alias realIntUnitsConstOneMap_def := Bundle.PrincipalBundle.realIntUnitsConstOneMap_def

alias realIntUnitsConstOneMap_apply := Bundle.PrincipalBundle.realIntUnitsConstOneMap_apply

alias continuous_totalSpace_realIntUnitsConstOneMap :=
  Bundle.PrincipalBundle.continuous_totalSpace_realIntUnitsConstOneMap

alias not_equivariant_realIntUnitsConstOneMap :=
  Bundle.PrincipalBundle.not_equivariant_realIntUnitsConstOneMap

alias not_bijective_realIntUnitsConstOneMap :=
  Bundle.PrincipalBundle.not_bijective_realIntUnitsConstOneMap

end TauCeti.PrincipalBundle

