module

public import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.DiscreteLattice
public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Homogeneous Orbits, Invariant Quotient Measures, and Unimodularity of Lattice Groups

We develop the orbit-stabilizer topology and measure theory of subgroup actions by left translation
on homogeneous coset spaces $G / \Gamma$:

1. **Orbit stabilizers and homogeneous measures**: the stabilizer
   $\mathrm{Stab}_L(g\Gamma) = \{l \in L \mid g^{-1} l g \in \Gamma\} \le L$, the injective
   $L$-equivariant coset map $\iota_{L,\Gamma,g} : L / \mathrm{Stab}_L(g\Gamma) \to G / \Gamma$
   onto $L \cdot g\Gamma$, and Borel homogeneous probability measures pushed forward onto closed
   orbits in $G / \Gamma$.
2. **Baire orbit homeomorphism and compact orbits**: when $G / \Gamma$ is Hausdorff and $L$ is
   $\sigma$-compact, the Baire open-mapping theorem upgrades $\iota_{L,\Gamma,g}$ to an
   $L$-equivariant homeomorphism onto any Baire (in particular closed locally compact) orbit, and
   characterizes compact orbits via cocompact stabilizer lattices in $L$ when $\Gamma$ is discrete.
3. **Unimodularity and circle separation**: right translation preserves measurable fundamental
   domains and their Haar covolume, forcing any locally compact group admitting a finite-covolume
   measure lattice to be unimodular; on $\mathbb{R} / \mathbb{Z}$, Dirac and $G$-invariant measures
   are homogeneous whereas symmetric two-point averages at irrational shifts are not.

## Main declarations

- `Dynamics.orbitStabilizerSubgroup`, `Dynamics.homogeneousOrbitMap`: stabilizer subgroup
  $\mathrm{Stab}_L(g\Gamma) \le L$ and equivariant coset map
  $L / \mathrm{Stab}_L(g\Gamma) \to G / \Gamma$.
- `Dynamics.IsHomogeneousProbabilityMeasure`: predicate that a Borel probability measure on
  $G / \Gamma$ is the pushforward along `homogeneousOrbitMap` of an $L$-invariant Borel probability
  measure on $L / \mathrm{Stab}_L(g\Gamma)$ for closed $L \le G$ and closed orbit $L \cdot g\Gamma$.
- `Dynamics.homogeneousOrbitHomeomorph`, `Dynamics.homogeneousOrbitHomeomorphOfIsClosed`:
  $L$-equivariant homeomorphism $L / \mathrm{Stab}_L(g\Gamma) \simeq_t L \cdot g\Gamma$ for Baire
  and closed locally compact orbits of $\sigma$-compact subgroups.
- `Dynamics.isCompact_orbit_iff_compactSpace_quotient`,
  `Dynamics.isCompact_orbit_iff_isCocompactLattice_orbitStabilizerSubgroup`: compact orbit criteria.
- `Dynamics.isFundamentalDomain_preimage_mul_right`,
  `Dynamics.measure_preimage_mul_right_of_isFundamentalDomain`,
  `Dynamics.modularCharacter_eq_one_of_isMeasureLattice`,
  `Dynamics.isMulRightInvariant_of_isMeasureLattice`: right-translated fundamental domains and
  unimodularity of groups admitting `Subgroup.IsMeasureLattice`.
- `Dynamics.isHomogeneousProbabilityMeasure_dirac`,
  `Dynamics.isHomogeneousProbabilityMeasure_of_smulInvariantMeasure`,
  `Dynamics.not_isHomogeneousProbabilityMeasure_twoPoint_of_irrational`,
  `Dynamics.exists_isHomogeneousProbabilityMeasure_intMulSubgroup`,
  `Dynamics.exists_isProbabilityMeasure_not_isHomogeneousProbabilityMeasure_intMulSubgroup`:
  positive homogeneous measure constructions and irrational two-point circle separation on
  `Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup`.
-/

public section

open MeasureTheory Set
open scoped Pointwise Topology ENNReal

namespace Dynamics

/-! ### Orbit stabilizers and homogeneous orbit maps -/

section AlgebraicOrbit

variable {G : Type*} [Group G]

/-- The **orbit stabilizer subgroup** $\mathrm{Stab}_L(g\Gamma) = \{l \in L \mid g^{-1} l g \in
\Gamma\} \le L$ of the left coset $g\Gamma \in G / \Gamma$ under left multiplication by a subgroup
$L \le G$. -/
def orbitStabilizerSubgroup (L Γ : Subgroup G) (g : G) : Subgroup L where
  carrier := {l : L | g⁻¹ * (l : G) * g ∈ Γ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have heq : g⁻¹ * ((a * b : L) : G) * g =
        (g⁻¹ * (a : G) * g) * (g⁻¹ * (b : G) * g) := by simp [mul_assoc]
    rw [mem_ofPred_eq, heq]
    exact Γ.mul_mem ha hb
  inv_mem' {a} ha := by
    have heq : g⁻¹ * ((a⁻¹ : L) : G) * g = (g⁻¹ * (a : G) * g)⁻¹ := by simp [mul_assoc]
    rw [mem_ofPred_eq, heq]
    exact Γ.inv_mem ha

/-- Definitional carrier identity for `Dynamics.orbitStabilizerSubgroup`. -/
theorem orbitStabilizerSubgroup_def (L Γ : Subgroup G) (g : G) :
    (orbitStabilizerSubgroup L Γ g : Set L) = {l : L | g⁻¹ * (l : G) * g ∈ Γ} := by rfl

/-- An element `l : L` belongs to `orbitStabilizerSubgroup L Γ g` if and only if
`g⁻¹ * (l : G) * g ∈ Γ`. -/
@[simp, grind =]
theorem mem_orbitStabilizerSubgroup_iff {L Γ : Subgroup G} {g : G} {l : L} :
    l ∈ orbitStabilizerSubgroup L Γ g ↔ g⁻¹ * (l : G) * g ∈ Γ := by rfl

/-- `orbitStabilizerSubgroup L Γ g` coincides with `MulAction.stabilizer L` of the coset
`QuotientGroup.mk g : G ⧸ Γ`. -/
theorem orbitStabilizerSubgroup_eq_stabilizer (L Γ : Subgroup G) (g : G) :
    orbitStabilizerSubgroup L Γ g = MulAction.stabilizer L (QuotientGroup.mk g : G ⧸ Γ) := by
  ext l
  have hsmul : l • (QuotientGroup.mk g : G ⧸ Γ) = QuotientGroup.mk ((l : G) * g) := rfl
  rw [mem_orbitStabilizerSubgroup_iff, MulAction.mem_stabilizer_iff, hsmul, eq_comm,
    QuotientGroup.eq, ← mul_assoc]

/-- `orbitStabilizerSubgroup L Γ g` is the preimage under `L.subtype : L →* G` of the conjugate
subgroup `ConjAct.toConjAct g • Γ = g Γ g⁻¹`. -/
theorem orbitStabilizerSubgroup_eq_comap_conjAct (L Γ : Subgroup G) (g : G) :
    orbitStabilizerSubgroup L Γ g = (ConjAct.toConjAct g • Γ).comap L.subtype := by
  ext l
  rw [mem_orbitStabilizerSubgroup_iff, Subgroup.mem_comap, Subgroup.coe_subtype,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv]

/-- At the identity element `g = 1`, `orbitStabilizerSubgroup L Γ 1` is `Γ.subgroupOf L`. -/
@[simp, grind =]
theorem orbitStabilizerSubgroup_one (L Γ : Subgroup G) :
    orbitStabilizerSubgroup L Γ 1 = Γ.subgroupOf L := by
  ext l
  simp [Subgroup.mem_subgroupOf]

/-- For `l₁, l₂ : L`, the cosets `((l₁ : G) * g) Γ` and `((l₂ : G) * g) Γ` in `G ⧸ Γ` coincide if
and only if `l₁⁻¹ * l₂ ∈ orbitStabilizerSubgroup L Γ g`. -/
theorem mk_mul_eq_mk_mul_iff_mem_orbitStabilizerSubgroup
    {L Γ : Subgroup G} {g : G} {l₁ l₂ : L} :
    (QuotientGroup.mk ((l₁ : G) * g) : G ⧸ Γ) = QuotientGroup.mk ((l₂ : G) * g) ↔
      l₁⁻¹ * l₂ ∈ orbitStabilizerSubgroup L Γ g := by
  rw [QuotientGroup.eq, mem_orbitStabilizerSubgroup_iff]
  have heq : ((l₁ : G) * g)⁻¹ * ((l₂ : G) * g) =
      g⁻¹ * ((l₁⁻¹ * l₂ : L) : G) * g := by simp [mul_assoc]
  rw [heq]

/-- The **homogeneous orbit map** $\iota_{L,\Gamma,g} : L / \mathrm{Stab}_L(g\Gamma) \to G / \Gamma$
sending the left coset of `l : L` modulo `orbitStabilizerSubgroup L Γ g` to the left coset
`((l : G) * g) Γ` in `G ⧸ Γ`. -/
def homogeneousOrbitMap (L Γ : Subgroup G) (g : G) :
    L ⧸ orbitStabilizerSubgroup L Γ g → G ⧸ Γ :=
  Quotient.lift (fun l : L ↦ QuotientGroup.mk ((l : G) * g)) fun _ _ h ↦
    mk_mul_eq_mk_mul_iff_mem_orbitStabilizerSubgroup.mpr (QuotientGroup.leftRel_apply.mp h)

/-- Definitional unfolding of `Dynamics.homogeneousOrbitMap`. -/
theorem homogeneousOrbitMap_def (L Γ : Subgroup G) (g : G)
    (y : L ⧸ orbitStabilizerSubgroup L Γ g) :
    homogeneousOrbitMap L Γ g y =
      Quotient.lift (fun l : L ↦ QuotientGroup.mk ((l : G) * g))
        (fun _ _ h ↦
          mk_mul_eq_mk_mul_iff_mem_orbitStabilizerSubgroup.mpr (QuotientGroup.leftRel_apply.mp h))
        y := by rfl

/-- `homogeneousOrbitMap L Γ g` sends `QuotientGroup.mk l` to `QuotientGroup.mk ((l : G) * g)`. -/
@[simp, grind =]
theorem homogeneousOrbitMap_mk (L Γ : Subgroup G) (g : G) (l : L) :
    homogeneousOrbitMap L Γ g (QuotientGroup.mk l) = QuotientGroup.mk ((l : G) * g) := by rfl

/-- The homogeneous orbit map `homogeneousOrbitMap L Γ g` is injective. -/
theorem homogeneousOrbitMap_injective (L Γ : Subgroup G) (g : G) :
    Function.Injective (homogeneousOrbitMap L Γ g) := by
  intro y₁ y₂ hy
  obtain ⟨l₁, rfl⟩ := QuotientGroup.mk_surjective y₁
  obtain ⟨l₂, rfl⟩ := QuotientGroup.mk_surjective y₂
  exact QuotientGroup.eq.mpr
    (mk_mul_eq_mk_mul_iff_mem_orbitStabilizerSubgroup.mp hy)

/-- The homogeneous orbit map `homogeneousOrbitMap L Γ g` is `L`-equivariant with respect to left
coset multiplication. -/
@[simp, grind =]
theorem homogeneousOrbitMap_smul (L Γ : Subgroup G) (g : G) (l₀ : L)
    (y : L ⧸ orbitStabilizerSubgroup L Γ g) :
    homogeneousOrbitMap L Γ g (l₀ • y) = l₀ • homogeneousOrbitMap L Γ g y := by
  obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective y
  change homogeneousOrbitMap L Γ g (QuotientGroup.mk (l₀ * l)) = _
  rw [homogeneousOrbitMap_mk, homogeneousOrbitMap_mk]
  change QuotientGroup.mk (((l₀ * l : L) : G) * g) = QuotientGroup.mk ((l₀ : G) * ((l : G) * g))
  rw [Subgroup.coe_mul, mul_assoc]

/-- The range of `homogeneousOrbitMap L Γ g` equals the `L`-orbit of `QuotientGroup.mk g` in
`G ⧸ Γ`. -/
@[simp, grind =]
theorem range_homogeneousOrbitMap_eq_orbit (L Γ : Subgroup G) (g : G) :
    range (homogeneousOrbitMap L Γ g) = MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨l, rfl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨QuotientGroup.mk l, rfl⟩

end AlgebraicOrbit

/-! ### Homogeneous probability measures -/

section HomogeneousMeasureDef

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A Borel measure `ν` on `G ⧸ Γ` is a **homogeneous probability measure** if `G ⧸ Γ` carries its
Borel $\sigma$-algebra, `ν` is a probability measure, and there exist a closed subgroup `L ≤ G`,
an element `g : G` with closed orbit `L • gΓ` in `G ⧸ Γ`, and an `L`-left-invariant Borel
probability measure `μL` on `L ⧸ orbitStabilizerSubgroup L Γ g` pushing forward to `ν` along
`homogeneousOrbitMap L Γ g`. -/
def IsHomogeneousProbabilityMeasure (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    (ν : Measure (G ⧸ Γ)) : Prop :=
  BorelSpace (G ⧸ Γ) ∧
    IsProbabilityMeasure ν ∧
    ∃ (L : Subgroup G) (g : G),
      IsClosed (L : Set G) ∧
      IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) ∧
      ∃ (μL : @Measure (L ⧸ orbitStabilizerSubgroup L Γ g)
          (borel (L ⧸ orbitStabilizerSubgroup L Γ g))),
        @IsProbabilityMeasure _ (borel _) μL ∧
        @SMulInvariantMeasure L (L ⧸ orbitStabilizerSubgroup L Γ g) _ (borel _) μL ∧
        @Measure.map _ _ (borel _) _ (homogeneousOrbitMap L Γ g) μL = ν

/-- Definitional equality unfolding `Dynamics.IsHomogeneousProbabilityMeasure`. -/
theorem isHomogeneousProbabilityMeasure_def (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    (ν : Measure (G ⧸ Γ)) :
    IsHomogeneousProbabilityMeasure Γ ν =
      (BorelSpace (G ⧸ Γ) ∧
        IsProbabilityMeasure ν ∧
        ∃ (L : Subgroup G) (g : G),
          IsClosed (L : Set G) ∧
          IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) ∧
          ∃ (μL : @Measure (L ⧸ orbitStabilizerSubgroup L Γ g)
              (borel (L ⧸ orbitStabilizerSubgroup L Γ g))),
            @IsProbabilityMeasure _ (borel _) μL ∧
            @SMulInvariantMeasure L (L ⧸ orbitStabilizerSubgroup L Γ g) _ (borel _) μL ∧
            @Measure.map _ _ (borel _) _ (homogeneousOrbitMap L Γ g) μL = ν) := by rfl

/-- Logical characterization of `Dynamics.IsHomogeneousProbabilityMeasure` when `G ⧸ Γ` is
equipped with its Borel $\sigma$-algebra. -/
@[simp, grind =]
theorem isHomogeneousProbabilityMeasure_iff (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    [BorelSpace (G ⧸ Γ)] (ν : Measure (G ⧸ Γ)) :
    IsHomogeneousProbabilityMeasure Γ ν ↔
      IsProbabilityMeasure ν ∧
        ∃ (L : Subgroup G) (g : G),
          IsClosed (L : Set G) ∧
          IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) ∧
          ∃ (μL : @Measure (L ⧸ orbitStabilizerSubgroup L Γ g)
              (borel (L ⧸ orbitStabilizerSubgroup L Γ g))),
            @IsProbabilityMeasure _ (borel _) μL ∧
            @SMulInvariantMeasure L (L ⧸ orbitStabilizerSubgroup L Γ g) _ (borel _) μL ∧
            @Measure.map _ _ (borel _) _ (homogeneousOrbitMap L Γ g) μL = ν := by
  rw [isHomogeneousProbabilityMeasure_def]
  exact and_iff_right ‹BorelSpace (G ⧸ Γ)›

/-- Any measure satisfying `IsHomogeneousProbabilityMeasure` lives on a Borel coset space. -/
theorem IsHomogeneousProbabilityMeasure.borelSpace {Γ : Subgroup G} [MeasurableSpace (G ⧸ Γ)]
    {ν : Measure (G ⧸ Γ)} (h : IsHomogeneousProbabilityMeasure Γ ν) : BorelSpace (G ⧸ Γ) :=
  h.1

/-- Any homogeneous probability measure is a probability measure. -/
theorem IsHomogeneousProbabilityMeasure.isProbabilityMeasure {Γ : Subgroup G}
    [MeasurableSpace (G ⧸ Γ)] {ν : Measure (G ⧸ Γ)}
    (h : IsHomogeneousProbabilityMeasure Γ ν) : IsProbabilityMeasure ν :=
  h.2.1

end HomogeneousMeasureDef

/-! ### Baire orbit homeomorphism and compact orbit criterion -/

section BaireOrbit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In a topological group `G`, the homogeneous orbit map `homogeneousOrbitMap L Γ g` is
continuous. -/
theorem continuous_homogeneousOrbitMap (L Γ : Subgroup G) (g : G) :
    Continuous (homogeneousOrbitMap L Γ g) :=
  (QuotientGroup.isQuotientMap_mk (orbitStabilizerSubgroup L Γ g)).continuous_iff.mpr <|
    QuotientGroup.continuous_mk.comp ((continuous_mul_const g).comp continuous_subtypeVal)

/-- **Baire orbit homeomorphism.** If `G` is a topological group, `G ⧸ Γ` is Hausdorff, `L ≤ G`
is $\sigma$-compact, and `MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)` is a Baire space, then
`homogeneousOrbitMap L Γ g` restricts in codomain to a homeomorphism from
`L ⧸ orbitStabilizerSubgroup L Γ g` onto `L • gΓ`. -/
noncomputable def homogeneousOrbitHomeomorph (L Γ : Subgroup G) (g : G) [T2Space (G ⧸ Γ)]
    [SigmaCompactSpace L] [BaireSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))] :
    (L ⧸ orbitStabilizerSubgroup L Γ g) ≃ₜ
      MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ) :=
  let f : L ⧸ orbitStabilizerSubgroup L Γ g →
      MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ) := fun y ↦
    ⟨homogeneousOrbitMap L Γ g y,
      range_homogeneousOrbitMap_eq_orbit L Γ g ▸ mem_range_self y⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun y₁ y₂ h ↦ homogeneousOrbitMap_injective L Γ g (congrArg Subtype.val h),
      fun ⟨x, hx⟩ ↦ by
        rw [← range_homogeneousOrbitMap_eq_orbit L Γ g] at hx
        obtain ⟨y, rfl⟩ := hx
        exact ⟨y, rfl⟩⟩
  let e := Equiv.ofBijective f hf_bij
  have hf_open : IsOpenMap f := by
    have : ContinuousSMul L (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) :=
      ⟨((continuous_subtypeVal.comp continuous_fst).smul
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩
    have : MulAction.IsPretransitive L (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) :=
      ⟨by
        rintro ⟨_, l₁, rfl⟩ ⟨_, l₂, rfl⟩
        refine ⟨l₂ * l₁⁻¹, Subtype.ext ?_⟩
        change (l₂ * l₁⁻¹ : L) • l₁ • (QuotientGroup.mk g : G ⧸ Γ) =
          l₂ • (QuotientGroup.mk g : G ⧸ Γ)
        rw [← mul_smul, inv_mul_cancel_right]⟩
    let x₀ : MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ) :=
      ⟨QuotientGroup.mk g, MulAction.mem_orbit_self _⟩
    have hsmul_open : IsOpenMap (fun l : L ↦ l • x₀) := isOpenMap_smul_of_sigmaCompact x₀
    intro U hU
    have heq : f '' U = (fun l : L ↦ l • x₀) '' (QuotientGroup.mk ⁻¹' U) := by
      ext z
      constructor
      · rintro ⟨y, hyU, rfl⟩
        obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective y
        exact ⟨l, hyU, rfl⟩
      · rintro ⟨l, hlU, rfl⟩
        exact ⟨QuotientGroup.mk l, hlU, rfl⟩
    rw [heq]
    exact hsmul_open _ (hU.preimage QuotientGroup.continuous_mk)
  { toEquiv := e
    continuous_toFun := (continuous_homogeneousOrbitMap L Γ g).codRestrict _
    continuous_invFun := continuous_def.mpr fun U hU ↦ by
      change IsOpen (e.symm ⁻¹' U)
      have heq : e.symm ⁻¹' U = f '' U := by
        ext z
        exact ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩,
          by
            rintro ⟨y, hy, rfl⟩
            rw [mem_preimage, show f y = e y from rfl, e.symm_apply_apply]
            exact hy⟩
      rw [heq]
      exact hf_open U hU }

/-- Pointwise evaluation formula for `Dynamics.homogeneousOrbitHomeomorph`. -/
theorem homogeneousOrbitHomeomorph_def (L Γ : Subgroup G) (g : G) [T2Space (G ⧸ Γ)]
    [SigmaCompactSpace L] [BaireSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))]
    (y : L ⧸ orbitStabilizerSubgroup L Γ g) :
    homogeneousOrbitHomeomorph L Γ g y =
      ⟨homogeneousOrbitMap L Γ g y,
        range_homogeneousOrbitMap_eq_orbit L Γ g ▸ mem_range_self y⟩ := by rfl

/-- Coercing `homogeneousOrbitHomeomorph L Γ g y` to `G ⧸ Γ` yields
`homogeneousOrbitMap L Γ g y`. -/
@[simp, grind =]
theorem coe_homogeneousOrbitHomeomorph_apply (L Γ : Subgroup G) (g : G) [T2Space (G ⧸ Γ)]
    [SigmaCompactSpace L] [BaireSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))]
    (y : L ⧸ orbitStabilizerSubgroup L Γ g) :
    (homogeneousOrbitHomeomorph L Γ g y : G ⧸ Γ) = homogeneousOrbitMap L Γ g y := by rfl

/-- Evaluation of `homogeneousOrbitHomeomorph L Γ g` on a coset `QuotientGroup.mk l`. -/
@[simp, grind =]
theorem homogeneousOrbitHomeomorph_mk (L Γ : Subgroup G) (g : G) [T2Space (G ⧸ Γ)]
    [SigmaCompactSpace L] [BaireSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))] (l : L) :
    homogeneousOrbitHomeomorph L Γ g (QuotientGroup.mk l) =
      ⟨QuotientGroup.mk ((l : G) * g), ⟨l, rfl⟩⟩ := by rfl

/-- Evaluation of `(homogeneousOrbitHomeomorph L Γ g).symm` on an orbit element
`((l : G) * g) Γ`. -/
@[simp, grind =]
theorem homogeneousOrbitHomeomorph_symm_mk (L Γ : Subgroup G) (g : G) [T2Space (G ⧸ Γ)]
    [SigmaCompactSpace L] [BaireSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))] (l : L) :
    (homogeneousOrbitHomeomorph L Γ g).symm ⟨QuotientGroup.mk ((l : G) * g), ⟨l, rfl⟩⟩ =
      QuotientGroup.mk l := by
  apply (homogeneousOrbitHomeomorph L Γ g).injective
  rw [Homeomorph.apply_symm_apply, homogeneousOrbitHomeomorph_mk]

/-- `homogeneousOrbitHomeomorph L Γ g` is `L`-equivariant. -/
@[simp, grind =]
theorem homogeneousOrbitHomeomorph_smul (L Γ : Subgroup G) (g : G) [T2Space (G ⧸ Γ)]
    [SigmaCompactSpace L] [BaireSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))]
    (l₀ : L) (y : L ⧸ orbitStabilizerSubgroup L Γ g) :
    homogeneousOrbitHomeomorph L Γ g (l₀ • y) = l₀ • homogeneousOrbitHomeomorph L Γ g y :=
  Subtype.ext (homogeneousOrbitMap_smul L Γ g l₀ y)

/-- `(homogeneousOrbitHomeomorph L Γ g).symm` is `L`-equivariant. -/
@[simp, grind =]
theorem homogeneousOrbitHomeomorph_symm_smul (L Γ : Subgroup G) (g : G) [T2Space (G ⧸ Γ)]
    [SigmaCompactSpace L] [BaireSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))]
    (l₀ : L) (z : MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) :
    (homogeneousOrbitHomeomorph L Γ g).symm (l₀ • z) =
      l₀ • (homogeneousOrbitHomeomorph L Γ g).symm z := by
  apply (homogeneousOrbitHomeomorph L Γ g).injective
  rw [Homeomorph.apply_symm_apply, homogeneousOrbitHomeomorph_smul, Homeomorph.apply_symm_apply]

/-- **Closed orbit homeomorphism in locally compact Hausdorff coset spaces.** When `G ⧸ Γ` is
locally compact Hausdorff, `L ≤ G` is $\sigma$-compact, and the orbit `L • gΓ` is closed in
`G ⧸ Γ`, the orbit inherits local compactness and the Baire property, so `homogeneousOrbitMap`
restricts to an `L`-equivariant homeomorphism onto `L • gΓ`. -/
noncomputable def homogeneousOrbitHomeomorphOfIsClosed {L Γ : Subgroup G} {g : G}
    [T2Space (G ⧸ Γ)] [LocallyCompactSpace (G ⧸ Γ)] [SigmaCompactSpace L]
    (hClosed : IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))) :
    (L ⧸ orbitStabilizerSubgroup L Γ g) ≃ₜ
      MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ) :=
  have : LocallyCompactSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) :=
    hClosed.locallyCompactSpace
  have : BaireSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) :=
    BaireSpace.of_t2Space_locallyCompactSpace
  homogeneousOrbitHomeomorph L Γ g

/-- Definitional relation between `homogeneousOrbitHomeomorphOfIsClosed` and
`homogeneousOrbitMap`. -/
theorem homogeneousOrbitHomeomorphOfIsClosed_def {L Γ : Subgroup G} {g : G}
    [T2Space (G ⧸ Γ)] [LocallyCompactSpace (G ⧸ Γ)] [SigmaCompactSpace L]
    (hClosed : IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)))
    (y : L ⧸ orbitStabilizerSubgroup L Γ g) :
    homogeneousOrbitHomeomorphOfIsClosed hClosed y =
      ⟨homogeneousOrbitMap L Γ g y,
        range_homogeneousOrbitMap_eq_orbit L Γ g ▸ mem_range_self y⟩ := by rfl

/-- Coercing `homogeneousOrbitHomeomorphOfIsClosed hClosed y` to `G ⧸ Γ` yields
`homogeneousOrbitMap L Γ g y`. -/
@[simp, grind =]
theorem coe_homogeneousOrbitHomeomorphOfIsClosed_apply {L Γ : Subgroup G} {g : G}
    [T2Space (G ⧸ Γ)] [LocallyCompactSpace (G ⧸ Γ)] [SigmaCompactSpace L]
    (hClosed : IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)))
    (y : L ⧸ orbitStabilizerSubgroup L Γ g) :
    (homogeneousOrbitHomeomorphOfIsClosed hClosed y : G ⧸ Γ) = homogeneousOrbitMap L Γ g y := by rfl

/-- Evaluation of `homogeneousOrbitHomeomorphOfIsClosed` on `QuotientGroup.mk l`. -/
@[simp, grind =]
theorem homogeneousOrbitHomeomorphOfIsClosed_mk {L Γ : Subgroup G} {g : G}
    [T2Space (G ⧸ Γ)] [LocallyCompactSpace (G ⧸ Γ)] [SigmaCompactSpace L]
    (hClosed : IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))) (l : L) :
    homogeneousOrbitHomeomorphOfIsClosed hClosed (QuotientGroup.mk l) =
      ⟨QuotientGroup.mk ((l : G) * g), ⟨l, rfl⟩⟩ := by rfl

/-- Inverse evaluation of `homogeneousOrbitHomeomorphOfIsClosed` on an orbit coset. -/
@[simp, grind =]
theorem homogeneousOrbitHomeomorphOfIsClosed_symm_mk {L Γ : Subgroup G} {g : G}
    [T2Space (G ⧸ Γ)] [LocallyCompactSpace (G ⧸ Γ)] [SigmaCompactSpace L]
    (hClosed : IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))) (l : L) :
    (homogeneousOrbitHomeomorphOfIsClosed hClosed).symm
      ⟨QuotientGroup.mk ((l : G) * g), ⟨l, rfl⟩⟩ = QuotientGroup.mk l := by
  have : LocallyCompactSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) :=
    hClosed.locallyCompactSpace
  have : BaireSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) :=
    BaireSpace.of_t2Space_locallyCompactSpace
  exact homogeneousOrbitHomeomorph_symm_mk L Γ g l

/-- `homogeneousOrbitHomeomorphOfIsClosed` is `L`-equivariant. -/
@[simp, grind =]
theorem homogeneousOrbitHomeomorphOfIsClosed_smul {L Γ : Subgroup G} {g : G}
    [T2Space (G ⧸ Γ)] [LocallyCompactSpace (G ⧸ Γ)] [SigmaCompactSpace L]
    (hClosed : IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)))
    (l₀ : L) (y : L ⧸ orbitStabilizerSubgroup L Γ g) :
    homogeneousOrbitHomeomorphOfIsClosed hClosed (l₀ • y) =
      l₀ • homogeneousOrbitHomeomorphOfIsClosed hClosed y :=
  Subtype.ext (homogeneousOrbitMap_smul L Γ g l₀ y)

/-- **Compact orbit criterion.** When `G` is a topological group, `G ⧸ Γ` is Hausdorff, and
`L ≤ G` is $\sigma$-compact, the orbit `L • gΓ` is compact in `G ⧸ Γ` if and only if the
homogeneous quotient `L ⧸ orbitStabilizerSubgroup L Γ g` is compact. -/
theorem isCompact_orbit_iff_compactSpace_quotient (L Γ : Subgroup G) (g : G)
    [T2Space (G ⧸ Γ)] [SigmaCompactSpace L] :
    IsCompact (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) ↔
      CompactSpace (L ⧸ orbitStabilizerSubgroup L Γ g) := by
  constructor
  · intro hK
    have : CompactSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) :=
      isCompact_iff_compactSpace.mp hK
    have : BaireSpace (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) :=
      BaireSpace.of_t2Space_locallyCompactSpace
    exact (homogeneousOrbitHomeomorph L Γ g).symm.compactSpace
  · intro _
    rw [← range_homogeneousOrbitMap_eq_orbit L Γ g]
    exact isCompact_range (continuous_homogeneousOrbitMap L Γ g)

/-- When `G ⧸ Γ` is Hausdorff and `L ⧸ orbitStabilizerSubgroup L Γ g` is compact, the orbit
`L • gΓ` is closed in `G ⧸ Γ`. -/
theorem isClosed_orbit_of_compactSpace_quotient (L Γ : Subgroup G) (g : G)
    [T2Space (G ⧸ Γ)] [CompactSpace (L ⧸ orbitStabilizerSubgroup L Γ g)] :
    IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) := by
  rw [← range_homogeneousOrbitMap_eq_orbit L Γ g]
  exact (isCompact_range (continuous_homogeneousOrbitMap L Γ g)).isClosed

/-- If `Γ ≤ G` carries the discrete subspace topology, then `orbitStabilizerSubgroup L Γ g`
carries the discrete subspace topology inside `L`. -/
theorem discreteTopology_orbitStabilizerSubgroup (L Γ : Subgroup G) (g : G)
    [DiscreteTopology Γ] : DiscreteTopology (orbitStabilizerSubgroup L Γ g) := by
  rw [discreteTopology_iff_forall_isOpen]
  intro S
  have hS : S = ⋃ u ∈ S, ({u} : Set (orbitStabilizerSubgroup L Γ g)) := by ext u; simp
  rw [hS]
  refine isOpen_biUnion fun u _ ↦ ?_
  let φ : orbitStabilizerSubgroup L Γ g → Γ := fun v ↦
    ⟨g⁻¹ * ((v : L) : G) * g, mem_orbitStabilizerSubgroup_iff.mp v.property⟩
  have hφ_cont : Continuous φ :=
    (((continuous_const.mul (continuous_subtypeVal.comp continuous_subtypeVal)).mul
      continuous_const)).subtype_mk _
  have hpre : ({u} : Set (orbitStabilizerSubgroup L Γ g)) = φ ⁻¹' {φ u} := by
    ext v
    simp only [mem_singleton_iff, mem_preimage]
    refine ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext (Subtype.ext ?_)⟩
    simpa [φ, mul_assoc] using congrArg (fun w : Γ ↦ g * (w : G) * g⁻¹) h
  rw [hpre]
  exact (isOpen_discrete _).preimage hφ_cont

/-- **Cocompact stabilizer characterization of compact orbits.** When `G` is a topological group,
`G ⧸ Γ` is Hausdorff, `L ≤ G` is $\sigma$-compact, and `Γ` is discrete, the orbit `L • gΓ` is
compact if and only if `orbitStabilizerSubgroup L Γ g` is a cocompact lattice in `L`. -/
theorem isCompact_orbit_iff_isCocompactLattice_orbitStabilizerSubgroup (L Γ : Subgroup G) (g : G)
    [T2Space (G ⧸ Γ)] [SigmaCompactSpace L] [DiscreteTopology Γ] :
    IsCompact (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) ↔
      (orbitStabilizerSubgroup L Γ g).IsCocompactLattice := by
  rw [Subgroup.isCocompactLattice_iff, isCompact_orbit_iff_compactSpace_quotient]
  exact ⟨fun h ↦ ⟨discreteTopology_orbitStabilizerSubgroup L Γ g, h⟩, And.right⟩

end BaireOrbit

/-! ### Right-translated fundamental domains and unimodularity of lattice ambient groups -/

section Unimodularity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- For any subgroup `Γ ≤ G`, any measurable fundamental domain `F ⊆ G` for left multiplication
by `Γ` with respect to a regular left Haar measure `μ`, and any `g : G`, the right-translate
preimage `(· * g) ⁻¹' F = F g⁻¹` is again a measurable fundamental domain for `Γ` under `μ`. -/
theorem isFundamentalDomain_preimage_mul_right (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup G} {F : Set G} (hF : IsFundamentalDomain Γ F μ) (g : G) :
    IsFundamentalDomain Γ ((fun x ↦ x * g) ⁻¹' F) μ :=
  hF.preimage_of_equiv (Measure.quasiMeasurePreserving_mul_right_of_regular μ g)
    Function.bijective_id fun γ x ↦ mul_assoc (γ : G) x g

/-- For any countable subgroup `Γ ≤ G`, any measurable fundamental domain `F ⊆ G` for left
multiplication by `Γ` with respect to a regular left Haar measure `μ`, and any `g : G`, the
right-translate preimage `(· * g) ⁻¹' F` has the same `μ`-measure as `F`. -/
theorem measure_preimage_mul_right_of_isFundamentalDomain (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] {Γ : Subgroup G} [Countable Γ] {F : Set G} (hF : IsFundamentalDomain Γ F μ)
    (g : G) : μ ((fun x ↦ x * g) ⁻¹' F) = μ F := by
  have : MeasurableConstSMul Γ G := ⟨fun γ ↦ measurable_const_smul (γ : G)⟩
  have : SMulInvariantMeasure Γ G μ :=
    ⟨fun γ ↦ SMulInvariantMeasure.measure_preimage_smul (γ : G)⟩
  exact (isFundamentalDomain_preimage_mul_right μ hF g).measure_eq hF

/-- **Unimodularity of lattice ambient groups.** If a locally compact topological group `G` admits
a finite-covolume measure lattice `Γ ≤ G` with respect to a regular left Haar measure `μ`, then
the modular character `Measure.modularCharacter` is identically `1` on `G`. -/
theorem modularCharacter_eq_one_of_isMeasureLattice {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup G} (hΓ : Γ.IsMeasureLattice μ) (g : G) :
    Measure.modularCharacter g = 1 := by
  have := hΓ.countable
  have : MeasurableConstSMul Γ G := ⟨fun γ ↦ measurable_const_smul (γ : G)⟩
  have : SMulInvariantMeasure Γ G μ :=
    ⟨fun γ ↦ SMulInvariantMeasure.measure_preimage_smul (γ : G)⟩
  obtain ⟨F, hF⟩ := hΓ.hasFundamentalDomain.ExistsIsFundamentalDomain
  have hcov : covolume Γ G μ = μ F := hF.covolume_eq_volume
  have hF_ne_zero : μ F ≠ 0 := hcov ▸ hΓ.covolume_ne_zero
  have hF_ne_top : μ F ≠ ⊤ := hcov ▸ hΓ.covolume_ne_top
  have hmod : (Measure.modularCharacter g : ℝ≥0∞) * μ F = μ F := by
    rw [← Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular μ g F,
      measure_preimage_mul_right_of_isFundamentalDomain μ hF g]
  exact ENNReal.coe_eq_one.mp ((ENNReal.mul_eq_right hF_ne_zero hF_ne_top).mp hmod)

/-- **Right invariance of Haar measure in lattice ambient groups.** If `G` admits a finite-covolume
measure lattice `Γ ≤ G` with respect to a regular left Haar measure `μ`, then `μ` is also
right-invariant. -/
theorem isMulRightInvariant_of_isMeasureLattice {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup G} (hΓ : Γ.IsMeasureLattice μ) : μ.IsMulRightInvariant :=
  ⟨fun g ↦ by
    rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular μ g,
      modularCharacter_eq_one_of_isMeasureLattice hΓ g, one_smul]⟩

end Unimodularity

/-! ### Positive homogeneous probability measure constructions -/

section PositiveHomogeneousMeasures

/-- In any `T₁` topological group `G` and subgroup `Γ ≤ G` with Hausdorff coset space `G ⧸ Γ`,
every Dirac probability measure `Measure.dirac x` (`x : G ⧸ Γ`) is a homogeneous probability
measure, supported on the singleton orbit of the trivial subgroup `⊥ ≤ G`. -/
theorem isHomogeneousProbabilityMeasure_dirac {G : Type*} [Group G] [TopologicalSpace G]
    [T1Space G] (Γ : Subgroup G) [T2Space (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)]
    [BorelSpace (G ⧸ Γ)] (x : G ⧸ Γ) :
    IsHomogeneousProbabilityMeasure Γ (Measure.dirac x) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [isHomogeneousProbabilityMeasure_iff]
  refine ⟨Measure.dirac.isProbabilityMeasure, ⊥, g, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_bot]
    exact isClosed_singleton
  · have horb : MulAction.orbit (⊥ : Subgroup G) (QuotientGroup.mk g : G ⧸ Γ) =
        {QuotientGroup.mk g} := by
      ext y
      simp only [MulAction.mem_orbit_iff, mem_singleton_iff]
      refine ⟨?_, fun hy ↦ ⟨1, by simp [hy]⟩⟩
      rintro ⟨l, rfl⟩
      rw [Subsingleton.elim l 1, one_smul]
    rw [horb]
    exact isClosed_singleton
  · let Q := (⊥ : Subgroup G) ⧸ orbitStabilizerSubgroup (⊥ : Subgroup G) Γ g
    let _ : MeasurableSpace Q := borel Q
    refine ⟨Measure.dirac (1 : Q), Measure.dirac.isProbabilityMeasure,
      ⟨fun l s _ ↦ by rw [Subsingleton.elim l 1]; simp⟩, ?_⟩
    have hconst : homogeneousOrbitMap (⊥ : Subgroup G) Γ g =
        fun _ : Q ↦ (QuotientGroup.mk g : G ⧸ Γ) := by
      funext q
      obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective q
      rw [Subsingleton.elim l 1, homogeneousOrbitMap_mk, Subgroup.coe_one, one_mul]
    rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- For any topological group `G`, subgroup `Γ ≤ G`, and `G`-left-invariant Borel probability
measure `ν` on `G ⧸ Γ`, `ν` is a homogeneous probability measure, realized on the full orbit of
`⊤ ≤ G` at `1 : G`. -/
theorem isHomogeneousProbabilityMeasure_of_smulInvariantMeasure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    [BorelSpace (G ⧸ Γ)] (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G (G ⧸ Γ) ν] :
    IsHomogeneousProbabilityMeasure Γ ν := by
  rw [isHomogeneousProbabilityMeasure_iff]
  let Q := (⊤ : Subgroup G) ⧸ orbitStabilizerSubgroup (⊤ : Subgroup G) Γ 1
  let e : Q ≃ₜ (G ⧸ Γ) :=
    { toFun := homogeneousOrbitMap (⊤ : Subgroup G) Γ 1
      invFun := Quotient.lift
        (fun h : G ↦ QuotientGroup.mk (⟨h, Subgroup.mem_top h⟩ : (⊤ : Subgroup G)))
        fun h₁ h₂ hh ↦ QuotientGroup.eq.mpr <| by
          rw [mem_orbitStabilizerSubgroup_iff]
          simpa using QuotientGroup.leftRel_apply.mp hh
      left_inv := fun q ↦ by
        obtain ⟨⟨h, _⟩, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (⟨h * 1, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)) = _
        simp
      right_inv := fun x ↦ by
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
        change QuotientGroup.mk (h * 1) = QuotientGroup.mk h
        rw [mul_one]
      continuous_toFun := continuous_homogeneousOrbitMap (⊤ : Subgroup G) Γ 1
      continuous_invFun := (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr <|
        QuotientGroup.continuous_mk.comp (continuous_id.subtype_mk _) }
  have horb : MulAction.orbit (⊤ : Subgroup G) (QuotientGroup.mk (1 : G) : G ⧸ Γ) = univ := by
    rw [← range_homogeneousOrbitMap_eq_orbit]
    exact e.surjective.range_eq
  let _ : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let μL : Measure Q := Measure.map e.symm ν
  have he_meas : Measurable e := e.continuous.measurable
  have he_symm_meas : Measurable e.symm := e.symm.continuous.measurable
  have hμL_prob : IsProbabilityMeasure μL :=
    ⟨by rw [Measure.map_apply he_symm_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμL_inv : SMulInvariantMeasure (⊤ : Subgroup G) Q μL := by
    refine ⟨fun l s hs ↦ ?_⟩
    rw [Measure.map_apply he_symm_meas (hs.preimage (continuous_const_smul l).measurable),
      Measure.map_apply he_symm_meas hs]
    have hpre :
        e.symm ⁻¹' ((l • ·) ⁻¹' s) = ((l : G) • ·) ⁻¹' (e.symm ⁻¹' s) := by
      ext x
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
      exact Iff.rfl
    rw [hpre]
    exact SMulInvariantMeasure.measure_preimage_smul (l : G) (hs.preimage he_symm_meas)
  have hmap : Measure.map (homogeneousOrbitMap (⊤ : Subgroup G) Γ 1) μL = ν := by
    change Measure.map e (Measure.map e.symm ν) = ν
    rw [Measure.map_map he_meas he_symm_meas, e.self_comp_symm, Measure.map_id]
  refine ⟨‹IsProbabilityMeasure ν›, ⊤, 1, ?_, horb ▸ isClosed_univ, μL, hμL_prob, hμL_inv, hmap⟩
  rw [Subgroup.coe_top]
  exact isClosed_univ

end PositiveHomogeneousMeasures

/-! ### Circle quotient separation and non-vacuity witnesses -/

section CircleSeparation

/-- `QuotientGroup.intMulSubgroup` carries the discrete subspace topology inside
`Multiplicative ℝ`. -/
theorem discreteTopology_intMulSubgroup : DiscreteTopology QuotientGroup.intMulSubgroup := by
  have hcont_ofAdd : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) := continuous_id
  have hcont_toAdd : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := continuous_id
  have hmem_iff : ∀ x : Multiplicative ℝ,
      x ∈ QuotientGroup.intMulSubgroup ↔ Multiplicative.toAdd x ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    fun x ↦ by
      rw [QuotientGroup.mem_intMulSubgroup_iff, AddSubgroup.mem_zmultiples_iff]
      exact exists_congr fun n ↦ by
        rw [zsmul_one, eq_comm]; exact ⟨fun h ↦ by simpa using congrArg Multiplicative.toAdd h,
          fun h ↦ by simpa using congrArg Multiplicative.ofAdd h⟩
  exact Homeomorph.discreteTopology (X := AddSubgroup.zmultiples (1 : ℝ))
    (Y := QuotientGroup.intMulSubgroup)
    { toFun := fun x ↦ ⟨Multiplicative.ofAdd x.val, (hmem_iff _).mpr x.property⟩
      invFun := fun y ↦ ⟨Multiplicative.toAdd y.val, (hmem_iff _).mp y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (hcont_ofAdd.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (hcont_toAdd.comp continuous_subtypeVal).subtype_mk _ }

end CircleSeparation

end Dynamics

namespace QuotientGroup

/-- `QuotientGroup.intMulSubgroup` is a closed subset of `Multiplicative ℝ`. -/
instance instIsClosedIntMulSubgroup :
    IsClosed (intMulSubgroup : Set (Multiplicative ℝ)) := by
  have := Dynamics.discreteTopology_intMulSubgroup
  exact Subgroup.isClosed_of_discreteTopology

/-- The circle quotient `Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup` is Hausdorff. -/
instance instT2SpaceQuotientIntMulSubgroup :
    T2Space (Multiplicative ℝ ⧸ intMulSubgroup) :=
  QuotientGroup.instT2Space

/-- The canonical quotient measurable space on `Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup`
coincides with its Borel $\sigma$-algebra. -/
instance instBorelSpaceQuotientIntMulSubgroup :
    BorelSpace (Multiplicative ℝ ⧸ intMulSubgroup) := by
  have hhomeo : ℝ ≃ₜ Multiplicative ℝ :=
    { toFun := Multiplicative.ofAdd
      invFun := Multiplicative.toAdd
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  have : PolishSpace (Multiplicative ℝ) := hhomeo.symm.isClosedEmbedding.polishSpace
  have : intMulSubgroup.Normal :=
    ⟨fun n hn g ↦ by rwa [mul_comm g n, mul_inv_cancel_right]⟩
  exact QuotientGroup.borelSpace

end QuotientGroup

namespace Dynamics

section CircleSeparation

/-- For every `α : ℝ`, the equal-weight two-point average
$\frac{1}{2}\delta_{\overline{0}} + \frac{1}{2}\delta_{\overline{\alpha}}$ on
`Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup` is a probability measure. -/
theorem isProbabilityMeasure_twoPointCircleMeasure (α : ℝ) :
    IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) •
          Measure.dirac (QuotientGroup.mk (Multiplicative.ofAdd 0) :
            Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (QuotientGroup.mk (Multiplicative.ofAdd α))) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- **Irrational two-point non-homogeneity on $\mathbb{R} / \mathbb{Z}$.** For every irrational
real number `α`, the two-point probability measure
$\frac{1}{2}\delta_{\overline{0}} + \frac{1}{2}\delta_{\overline{\alpha}}$ on
`Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup` is not a homogeneous probability measure. -/
theorem not_isHomogeneousProbabilityMeasure_twoPoint_of_irrational {α : ℝ}
    (hα : Irrational α) :
    ¬ IsHomogeneousProbabilityMeasure QuotientGroup.intMulSubgroup
      ((2⁻¹ : ℝ≥0∞) •
          Measure.dirac (QuotientGroup.mk (Multiplicative.ofAdd 0) :
            Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (QuotientGroup.mk (Multiplicative.ofAdd α))) := by
  set x₀ : Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup :=
    QuotientGroup.mk (Multiplicative.ofAdd 0)
  set x₁ : Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup :=
    QuotientGroup.mk (Multiplicative.ofAdd α)
  set ν : Measure (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
  intro hhom
  obtain ⟨_, L, g, _, _, μL, _, hμL_inv, hmap⟩ :=
    (isHomogeneousProbabilityMeasure_iff QuotientGroup.intMulSubgroup ν).mp hhom
  have hx_ne : x₀ ≠ x₁ := fun heq ↦ by
    obtain ⟨k, hk⟩ := QuotientGroup.mem_intMulSubgroup_iff.mp (QuotientGroup.eq.mp heq)
    have hval : α = (k : ℝ) := by simpa using congrArg Multiplicative.toAdd hk
    exact hα.ne_int k hval
  let Q := L ⧸ orbitStabilizerSubgroup L QuotientGroup.intMulSubgroup g
  let _ : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  have : SMulInvariantMeasure L Q μL := hμL_inv
  set ι : Q → Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup :=
    homogeneousOrbitMap L QuotientGroup.intMulSubgroup g
  have hι_meas : Measurable ι :=
    (continuous_homogeneousOrbitMap L QuotientGroup.intMulSubgroup g).measurable
  have hι_inj : Function.Injective ι :=
    homogeneousOrbitMap_injective L QuotientGroup.intMulSubgroup g
  have hhalf_ne : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
  have hx₀_meas : MeasurableSet ({x₀} : Set _) := isClosed_singleton.measurableSet
  have hx₁_meas : MeasurableSet ({x₁} : Set _) := isClosed_singleton.measurableSet
  have hν_x₀ : ν {x₀} = 2⁻¹ := by
    simp [ν, Measure.dirac_apply' _ hx₀_meas, indicator_of_mem, indicator_of_notMem, hx_ne.symm]
  have hν_x₁ : ν {x₁} = 2⁻¹ := by
    simp [ν, Measure.dirac_apply' _ hx₁_meas, indicator_of_mem, indicator_of_notMem, hx_ne]
  have hpair_meas : MeasurableSet ({x₀, x₁} : Set _) := hx₀_meas.union hx₁_meas
  have hν_compl : ν ({x₀, x₁} : Set _)ᶜ = 0 := by
    have h0 : x₀ ∉ ({x₀, x₁} : Set _)ᶜ := fun h ↦ h (Or.inl rfl)
    have h1 : x₁ ∉ ({x₀, x₁} : Set _)ᶜ := fun h ↦ h (Or.inr rfl)
    simp [ν, Measure.dirac_apply' _ hpair_meas.compl, indicator_of_notMem, h0, h1]
  have hpre₀_ne : (ι ⁻¹' {x₀}).Nonempty :=
    ne_empty_iff_nonempty.mp fun hemp ↦ hhalf_ne <| by
      rw [← hν_x₀, ← hmap, Measure.map_apply hι_meas hx₀_meas, hemp, measure_empty]
  have hpre₁_ne : (ι ⁻¹' {x₁}).Nonempty :=
    ne_empty_iff_nonempty.mp fun hemp ↦ hhalf_ne <| by
      rw [← hν_x₁, ← hmap, Measure.map_apply hι_meas hx₁_meas, hemp, measure_empty]
  obtain ⟨y₀, hy₀⟩ := hpre₀_ne
  obtain ⟨y₁, hy₁⟩ := hpre₁_ne
  have hy₀_eq : ι y₀ = x₀ := hy₀
  have hy₁_eq : ι y₁ = x₁ := hy₁
  have hpre_single : ∀ y : Q, ι ⁻¹' {ι y} = {y} := fun y ↦
    ext fun _ ↦ ⟨fun hq ↦ hι_inj hq, fun hq ↦ hq ▸ rfl⟩
  have hmeas_single : ∀ y : Q, MeasurableSet ({y} : Set Q) := fun y ↦ by
    rw [← hpre_single y]
    exact isClosed_singleton.measurableSet.preimage hι_meas
  have hμL_y₁ : μL {y₁} = 2⁻¹ := by
    have hpre₁ : ι ⁻¹' {x₁} = {y₁} := hy₁_eq ▸ hpre_single y₁
    rw [← hpre₁, ← Measure.map_apply hι_meas hx₁_meas, hmap, hν_x₁]
  have hsub_compl : ({y₀, y₁} : Set Q)ᶜ ⊆ ι ⁻¹' ({x₀, x₁} : Set _)ᶜ :=
    fun _ hq hιq ↦ hq (hιq.elim (fun h0 ↦ Or.inl (hι_inj (h0.trans hy₀_eq.symm)))
      (fun h1 ↦ Or.inr (hι_inj (h1.trans hy₁_eq.symm))))
  have hμL_compl : μL ({y₀, y₁} : Set Q)ᶜ = 0 := by
    refine measure_mono_null hsub_compl ?_
    rw [← Measure.map_apply hι_meas hpair_meas.compl, hmap]
    exact hν_compl
  obtain ⟨l₀, rfl⟩ := QuotientGroup.mk_surjective y₀
  obtain ⟨l₁, rfl⟩ := QuotientGroup.mk_surjective y₁
  let l : L := l₁ * l₀⁻¹
  have hl_y₀ : l • (QuotientGroup.mk l₀ : Q) = QuotientGroup.mk l₁ := by
    change QuotientGroup.mk (l * l₀) = QuotientGroup.mk l₁
    rw [inv_mul_cancel_right]
  have hl_x₀ : (l : Multiplicative ℝ) • x₀ = x₁ := by
    change l • x₀ = x₁
    rw [← hy₀_eq, ← hy₁_eq, ← hl_y₀]
    exact (homogeneousOrbitMap_smul L QuotientGroup.intMulSubgroup g l (QuotientGroup.mk l₀)).symm
  let z : Q := l • QuotientGroup.mk l₁
  have hμL_z : μL {z} = 2⁻¹ := by
    have hpre_z : (l • ·) ⁻¹' ({z} : Set Q) = {QuotientGroup.mk l₁} :=
      ext fun _ ↦ ⟨fun h ↦ MulAction.injective l h, fun h ↦ h ▸ rfl⟩
    have hinv_z := SMulInvariantMeasure.measure_preimage_smul l (hmeas_single z) (μ := μL)
    rw [hpre_z, hμL_y₁] at hinv_z
    exact hinv_z.symm
  have hz_mem : z ∈ ({QuotientGroup.mk l₀, QuotientGroup.mk l₁} : Set Q) := by
    by_contra hz_not
    have hle : μL {z} ≤ μL ({QuotientGroup.mk l₀, QuotientGroup.mk l₁} : Set Q)ᶜ :=
      measure_mono (singleton_subset_iff.mpr hz_not)
    rw [hμL_z, hμL_compl] at hle
    exact hhalf_ne (nonpos_iff_eq_zero.mp hle)
  have hl_mem_α : (l : Multiplicative ℝ)⁻¹ * Multiplicative.ofAdd α ∈
      QuotientGroup.intMulSubgroup := by
    have hmk : QuotientGroup.mk ((l : Multiplicative ℝ) * Multiplicative.ofAdd 0) = x₁ :=
      hl_x₀
    simpa [x₁, ofAdd_zero, mul_one] using QuotientGroup.eq.mp hmk
  rcases hz_mem with hz₀ | hz₁
  · have hl_x₁ : (l : Multiplicative ℝ) • x₁ = x₀ := by
      have h :=
        homogeneousOrbitMap_smul L QuotientGroup.intMulSubgroup g l (QuotientGroup.mk l₁)
      change ι z = (l : Multiplicative ℝ) • ι (QuotientGroup.mk l₁) at h
      rw [hz₀, hy₀_eq, hy₁_eq] at h
      exact h.symm
    have hmk₁ : QuotientGroup.mk ((l : Multiplicative ℝ) * Multiplicative.ofAdd α) = x₀ :=
      hl_x₁
    have hl_inv :
        ((l : Multiplicative ℝ) * Multiplicative.ofAdd α)⁻¹ * 1 ∈
          QuotientGroup.intMulSubgroup := by
      simpa [x₀, ofAdd_zero] using QuotientGroup.eq.mp hmk₁
    have hprod := QuotientGroup.intMulSubgroup.mul_mem
      (QuotientGroup.intMulSubgroup.inv_mem hl_inv) hl_mem_α
    have hcalc : (((l : Multiplicative ℝ) * Multiplicative.ofAdd α)⁻¹ * 1)⁻¹ *
        ((l : Multiplicative ℝ)⁻¹ * Multiplicative.ofAdd α) =
        Multiplicative.ofAdd (α + α) := by
      rw [mul_one, inv_inv, ofAdd_add, mul_comm (l : Multiplicative ℝ) (Multiplicative.ofAdd α),
        mul_assoc, mul_inv_cancel_left]
    rw [hcalc] at hprod
    obtain ⟨k, hk⟩ := QuotientGroup.mem_intMulSubgroup_iff.mp hprod
    have hval : α + α = (k : ℝ) := by simpa using congrArg Multiplicative.toAdd hk
    have hrat : α = ((k : ℚ) / 2 : ℚ) := by push_cast; linarith
    exact hα ⟨(k : ℚ) / 2, hrat.symm⟩
  · have hl_x₁ : (l : Multiplicative ℝ) • x₁ = x₁ := by
      have h :=
        homogeneousOrbitMap_smul L QuotientGroup.intMulSubgroup g l (QuotientGroup.mk l₁)
      change ι z = (l : Multiplicative ℝ) • ι (QuotientGroup.mk l₁) at h
      rw [hz₁, hy₁_eq] at h
      exact h.symm
    have hmk₁ : QuotientGroup.mk ((l : Multiplicative ℝ) * Multiplicative.ofAdd α) = x₁ :=
      hl_x₁
    have hl_inv :
        ((l : Multiplicative ℝ) * Multiplicative.ofAdd α)⁻¹ * Multiplicative.ofAdd α ∈
          QuotientGroup.intMulSubgroup := QuotientGroup.eq.mp hmk₁
    have hcalc :
        ((l : Multiplicative ℝ) * Multiplicative.ofAdd α)⁻¹ * Multiplicative.ofAdd α =
          (l : Multiplicative ℝ)⁻¹ := by
      rw [mul_comm (l : Multiplicative ℝ) (Multiplicative.ofAdd α), mul_inv_rev,
        inv_mul_cancel_right]
    rw [hcalc] at hl_inv
    have hα_mem : Multiplicative.ofAdd α ∈ QuotientGroup.intMulSubgroup := by
      have hprod := QuotientGroup.intMulSubgroup.mul_mem
        (QuotientGroup.intMulSubgroup.inv_mem hl_inv) hl_mem_α
      simpa [inv_inv, mul_inv_cancel_left] using hprod
    obtain ⟨k, hk⟩ := QuotientGroup.mem_intMulSubgroup_iff.mp hα_mem
    have hval : α = (k : ℝ) := by simpa using congrArg Multiplicative.toAdd hk
    exact hα.ne_int k hval

/-- **Positive non-vacuity witness** for `Dynamics.IsHomogeneousProbabilityMeasure` on the
nontrivial circle quotient `Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup`. -/
theorem exists_isHomogeneousProbabilityMeasure_intMulSubgroup :
    ∃ ν : Measure (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup),
      IsHomogeneousProbabilityMeasure QuotientGroup.intMulSubgroup ν :=
  ⟨Measure.dirac 1, isHomogeneousProbabilityMeasure_dirac QuotientGroup.intMulSubgroup 1⟩

/-- **Negative non-tautology witness** for `Dynamics.IsHomogeneousProbabilityMeasure` among Borel
probability measures on the nontrivial circle quotient
`Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup`. -/
theorem exists_isProbabilityMeasure_not_isHomogeneousProbabilityMeasure_intMulSubgroup :
    ∃ ν : Measure (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup),
      IsProbabilityMeasure ν ∧
        ¬ IsHomogeneousProbabilityMeasure QuotientGroup.intMulSubgroup ν :=
  ⟨_, isProbabilityMeasure_twoPointCircleMeasure (Real.sqrt 2),
    not_isHomogeneousProbabilityMeasure_twoPoint_of_irrational irrational_sqrt_two⟩

end CircleSeparation

end Dynamics
