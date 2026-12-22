module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.FrobeniusEndomorphism
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.GeneralLinear
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Translation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Power

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedPoints

/-!
# Projective Rational Points, the Projective Line, and Valuative Section Extension

For a commutative ring $R$ and an $R$-module $M$ (with no freeness or finite-generation
assumption), Grothendieck's projective spectrum $\mathrm{Proj}(\mathrm{Sym}_R M)$ is an $R$-scheme
via `TauCeti.SymmetricAlgebra.projToSpec R M`. This module classifies its $L$-rational points over
$\mathrm{Spec}\,R$ for any field $L$ over $R$, specializes to finite coordinate products and
$\mathbb{P}^1_R$, and establishes the valuative equivalence comparing $R$-sections and $K$-rational
points over valuation rings:

- **Projective rational points**: nonzero $v \colon M \to L$ defines $\Phi_v \colon \mathrm{Spec}\,L
  \to \mathrm{Proj}(\mathrm{Sym}_R M)$ (`projPointOfLinearMap`), descending under $L^\times$-scaling
  to $(\mathrm{Proj}(\mathrm{Sym}_R M))(L) \simeq \mathbb{P}_L(\mathrm{Hom}_R(M, L))$
  (`projPointsEquivProjectivization`).
- **Coordinate specialization and $\mathbb{P}^1_R(L)$**: for `[Finite ι]`, `piLinearMapEquiv` gives
  `projPiPointsEquivProjectivization`, specializing (without `DecidableEq L`) to
  `projectiveLine.pointsEquivOnePoint` matching `polynomialChartι R 0` and `infinitySection R`.
- **Valuative section extension**: over a valuation ring $R$ with fraction field $K$,
  `restrictToFractionRing` yields separated injectivity, universally closed surjectivity, and proper
  bijectivity (`valuativeSectionEquiv`), with pullback and projective specializations and nontrivial
  positive/negative witnesses over $\mathbb{Z}_{(2)}$.

## Main declarations

- `TauCeti.SymmetricAlgebra.projPointOfLinearMap`, `projPointOfProjectivization`,
  `projPointsEquivProjectivization`, `piLinearMapEquiv`, `projPiPointsEquivProjectivization`,
  `projSectionsEquivProjectivization`
- `TauCeti.AlgebraicGeometry.projectiveLine.pointsEquivOnePoint`, `sectionsEquivOnePoint`
- `AlgebraicGeometry.Scheme.Hom.restrictToFractionRing`,
  `valuativeSectionEquivOfValuativeCriterion`, `valuativeSectionEquiv`,
  `valuativeSectionEquivOfIsPullback`
- `AlgebraicGeometry.instIsDiscreteValuationRingAtPrimeSpanTwoInt`,
  `exists_section_projectiveLine_intLocTwo_half`,
  `not_surjective_restrictToFractionRing_affineLine_intLocTwo`

## Source correspondence

- `sec:rp-projective-and-valuative`: section overview.
- `def:rp-projective-point-map`: `TauCeti.SymmetricAlgebra.map_irrelevant_lift_eq_top`,
  `projPointOfLinearMap`, `projPointOfLinearMap_eq_awayLift`, `projPointOfLinearMap_projToSpec`.
- `thm:rp-projective-points-equiv`:
  `TauCeti.SymmetricAlgebra.lift_smul_apply_of_mem_homogeneousSubmodule`,
  `projPointOfLinearMap_smul`, `projPointOfProjectivization`,
  `projPointOfLinearMap_apply_mem_basicOpen_ι_iff`, `projPointOfProjectivization_bijective`,
  `projPointsEquivProjectivization`, `piLinearMapEquiv`, `projPiPointsEquivProjectivization`,
  `TauCeti.AlgebraicGeometry.projectiveLine.pointsEquivOnePoint`,
  `coe_pointsEquivOnePoint_symm_infty`, `coe_pointsEquivOnePoint_symm_coe`.
- `thm:rp-valuative-section-equiv`: `AlgebraicGeometry.Scheme.Hom.restrictToFractionRing`,
  `restrictToFractionRing_injective_of_uniqueness`, `restrictToFractionRing_injective`,
  `restrictToFractionRing_surjective_of_existence`, `restrictToFractionRing_surjective`,
  `valuativeSectionEquivOfValuativeCriterion`, `valuativeSectionEquiv`,
  `coe_valuativeSectionEquiv_symm_comp`, `valuativeSectionEquivOfIsPullback`,
  `TauCeti.SymmetricAlgebra.projSectionsEquivProjectivization`,
  `TauCeti.AlgebraicGeometry.projectiveLine.sectionsEquivOnePoint`.

## References

* Sara Checcoli, Arno Fehm, *On Widmer's criteria for the Northcott property*, arXiv:2401.03730
  (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization OnePoint
open scoped Polynomial

/-! ### 1. Homogeneous coordinate morphisms and projective rational points -/

namespace TauCeti.SymmetricAlgebra

universe u v

/-- Scaling $v \colon M \to A$ by $c \in A$ multiplies degree-$d$ symmetric-algebra evaluations by
$c^d$. -/
theorem lift_smul_apply_of_mem_homogeneousSubmodule {R M A : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [CommSemiring A] [Algebra R A] (c : A) (v : M →ₗ[R] A)
    {d : ℕ} {a : _root_.SymmetricAlgebra R M} (ha : a ∈ homogeneousSubmodule R M d) :
    _root_.SymmetricAlgebra.lift (c • v) a = c ^ d * _root_.SymmetricAlgebra.lift v a :=
  AlgHom.apply_eq_pow_mul_of_forall_ι_eq (_root_.SymmetricAlgebra.lift v)
    (_root_.SymmetricAlgebra.lift (c • v)) c (fun m ↦ by simp) ha

section ProjPoints

variable {R M L : Type u} [CommRing R] [AddCommMonoid M] [Module R M] [Field L] [Algebra R L]

/-- For a nonzero $R$-linear map $v \colon M \to L$ into a field $L$ over $R$, the image of the
irrelevant ideal $\mathrm{Sym}_R(M)_+$ generates the unit ideal of $L$. -/
theorem map_irrelevant_lift_eq_top {v : M →ₗ[R] L} (hv : v ≠ 0) :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)).toIdeal.map
      (_root_.SymmetricAlgebra.lift v).toRingHom = ⊤ := by
  obtain ⟨m, hm⟩ : ∃ m : M, v m ≠ 0 := by by_contra! h; exact hv (LinearMap.ext h)
  exact Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
      (ι_mem_homogeneousSubmodule R M m))) (by simpa using hm.isUnit)

/-- The $L$-rational point morphism $\Phi_v \colon \mathrm{Spec}\,L \to
\mathrm{Proj}(\mathrm{Sym}_R M)$ induced by global homogeneous coordinates of $v \neq 0$. -/
noncomputable def projPointOfLinearMap (v : M →ₗ[R] L) (hv : v ≠ 0) :
    Spec (.of L) ⟶ Proj (homogeneousSubmodule R M) :=
  Proj.fromOfGlobalSections (homogeneousSubmodule R M)
    (((Scheme.ΓSpecIso (.of L)).inv.hom).comp (_root_.SymmetricAlgebra.lift v).toRingHom)
    (by rw [← Ideal.map_map, map_irrelevant_lift_eq_top hv, Ideal.map_top])

theorem projPointOfLinearMap_def (v : M →ₗ[R] L) (hv : v ≠ 0) :
    projPointOfLinearMap v hv =
      Proj.fromOfGlobalSections (homogeneousSubmodule R M)
        (((Scheme.ΓSpecIso (.of L)).inv.hom).comp (_root_.SymmetricAlgebra.lift v).toRingHom)
        (by rw [← Ideal.map_map, map_irrelevant_lift_eq_top hv, Ideal.map_top]) := by rfl

/-- On any positive-degree homogeneous chart $D_+(t)$ with $\widetilde{v}(t) \neq 0$,
`projPointOfLinearMap v hv` factors through `HomogeneousLocalization.Away.lift`. -/
theorem projPointOfLinearMap_eq_awayLift_of_mem {v : M →ₗ[R] L} (hv : v ≠ 0)
    {d : ℕ} (hd : 0 < d) {t : _root_.SymmetricAlgebra R M} (ht : t ∈ homogeneousSubmodule R M d)
    (hvt : _root_.SymmetricAlgebra.lift v t ≠ 0) :
    projPointOfLinearMap v hv =
      Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule R M)
        (_root_.SymmetricAlgebra.lift v).toRingHom hvt.isUnit)) ≫
        Proj.awayι (homogeneousSubmodule R M) t ht hd :=
  Proj.fromOfGlobalSections_Spec_eq_awayLift (_root_.SymmetricAlgebra.lift v).toRingHom
    (map_irrelevant_lift_eq_top hv) hd ht hvt.isUnit

/-- On every standard degree-one chart $D_+(\iota(m))$ with $v(m) \neq 0$,
`projPointOfLinearMap v hv` factors through `HomogeneousLocalization.Away.lift`. -/
theorem projPointOfLinearMap_eq_awayLift {v : M →ₗ[R] L} (hv : v ≠ 0) {m : M} (hm : v m ≠ 0) :
    projPointOfLinearMap v hv =
      Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule R M)
        (_root_.SymmetricAlgebra.lift v).toRingHom
        (show IsUnit ((_root_.SymmetricAlgebra.lift v).toRingHom
          (_root_.SymmetricAlgebra.ι R M m)) by simpa using hm.isUnit))) ≫
        Proj.awayι (homogeneousSubmodule R M) (_root_.SymmetricAlgebra.ι R M m)
          (ι_mem_homogeneousSubmodule R M m) one_pos :=
  projPointOfLinearMap_eq_awayLift_of_mem hv one_pos (ι_mem_homogeneousSubmodule R M m)
    (by simpa using hm)

/-- `projPointOfLinearMap v hv` commutes with the structural morphism `projToSpec R M`. -/
@[reassoc (attr := simp)]
theorem projPointOfLinearMap_projToSpec (v : M →ₗ[R] L) (hv : v ≠ 0) :
    projPointOfLinearMap v hv ≫ projToSpec R M =
      Spec.map (CommRingCat.ofHom (algebraMap R L)) := by
  obtain ⟨m, hm⟩ : ∃ m : M, v m ≠ 0 := by by_contra! h; exact hv (LinearMap.ext h)
  rw [projPointOfLinearMap_eq_awayLift hv hm, Category.assoc, awayι_projToSpec,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; ext r; simp [← HomogeneousLocalization.algebraMap_eq]

@[reassoc (attr := simp)]
theorem projPointOfLinearMap_over (v : M →ₗ[R] L) (hv : v ≠ 0) :
    projPointOfLinearMap v hv ≫ (Proj (homogeneousSubmodule R M) ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R L)) := by
  rw [over_eq_projToSpec, projPointOfLinearMap_projToSpec]

/-- For $a \in \mathrm{Sym}^d_R(M)$ with $d > 0$, `projPointOfLinearMap v hv x` lies in $D_+(a)$ if
and only if $\widetilde{v}(a) \neq 0$. -/
theorem projPointOfLinearMap_apply_mem_basicOpen_of_mem (v : M →ₗ[R] L) (hv : v ≠ 0)
    {d : ℕ} (hd : 0 < d) {a : _root_.SymmetricAlgebra R M} (ha : a ∈ homogeneousSubmodule R M d)
    (x : Spec (.of L)) :
    projPointOfLinearMap v hv x ∈ Proj.basicOpen (homogeneousSubmodule R M) a ↔
      _root_.SymmetricAlgebra.lift v a ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m : M, v m ≠ 0 := by by_contra! h; exact hv (LinearMap.ext h)
  have hm_deg := ι_mem_homogeneousSubmodule R M m
  rw [projPointOfLinearMap_eq_awayLift hv hm, Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage,
    Proj.awayι_preimage_basicOpen _ hm_deg one_pos ha hd]
  refine (PrimeSpectrum.mem_basicOpen (Away.isLocalizationElem hm_deg ha) _).trans ?_
  let φ := Away.lift (homogeneousSubmodule R M) (_root_.SymmetricAlgebra.lift v).toRingHom
    (show IsUnit ((_root_.SymmetricAlgebra.lift v).toRingHom
      (_root_.SymmetricAlgebra.ι R M m)) by simpa using hm.isUnit)
  change Away.isLocalizationElem hm_deg ha ∉ Ideal.comap φ (x : PrimeSpectrum L).asIdeal ↔ _
  have hnotMem (b : L) : b ∉ (x : PrimeSpectrum L).asIdeal ↔ b ≠ 0 :=
    ⟨by rintro hb rfl; exact hb (zero_mem _), fun hb hmem ↦
      (x : PrimeSpectrum L).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hb.isUnit)⟩
  rw [Ideal.mem_comap, hnotMem, Away.isLocalizationElem, Away.lift_mk]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pow_one, ne_eq, mul_eq_zero, not_or]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Units.ne_zero _⟩⟩

/-- Basic-open membership on degree-one generators: `projPointOfLinearMap v hv x ∈ D₊(ι m)` iff
`v m ≠ 0`. -/
theorem projPointOfLinearMap_apply_mem_basicOpen_ι_iff (v : M →ₗ[R] L) (hv : v ≠ 0)
    (m : M) (x : Spec (.of L)) :
    projPointOfLinearMap v hv x ∈
      Proj.basicOpen (homogeneousSubmodule R M) (_root_.SymmetricAlgebra.ι R M m) ↔ v m ≠ 0 := by
  simpa using projPointOfLinearMap_apply_mem_basicOpen_of_mem v hv one_pos
    (ι_mem_homogeneousSubmodule R M m) x

@[simp, grind =]
theorem ι_mem_asHomogeneousIdeal_projPointOfLinearMap_iff (v : M →ₗ[R] L) (hv : v ≠ 0)
    (m : M) (x : Spec (.of L)) :
    _root_.SymmetricAlgebra.ι R M m ∈ (projPointOfLinearMap v hv x).asHomogeneousIdeal ↔
      v m = 0 := by
  rw [← not_iff_not, ← Proj.mem_basicOpen, projPointOfLinearMap_apply_mem_basicOpen_ι_iff]

/-- Scaling $v \colon M \to L$ by $c \neq 0$ leaves `projPointOfLinearMap` unchanged. -/
theorem projPointOfLinearMap_smul {v : M →ₗ[R] L} (hv : v ≠ 0) {c : L} (hc : c ≠ 0) :
    projPointOfLinearMap (c • v) (smul_ne_zero hc hv) = projPointOfLinearMap v hv := by
  let u := Units.map ((Scheme.ΓSpecIso (.of L)).inv.hom : L →+* Γ(Spec (.of L), ⊤)).toMonoidHom
    (Units.mk0 c hc)
  exact TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
    (homogeneousSubmodule R M)
    (((Scheme.ΓSpecIso (.of L)).inv.hom).comp (_root_.SymmetricAlgebra.lift v).toRingHom)
    (((Scheme.ΓSpecIso (.of L)).inv.hom).comp (_root_.SymmetricAlgebra.lift (c • v)).toRingHom) u
    (fun n a ha ↦ by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        lift_smul_apply_of_mem_homogeneousSubmodule c v ha, map_mul, map_pow]; rfl)
    (by rw [← Ideal.map_map, map_irrelevant_lift_eq_top hv, Ideal.map_top])

@[simp]
theorem projPointOfLinearMap_units_smul {v : M →ₗ[R] L} (hv : v ≠ 0) (c : Lˣ) {hcv : c • v ≠ 0} :
    projPointOfLinearMap (c • v) hcv = projPointOfLinearMap v hv :=
  projPointOfLinearMap_smul hv (c : Lˣ).ne_zero

/-- Two nonzero $R$-linear maps $v, w \colon M \to L$ define the same projective point morphism if
and only if they differ by a unit $c \in L^\times$. -/
theorem projPointOfLinearMap_eq_iff {v w : M →ₗ[R] L} (hv : v ≠ 0) (hw : w ≠ 0) :
    projPointOfLinearMap v hv = projPointOfLinearMap w hw ↔ ∃ c : Lˣ, c • v = w := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ : ∃ m : M, v m ≠ 0 := by by_contra! hc; exact hv (LinearMap.ext hc)
    have hwm : w m ≠ 0 := by
      rwa [← projPointOfLinearMap_apply_mem_basicOpen_ι_iff w hw m (default : Spec (.of L)), ← h,
        projPointOfLinearMap_apply_mem_basicOpen_ι_iff]
    rw [projPointOfLinearMap_eq_awayLift hv hm, projPointOfLinearMap_eq_awayLift hw hwm,
      Proj.SpecMap_awayLift_awayι_eq_iff _ _ (ι_mem_homogeneousSubmodule R M m)] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, LinearMap.ext fun x ↦ by
      simpa [Units.smul_def] using (hc 1 (_root_.SymmetricAlgebra.ι R M x)
        (ι_mem_homogeneousSubmodule R M x)).symm⟩
  · rintro ⟨c, rfl⟩; exact (projPointOfLinearMap_units_smul hv c).symm

variable (R M L) in
/-- Scale-invariant descent $\Phi_{R, M, L} \colon \mathbb{P}_L(\mathrm{Hom}_R(M, L)) \to
(\mathrm{Proj}(\mathrm{Sym}_R M))(L)$ via `Projectivization.lift`. -/
noncomputable def projPointOfProjectivization :
    Projectivization L (M →ₗ[R] L) →
      {x : Spec (.of L) ⟶ Proj (homogeneousSubmodule R M) //
        x ≫ projToSpec R M = Spec.map (CommRingCat.ofHom (algebraMap R L))} :=
  Projectivization.lift
    (fun v : {v : M →ₗ[R] L // v ≠ 0} ↦
      ⟨projPointOfLinearMap v.val v.property, projPointOfLinearMap_projToSpec v.val v.property⟩)
    (by rintro ⟨_, ha⟩ ⟨b, hb⟩ t rfl; ext1
        exact projPointOfLinearMap_smul hb (by rintro rfl; simp at ha))

theorem projPointOfProjectivization_def (p : Projectivization L (M →ₗ[R] L)) :
    projPointOfProjectivization R M L p =
      Projectivization.lift
        (fun v : {v : M →ₗ[R] L // v ≠ 0} ↦
          ⟨projPointOfLinearMap v.val v.property, projPointOfLinearMap_projToSpec v.val v.property⟩)
        (by rintro ⟨_, ha⟩ ⟨b, hb⟩ t rfl; ext1
            exact projPointOfLinearMap_smul hb (by rintro rfl; simp at ha)) p := by rfl

@[simp, grind =]
theorem projPointOfProjectivization_mk (v : M →ₗ[R] L) (hv : v ≠ 0) :
    projPointOfProjectivization R M L (Projectivization.mk L v hv) =
      ⟨projPointOfLinearMap v hv, projPointOfLinearMap_projToSpec v hv⟩ := by rfl

/-- With no finite-generation or freeness assumption on $M$, `projPointOfProjectivization R M L` is
bijective. -/
theorem projPointOfProjectivization_bijective :
    Function.Bijective (projPointOfProjectivization R M L) := by
  constructor
  · intro p q hpq
    induction p using Projectivization.ind with | h v hv =>
    induction q using Projectivization.ind with | h w hw =>
    obtain ⟨c, rfl⟩ := (projPointOfLinearMap_eq_iff hv hw).mp (congrArg Subtype.val hpq)
    exact (Projectivization.mk_eq_mk_iff L v (c • v) hv hw).mpr ⟨c⁻¹, inv_smul_smul c v⟩
  · rintro ⟨x, hx⟩
    let oL : Spec (.of L) := default
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : M,
        _root_.SymmetricAlgebra.ι R M m₀ ∉ (x oL).asHomogeneousIdeal := by
      by_contra! h
      refine (x oL).not_irrelevant_le ((HomogeneousIdeal.irrelevant_le _).mpr fun n hn t ht ↦ ?_)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
      rw [homogeneousSubmodule, pow_succ'] at ht
      refine (Submodule.mul_le (P := (x oL).asHomogeneousIdeal.toIdeal.restrictScalars R)).mpr
        (fun a ha b _ ↦ ?_) ht
      obtain ⟨c, rfl⟩ := ha; exact Ideal.mul_mem_right b _ (h c)
    have hdeg₀ := ι_mem_homogeneousSubmodule R M m₀
    let ι₀ := Proj.awayι (homogeneousSubmodule R M) (_root_.SymmetricAlgebra.ι R M m₀) hdeg₀ one_pos
    have hrange : Set.range x ⊆ Set.range ι₀ := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z oL, ← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]; exact hm₀
    let u := IsOpenImmersion.lift ι₀ x hrange
    have hu_fac : u ≫ ι₀ = x := IsOpenImmersion.lift_fac ι₀ x hrange
    obtain ⟨ψ₀, hψ₀⟩ := Spec.map_surjective u
    let ψ_ring : Away (homogeneousSubmodule R M) (_root_.SymmetricAlgebra.ι R M m₀) →+* L := ψ₀.hom
    have hu_eq : u = Spec.map (CommRingCat.ofHom ψ_ring) := by rw [← hψ₀]; rfl
    have hcomm (r : R) : ψ_ring (algebraMap R _ r) = algebraMap R L r := by
      have h1 : Spec.map (CommRingCat.ofHom ψ_ring) ≫ ι₀ ≫ projToSpec R M =
          Spec.map (CommRingCat.ofHom (algebraMap R L)) := by
        rw [← Category.assoc, ← hu_eq, hu_fac, hx]
      rw [awayι_projToSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at h1
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h1)) r
    let ψ : Away (homogeneousSubmodule R M) (_root_.SymmetricAlgebra.ι R M m₀) →ₐ[R] L :=
      { ψ_ring with commutes' := hcomm }
    let v : M →ₗ[R] L := ψ.toLinearMap ∘ₗ Away.mkLinearMap hdeg₀ 1 ∘ₗ
      (_root_.SymmetricAlgebra.ι R M).codRestrict (homogeneousSubmodule R M (1 • 1)) (by simp)
    have hv_apply (c : M) :
        ψ (Away.mk _ hdeg₀ 1 (_root_.SymmetricAlgebra.ι R M c) (by simp)) = v c := by simp [v]
    have hv_m₀ : v m₀ = 1 := by
      rw [← hv_apply, show Away.mk _ hdeg₀ 1 (_root_.SymmetricAlgebra.ι R M m₀) (by simp) = 1 from
        val_injective _ (by simp), map_one]
    have hv : v ≠ 0 := fun hv0 ↦
      one_ne_zero (by rw [← hv_m₀, hv0, LinearMap.zero_apply] : (1 : L) = 0)
    have hvm₀_ne : v m₀ ≠ 0 := by rw [hv_m₀]; exact one_ne_zero
    refine ⟨Projectivization.mk L v hv, Subtype.ext ?_⟩
    change projPointOfLinearMap v hv = x
    rw [projPointOfLinearMap_eq_awayLift hv hvm₀_ne, ← hu_fac, hu_eq]
    congr 3; ext z
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (homogeneousSubmodule R M) hdeg₀ z
    rw [Away.lift_mk]
    have hu_one : (show IsUnit ((_root_.SymmetricAlgebra.lift v).toRingHom
        (_root_.SymmetricAlgebra.ι R M m₀)) by simpa using hvm₀_ne.isUnit).unit = 1 := by
      ext; simp [hv_m₀]
    rw [hu_one, one_pow, inv_one, Units.val_one, mul_one]
    exact (ψ.apply_awayMk_eq_lift v hv_apply (by simpa using ha)).symm

variable (R M L) in
/-- **Projective rational points are projectivized linear functionals**: canonical equivalence
between $L$-rational points of $\mathrm{Proj}(\mathrm{Sym}_R M)$ over $\mathrm{Spec}\,R$ and
$\mathbb{P}_L(\mathrm{Hom}_R(M, L))$. -/
noncomputable def projPointsEquivProjectivization :
    {x : Spec (.of L) ⟶ Proj (homogeneousSubmodule R M) //
      x ≫ projToSpec R M = Spec.map (CommRingCat.ofHom (algebraMap R L))} ≃
      Projectivization L (M →ₗ[R] L) :=
  (Equiv.ofBijective (projPointOfProjectivization R M L)
    projPointOfProjectivization_bijective).symm

theorem projPointsEquivProjectivization_def :
    projPointsEquivProjectivization R M L =
      (Equiv.ofBijective (projPointOfProjectivization R M L)
        projPointOfProjectivization_bijective).symm := by rfl

@[simp, grind =]
theorem projPointsEquivProjectivization_symm_mk (v : M →ₗ[R] L) (hv : v ≠ 0) :
    (projPointsEquivProjectivization R M L).symm (Projectivization.mk L v hv) =
      ⟨projPointOfLinearMap v hv, projPointOfLinearMap_projToSpec v hv⟩ := by rfl

@[simp, grind =]
theorem projPointsEquivProjectivization_mk (v : M →ₗ[R] L) (hv : v ≠ 0)
    {h : projPointOfLinearMap v hv ≫ projToSpec R M =
      Spec.map (CommRingCat.ofHom (algebraMap R L))} :
    projPointsEquivProjectivization R M L ⟨projPointOfLinearMap v hv, h⟩ =
      Projectivization.mk L v hv :=
  (projPointsEquivProjectivization R M L).eq_symm_apply.mp rfl

/-- Basic-open membership for an $L$-point $x$ classified by $[v]$. -/
theorem mem_basicOpen_ι_iff_of_projPointsEquivProjectivization
    {x : {x : Spec (.of L) ⟶ Proj (homogeneousSubmodule R M) //
      x ≫ projToSpec R M = Spec.map (CommRingCat.ofHom (algebraMap R L))}}
    {v : M →ₗ[R] L} (hv : v ≠ 0)
    (hx : projPointsEquivProjectivization R M L x = Projectivization.mk L v hv)
    (m : M) (y : Spec (.of L)) :
    x.val y ∈ Proj.basicOpen (homogeneousSubmodule R M) (_root_.SymmetricAlgebra.ι R M m) ↔
      v m ≠ 0 := by
  rw [(projPointsEquivProjectivization R M L).eq_symm_apply.mpr hx,
    projPointsEquivProjectivization_symm_mk, projPointOfLinearMap_apply_mem_basicOpen_ι_iff]

end ProjPoints

/-! ### 2. Free coordinate specialization and rational points of the projective line -/

section PiPoints

private def projectivizationMapEquiv {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) :
    Projectivization K V ≃ Projectivization K W where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv x := by induction x using Projectivization.ind with | h _ _ =>
    simp [Projectivization.map_mk]
  right_inv y := by induction y using Projectivization.ind with | h _ _ =>
    simp [Projectivization.map_mk]

/-- For any finite index type $\iota$ (without `Fintype` or `DecidableEq`), dualizing along
standard coordinate vectors gives $\mathrm{Hom}_R(\iota \to R, L) \simeq_L (\iota \to L)$. -/
noncomputable def piLinearMapEquiv (R : Type*) [Semiring R] (L : Type*) [Semiring L]
    [Module R L] [SMulCommClass R L L] (ι : Type*) [Finite ι] : ((ι → R) →ₗ[R] L) ≃ₗ[L] (ι → L) :=
  let _ := Fintype.ofFinite ι; have := Classical.decEq ι; LinearEquiv.piRing R L ι L

theorem piLinearMapEquiv_def (R : Type*) [Semiring R] (L : Type*) [Semiring L]
    [Module R L] [SMulCommClass R L L] (ι : Type*) [Finite ι] :
    piLinearMapEquiv R L ι =
      (let _ := Fintype.ofFinite ι; have := Classical.decEq ι; LinearEquiv.piRing R L ι L) := by rfl

@[simp, grind =]
theorem piLinearMapEquiv_apply {R L ι : Type*} [Semiring R] [Semiring L] [Module R L]
    [SMulCommClass R L L] [Finite ι] [DecidableEq ι] (v : (ι → R) →ₗ[R] L) (i : ι) :
    piLinearMapEquiv R L ι v i = v (Pi.single i 1) := by
  rw [piLinearMapEquiv_def]; simp only [LinearEquiv.piRing_apply]
  congr 1; ext j; simp [Pi.single_apply]

@[simp, grind =]
theorem piLinearMapEquiv_symm_apply {R L ι : Type*} [Semiring R] [Semiring L] [Module R L]
    [SMulCommClass R L L] [Fintype ι] (c : ι → L) (m : ι → R) :
    (piLinearMapEquiv R L ι).symm c m = ∑ i, m i • c i := by
  rw [piLinearMapEquiv_def]; simp only [LinearEquiv.piRing_symm_apply]
  exact Finset.sum_congr (congrArg (@Finset.univ ι) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

@[simp, grind =]
theorem piLinearMapEquiv_symm_apply_single {R L ι : Type*} [Semiring R] [Semiring L] [Module R L]
    [SMulCommClass R L L] [Finite ι] [DecidableEq ι] (c : ι → L) (i : ι) :
    (piLinearMapEquiv R L ι).symm c (Pi.single i 1) = c i := by
  rw [← piLinearMapEquiv_apply ((piLinearMapEquiv R L ι).symm c) i, LinearEquiv.apply_symm_apply]

variable (R L : Type (max u v)) (ι : Type v) [CommRing R] [Field L] [Algebra R L] [Finite ι]

/-- Canonical equivalence between $L$-points of $\mathrm{Proj}(\mathrm{Sym}_R(\iota \to R))$ over
$\mathrm{Spec}\,R$ and $\mathbb{P}_L(\iota \to L)$ for `[Finite ι]`. -/
noncomputable def projPiPointsEquivProjectivization :
    {x : Spec (.of L) ⟶ Proj (homogeneousSubmodule R (ι → R)) //
      x ≫ projToSpec R (ι → R) = Spec.map (CommRingCat.ofHom (algebraMap R L))} ≃
      Projectivization L (ι → L) :=
  (projPointsEquivProjectivization R (ι → R) L).trans
    (projectivizationMapEquiv (piLinearMapEquiv R L ι))

theorem projPiPointsEquivProjectivization_def
    (x : {x : Spec (.of L) ⟶ Proj (homogeneousSubmodule R (ι → R)) //
      x ≫ projToSpec R (ι → R) = Spec.map (CommRingCat.ofHom (algebraMap R L))}) :
    projPiPointsEquivProjectivization R L ι x =
      Projectivization.map (piLinearMapEquiv R L ι).toLinearMap
        (piLinearMapEquiv R L ι).injective (projPointsEquivProjectivization R (ι → R) L x) := by rfl

@[simp, grind =]
theorem projPiPointsEquivProjectivization_symm_mk (c : ι → L) (hc : c ≠ 0) :
    (projPiPointsEquivProjectivization R L ι).symm (Projectivization.mk L c hc) =
      ⟨projPointOfLinearMap ((piLinearMapEquiv R L ι).symm c)
          (map_zero (piLinearMapEquiv R L ι).symm ▸
            (piLinearMapEquiv R L ι).symm.injective.ne hc),
        projPointOfLinearMap_projToSpec _ _⟩ := by rfl

end PiPoints

end TauCeti.SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

private noncomputable def finTwoProjectivizationEquivOnePoint (K : Type*) [DivisionRing K] :
    Projectivization K (Fin 2 → K) ≃ OnePoint K where
  toFun p :=
    Projectivization.lift (α := OnePoint K)
      (fun u : {v : Fin 2 → K // v ≠ 0} ↦
        have := Classical.propDecidable (u.val 0 = 0)
        if u.val 0 = 0 then ∞ else (((u.val 0)⁻¹ * u.val 1 : K) : OnePoint K))
      (by rintro ⟨_, hv⟩ ⟨w, _⟩ t rfl; classical
          have ht : t ≠ 0 := by rintro rfl; simp at hv
          by_cases h₀ : w 0 = 0 <;> simp [h₀, ht, mul_assoc]) p
  invFun p := p.elim (.mk K ![0, 1] (by simp)) (fun t ↦ .mk K ![1, t] (by simp))
  left_inv p := by
    classical
    induction p using Projectivization.ind with | h w hw =>
    by_cases h₀ : w 0 = 0
    · simp only [Projectivization.lift_mk, h₀, ↓reduceIte, OnePoint.elim_infty,
        Projectivization.mk_eq_mk_iff']
      have hw1 : w 1 ≠ 0 := fun h1 ↦ hw (funext fun i ↦ by fin_cases i <;> simp_all)
      exact ⟨(w 1)⁻¹, funext fun i ↦ by fin_cases i <;> simp [h₀, inv_mul_cancel₀ hw1]⟩
    · simp only [Projectivization.lift_mk, h₀, ↓reduceIte, OnePoint.elim_some,
        Projectivization.mk_eq_mk_iff']
      exact ⟨(w 0)⁻¹, funext fun i ↦ by fin_cases i <;> simp [inv_mul_cancel₀ h₀]⟩
  right_inv p := by classical cases p <;> simp

private theorem specMap_aeval_polynomialChartι_eq_projPoint {R L : Type u} [CommRing R] [Field L]
    [Algebra R L] (i : Fin 2) (t : L) {v : (Fin 2 → R) →ₗ[R] L} (hv : v ≠ 0)
    (hvi : v (Pi.single i 1) = 1) (hvrev : v (Pi.single i.rev 1) = t) :
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := R) t).toRingHom) ≫ polynomialChartι R i =
      SymmetricAlgebra.projPointOfLinearMap v hv := by
  have hlift_coord : _root_.SymmetricAlgebra.lift v (coord R i) = 1 := by
    have h1 := congrArg (_root_.SymmetricAlgebra.lift v)
      (ι_eq_smul_coord_add_smul_coord R i (Pi.single i 1))
    have hrev : (Pi.single i (1 : R) : Fin 2 → R) i.rev = 0 := by fin_cases i <;> simp
    simpa [hrev, hvi] using h1.symm
  have hvc_ne : _root_.SymmetricAlgebra.lift v (coord R i) ≠ 0 := by
    rw [hlift_coord]; exact one_ne_zero
  rw [SymmetricAlgebra.projPointOfLinearMap_eq_awayLift_of_mem hv one_pos (coord_mem R i) hvc_ne,
    polynomialChartι_def, ← Category.assoc, ← Spec.map_comp]
  congr 1; apply congrArg Spec.map; apply CommRingCat.hom_ext; ext z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ (coord_mem R i) z
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingEquiv.toCommRingCatIso_hom,
    RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
    awayEquivPolynomial_mk R i ha, Away.lift_mk]
  have hu_one : hvc_ne.isUnit.unit = 1 := by ext; simp [hlift_coord]
  rw [hu_one, one_pow, inv_one, Units.val_one, mul_one]
  symm
  change _root_.SymmetricAlgebra.lift v a =
    ((Polynomial.aeval (R := R) t).comp (dehomogenize R i)) a
  congr 1; apply _root_.SymmetricAlgebra.algHom_ext; apply LinearMap.ext; intro m
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_ofClass, AlgHom.coe_comp,
    _root_.SymmetricAlgebra.lift_ι_apply]
  rw [ι_eq_smul_coord_add_smul_coord R i m, map_add, map_smul, map_smul,
    dehomogenize_coord_self, dehomogenize_coord_rev, map_add, map_smul, map_smul,
    Polynomial.aeval_one, Polynomial.aeval_X]
  have hm : m = m i • Pi.single i 1 + m i.rev • Pi.single i.rev 1 := by
    ext j; fin_cases i <;> fin_cases j <;> simp
  conv_lhs => rw [hm]
  rw [map_add, map_smul, map_smul, hvi, hvrev]

variable (R L : Type u) [CommRing R] [Field L] [Algebra R L]

/-- **Rational points of the projective line**: canonical equivalence between $L$-rational points of
$\mathbb{P}^1_R$ over $\mathrm{Spec}\,R$ and `OnePoint L` ($L \sqcup \{\infty\}$), without
`DecidableEq L`, matching `[1 : t]` on `polynomialChartι R 0` with $t \in L$ and
`infinitySection R` (`[0 : 1]`) with $\infty$. -/
noncomputable def pointsEquivOnePoint :
    {x : Spec (.of L) ⟶ projectiveLine R //
      x ≫ (projectiveLine R ↘ Spec (.of R)) = Spec.map (CommRingCat.ofHom (algebraMap R L))} ≃
      OnePoint L :=
  (Equiv.subtypeEquivRight (fun x ↦ by rw [SymmetricAlgebra.over_eq_projToSpec])).trans
    ((SymmetricAlgebra.projPiPointsEquivProjectivization R L (Fin 2)).trans
      (finTwoProjectivizationEquivOnePoint L))

theorem pointsEquivOnePoint_symm_def (p : OnePoint L) :
    (pointsEquivOnePoint R L).symm p =
      (Equiv.subtypeEquivRight (fun x ↦ by rw [SymmetricAlgebra.over_eq_projToSpec])).symm
        ((SymmetricAlgebra.projPiPointsEquivProjectivization R L (Fin 2)).symm
          (p.elim (.mk L ![0, 1] (by simp)) (fun t ↦ .mk L ![1, t] (by simp)))) := by rfl

/-- Under `pointsEquivOnePoint`, $t \in L$ corresponds to `Polynomial.aeval t` on
`polynomialChartι R 0`. -/
@[simp, grind =]
theorem coe_pointsEquivOnePoint_symm_coe (t : L) :
    ((pointsEquivOnePoint R L).symm (t : OnePoint L)).val =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := R) t).toRingHom) ≫
        polynomialChartι R 0 := by
  rw [pointsEquivOnePoint_symm_def, OnePoint.elim_some,
    SymmetricAlgebra.projPiPointsEquivProjectivization_symm_mk]
  let v := (SymmetricAlgebra.piLinearMapEquiv R L (Fin 2)).symm ![1, t]
  have hv : v ≠ 0 := map_zero (SymmetricAlgebra.piLinearMapEquiv R L (Fin 2)).symm ▸
    (SymmetricAlgebra.piLinearMapEquiv R L (Fin 2)).symm.injective.ne (by simp)
  exact (specMap_aeval_polynomialChartι_eq_projPoint 0 t hv (by simp [v]) (by simp [v])).symm

/-- Under `pointsEquivOnePoint`, $\infty \in \mathrm{OnePoint}\,L$ corresponds to
`Spec.map (algebraMap R L) ≫ infinitySection R`. -/
@[simp, grind =]
theorem coe_pointsEquivOnePoint_symm_infty :
    ((pointsEquivOnePoint R L).symm ∞).val =
      Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ infinitySection R := by
  rw [pointsEquivOnePoint_symm_def, OnePoint.elim_infty,
    SymmetricAlgebra.projPiPointsEquivProjectivization_symm_mk, infinitySection_def,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have heval : (algebraMap R L).comp (Polynomial.evalRingHom (0 : R)) =
      (Polynomial.aeval (R := R) (0 : L)).toRingHom := by ext <;> simp
  rw [heval]
  let v := (SymmetricAlgebra.piLinearMapEquiv R L (Fin 2)).symm ![0, 1]
  have hv : v ≠ 0 := map_zero (SymmetricAlgebra.piLinearMapEquiv R L (Fin 2)).symm ▸
    (SymmetricAlgebra.piLinearMapEquiv R L (Fin 2)).symm.injective.ne (by simp)
  exact (specMap_aeval_polynomialChartι_eq_projPoint 1 (0 : L) hv (by simp [v]) (by simp [v])).symm

@[simp, grind =]
theorem pointsEquivOnePoint_polynomialChartι (t : L)
    {h : (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := R) t : R[X] →+* L)) ≫
      polynomialChartι R 0) ≫ (projectiveLine R ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R L))} :
    pointsEquivOnePoint R L
      ⟨Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := R) t : R[X] →+* L)) ≫
        polynomialChartι R 0, h⟩ = (t : OnePoint L) :=
  (pointsEquivOnePoint R L).eq_symm_apply.mp
    (Subtype.ext (coe_pointsEquivOnePoint_symm_coe R L t).symm)

@[simp, grind =]
theorem pointsEquivOnePoint_infinitySection
    {h : (Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ infinitySection R) ≫
      (projectiveLine R ↘ Spec (.of R)) = Spec.map (CommRingCat.ofHom (algebraMap R L))} :
    pointsEquivOnePoint R L
      ⟨Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ infinitySection R, h⟩ = ∞ :=
  (pointsEquivOnePoint R L).eq_symm_apply.mp
    (Subtype.ext (coe_pointsEquivOnePoint_symm_infty R L).symm)

/-- An $L$-point $x$ of $\mathbb{P}^1_R$ lies in `Set.range (polynomialChartι R 0)` if and only if
its coordinate in `OnePoint L` is not $\infty$. -/
theorem mem_range_polynomialChartι_zero_iff
    (x : {x : Spec (.of L) ⟶ projectiveLine R //
      x ≫ (projectiveLine R ↘ Spec (.of R)) = Spec.map (CommRingCat.ofHom (algebraMap R L))})
    (y : Spec (.of L)) :
    x.val y ∈ Set.range (polynomialChartι R 0) ↔ pointsEquivOnePoint R L x ≠ ∞ := by
  obtain ⟨p, rfl⟩ := (pointsEquivOnePoint R L).symm.surjective x
  rw [Equiv.apply_symm_apply]
  cases p with
  | infty =>
    simp only [ne_eq, not_true_eq_false, iff_false, coe_pointsEquivOnePoint_symm_infty,
      Scheme.Hom.comp_apply]
    exact infinitySection_notMem_range_polynomialChartι R _
  | coe t =>
    simp only [ne_eq, OnePoint.coe_ne_infty, not_false_eq_true, iff_true,
      coe_pointsEquivOnePoint_symm_coe, Scheme.Hom.comp_apply]
    exact Set.mem_range_self _

end TauCeti.AlgebraicGeometry.projectiveLine

/-! ### 3. Valuative criterion for integral sections and generic-fiber rational points -/

namespace AlgebraicGeometry.Scheme.Hom

universe u

section RestrictionAndPullback

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- Generic-fiber restriction map $\mathrm{res}_{R, K} \colon X(\mathrm{Spec}\,R) \to X(K)$ sending
an $R$-section $s$ of $f$ to $\mathrm{Spec}(\mathrm{algebraMap}\,R\,K) \gg s$. -/
noncomputable def restrictToFractionRing (K : Type u) [CommRing K] [Algebra R K] :
    {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 (Spec (.of R))} →
      {x : Spec (.of K) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))} :=
  fun s ↦ ⟨Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s.val, by
    rw [Category.assoc, s.property, Category.comp_id]⟩

theorem restrictToFractionRing_def (K : Type u) [CommRing K] [Algebra R K]
    (s : {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 (Spec (.of R))}) :
    f.restrictToFractionRing K s =
      ⟨Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s.val, by
        rw [Category.assoc, s.property, Category.comp_id]⟩ := by rfl

@[simp, grind =]
theorem coe_restrictToFractionRing (K : Type u) [CommRing K] [Algebra R K]
    (s : {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 (Spec (.of R))}) :
    (f.restrictToFractionRing K s).val = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s.val := by
  rfl

private noncomputable def pullbackGenericSectionEquiv {K : Type u} [CommRing K] [Algebra R K]
    {X_K : Scheme.{u}} {g : X_K ⟶ X} {f_K : X_K ⟶ Spec (.of K)} {f' : X ⟶ Spec (.of R)}
    (hP : IsPullback g f_K f' (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :
    {p : Spec (.of K) ⟶ X_K // p ≫ f_K = 𝟙 (Spec (.of K))} ≃
      {x : Spec (.of K) ⟶ X // x ≫ f' = Spec.map (CommRingCat.ofHom (algebraMap R K))} where
  toFun p := ⟨p.val ≫ g, by rw [Category.assoc, hP.w, ← Category.assoc, p.property,
    Category.id_comp]⟩
  invFun x := ⟨hP.lift x.val (𝟙 _) (by rw [x.property, Category.id_comp]), hP.lift_snd _ _ _⟩
  left_inv p := Subtype.ext (hP.hom_ext (by simp) (by simp [p.property]))
  right_inv x := Subtype.ext (hP.lift_fst _ _ _)

end RestrictionAndPullback

section ValuationRing

variable {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

private noncomputable def valuativeCommSqOfPoint
    (x : {x : Spec (.of K) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))}) :
    ValuativeCommSq f where
  R := R; K := K; i₁ := x.val; i₂ := 𝟙 (Spec (.of R)); commSq :=
    ⟨by rw [x.property, Category.comp_id]⟩

/-- **Valuative uniqueness on sections**: `f.restrictToFractionRing K` is injective under
`ValuativeCriterion.Uniqueness f`. -/
theorem restrictToFractionRing_injective_of_uniqueness (hf : ValuativeCriterion.Uniqueness f) :
    Function.Injective (f.restrictToFractionRing K) := fun s₁ s₂ hs ↦ by
  let S := valuativeCommSqOfPoint f (f.restrictToFractionRing K s₂)
  have : Subsingleton S.commSq.LiftStruct := hf S
  exact Subtype.ext (congrArg CommSq.LiftStruct.l
    (Subsingleton.elim (⟨s₁.val, congrArg Subtype.val hs, s₁.property⟩ : S.commSq.LiftStruct)
      ⟨s₂.val, rfl, s₂.property⟩))

/-- **Separated uniqueness on sections**: for separated $f \colon X \to \mathrm{Spec}\,R$ over a
valuation ring $R$, two $R$-sections agreeing on $\mathrm{Spec}\,K$ are equal. -/
theorem restrictToFractionRing_injective [IsSeparated f] :
    Function.Injective (f.restrictToFractionRing K) :=
  f.restrictToFractionRing_injective_of_uniqueness (IsSeparated.valuativeCriterion f)

/-- **Valuative existence on sections**: `f.restrictToFractionRing K` is surjective under
`ValuativeCriterion.Existence f`. -/
theorem restrictToFractionRing_surjective_of_existence (hf : ValuativeCriterion.Existence f) :
    Function.Surjective (f.restrictToFractionRing K) := fun x ↦ by
  obtain ⟨l, hl₁, hl₂⟩ := (hf (valuativeCommSqOfPoint f x)).exists_lift
  exact ⟨⟨l, hl₂⟩, Subtype.ext hl₁⟩

/-- **Universally closed existence on sections**: for universally closed $f \colon X \to
\mathrm{Spec}\,R$ over a valuation ring $R$, every $K$-point extends to an $R$-section. -/
theorem restrictToFractionRing_surjective [hf : UniversallyClosed f] :
    Function.Surjective (f.restrictToFractionRing K) :=
  f.restrictToFractionRing_surjective_of_existence
    ((UniversallyClosed.eq_valuativeCriterion ▸ hf).1)

variable (K) in
/-- **Valuative section equivalence**: under `ValuativeCriterion f` over a valuation ring $R$ with
fraction field $K$, generic-fiber restriction is a canonical equivalence
$X(\mathrm{Spec}\,R) \simeq X(K)$. -/
noncomputable def valuativeSectionEquivOfValuativeCriterion (hf : ValuativeCriterion f) :
    {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 (Spec (.of R))} ≃
      {x : Spec (.of K) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))} :=
  Equiv.ofBijective (f.restrictToFractionRing K)
    ⟨f.restrictToFractionRing_injective_of_uniqueness hf.uniqueness,
      f.restrictToFractionRing_surjective_of_existence hf.existence⟩

variable (K) in
theorem valuativeSectionEquivOfValuativeCriterion_def (hf : ValuativeCriterion f) :
    f.valuativeSectionEquivOfValuativeCriterion K hf =
      Equiv.ofBijective (f.restrictToFractionRing K)
        ⟨f.restrictToFractionRing_injective_of_uniqueness hf.uniqueness,
          f.restrictToFractionRing_surjective_of_existence hf.existence⟩ := by rfl

@[simp, grind =]
theorem valuativeSectionEquivOfValuativeCriterion_apply (hf : ValuativeCriterion f)
    (s : {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 (Spec (.of R))}) :
    f.valuativeSectionEquivOfValuativeCriterion K hf s = f.restrictToFractionRing K s := by rfl

@[simp, grind =]
theorem specMap_comp_valuativeSectionEquivOfValuativeCriterion_symm (hf : ValuativeCriterion f)
    (x : {x : Spec (.of K) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))}) :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
      ((f.valuativeSectionEquivOfValuativeCriterion K hf).symm x).val = x.val :=
  congrArg Subtype.val ((f.valuativeSectionEquivOfValuativeCriterion K hf).apply_symm_apply x)

variable (K) in
/-- **Proper valuative section equivalence**: for proper $f \colon X \to \mathrm{Spec}\,R$ over a
valuation ring $R$ with fraction field $K$, generic-fiber restriction is a canonical equivalence
$X(\mathrm{Spec}\,R) \simeq X(K)$. -/
noncomputable def valuativeSectionEquiv [hp : IsProper f] :
    {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 (Spec (.of R))} ≃
      {x : Spec (.of K) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))} :=
  f.valuativeSectionEquivOfValuativeCriterion K ((IsProper.eq_valuativeCriterion ▸ hp).1.1.1)

variable (K) in
theorem valuativeSectionEquiv_def [hp : IsProper f] :
    f.valuativeSectionEquiv K =
      f.valuativeSectionEquivOfValuativeCriterion K
        ((IsProper.eq_valuativeCriterion ▸ hp).1.1.1) := by rfl

@[simp, grind =]
theorem valuativeSectionEquiv_apply [IsProper f]
    (s : {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 (Spec (.of R))}) :
    f.valuativeSectionEquiv K s = f.restrictToFractionRing K s := by rfl

@[simp, grind =]
theorem specMap_comp_valuativeSectionEquiv_symm [IsProper f]
    (x : {x : Spec (.of K) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))}) :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ ((f.valuativeSectionEquiv K).symm x).val =
      x.val :=
  f.specMap_comp_valuativeSectionEquivOfValuativeCriterion_symm _ x

theorem valuativeSectionEquiv_symm_eq_iff [IsProper f]
    (x : {x : Spec (.of K) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))})
    (s : {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 (Spec (.of R))}) :
    (f.valuativeSectionEquiv K).symm x = s ↔
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s.val = x.val := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, valuativeSectionEquiv_apply,
    coe_restrictToFractionRing, eq_comm]

/-- **Naturality of proper valuative section extension** along an $R$-morphism
$g \colon X \to Y$. -/
theorem coe_valuativeSectionEquiv_symm_comp [IsProper f] {Y : Scheme.{u}}
    {fY : Y ⟶ Spec (.of R)} [IsProper fY] (g : X ⟶ Y) (hg : g ≫ fY = f)
    (x : {x : Spec (.of K) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))}) :
    ((fY.valuativeSectionEquiv K).symm ⟨x.val ≫ g, by rw [Category.assoc, hg, x.property]⟩).val =
      ((f.valuativeSectionEquiv K).symm x).val ≫ g := by
  let sX := (f.valuativeSectionEquiv K).symm x
  exact congrArg Subtype.val ((fY.valuativeSectionEquiv_symm_eq_iff _
    ⟨sX.val ≫ g, by rw [Category.assoc, hg, sX.property]⟩).mpr
      (by rw [← Category.assoc, specMap_comp_valuativeSectionEquiv_symm]))

/-- **Proper generic-fiber section equivalence**: for proper $f \colon X \to \mathrm{Spec}\,R$ over
a valuation ring $R$ and any pullback $X_K \cong X \times_{\mathrm{Spec}\,R} \mathrm{Spec}\,K$,
$R$-sections of $f$ stand in canonical bijection with $K$-sections of $f_K$. -/
noncomputable def valuativeSectionEquivOfIsPullback [IsProper f] {X_K : Scheme.{u}}
    {g : X_K ⟶ X} {f_K : X_K ⟶ Spec (.of K)}
    (hP : IsPullback g f_K f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :
    {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 (Spec (.of R))} ≃
      {p : Spec (.of K) ⟶ X_K // p ≫ f_K = 𝟙 (Spec (.of K))} :=
  (f.valuativeSectionEquiv K).trans (pullbackGenericSectionEquiv hP).symm

theorem valuativeSectionEquivOfIsPullback_def [IsProper f] {X_K : Scheme.{u}}
    {g : X_K ⟶ X} {f_K : X_K ⟶ Spec (.of K)}
    (hP : IsPullback g f_K f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (s : {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 (Spec (.of R))}) :
    (f.valuativeSectionEquivOfIsPullback hP s).val =
      hP.lift (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s.val) (𝟙 _)
        (by rw [Category.assoc, s.property, Category.comp_id, Category.id_comp]) := by rfl

@[simp, grind =]
theorem valuativeSectionEquivOfIsPullback_comp [IsProper f] {X_K : Scheme.{u}}
    {g : X_K ⟶ X} {f_K : X_K ⟶ Spec (.of K)}
    (hP : IsPullback g f_K f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (s : {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 (Spec (.of R))}) :
    (f.valuativeSectionEquivOfIsPullback hP s).val ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s.val :=
  hP.lift_fst _ _ _

@[simp, grind =]
theorem specMap_comp_valuativeSectionEquivOfIsPullback_symm [IsProper f] {X_K : Scheme.{u}}
    {g : X_K ⟶ X} {f_K : X_K ⟶ Spec (.of K)}
    (hP : IsPullback g f_K f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (p : {p : Spec (.of K) ⟶ X_K // p ≫ f_K = 𝟙 (Spec (.of K))}) :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
      ((f.valuativeSectionEquivOfIsPullback hP).symm p).val = p.val ≫ g :=
  f.specMap_comp_valuativeSectionEquiv_symm (pullbackGenericSectionEquiv hP p)

end ValuationRing

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.SymmetricAlgebra

universe u

variable (R M K : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
  [AddCommMonoid M] [Module R M] [Module.Finite R M] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Valuative extension for projective spectra of finite modules**: over a valuation ring $R$
with fraction field $K$, for any finite $R$-module $M$, $R$-sections of `projToSpec R M` stand in
canonical bijection with $\mathbb{P}_K(\mathrm{Hom}_R(M, K))$. -/
noncomputable def projSectionsEquivProjectivization :
    {s : Spec (.of R) ⟶ Proj (homogeneousSubmodule R M) //
      s ≫ projToSpec R M = 𝟙 (Spec (.of R))} ≃ Projectivization K (M →ₗ[R] K) :=
  ((projToSpec R M).valuativeSectionEquiv K).trans (projPointsEquivProjectivization R M K)

theorem projSectionsEquivProjectivization_def :
    projSectionsEquivProjectivization R M K =
      ((projToSpec R M).valuativeSectionEquiv K).trans
        (projPointsEquivProjectivization R M K) := by rfl

@[simp, grind =]
theorem projSectionsEquivProjectivization_apply
    (s : {s : Spec (.of R) ⟶ Proj (homogeneousSubmodule R M) //
      s ≫ projToSpec R M = 𝟙 (Spec (.of R))}) :
    projSectionsEquivProjectivization R M K s =
      projPointsEquivProjectivization R M K ((projToSpec R M).restrictToFractionRing K s) := by rfl

@[simp, grind =]
theorem specMap_comp_projSectionsEquivProjectivization_symm_mk (v : M →ₗ[R] K) (hv : v ≠ 0) :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
      ((projSectionsEquivProjectivization R M K).symm (Projectivization.mk K v hv)).val =
      projPointOfLinearMap v hv :=
  (projToSpec R M).specMap_comp_valuativeSectionEquiv_symm
    ((projPointsEquivProjectivization R M K).symm (Projectivization.mk K v hv))

end TauCeti.SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Integral sections of $\mathbb{P}^1_R$ over a valuation ring**: canonical equivalence between
$R$-sections of $\mathbb{P}^1_R \to \mathrm{Spec}\,R$ and `OnePoint K` ($K \sqcup \{\infty\}$). -/
noncomputable def sectionsEquivOnePoint :
    {s : Spec (.of R) ⟶ projectiveLine R //
      s ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 (Spec (.of R))} ≃ OnePoint K :=
  ((projectiveLine R ↘ Spec (.of R)).valuativeSectionEquiv K).trans (pointsEquivOnePoint R K)

theorem sectionsEquivOnePoint_def :
    sectionsEquivOnePoint R K =
      ((projectiveLine R ↘ Spec (.of R)).valuativeSectionEquiv K).trans
        (pointsEquivOnePoint R K) := by rfl

@[simp, grind =]
theorem coe_sectionsEquivOnePoint_symm_infty :
    ((sectionsEquivOnePoint R K).symm ∞).val = infinitySection R :=
  congrArg Subtype.val (by
    rw [sectionsEquivOnePoint_def, Equiv.symm_trans_apply,
      Scheme.Hom.valuativeSectionEquiv_symm_eq_iff, coe_pointsEquivOnePoint_symm_infty] :
    (sectionsEquivOnePoint R K).symm ∞ = ⟨infinitySection R, infinitySection_over R⟩)

@[simp, grind =]
theorem specMap_comp_sectionsEquivOnePoint_symm_coe (t : K) :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
      ((sectionsEquivOnePoint R K).symm (t : OnePoint K)).val =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := R) t).toRingHom) ≫
        polynomialChartι R 0 := by
  rw [sectionsEquivOnePoint_def, Equiv.symm_trans_apply,
    Scheme.Hom.specMap_comp_valuativeSectionEquiv_symm, coe_pointsEquivOnePoint_symm_coe]

end TauCeti.AlgebraicGeometry.projectiveLine

/-! ### 4. Arithmetic non-vacuity and properness-sharpness witnesses over $\mathbb{Z}_{(2)}$ -/

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

/-- The principal ideal $(2) \subseteq \mathbb{Z}$ is prime. -/
instance instIsPrimeSpanTwoInt : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two

/-- The local ring $\mathbb{Z}_{(2)} = \mathrm{Localization.AtPrime}(\mathrm{span}\{2\})$ is a
discrete valuation ring (hence a nontrivial valuation ring). -/
instance instIsDiscreteValuationRingAtPrimeSpanTwoInt :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
    (Ideal.span_singleton_eq_bot.not.mpr (by decide : (2 : ℤ) ≠ 0)) _

/-- Canonical localization algebra structure $\mathbb{Z}_{(2)} \to \mathbb{Q}$ exhibiting
$\mathbb{Q}$ as the fraction field of $\mathbb{Z}_{(2)}$. -/
@[instance_reducible]
noncomputable def intLocTwoRatAlgebra :
    Algebra (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ :=
  (Localization.mapToFractionRing ℚ (Ideal.span {(2 : ℤ)}).primeCompl
    (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
    (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors).toRingHom.toAlgebra

theorem intLocTwoRatAlgebra_def :
    intLocTwoRatAlgebra =
      (Localization.mapToFractionRing ℚ (Ideal.span {(2 : ℤ)}).primeCompl
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors).toRingHom.toAlgebra := by rfl

section IntLocTwoWitnesses

attribute [local instance] intLocTwoRatAlgebra

private instance instIsScalarTowerIntLocTwoRat :
    IsScalarTower ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ where
  smul_assoc n r q := by
    change algebraMap (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ (n • r) * q =
      n • (algebraMap (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ r * q)
    rw [map_zsmul, smul_mul_assoc]

local instance instIsFractionRingAtPrimeSpanTwoIntRat :
    IsFractionRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Ideal.span {(2 : ℤ)}).primeCompl
    (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ

/-- Positive valuative witness on $\mathbb{P}^1_{\mathbb{Z}_{(2)}}$: the $\mathbb{Z}_{(2)}$-section
space is `[Nontrivial]`, every $\mathbb{Q}$-point extends uniquely to a $\mathbb{Z}_{(2)}$-section,
and the non-integral $\mathbb{Q}$-point $1/2 \in \mathrm{OnePoint}\,\mathbb{Q}$ extends explicitly
via $X \mapsto 2$ on the opposite chart $D_+(X_1)$. -/
theorem exists_section_projectiveLine_intLocTwo_half :
    let R₂ := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    Nontrivial {s : Spec (.of R₂) ⟶ projectiveLine R₂ //
        s ≫ (projectiveLine R₂ ↘ Spec (.of R₂)) = 𝟙 _} ∧
      ∃ hsec : (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (2 : R₂))) ≫
          projectiveLine.polynomialChartι R₂ 1) ≫ (projectiveLine R₂ ↘ Spec (.of R₂)) = 𝟙 _,
        projectiveLine.sectionsEquivOnePoint R₂ ℚ
          ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (2 : R₂))) ≫
            projectiveLine.polynomialChartι R₂ 1, hsec⟩ = ((1 / 2 : ℚ) : OnePoint ℚ) := by
  let R₂ := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  refine ⟨(projectiveLine.sectionsEquivOnePoint R₂ ℚ).symm.injective.nontrivial, ?_⟩
  let s₂ : Spec (.of R₂) ⟶ projectiveLine R₂ :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (2 : R₂))) ≫
      projectiveLine.polynomialChartι R₂ 1
  have hsec : s₂ ≫ (projectiveLine R₂ ↘ Spec (.of R₂)) = 𝟙 _ := by
    rw [Category.assoc, projectiveLine.polynomialChartι_over, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← Spec.map_id]; congr 2; ext; simp
  refine ⟨hsec, ?_⟩
  rw [projectiveLine.sectionsEquivOnePoint_def, Equiv.trans_apply,
    Scheme.Hom.valuativeSectionEquiv_apply]
  have hpt_over : (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := R₂) (1 / 2 : ℚ)).toRingHom) ≫
      projectiveLine.polynomialChartι R₂ 0) ≫ (projectiveLine R₂ ↘ Spec (.of R₂)) =
      Spec.map (CommRingCat.ofHom (algebraMap R₂ ℚ)) := by
    rw [Category.assoc, projectiveLine.polynomialChartι_over, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]; congr 2; ext; simp
  suffices hpt : Spec.map (CommRingCat.ofHom (algebraMap R₂ ℚ)) ≫ s₂ =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := R₂) (1 / 2 : ℚ)).toRingHom) ≫
        projectiveLine.polynomialChartι R₂ 0 by
    have hsub : (projectiveLine R₂ ↘ Spec (.of R₂)).restrictToFractionRing ℚ ⟨s₂, hsec⟩ =
        ⟨_, hpt_over⟩ := Subtype.ext hpt
    rw [hsub]; simp only [AlgHom.toRingHom_eq_coe]
    exact projectiveLine.pointsEquivOnePoint_polynomialChartι R₂ ℚ (1 / 2 : ℚ)
  dsimp only [s₂]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have haeval : (algebraMap R₂ ℚ).comp (Polynomial.evalRingHom (2 : R₂)) =
      (Polynomial.aeval (R := R₂) (2 : ℚ)).toRingHom := by ext <;> simp [map_ofNat]
  rw [haeval]
  let w : (Fin 2 → R₂) →ₗ[R₂] ℚ :=
    (TauCeti.SymmetricAlgebra.piLinearMapEquiv R₂ ℚ (Fin 2)).symm ![2, 1]
  have hw1 : w (Pi.single 1 1) = 1 := by simp [w]
  have hw : w ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hw1, h0, LinearMap.zero_apply] : (1 : ℚ) = 0)
  let v : (Fin 2 → R₂) →ₗ[R₂] ℚ :=
    (TauCeti.SymmetricAlgebra.piLinearMapEquiv R₂ ℚ (Fin 2)).symm ![1, 1 / 2]
  have hv0 : v (Pi.single 0 1) = 1 := by simp [v]
  have hv : v ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hv0, h0, LinearMap.zero_apply] : (1 : ℚ) = 0)
  rw [projectiveLine.specMap_aeval_polynomialChartι_eq_projPoint 1 (2 : ℚ) hw hw1 (by simp [w]),
    projectiveLine.specMap_aeval_polynomialChartι_eq_projPoint 0 (1 / 2 : ℚ) hv hv0 (by simp [v]),
    TauCeti.SymmetricAlgebra.projPointOfLinearMap_eq_iff]
  refine ⟨Units.mk0 (2 : ℚ)⁻¹ (inv_ne_zero two_ne_zero),
    (TauCeti.SymmetricAlgebra.piLinearMapEquiv R₂ ℚ (Fin 2)).injective ?_⟩
  ext i; fin_cases i <;> simp [w, v, Units.smul_def]

/-- Negative valuative witness on the affine line $\mathrm{Spec}\,\mathbb{Z}_{(2)}[X]$ over
$\mathrm{Spec}\,\mathbb{Z}_{(2)}$: the $\mathbb{Z}_{(2)}$-section space is `[Nontrivial]` and
generic-fiber restriction to $\mathbb{Q}$ is injective (by separatedness), yet not surjective since
the $\mathbb{Q}$-point $X \mapsto 1/2$ admits no $\mathbb{Z}_{(2)}$-section lift. -/
theorem not_surjective_restrictToFractionRing_affineLine_intLocTwo :
    let R₂ := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let f := Spec.map (CommRingCat.ofHom (algebraMap R₂ R₂[X]))
    Nontrivial {s : Spec (.of R₂) ⟶ Spec (.of R₂[X]) // s ≫ f = 𝟙 (Spec (.of R₂))} ∧
      Function.Injective (f.restrictToFractionRing ℚ) ∧
      ¬ Function.Surjective (f.restrictToFractionRing ℚ) := by
  let R₂ := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  let f := Spec.map (CommRingCat.ofHom (algebraMap R₂ R₂[X]))
  refine ⟨?_, f.restrictToFractionRing_injective, ?_⟩
  · let s₀ : {s : Spec (.of R₂) ⟶ Spec (.of R₂[X]) // s ≫ f = 𝟙 (Spec (.of R₂))} :=
      ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R₂))), by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]; congr 2; ext; simp⟩
    let s₁ : {s : Spec (.of R₂) ⟶ Spec (.of R₂[X]) // s ≫ f = 𝟙 (Spec (.of R₂))} :=
      ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : R₂))), by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]; congr 2; ext; simp⟩
    refine ⟨⟨s₀, s₁, fun h ↦ zero_ne_one (α := R₂) ?_⟩⟩
    simpa using DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg Subtype.val h))) Polynomial.X
  · intro hsurj
    let φ : R₂[X] →ₐ[R₂] ℚ := Polynomial.aeval (1 / 2 : ℚ)
    let x : {x : Spec (.of ℚ) ⟶ Spec (.of R₂[X]) //
        x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R₂ ℚ))} :=
      ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext r; exact φ.commutes r⟩
    obtain ⟨⟨s, _⟩, hsx⟩ := hsurj x
    obtain ⟨ψ₀, rfl⟩ := Spec.map_surjective s
    have hcomp : Spec.map (CommRingCat.ofHom (algebraMap R₂ ℚ)) ≫ Spec.map ψ₀ =
        Spec.map (CommRingCat.ofHom φ.toRingHom) := congrArg Subtype.val hsx
    rw [← Spec.map_comp] at hcomp
    have hX : algebraMap R₂ ℚ (ψ₀.hom Polynomial.X) = (1 / 2 : ℚ) := by
      simpa [φ] using DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom (Spec.map_injective hcomp)) Polynomial.X
    obtain ⟨⟨a, b⟩, hab⟩ :=
      IsLocalization.surj (Ideal.span {(2 : ℤ)}).primeCompl (ψ₀.hom Polynomial.X)
    have hmul : algebraMap ℤ ℚ b * (1 / 2 : ℚ) = algebraMap ℤ ℚ a := by
      have h1 := congrArg (algebraMap R₂ ℚ) hab
      rwa [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hX,
        mul_comm] at h1
    have hq : (b.val : ℚ) = 2 * (a : ℚ) := by simp only [eq_intCast] at hmul; linarith
    exact b.property (Ideal.mem_span_singleton.mpr ⟨a, by exact_mod_cast hq⟩)

end IntLocTwoWitnesses

end AlgebraicGeometry
