module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Henselian
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Nilpotent
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Quotient
public import TauCeti.Algebra.MonoidAlgebra.Center
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis

import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Idempotents.Module

/-!
# Central Reduction, Henselian Block Lifting, Block Membership, and the Principal Block

For a finite group `G`, this module establishes central reduction and Henselian block-idempotent
lifting for `R[G]` and `F[G]`, module block membership, and the principal block idempotent:

1. **Central reduction and adic Henselianity**: builds on `MonoidAlgebra.centerMapRingHom`
   (`TauCeti.Algebra.MonoidAlgebra.Center`), proving it is surjective for finite `G` and surjective
   `π : R →+* F` with kernel
   `{z ∈ Z(R[G]) | ∀ g, z.coeff g ∈ ker π} = Ideal.map (algebraMap R Z(R[G])) (ker π)`.
   Freeness of `Subalgebra.center R R[G]` on `ConjClasses G` transfers adic completeness and
   `HenselianRing` from `(R, I)` to `(Z(R[G]), Ideal.map _ I)`, yielding the canonical `OrderIso`
   `MonoidAlgebra.centralIdempotentsLiftOrderIso` preserving `Ring.IsBlockIdempotent`,
   `CompleteOrthogonalIdempotents`, and `∑ b̂ = 1`, and embedding into `K[G]`.
2. **Block membership and principal block**: defines `MonoidAlgebra.BelongsToBlock`, proves its
   ideal/set and representation characterizations, central dichotomy and unique block assignment on
   indecomposable/simple modules, existence of simple modules in every block, and defines
   `MonoidAlgebra.principalBlockIdempotent F G` via `MonoidAlgebra.augmentation`.
3. **Separation witnesses**: `principalBlockIdempotent (ZMod 3) (Multiplicative (ZMod 2)) ≠ 1`
   versus `principalBlockIdempotent (ZMod 2) (Multiplicative (ZMod 2)) = 1`.

## Main declarations

* `MonoidAlgebra.centerMapRingHom_surjective`, `MonoidAlgebra.ker_centerMapRingHom_eq_map`,
  `MonoidAlgebra.instModuleFreeCenterMonoidAlgebra`, `MonoidAlgebra.instIsAdicCompleteMapCenter`,
  `MonoidAlgebra.centralLift`, `MonoidAlgebra.centralIdempotentsLiftOrderIso`,
  `Ring.isBlockIdempotent_centralLift_iff`.
* `MonoidAlgebra.BelongsToBlock`, `MonoidAlgebra.exists_isSimpleModule_belongsToBlock`,
  `MonoidAlgebra.principalBlockIdempotent`, `MonoidAlgebra.eq_principalBlockIdempotent_iff`.
-/

public section

open scoped MonoidAlgebra Pointwise

/-! ### 1. Central Reduction and Extended-Ideal Kernels for Group Algebras -/

namespace MonoidAlgebra

section CenterMap

variable {R F : Type*} (G : Type*) [CommSemiring R] [CommSemiring F] [Monoid G]

/-- The `g`-coefficient of `(centerMapRingHom G π z : F[G])` equals `π (z.1.coeff g)`. -/
@[grind =]
theorem coeff_centerMapRingHom (π : R →+* F) (z : Subalgebra.center R R[G]) (g : G) :
    (centerMapRingHom G π z : F[G]).coeff g = π (z.val.coeff g) := by
  rw [coe_centerMapRingHom, coeff_mapRingHom]

end CenterMap

/-- For a finite group `G` and surjective `π : R →+* F`, `centerMapRingHom G π` is surjective. -/
theorem centerMapRingHom_surjective {R F G : Type*} [CommSemiring R] [CommSemiring F]
    [Group G] [Finite G] {π : R →+* F} (hπ : Function.Surjective π) :
    Function.Surjective (centerMapRingHom G π) := by
  let _ := Fintype.ofFinite G; classical
  intro w
  choose f hf using fun C : ConjClasses G ↦ hπ (TauCeti.centerToConjClasses w C)
  refine ⟨TauCeti.ofConjClassesCenter f, Subtype.ext <| MonoidAlgebra.ext <| Finsupp.ext fun g ↦ ?_⟩
  change (centerMapRingHom G π (TauCeti.ofConjClassesCenter f) : F[G]).coeff g = w.val.coeff g
  rw [coe_centerMapRingHom, coeff_mapRingHom, TauCeti.ofConjClassesCenter_coeff, hf,
    TauCeti.centerToConjClasses_mk]

/-- `z ∈ RingHom.ker (centerMapRingHom G π)` iff `∀ g : G, z.1.coeff g ∈ RingHom.ker π`. -/
@[grind =]
theorem mem_ker_centerMapRingHom_iff {R F G : Type*} [CommRing R] [CommRing F] [Monoid G]
    (π : R →+* F) {z : Subalgebra.center R R[G]} :
    z ∈ RingHom.ker (centerMapRingHom G π) ↔ ∀ g : G, z.val.coeff g ∈ RingHom.ker π := by
  rw [RingHom.mem_ker, Subtype.ext_iff, Subalgebra.coe_zero, coe_centerMapRingHom,
    ← coeff_inj, Finsupp.ext_iff]
  simp [RingHom.mem_ker]

section CommRingFiniteGroup

variable {R F G : Type*} [CommRing R] [CommRing F] [Group G] [Finite G]

/-- Over a commutative ring `R` and finite group `G`, `z ∈ Subalgebra.center R R[G]` lies in
`Ideal.map (algebraMap R (Subalgebra.center R R[G])) I` iff every `z.1.coeff g` lies in `I`. -/
theorem mem_map_algebraMap_center_iff (I : Ideal R) {z : Subalgebra.center R R[G]} :
    z ∈ Ideal.map (algebraMap R (Subalgebra.center R R[G])) I ↔ ∀ g : G, z.val.coeff g ∈ I := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rw [Ideal.map] at hz
    induction hz using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨r, hr, rfl⟩; intro g; classical
      change (algebraMap R R[G] r).coeff g ∈ I
      rw [coe_algebraMap, Function.comp_apply, coeff_single, Finsupp.single_apply]
      split_ifs <;> [exact hr; exact I.zero_mem]
    | zero => simp
    | add _ _ _ _ hu hv =>
      intro g
      exact by simpa only [Subalgebra.coe_add, coeff_add, add_apply] using
        I.add_mem (hu g) (hv g)
    | smul w u _ hu =>
      intro g; classical
      change (w.val * u.val).coeff g ∈ I
      rw [coeff_mul, Finsupp.sum]
      refine Submodule.sum_mem _ fun a _ ↦ ?_
      rw [Finsupp.sum]; refine Submodule.sum_mem _ fun b _ ↦ ?_
      split_ifs <;> [exact I.mul_mem_left _ (hu b); exact I.zero_mem]
  · let _ := Fintype.ofFinite G; classical
    rw [← (TauCeti.classSumBasis (k := R) (G := G)).sum_repr z]
    refine Submodule.sum_mem _ fun C _ ↦ ?_
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep C
    have hmem : (TauCeti.classSumBasis (k := R) (G := G)).repr z C ∈ I := by
      rw [TauCeti.classSumBasis_repr_apply, ← hg, TauCeti.centerToConjClasses_mk]; exact hz g
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hmem)

/-- Set identity `{z ∈ Z(R[G]) | ∀ g, z.coeff g ∈ I} = Ideal.map (algebraMap R Z(R[G])) I`. -/
theorem setOf_coeff_mem_eq_map_algebraMap_center (I : Ideal R) :
    {z : Subalgebra.center R R[G] | ∀ g : G, z.val.coeff g ∈ I} =
      (Ideal.map (algebraMap R (Subalgebra.center R R[G])) I :
        Set (Subalgebra.center R R[G])) :=
  Set.ext fun _ ↦ (mem_map_algebraMap_center_iff I).symm

/-- For finite `G` and `π : R →+* F`, `RingHom.ker (centerMapRingHom G π)` equals
`Ideal.map (algebraMap R (Subalgebra.center R R[G])) (RingHom.ker π)`. -/
theorem ker_centerMapRingHom_eq_map (π : R →+* F) :
    RingHom.ker (centerMapRingHom G π) =
      Ideal.map (algebraMap R (Subalgebra.center R R[G])) (RingHom.ker π) := by
  ext z; rw [mem_ker_centerMapRingHom_iff, mem_map_algebraMap_center_iff]

end CommRingFiniteGroup

/-! ### 2. Free Class-Sum Basis, Adic Completeness, and Henselianity of `Z(R[G])` -/

/-- Over any commutative semiring `R` and finite group `G`, `Subalgebra.center R R[G]` is a free
`R`-module (with basis indexed by `ConjClasses G`). -/
instance instModuleFreeCenterMonoidAlgebra (R G : Type*) [CommSemiring R] [Group G] [Finite G] :
    Module.Free R (Subalgebra.center R R[G]) := by
  let _ := Fintype.ofFinite G; classical exact Module.Free.of_basis TauCeti.classSumBasis

/-- When `R` is `I`-adically complete and `G` is finite, `Subalgebra.center R R[G]` is `I`-adically
complete as an `R`-module. -/
instance instIsAdicCompleteCenter (R G : Type*) [CommRing R] [Group G] [Finite G]
    (I : Ideal R) [IsAdicComplete I R] : IsAdicComplete I (Subalgebra.center R R[G]) := by
  let _ := Fintype.ofFinite G; classical
  have : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  exact IsAdicComplete.of_linearEquiv TauCeti.centerEquivConjClasses.symm

/-- When `R` is `I`-adically complete and `G` is finite, `Subalgebra.center R R[G]` is adically
complete as a commutative ring with respect to `Ideal.map (algebraMap R _) I`. -/
instance instIsAdicCompleteMapCenter (R G : Type*) [CommRing R] [Group G] [Finite G]
    (I : Ideal R) [IsAdicComplete I R] :
    IsAdicComplete (Ideal.map (algebraMap R (Subalgebra.center R R[G])) I)
      (Subalgebra.center R R[G]) where
  toIsHausdorff := IsHausdorff.map_algebraMap_iff.mpr inferInstance
  toIsPrecomplete := IsPrecomplete.map_algebraMap_iff.mpr inferInstance

/-- When `(R, I)` is `I`-adically complete (in particular an `𝔪_R`-adically complete local ring or
DVR) and `G` is finite, `(Subalgebra.center R R[G], Ideal.map _ I)` is a `HenselianRing`. -/
theorem henselianRing_center_of_isAdicComplete (R G : Type*) [CommRing R] [Group G] [Finite G]
    (I : Ideal R) [IsAdicComplete I R] :
    HenselianRing (Subalgebra.center R R[G])
      (Ideal.map (algebraMap R (Subalgebra.center R R[G])) I) := inferInstance

/-! ### 3. Henselian Central Idempotent Lifting and Generic-Fiber Embedding -/

private theorem mapRingHom_mem_centralIdempotents {R F : Type*} (G : Type*) [CommRing R]
    [CommRing F] [Monoid G] (π : R →+* F) {e : R[G]} (he : e ∈ TauCeti.centralIdempotents R[G]) :
    mapRingHom G π e ∈ TauCeti.centralIdempotents F[G] := by
  rcases TauCeti.mem_centralIdempotents.mp he with ⟨he_idem, he_cent⟩
  refine TauCeti.mem_centralIdempotents.mpr ⟨he_idem.map (mapRingHom G π), ?_⟩
  have hz : e ∈ Subalgebra.center R R[G] :=
    Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp he_cent)
  exact Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp (mapRingHom_mem_center G π hz))

/-- When `algebraMap R K` is injective, `MonoidAlgebra.mapRingHom G (algebraMap R K)` induces an
order embedding `TauCeti.centralIdempotents R[G] ↪o TauCeti.centralIdempotents K[G]`. -/
noncomputable def centralIdempotentsMapOrderEmbedding {R K : Type*} (G : Type*) [CommRing R]
    [CommRing K] [Algebra R K] [Monoid G] (hK : Function.Injective (algebraMap R K)) :
    TauCeti.centralIdempotents R[G] ↪o TauCeti.centralIdempotents K[G] where
  toFun e := ⟨mapRingHom G (algebraMap R K) (e : R[G]),
    mapRingHom_mem_centralIdempotents G (algebraMap R K) e.property⟩
  inj' _ _ hab := Subtype.ext <| mapRingHom_injective hK (congrArg Subtype.val hab)
  map_rel_iff' {a b} := by
    change mapRingHom G (algebraMap R K) (a : R[G]) * mapRingHom G (algebraMap R K) (b : R[G]) =
      mapRingHom G (algebraMap R K) (a : R[G]) ↔ (a : R[G]) * (b : R[G]) = (a : R[G])
    rw [← map_mul, (mapRingHom_injective hK).eq_iff]

@[simp, grind =]
theorem coe_centralIdempotentsMapOrderEmbedding_apply {R K G : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [Monoid G] (hK : Function.Injective (algebraMap R K))
    (e : TauCeti.centralIdempotents R[G]) :
    (centralIdempotentsMapOrderEmbedding G hK e : K[G]) =
      mapRingHom G (algebraMap R K) (e : R[G]) := (rfl)

section CentralIdempotentLift

variable {R F G : Type*} [CommRing R] [CommRing F] [Algebra R F] [Group G] [Finite G]
  {I : Ideal R} [HenselianRing R I]

/-- **Unique Henselian Central Idempotent Lifting**: for finite `G`, Henselian `(R, I)`, and
surjective `algebraMap R F` with kernel `I`, every `b ∈ TauCeti.centralIdempotents F[G]` lifts to a
unique `e ∈ TauCeti.centralIdempotents R[G]`. -/
theorem existsUnique_mem_centralIdempotents_mapRingHom_eq
    (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I)
    {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) :
    ∃! e : R[G], e ∈ TauCeti.centralIdempotents R[G] ∧ mapRingHom G (algebraMap R F) e = b := by
  have : Algebra.IsIntegral R (Subalgebra.center R R[G]) :=
    Algebra.IsIntegral.of_finite R (Subalgebra.center R R[G])
  let φ := centerMapRingHom G (algebraMap R F)
  have hker : RingHom.ker φ = Ideal.map (algebraMap R (Subalgebra.center R R[G])) I := by
    rw [ker_centerMapRingHom_eq_map, hI]
  have : HenselianRing (Subalgebra.center R R[G]) (RingHom.ker φ) := hker.symm ▸ inferInstance
  let eqv := RingHom.quotientKerEquivOfSurjective (centerMapRingHom_surjective (G := G) hπ)
  rcases TauCeti.mem_centralIdempotents.mp hb with ⟨hb_idem, hb_cent⟩
  let bS : Subalgebra.center F F[G] :=
    ⟨b, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp hb_cent)⟩
  have ht_idem : IsIdempotentElem (eqv.symm bS) :=
    (show IsIdempotentElem bS from Subtype.ext hb_idem.eq).map eqv.symm
  obtain ⟨z, ⟨hz_idem, hz_mk⟩, hz_uniq⟩ :=
    TauCeti.HenselianRing.existsUnique_isIdempotentElem_mk_eq (RingHom.ker φ) ht_idem
  have hz_cent : z.val ∈ TauCeti.centralIdempotents R[G] :=
    TauCeti.mem_centralIdempotents.mpr ⟨congrArg Subtype.val hz_idem.eq,
      Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp z.property)⟩
  have hmk_eq : ∀ u : Subalgebra.center R R[G], eqv (Ideal.Quotient.mk (RingHom.ker φ) u) = φ u :=
    RingHom.quotientKerEquivOfSurjective_apply_mk (centerMapRingHom_surjective (G := G) hπ)
  have hz_img : mapRingHom G (algebraMap R F) z.val = b :=
    (coe_centerMapRingHom G (algebraMap R F) z).symm.trans <| congrArg Subtype.val <|
      (hmk_eq z).symm.trans ((congrArg eqv hz_mk).trans (eqv.apply_symm_apply bS))
  refine ⟨z.val, ⟨hz_cent, hz_img⟩, fun e' ⟨he'_cent, he'_img⟩ ↦ ?_⟩
  rcases TauCeti.mem_centralIdempotents.mp he'_cent with ⟨he'_idem, he'_sub⟩
  let z' : Subalgebra.center R R[G] :=
    ⟨e', Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp he'_sub)⟩
  have hz'_eq : φ z' = bS :=
    Subtype.ext <| (coe_centerMapRingHom G (algebraMap R F) z').trans he'_img
  have hz'_mk : Ideal.Quotient.mk (RingHom.ker φ) z' = eqv.symm bS := eqv.injective <|
    (hmk_eq z').trans (hz'_eq.trans (eqv.apply_symm_apply bS).symm)
  exact congrArg Subtype.val (hz_uniq z' ⟨Subtype.ext he'_idem.eq, hz'_mk⟩)

/-- The unique central idempotent lift `b̂ : R[G]` of `b ∈ TauCeti.centralIdempotents F[G]`. -/
noncomputable def centralLift (hπ : Function.Surjective (algebraMap R F))
    (hI : RingHom.ker (algebraMap R F) = I) {b : F[G]}
    (hb : b ∈ TauCeti.centralIdempotents F[G]) : R[G] :=
  (existsUnique_mem_centralIdempotents_mapRingHom_eq hπ hI hb).choose

section LiftProps

variable (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I)

theorem centralLift_def {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) :
    centralLift hπ hI hb = (existsUnique_mem_centralIdempotents_mapRingHom_eq hπ hI hb).choose :=
  (rfl)

theorem centralLift_mem_centralIdempotents {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) :
    centralLift hπ hI hb ∈ TauCeti.centralIdempotents R[G] :=
  (existsUnique_mem_centralIdempotents_mapRingHom_eq hπ hI hb).choose_spec.1.1

theorem isIdempotentElem_centralLift {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) :
    IsIdempotentElem (centralLift hπ hI hb) :=
  TauCeti.isIdempotentElem_of_mem_centralIdempotents (centralLift_mem_centralIdempotents hπ hI hb)

@[simp, grind =]
theorem mapRingHom_centralLift {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) :
    mapRingHom G (algebraMap R F) (centralLift hπ hI hb) = b :=
  (existsUnique_mem_centralIdempotents_mapRingHom_eq hπ hI hb).choose_spec.1.2

theorem centralLift_eq_iff {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) {e : R[G]}
    (he : e ∈ TauCeti.centralIdempotents R[G]) :
    centralLift hπ hI hb = e ↔ mapRingHom G (algebraMap R F) e = b :=
  ⟨fun h ↦ h ▸ mapRingHom_centralLift hπ hI hb, fun h ↦
    ((existsUnique_mem_centralIdempotents_mapRingHom_eq hπ hI hb).choose_spec.2 e ⟨he, h⟩).symm⟩

@[simp, grind =]
theorem centralLift_one :
    centralLift hπ hI (TauCeti.one_mem_centralIdempotents : (1 : F[G]) ∈ _) = 1 :=
  (centralLift_eq_iff hπ hI _ TauCeti.one_mem_centralIdempotents).mpr (map_one _)

@[simp, grind =]
theorem centralLift_mul_eq_zero_iff {b₁ b₂ : F[G]} (hb₁ : b₁ ∈ TauCeti.centralIdempotents F[G])
    (hb₂ : b₂ ∈ TauCeti.centralIdempotents F[G]) :
    centralLift hπ hI hb₁ * centralLift hπ hI hb₂ = 0 ↔ b₁ * b₂ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ (existsUnique_mem_centralIdempotents_mapRingHom_eq hπ hI
    TauCeti.zero_mem_centralIdempotents).unique
    ⟨TauCeti.mul_mem_centralIdempotents (centralLift_mem_centralIdempotents hπ hI hb₁)
      (centralLift_mem_centralIdempotents hπ hI hb₂), by
        rw [map_mul, mapRingHom_centralLift, mapRingHom_centralLift, h]⟩
    ⟨TauCeti.zero_mem_centralIdempotents, map_zero _⟩⟩
  simpa only [map_mul, mapRingHom_centralLift, map_zero] using
    congrArg (mapRingHom G (algebraMap R F)) h

end LiftProps

variable (G) in
/-- **Henselian Central Idempotent Order Isomorphism**: reduction along surjective `algebraMap R F`
with kernel `I` induces `TauCeti.centralIdempotents R[G] ≃o TauCeti.centralIdempotents F[G]`. -/
noncomputable def centralIdempotentsLiftOrderIso
    (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I) :
    TauCeti.centralIdempotents R[G] ≃o TauCeti.centralIdempotents F[G] where
  toFun e := ⟨mapRingHom G (algebraMap R F) (e : R[G]),
    mapRingHom_mem_centralIdempotents G (algebraMap R F) e.property⟩
  invFun b := ⟨centralLift hπ hI b.property, centralLift_mem_centralIdempotents hπ hI b.property⟩
  left_inv e := Subtype.ext <|
    (centralLift_eq_iff hπ hI (mapRingHom_mem_centralIdempotents G (algebraMap R F) e.property)
      e.property).mpr rfl
  right_inv b := Subtype.ext <| mapRingHom_centralLift hπ hI b.property
  map_rel_iff' {a b} := by
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · change (a : R[G]) * (b : R[G]) = (a : R[G])
      exact (existsUnique_mem_centralIdempotents_mapRingHom_eq hπ hI
        (mapRingHom_mem_centralIdempotents G (algebraMap R F) a.property)).unique
        ⟨TauCeti.mul_mem_centralIdempotents a.property b.property, by rw [map_mul]; exact hab⟩
            ⟨a.property, rfl⟩
    · change mapRingHom G (algebraMap R F) (a : R[G]) * mapRingHom G (algebraMap R F) (b : R[G]) =
        mapRingHom G (algebraMap R F) (a : R[G])
      rw [← map_mul]; exact congrArg (mapRingHom G (algebraMap R F)) hab

@[simp, grind =]
theorem coe_centralIdempotentsLiftOrderIso_apply
    (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I)
    (e : TauCeti.centralIdempotents R[G]) :
    (centralIdempotentsLiftOrderIso G hπ hI e : F[G]) =
      mapRingHom G (algebraMap R F) (e : R[G]) := (rfl)

@[simp, grind =]
theorem coe_centralIdempotentsLiftOrderIso_symm_apply
    (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I)
    (b : TauCeti.centralIdempotents F[G]) :
    ((centralIdempotentsLiftOrderIso G hπ hI).symm b : R[G]) = centralLift hπ hI b.property := (rfl)

end CentralIdempotentLift

end MonoidAlgebra

namespace Ring

section HenselianBlockLift

variable {R F G : Type*} [CommRing R] [CommRing F] [Algebra R F] [Group G] [Finite G]
  {I : Ideal R} [HenselianRing R I]
  (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I)

/-- `centralIdempotentsLiftOrderIso G hπ hI` preserves and reflects `Ring.IsBlockIdempotent`. -/
@[grind =]
theorem isBlockIdempotent_centralIdempotentsLiftOrderIso_iff (e : TauCeti.centralIdempotents R[G]) :
    Ring.IsBlockIdempotent (MonoidAlgebra.centralIdempotentsLiftOrderIso G hπ hI e : F[G]) ↔
      Ring.IsBlockIdempotent (e : R[G]) := by
  let Φ := MonoidAlgebra.centralIdempotentsLiftOrderIso G hπ hI
  rw [Ring.isBlockIdempotent_iff_exists_isAtom, Ring.isBlockIdempotent_iff_exists_isAtom]
  exact ⟨fun ⟨_, hatom⟩ ↦ ⟨e.property, (Φ.isAtom_iff e).mp hatom⟩,
    fun ⟨_, hatom⟩ ↦ ⟨(Φ e).property, (Φ.isAtom_iff e).mpr hatom⟩⟩

/-- **Block-Idempotent Preservation of Henselian Central Lifting**: `centralLift hπ hI hb` is a
block idempotent of `R[G]` if and only if `b` is a block idempotent of `F[G]`. -/
@[grind =]
theorem isBlockIdempotent_centralLift_iff {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) :
    Ring.IsBlockIdempotent (MonoidAlgebra.centralLift hπ hI hb) ↔ Ring.IsBlockIdempotent b := by
  let Φ := MonoidAlgebra.centralIdempotentsLiftOrderIso G hπ hI
  rw [← MonoidAlgebra.coe_centralIdempotentsLiftOrderIso_symm_apply hπ hI ⟨b, hb⟩,
    ← isBlockIdempotent_centralIdempotentsLiftOrderIso_iff hπ hI (Φ.symm ⟨b, hb⟩),
    Φ.apply_symm_apply]

end HenselianBlockLift

end Ring

namespace MonoidAlgebra

section BlockLiftFamilies

variable {R F K G ι : Type*} [CommRing R] [CommRing F] [Algebra R F] [CommRing K] [Algebra R K]
  [Group G] [Finite G] [Fintype ι] {I : Ideal R} [HenselianRing R I]

/-- Reduction `mapRingHom G (algebraMap R F)` restricts to a bijection between the block idempotents
of `R[G]` and `F[G]`. -/
theorem bijOn_mapRingHom_isBlockIdempotent
    (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I) :
    Set.BijOn (mapRingHom G (algebraMap R F))
      {e : R[G] | Ring.IsBlockIdempotent e} {b : F[G] | Ring.IsBlockIdempotent b} :=
  ⟨fun e he ↦ by
      simpa only [Set.mem_ofPred_eq, coe_centralIdempotentsLiftOrderIso_apply] using
        (Ring.isBlockIdempotent_centralIdempotentsLiftOrderIso_iff hπ hI
          ⟨e, he.mem_centralIdempotents⟩).mpr he,
    fun _ he₁ _ he₂ heq ↦ (existsUnique_mem_centralIdempotents_mapRingHom_eq hπ hI
      (mapRingHom_mem_centralIdempotents G (algebraMap R F) he₁.mem_centralIdempotents)).unique
      ⟨he₁.mem_centralIdempotents, rfl⟩ ⟨he₂.mem_centralIdempotents, heq.symm⟩,
    fun _ hb ↦ ⟨centralLift hπ hI hb.mem_centralIdempotents,
      (Ring.isBlockIdempotent_centralLift_iff hπ hI hb.mem_centralIdempotents).mpr hb,
      mapRingHom_centralLift hπ hI hb.mem_centralIdempotents⟩⟩

variable (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I)

/-- Lifting a finite complete orthogonal family of central idempotents of `F[G]` yields a complete
orthogonal family of central idempotents of `R[G]`. -/
theorem completeOrthogonalIdempotents_centralLift {b : ι → F[G]}
    (hcent : ∀ i, b i ∈ TauCeti.centralIdempotents F[G]) (hb : CompleteOrthogonalIdempotents b) :
    CompleteOrthogonalIdempotents (fun i ↦ centralLift hπ hI (hcent i)) := by
  have hortho : OrthogonalIdempotents (fun i ↦ centralLift hπ hI (hcent i)) :=
    ⟨fun i ↦ isIdempotentElem_centralLift hπ hI (hcent i),
      fun i j hij ↦ (centralLift_mul_eq_zero_iff hπ hI (hcent i) (hcent j)).mpr (hb.ortho hij)⟩
  refine ⟨hortho, ?_⟩
  have hsum_cent : (∑ i, centralLift hπ hI (hcent i)) ∈ TauCeti.centralIdempotents R[G] :=
    TauCeti.sum_mem_centralIdempotents_of_orthogonal hortho
      (fun i ↦ centralLift_mem_centralIdempotents hπ hI (hcent i)) Finset.univ
  refine ((centralLift_eq_iff hπ hI TauCeti.one_mem_centralIdempotents hsum_cent).mpr ?_).symm.trans
    (centralLift_one hπ hI)
  rw [map_sum]; simp_rw [mapRingHom_centralLift]; exact hb.complete

/-- The Henselian central lifts of any complete orthogonal central idempotent family sum to `1`. -/
theorem sum_centralLift_eq_one {b : ι → F[G]}
    (hcent : ∀ i, b i ∈ TauCeti.centralIdempotents F[G]) (hb : CompleteOrthogonalIdempotents b) :
    ∑ i, centralLift hπ hI (hcent i) = 1 :=
  (completeOrthogonalIdempotents_centralLift hπ hI hcent hb).complete

/-- Embedding the Henselian central lifts into `K[G]` along `algebraMap R K` yields a complete
orthogonal family of central idempotents in `K[G]`. -/
theorem completeOrthogonalIdempotents_mapRingHom_centralLift {b : ι → F[G]}
    (hcent : ∀ i, b i ∈ TauCeti.centralIdempotents F[G]) (hb : CompleteOrthogonalIdempotents b) :
    CompleteOrthogonalIdempotents
      (fun i ↦ mapRingHom G (algebraMap R K) (centralLift hπ hI (hcent i))) :=
  (completeOrthogonalIdempotents_centralLift hπ hI hcent hb).map (mapRingHom G (algebraMap R K))

/-- In `K[G]`, the embedded Henselian block lifts sum to `1`, and are nonzero when `R ↪ K`. -/
theorem sum_mapRingHom_centralLift_eq_one (hK : Function.Injective (algebraMap R K)) {b : ι → F[G]}
    (hblock : ∀ i, Ring.IsBlockIdempotent (b i)) (hb : CompleteOrthogonalIdempotents b) :
    (∑ i, mapRingHom G (algebraMap R K) (centralLift hπ hI (hblock i).mem_centralIdempotents)) = 1 ∧
      ∀ i, mapRingHom G (algebraMap R K) (centralLift hπ hI (hblock i).mem_centralIdempotents) ≠
        0 := by
  refine ⟨(completeOrthogonalIdempotents_mapRingHom_centralLift hπ hI
    (fun i ↦ (hblock i).mem_centralIdempotents) hb).complete, fun i h0 ↦ ?_⟩
  have hlift : Ring.IsBlockIdempotent (centralLift hπ hI (hblock i).mem_centralIdempotents) :=
    (Ring.isBlockIdempotent_centralLift_iff hπ hI (hblock i).mem_centralIdempotents).mpr (hblock i)
  exact hlift.ne_zero (mapRingHom_injective hK (h0.trans (map_zero _).symm))

end BlockLiftFamilies

/-! ### 4. Module Block Membership, Central Dichotomy, and Simple Modules in Blocks -/

section BelongsToBlock

variable {k G : Type*} [Semiring k] [Monoid G]

/-- A left `k[G]`-module `M` **belongs to the block** cut out by `b` if `∀ m : M, b • m = m`. -/
def BelongsToBlock (b : k[G]) (M : Type*) [AddCommMonoid M] [Module k[G] M] : Prop :=
  ∀ m : M, b • m = m

theorem belongsToBlock_def (b : k[G]) (M : Type*) [AddCommMonoid M] [Module k[G] M] :
    BelongsToBlock b M = ∀ m : M, b • m = m := (rfl)

@[simp, grind =]
theorem belongsToBlock_iff {b : k[G]} {M : Type*} [AddCommMonoid M] [Module k[G] M] :
    BelongsToBlock b M ↔ ∀ m : M, b • m = m := Iff.rfl

/-- For an idempotent `b : k[G]`, `BelongsToBlock b M` holds iff `b • (⊤ : Set M) = ⊤`. -/
theorem belongsToBlock_iff_smul_top_set {b : k[G]} (hb : IsIdempotentElem b) (M : Type*)
    [AddCommMonoid M] [Module k[G] M] : BelongsToBlock b M ↔ b • (⊤ : Set M) = ⊤ := by
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun m ↦ ⟨m, trivial, h m⟩, fun h m ↦ ?_⟩
  have hm : m ∈ b • (⊤ : Set M) := by rw [h]; trivial
  rcases hm with ⟨x, -, rfl⟩; rw [← mul_smul, hb.eq]

/-- On a `[Nontrivial]` `k[G]`-module `M`, `BelongsToBlock b M` and `∀ m : M, b • m = 0` are
mutually exclusive. -/
theorem not_belongsToBlock_and_forall_smul_eq_zero {M : Type*} [AddCommMonoid M] [Module k[G] M]
    [Nontrivial M] (b : k[G]) : ¬ (BelongsToBlock b M ∧ ∀ m : M, b • m = 0) := fun ⟨h1, h0⟩ ↦
  let ⟨m, hm⟩ := exists_ne (0 : M); hm ((h1 m).symm.trans (h0 m))

end BelongsToBlock

/-- For `ρ : Representation k G V`, `BelongsToBlock b ρ.asModule ↔ ρ.asAlgebraHom b = 1`. -/
theorem belongsToBlock_asModule_iff {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) (b : k[G]) :
    BelongsToBlock b ρ.asModule ↔ ρ.asAlgebraHom b = 1 := by
  rw [belongsToBlock_iff, LinearMap.ext_iff]
  refine ⟨fun h v ↦ ?_, fun h x ↦ ρ.asModuleEquiv.injective ?_⟩
  · simpa only [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
      Module.End.one_eq_id, LinearMap.id_apply] using
      congrArg ρ.asModuleEquiv (h (ρ.asModuleEquiv.symm v))
  · simpa only [Representation.asModuleEquiv_map_smul, Module.End.one_eq_id,
      LinearMap.id_apply] using h (ρ.asModuleEquiv x)

section BelongsToBlockRing

variable {k G : Type*} [Ring k] [Monoid G]

/-- For `b ∈ TauCeti.centralIdempotents k[G]`, `BelongsToBlock b M` holds iff
`(Ideal.span {b} : Ideal k[G]) • (⊤ : Submodule k[G] M) = ⊤`. -/
theorem belongsToBlock_iff_span_singleton_smul_top {b : k[G]}
    (hb : b ∈ TauCeti.centralIdempotents k[G]) (M : Type*) [AddCommGroup M] [Module k[G] M] :
    BelongsToBlock b M ↔ (Ideal.span {b} : Ideal k[G]) • (⊤ : Submodule k[G] M) = ⊤ := by
  refine ⟨fun h ↦ eq_top_iff.mpr fun m _ ↦ ?_, fun h m ↦ ?_⟩
  · rw [← h m]; exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self b) Submodule.mem_top
  · have hm : m ∈ (Ideal.span {b} : Ideal k[G]) • (⊤ : Submodule k[G] M) := by
      rw [h]; exact Submodule.mem_top
    refine Submodule.smul_induction_on hm (fun a ha x _ ↦ ?_) fun _ _ hu hv ↦ by
      rw [smul_add, hu, hv]
    have hab := (TauCeti.mem_span_singleton_iff_mul_eq_self
      (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb)).mp ha
    rw [← mul_smul, TauCeti.mul_comm_of_mem_centralIdempotents hb a, hab]

private def centralIdempotentEnd {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] {b : A}
    (hb : b ∈ TauCeti.centralIdempotents A) : Module.End A M where
  toFun m := b • m
  map_add' := smul_add b
  map_smul' a m := by
    change b • (a • m) = a • (b • m)
    rw [← mul_smul, ← mul_smul, TauCeti.mul_comm_of_mem_centralIdempotents hb a]

/-- **Central-Idempotent Dichotomy on Indecomposable Modules**: for
`b ∈ TauCeti.centralIdempotents k[G]` and indecomposable `P`, either `BelongsToBlock b P` or
`∀ p : P, b • p = 0`. -/
theorem belongsToBlock_or_smul_eq_zero_of_isIndecomposableModule {P : Type*} [AddCommGroup P]
    [Module k[G] P] {b : k[G]} (hb : b ∈ TauCeti.centralIdempotents k[G])
    (hP : TauCeti.IsIndecomposableModule k[G] P) :
    BelongsToBlock b P ∨ ∀ p : P, b • p = 0 := by
  have hidem : IsIdempotentElem (centralIdempotentEnd (M := P) hb) := by
    ext m; change b • (b • m) = b • m
    rw [← mul_smul, (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).eq]
  rcases hP.eq_zero_or_eq_one_of_isIdempotentElem hidem with h0 | h1
  · exact Or.inr fun p ↦ DFunLike.congr_fun h0 p
  · exact Or.inl fun p ↦ DFunLike.congr_fun h1 p

/-- **Central-Idempotent Dichotomy on Simple Modules**: for `b ∈ TauCeti.centralIdempotents k[G]`
and `[IsSimpleModule k[G] S]`, either `BelongsToBlock b S` or `∀ s : S, b • s = 0`. -/
theorem belongsToBlock_or_smul_eq_zero_of_isSimpleModule {S : Type*} [AddCommGroup S]
    [Module k[G] S] [IsSimpleModule k[G] S] {b : k[G]} (hb : b ∈ TauCeti.centralIdempotents k[G]) :
    BelongsToBlock b S ∨ ∀ s : S, b • s = 0 :=
  belongsToBlock_or_smul_eq_zero_of_isIndecomposableModule hb
    TauCeti.IsSimpleModule.isIndecomposableModule

/-- Under a finite `CompleteOrthogonalIdempotents` family of central idempotents `b : ι → k[G]`,
every indecomposable `k[G]`-module `P` belongs to a **unique** index `i : ι`. -/
theorem existsUnique_belongsToBlock_of_isIndecomposableModule {P ι : Type*} [AddCommGroup P]
    [Module k[G] P] [Fintype ι] {b : ι → k[G]} (hb : CompleteOrthogonalIdempotents b)
    (hcent : ∀ i, b i ∈ TauCeti.centralIdempotents k[G])
    (hP : TauCeti.IsIndecomposableModule k[G] P) : ∃! i : ι, BelongsToBlock (b i) P :=
  hP.existsUnique_forall_smul_eq_self hb fun i ↦
    (TauCeti.mem_centralIdempotents.mp (hcent i)).2

/-- Under a finite `CompleteOrthogonalIdempotents` family of central idempotents `b : ι → k[G]`,
every simple `k[G]`-module `S` belongs to a **unique** index `i : ι`. -/
theorem existsUnique_belongsToBlock_of_isSimpleModule {S ι : Type*} [AddCommGroup S]
    [Module k[G] S] [IsSimpleModule k[G] S] [Fintype ι] {b : ι → k[G]}
    (hb : CompleteOrthogonalIdempotents b) (hcent : ∀ i, b i ∈ TauCeti.centralIdempotents k[G]) :
    ∃! i : ι, BelongsToBlock (b i) S :=
  existsUnique_belongsToBlock_of_isIndecomposableModule hb hcent
    TauCeti.IsSimpleModule.isIndecomposableModule

end BelongsToBlockRing

end MonoidAlgebra

namespace Ring.IsBlockIdempotent

/-- For any block idempotent `b` in an associative ring `A`, `Ideal.span {b}` is nontrivial. -/
theorem nontrivial_span_singleton {A : Type*} [Ring A] {b : A} (hb : Ring.IsBlockIdempotent b) :
    Nontrivial (Ideal.span {b} : Ideal A) :=
  ⟨⟨⟨b, Ideal.mem_span_singleton_self b⟩, 0, fun h ↦ hb.ne_zero (congrArg Subtype.val h)⟩⟩

/-- For any block idempotent `b` in an associative ring `A`, the corner `b A b` is nontrivial. -/
theorem nontrivial_corner {A : Type*} [Ring A] {b : A} (hb : Ring.IsBlockIdempotent b) :
    Nontrivial hb.isIdempotentElem.Corner :=
  ⟨⟨1, 0, fun h ↦ hb.ne_zero (congrArg Subtype.val h)⟩⟩

end Ring.IsBlockIdempotent

namespace MonoidAlgebra

/-- **Non-emptiness of `IBr(B)`**: for every block idempotent `b` of `k[G]`, there exists a left
ideal `𝔪 : Ideal k[G]` such that `k[G] ⧸ 𝔪` is a simple `k[G]`-module belonging to `b`. -/
theorem exists_isSimpleModule_belongsToBlock {k G : Type*} [Ring k] [Monoid G] {b : k[G]}
    (hb : Ring.IsBlockIdempotent b) :
    ∃ 𝔪 : Ideal k[G], IsSimpleModule k[G] (k[G] ⧸ 𝔪) ∧ BelongsToBlock b (k[G] ⧸ 𝔪) := by
  have hc := hb.mem_centralIdempotents
  have hproper : (Ideal.span {1 - b} : Ideal k[G]) ≠ ⊤ := fun htop ↦ by
    have hmul : (1 : k[G]) * (1 - b) = 1 :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hb.isIdempotentElem.one_sub).mp
        (htop ▸ Submodule.mem_top)
    rw [one_mul, sub_eq_self] at hmul; exact hb.ne_zero hmul
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span {1 - b}) hproper
  refine ⟨𝔪, isSimpleModule_iff_isCoatom.mpr hmax.out,
    fun q ↦ Submodule.Quotient.induction_on 𝔪 q fun x ↦ ?_⟩
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.eq]
  have hxb : b * x - x = -(x • (1 - b)) := by
    rw [smul_eq_mul, mul_sub, mul_one, TauCeti.mul_comm_of_mem_centralIdempotents hc x, neg_sub]
  rw [hxb]; exact 𝔪.neg_mem (𝔪.smul_mem x (hle (Ideal.mem_span_singleton_self (1 - b))))

/-! ### 5. Augmentation Characterization and the Principal Block Idempotent -/

@[simp, grind =]
theorem trivial_asAlgebraHom_apply {k G : Type*} [CommSemiring k] [Monoid G] (x : k[G]) (c : k) :
    (Representation.trivial k G k).asAlgebraHom x c =
      MonoidAlgebra.augmentation k G x * c := by
  simp [Representation.asAlgebraHom_trivial]

@[grind =]
theorem belongsToBlock_trivial_iff_augmentation_eq_one {k G : Type*} [CommSemiring k] [Monoid G]
    (x : k[G]) :
    BelongsToBlock x (Representation.trivial k G k).asModule ↔
      MonoidAlgebra.augmentation k G x = 1 := by
  rw [belongsToBlock_asModule_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ LinearMap.ext fun c ↦ by simp [h]⟩
  simpa only [trivial_asAlgebraHom_apply, mul_one, Module.End.one_eq_id, LinearMap.id_apply] using
    DFunLike.congr_fun h (1 : k)

private theorem eq_of_isBlockIdempotent_augmentation_eq_one {k G : Type*} [Ring k] [Nontrivial k]
    [Monoid G] {b₁ b₂ : k[G]} (hb₁ : Ring.IsBlockIdempotent b₁) (hb₂ : Ring.IsBlockIdempotent b₂)
    (hε₁ : MonoidAlgebra.augmentation k G b₁ = 1)
    (hε₂ : MonoidAlgebra.augmentation k G b₂ = 1) : b₁ = b₂ := by
  have hne : b₂ * b₁ ≠ 0 := fun h0 ↦ one_ne_zero (α := k) <| by
    simpa only [map_mul, hε₁, hε₂, mul_one, map_zero] using
      congrArg (MonoidAlgebra.augmentation k G) h0
  have h1 := (hb₁.mul_eq_zero_or_eq hb₂.mem_centralIdempotents).resolve_left hne
  have h2 := (hb₂.mul_eq_zero_or_eq hb₁.mem_centralIdempotents).resolve_left fun h0 ↦
    hne ((TauCeti.mul_comm_of_mem_centralIdempotents hb₂.mem_centralIdempotents b₁).trans h0)
  exact h1.symm.trans
    ((TauCeti.mul_comm_of_mem_centralIdempotents hb₂.mem_centralIdempotents b₁).trans h2)

section FieldFiniteGroup

variable (F G : Type*) [Field F] [Group G] [Finite G]

/-- Over a field `F` and finite group `G`, there exists a unique block idempotent `b₀ : F[G]` with
`TauCeti.MonoidAlgebra.augmentation F G b₀ = 1`. -/
theorem existsUnique_isBlockIdempotent_augmentation_eq_one :
    ∃! b₀ : F[G], Ring.IsBlockIdempotent b₀ ∧ MonoidAlgebra.augmentation F G b₀ = 1 := by
  have : IsNoetherianRing F[G] :=
    let _ := Fintype.ofFinite G
    let _ : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
    IsNoetherianRing.of_finite F F[G]
  obtain ⟨_, b, hb, hblock⟩ := Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent F[G]
  have hsum : ∑ i, MonoidAlgebra.augmentation F G (b i) = 1 := by
    rw [← map_sum, hb.complete, map_one]
  obtain ⟨i, -, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ one_ne_zero)
  have hi_one : MonoidAlgebra.augmentation F G (b i) = 1 :=
    (IsIdempotentElem.iff_eq_zero_or_one.mp
      ((hblock i).isIdempotentElem.map (MonoidAlgebra.augmentation F G))).resolve_left hi_ne
  exact ⟨b i, ⟨hblock i, hi_one⟩, fun _ ⟨hb', hε'⟩ ↦
    eq_of_isBlockIdempotent_augmentation_eq_one hb' (hblock i) hε' hi_one⟩

/-- The **principal block idempotent** `b₀` of `F[G]`: the unique block idempotent of `F[G]`
satisfying `TauCeti.MonoidAlgebra.augmentation F G b₀ = 1`. -/
noncomputable def principalBlockIdempotent : F[G] :=
  (existsUnique_isBlockIdempotent_augmentation_eq_one F G).choose

theorem principalBlockIdempotent_def :
    principalBlockIdempotent F G =
      (existsUnique_isBlockIdempotent_augmentation_eq_one F G).choose := (rfl)

/-- `principalBlockIdempotent F G` is a block idempotent of `F[G]`. -/
theorem isBlockIdempotent_principalBlockIdempotent :
    Ring.IsBlockIdempotent (principalBlockIdempotent F G) :=
  (existsUnique_isBlockIdempotent_augmentation_eq_one F G).choose_spec.1.1

/-- The augmentation of `principalBlockIdempotent F G` equals `1`. -/
@[simp, grind =]
theorem augmentation_principalBlockIdempotent :
    MonoidAlgebra.augmentation F G (principalBlockIdempotent F G) = 1 :=
  (existsUnique_isBlockIdempotent_augmentation_eq_one F G).choose_spec.1.2

/-- `(Representation.trivial F G F).asModule` belongs to `principalBlockIdempotent F G`. -/
theorem belongsToBlock_principalBlockIdempotent_trivial :
    BelongsToBlock (principalBlockIdempotent F G) (Representation.trivial F G F).asModule :=
  (belongsToBlock_trivial_iff_augmentation_eq_one _).mpr (augmentation_principalBlockIdempotent F G)

end FieldFiniteGroup

/-- Uniqueness characterization of `principalBlockIdempotent F G` via augmentation `1`. -/
theorem eq_principalBlockIdempotent_iff {F G : Type*} [Field F] [Group G] [Finite G] {b : F[G]} :
    b = principalBlockIdempotent F G ↔
      Ring.IsBlockIdempotent b ∧ MonoidAlgebra.augmentation F G b = 1 :=
  ⟨fun h ↦ h ▸ ⟨isBlockIdempotent_principalBlockIdempotent F G,
      augmentation_principalBlockIdempotent F G⟩,
    fun ⟨hb, hε⟩ ↦ (existsUnique_isBlockIdempotent_augmentation_eq_one F G).choose_spec.2 b
      ⟨hb, hε⟩⟩

/-- Every non-principal block idempotent `b ≠ principalBlockIdempotent F G` has augmentation `0`. -/
theorem augmentation_eq_zero_of_isBlockIdempotent_of_ne {F G : Type*} [Field F] [Group G] [Finite G]
    {b : F[G]} (hb : Ring.IsBlockIdempotent b) (hne : b ≠ principalBlockIdempotent F G) :
    MonoidAlgebra.augmentation F G b = 0 :=
  (IsIdempotentElem.iff_eq_zero_or_one.mp
    (hb.isIdempotentElem.map (MonoidAlgebra.augmentation F G))).resolve_right
    fun h1 ↦ hne (eq_principalBlockIdempotent_iff.mpr ⟨hb, h1⟩)

@[simp, grind =]
theorem augmentation_centralLift_principalBlockIdempotent {R F G : Type*} [CommRing R] [Field F]
    [Algebra R F] [Group G] [Finite G] {I : Ideal R} [HenselianRing R I]
    (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I) :
    MonoidAlgebra.augmentation R G
      (centralLift hπ hI (isBlockIdempotent_principalBlockIdempotent F G).mem_centralIdempotents) =
      1 := by
  set hb₀ := (isBlockIdempotent_principalBlockIdempotent F G).mem_centralIdempotents
  set e := MonoidAlgebra.augmentation R G (centralLift hπ hI hb₀)
  have he := (isIdempotentElem_centralLift hπ hI hb₀).map (MonoidAlgebra.augmentation R G)
  have himg : algebraMap R F e = 1 := by
    rw [← augmentation_mapRingHom R, mapRingHom_centralLift, augmentation_principalBlockIdempotent]
  have hmk : Ideal.Quotient.mk I e = Ideal.Quotient.mk I 1 := by
    rw [Ideal.Quotient.eq, ← hI, RingHom.mem_ker, map_sub, himg, map_one, sub_self]
  exact (TauCeti.HenselianRing.bijOn_quotient_mk_isIdempotentElem I).injOn he IsIdempotentElem.one
    hmk

/-! ### 6. `[Nontrivial]` Separation Witnesses on `Multiplicative (ZMod 2)` -/

section Witnesses

private theorem zmod_two_mul_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases Fin.exists_fin_two.mp ⟨Multiplicative.toAdd g, rfl⟩ with h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective h0)
  · exact Or.inr (Multiplicative.toAdd.injective h1)

private theorem coeff_add_single_zmod_two {R : Type*} [Semiring R] (a b : R) :
    (single (1 : Multiplicative (ZMod 2)) a +
        single (Multiplicative.ofAdd (1 : ZMod 2)) b).coeff 1 = a ∧
      (single (1 : Multiplicative (ZMod 2)) a +
        single (Multiplicative.ofAdd (1 : ZMod 2)) b).coeff
          (Multiplicative.ofAdd (1 : ZMod 2)) = b := by constructor <;> simp [coeff_single]

private theorem monoidAlgebra_zmod_two_decomp {R : Type*} [Semiring R]
    (x : MonoidAlgebra R (Multiplicative (ZMod 2))) :
    x = single 1 (x.coeff 1) +
      single (Multiplicative.ofAdd (1 : ZMod 2)) (x.coeff (Multiplicative.ofAdd 1)) := by
  refine MonoidAlgebra.ext <| Finsupp.ext fun g ↦ ?_
  rcases zmod_two_mul_cases g with rfl | rfl
  · exact (coeff_add_single_zmod_two (x.coeff 1) (x.coeff (Multiplicative.ofAdd 1))).1.symm
  · exact (coeff_add_single_zmod_two (x.coeff 1) (x.coeff (Multiplicative.ofAdd 1))).2.symm

private theorem mul_add_single_zmod_two {R : Type*} [Semiring R] (a₁ b₁ a₂ b₂ : R) :
    (single (1 : Multiplicative (ZMod 2)) a₁ + single (Multiplicative.ofAdd (1 : ZMod 2)) b₁) *
      (single (1 : Multiplicative (ZMod 2)) a₂ + single (Multiplicative.ofAdd (1 : ZMod 2)) b₂) =
      single 1 (a₁ * a₂ + b₁ * b₂) +
        single (Multiplicative.ofAdd (1 : ZMod 2)) (a₁ * b₂ + b₁ * a₂) := by
  have hg₁_sq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
    decide
  simp only [add_mul, mul_add, single_mul_single, one_mul, mul_one, hg₁_sq]
  have hswap : ∀ u v w t : MonoidAlgebra R (Multiplicative (ZMod 2)),
      (u + v) + (w + t) = (u + t) + (w + v) := fun _ _ _ _ ↦ by abel
  rw [hswap, ← single_add, ← single_add]

/-- Over `ZMod 3` (`3 ∤ 2`), `1` in `(ZMod 3)[Multiplicative (ZMod 2)]` splits into two nonzero
orthogonal central idempotents, hence is not a block idempotent. -/
theorem not_isBlockIdempotent_one_zmod_three_zmod_two :
    ¬ Ring.IsBlockIdempotent (1 : MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2))) := by
  intro hblock
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let e₁ : MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2)) := single 1 2 + single g₁ 2
  let e₂ : MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2)) := single 1 2 + single g₁ 1
  have hsum : e₁ + e₂ = 1 := by
    have hs : e₁ + e₂ = single 1 (2 + 2) + single g₁ (2 + 1) := by
      dsimp only [e₁, e₂]; rw [add_add_add_comm, ← single_add, ← single_add]
    rw [hs, (by decide : (2 + 2 : ZMod 3) = 1), (by decide : (2 + 1 : ZMod 3) = 0),
      single_zero, add_zero, one_def]
  have hmul : e₁ * e₂ = 0 := by
    simpa only [e₁, e₂, g₁, (by decide : (2 * 2 + 2 * 1 : ZMod 3) = 0),
      (by decide : (2 * 1 + 2 * 2 : ZMod 3) = 0), single_zero, add_zero] using
      mul_add_single_zmod_two (2 : ZMod 3) 2 2 1
  obtain ⟨he₁, he₂⟩ := IsIdempotentElem.of_mul_add hmul hsum
  have hc₁ : e₁ ∈ TauCeti.centralIdempotents _ :=
    TauCeti.mem_centralIdempotents.mpr ⟨he₁, Subring.mem_center_iff.mpr fun x ↦ mul_comm x e₁⟩
  have hc₂ : e₂ ∈ TauCeti.centralIdempotents _ :=
    TauCeti.mem_centralIdempotents.mpr ⟨he₂, Subring.mem_center_iff.mpr fun x ↦ mul_comm x e₂⟩
  have hne : ∀ c : ZMod 3, single (1 : Multiplicative (ZMod 2)) 2 + single g₁ c ≠ 0 := fun c h0 ↦
    (by decide : (2 : ZMod 3) ≠ 0) <| by
      simpa only [g₁, (coeff_add_single_zmod_two (2 : ZMod 3) c).1, coeff_zero,
        zero_apply] using congrArg (fun u : MonoidAlgebra (ZMod 3) _ ↦ u.coeff 1) h0
  exact (hblock.2.2 e₁ e₂ hc₁ hc₂ hmul hsum).elim (hne 2) (hne 1)

/-- **Coprime-characteristic `[Nontrivial]` separation witness**: on `Multiplicative (ZMod 2)` over
`ZMod 3`, `principalBlockIdempotent ≠ 1`. -/
theorem principalBlockIdempotent_zmod_three_zmod_two_ne_one :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      Nontrivial (MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2))) ∧
      principalBlockIdempotent (ZMod 3) (Multiplicative (ZMod 2)) ≠ 1 :=
  ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩, inferInstance, fun h1 ↦
    not_isBlockIdempotent_one_zmod_three_zmod_two
      (h1 ▸ isBlockIdempotent_principalBlockIdempotent (ZMod 3) (Multiplicative (ZMod 2)))⟩

/-- **Modular-characteristic `[Nontrivial]` separation witness**: on `Multiplicative (ZMod 2)` over
`ZMod 2`, `principalBlockIdempotent = 1`. -/
theorem principalBlockIdempotent_zmod_two_zmod_two_eq_one :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      Nontrivial (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) ∧
      principalBlockIdempotent (ZMod 2) (Multiplicative (ZMod 2)) = 1 := by
  refine ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩, inferInstance, ?_⟩
  set b₀ := principalBlockIdempotent (ZMod 2) (Multiplicative (ZMod 2))
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hb₀_decomp : b₀ = single 1 (b₀.coeff 1) + single g₁ (b₀.coeff g₁) :=
    monoidAlgebra_zmod_two_decomp b₀
  have hsq_eq : b₀ = single 1 (b₀.coeff 1 * b₀.coeff 1 + b₀.coeff g₁ * b₀.coeff g₁) +
      single g₁ (b₀.coeff 1 * b₀.coeff g₁ + b₀.coeff g₁ * b₀.coeff 1) := by
    calc b₀ = b₀ * b₀ := (isBlockIdempotent_principalBlockIdempotent (ZMod 2)
          (Multiplicative (ZMod 2))).isIdempotentElem.eq.symm
      _ = _ := by
        conv_lhs => rw [hb₀_decomp]
        exact mul_add_single_zmod_two (b₀.coeff 1) (b₀.coeff g₁) (b₀.coeff 1) (b₀.coeff g₁)
  have hcoeff_g₁ : b₀.coeff g₁ = 0 := by
    have hc := congrArg (fun u : MonoidAlgebra (ZMod 2) _ ↦ u.coeff g₁) hsq_eq
    rw [(coeff_add_single_zmod_two _ _).2] at hc
    exact hc.trans <| by
      rw [mul_comm (b₀.coeff g₁), ← two_mul, (by decide : (2 : ZMod 2) = 0), zero_mul]
  have hcoeff_one : b₀.coeff 1 = 1 := by
    have haug : MonoidAlgebra.augmentation (ZMod 2) (Multiplicative (ZMod 2)) b₀ = 1 :=
      augmentation_principalBlockIdempotent (ZMod 2) (Multiplicative (ZMod 2))
    rwa [hb₀_decomp, hcoeff_g₁, single_zero, add_zero,
      MonoidAlgebra.augmentation_single] at haug
  rw [hb₀_decomp, hcoeff_one, hcoeff_g₁, single_zero, add_zero, one_def]

/-- Positive and negative `[Nontrivial]` witnesses for `MonoidAlgebra.BelongsToBlock` on
`Multiplicative (ZMod 2)` over `ZMod 3`. -/
theorem exists_nontrivial_belongsToBlock_zmod_three :
    Nontrivial (Representation.trivial (ZMod 3) (Multiplicative (ZMod 2)) (ZMod 3)).asModule ∧
      BelongsToBlock (principalBlockIdempotent (ZMod 3) (Multiplicative (ZMod 2)))
        (Representation.trivial (ZMod 3) (Multiplicative (ZMod 2)) (ZMod 3)).asModule ∧
      ¬ BelongsToBlock (1 - principalBlockIdempotent (ZMod 3) (Multiplicative (ZMod 2)))
        (Representation.trivial (ZMod 3) (Multiplicative (ZMod 2)) (ZMod 3)).asModule :=
  ⟨(Representation.trivial (ZMod 3) (Multiplicative (ZMod 2))
      (ZMod 3)).asModuleEquiv.toEquiv.nontrivial,
    belongsToBlock_principalBlockIdempotent_trivial (ZMod 3) (Multiplicative (ZMod 2)), by
      rw [belongsToBlock_trivial_iff_augmentation_eq_one, map_sub, map_one,
        augmentation_principalBlockIdempotent, sub_self]
      exact zero_ne_one⟩

end Witnesses

end MonoidAlgebra

end
