module

public import PaperLib.Algebra.DifferentialGraded.Subalgebra.Basic
public import PaperLib.Algebra.DifferentialGraded.Subalgebra.Equiv
public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation

/-!
# Differential Graded Ideals, Quotients, and Acyclic Quasi-Isomorphisms

This module develops differential graded two-sided ideals, quotient differential graded algebras,
universal factorization and isomorphism theorems, and the sharp acyclicity criterion for quotient
quasi-isomorphisms on internally `ℤ`-graded differential graded `R`-algebras
(`TauCeti.IsDGAlgebra`):

- **Differential graded two-sided ideals (`TauCeti.IsDGIdeal`)**: `Prop`-valued mixin class
  asserting that `I : TwoSidedIdeal A` is homogeneous (`I.asIdeal.IsHomogeneous 𝒜`) and closed
  under `d` (`x ∈ I → d x ∈ I`), with component membership (`decompose_mem`, `proj_mem`,
  `mem_iff_decompose_mem`), acyclicity `TauCeti.IsDGIdeal.IsAcyclic`, and the uniquely descended
  `R`-linear quotient differential `TauCeti.IsDGIdeal.quotientDifferential`.
- **Quotient differential graded algebras and universal property**: induced structure
  `TauCeti.IsDGIdeal.isDGAlgebra_quotient` on `TauCeti.GradedAlgebra.quotientPiece 𝒜 I.asIdeal`,
  canonical surjective projection `TauCeti.IsDGIdeal.quotientDGAlgHom` with kernel `I`, and
  universal factorization `TauCeti.IsDGIdeal.quotientLift` (`existsUnique_quotientDGAlgHom_comp`).
- **Closure and First Isomorphism Theorem**: closure of `TauCeti.IsDGIdeal` under `⊥`, `⊤`,
  `I ⊔ J`, `I ⊓ J`, `sInf`, `iInf`, `J.comap f`, `TwoSidedIdeal.ker f`, and `ε.twoSidedIdeal`,
  plus canonical equivalences `TauCeti.DGAlgHom.quotientKerEquivRange` and
  `TauCeti.DGAlgHom.quotientKerEquivOfSurjective`.
- **Acyclic ideal criterion and witnesses**: three-way `List.TFAE` equivalence between
  `IsDGIdeal.IsAcyclic d I`, `(quotientDGAlgHom hA I).IsQuasiIso`, and
  `(quotientDGAlgHom hA I).IsTrivialFibration`, alongside nontrivial separation witnesses over any
  `[CommRing R] [Nontrivial R]`.

## Main declarations

- `TauCeti.IsDGIdeal`, `TauCeti.IsDGIdeal.IsAcyclic`: differential graded two-sided ideals and
  cycle-level acyclicity.
- `TauCeti.IsDGIdeal.quotientDifferential`, `TauCeti.IsDGIdeal.isDGAlgebra_quotient`,
  `TauCeti.IsDGIdeal.quotientDGAlgHom`, `TauCeti.IsDGIdeal.quotientLift`: descended differential,
  quotient DG algebra structure, canonical projection, and universal quotient lift.
- `TauCeti.DGAlgHom.isDGIdeal_comap`, `TauCeti.DGAlgHom.isDGIdeal_ker`,
  `TauCeti.DGAlgAugmentation.isDGIdeal_twoSidedIdeal`: pullback, kernel, and augmentation ideals.
- `TauCeti.DGAlgHom.quotientKerEquivRange`, `TauCeti.DGAlgHom.quotientKerEquivOfSurjective`:
  First Isomorphism Theorem for morphisms of differential graded algebras.
- `TauCeti.IsDGIdeal.tfae_isAcyclic_quotientDGAlgHom`,
  `TauCeti.IsDGIdeal.isQuasiIso_quotientDGAlgHom_iff`,
  `TauCeti.IsDGIdeal.isTrivialFibration_quotientDGAlgHom_iff`: acyclic ideal quasi-isomorphism
  characterization.
- `TauCeti.exists_homogeneous_not_isDGIdeal`, `TauCeti.exists_ne_bot_isDGIdeal_not_isAcyclic`,
  `TauCeti.exists_proper_nontrivial_isAcyclic_isDGIdeal`: nontrivial separation witnesses.
-/

@[expose] public section

open scoped DirectSum
open PaperLib.Algebra.DifferentialGraded

namespace TauCeti

universe uR uA uB

/-! ### Differential graded two-sided ideals, acyclicity, and descended differentials -/

section IsDGIdealDef

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]

/-- A two-sided ideal `I` of an internally `ℤ`-graded `R`-algebra `(A, 𝒜)` with `R`-linear
endomorphism `d` is a **differential graded ideal** if `I` is homogeneous with respect to `𝒜`
(`I.asIdeal.IsHomogeneous 𝒜`) and stable under `d` (`d x ∈ I` whenever `x ∈ I`). -/
class IsDGIdeal (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]
    (d : A →ₗ[R] A) (I : TwoSidedIdeal A) : Prop where
  /-- Every homogeneous component of an element of `I` belongs to `I`. -/
  isHomogeneous : I.asIdeal.IsHomogeneous 𝒜
  /-- The differential maps `I` into `I`. -/
  map_mem : ∀ ⦃x : A⦄, x ∈ I → d x ∈ I

/-- A two-sided ideal `I` is a differential graded ideal if and only if its underlying ideal is
homogeneous and `I` is closed under `d`. -/
@[simp, grind =]
theorem isDGIdeal_iff {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} {I : TwoSidedIdeal A} :
    IsDGIdeal 𝒜 d I ↔ I.asIdeal.IsHomogeneous 𝒜 ∧ ∀ ⦃x : A⦄, x ∈ I → d x ∈ I :=
  ⟨fun h ↦ ⟨h.isHomogeneous, h.map_mem⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsDGIdeal

/-- A two-sided ideal `I` is **acyclic** with respect to `d` if every cycle of `(A, d)` lying in
`I` is the differential of an element of `I`: `∀ z ∈ I, d z = 0 → ∃ y ∈ I, d y = z`. -/
def IsAcyclic (d : A →ₗ[R] A) (I : TwoSidedIdeal A) : Prop :=
  ∀ ⦃z : A⦄, z ∈ I → d z = 0 → ∃ y ∈ I, d y = z

/-- Definitional equality for `IsDGIdeal.IsAcyclic`. -/
theorem isAcyclic_def (d : A →ₗ[R] A) (I : TwoSidedIdeal A) :
    IsAcyclic d I = (∀ ⦃z : A⦄, z ∈ I → d z = 0 → ∃ y ∈ I, d y = z) := rfl

/-- Characterization of `IsDGIdeal.IsAcyclic`: every `d`-cycle in `I` bounds inside `I`. -/
@[simp, grind =]
theorem isAcyclic_iff {d : A →ₗ[R] A} {I : TwoSidedIdeal A} :
    IsAcyclic d I ↔ ∀ ⦃z : A⦄, z ∈ I → d z = 0 → ∃ y ∈ I, d y = z := Iff.rfl

variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

/-- Every homogeneous component `(DirectSum.decompose 𝒜 x p : A)` of `x ∈ I` belongs to `I`. -/
theorem decompose_mem (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I] (p : ℤ) {x : A}
    (hx : x ∈ I) : (DirectSum.decompose 𝒜 x p : A) ∈ I :=
  TwoSidedIdeal.mem_asIdeal.mp (hI.isHomogeneous p (TwoSidedIdeal.mem_asIdeal.mpr hx))

/-- Every homogeneous projection `GradedRing.proj 𝒜 p x` of `x ∈ I` belongs to `I`. -/
theorem proj_mem (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I] (p : ℤ) {x : A}
    (hx : x ∈ I) : GradedRing.proj 𝒜 p x ∈ I :=
  decompose_mem (𝒜 := 𝒜) (d := d) I p hx

/-- Membership in a differential graded ideal holds iff every homogeneous component lies in `I`. -/
theorem mem_iff_decompose_mem (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I] {x : A} :
    x ∈ I ↔ ∀ p : ℤ, (DirectSum.decompose 𝒜 x p : A) ∈ I :=
  (TwoSidedIdeal.mem_asIdeal.symm.trans hI.isHomogeneous.mem_iff).trans
    (forall_congr' fun _ ↦ TwoSidedIdeal.mem_asIdeal)

/-- The **quotient differential** `d̄ : (A ⧸ I.asIdeal) →ₗ[R] (A ⧸ I.asIdeal)` descended from `d`
modulo a differential graded two-sided ideal `I`. -/
def quotientDifferential (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I] :
    (A ⧸ I.asIdeal) →ₗ[R] (A ⧸ I.asIdeal) :=
  (I.asIdeal.restrictScalars R).mapQ (I.asIdeal.restrictScalars R) d
    fun _ hx ↦ TwoSidedIdeal.mem_asIdeal.mpr (hI.map_mem (TwoSidedIdeal.mem_asIdeal.mp hx))

/-- Definitional equality for `IsDGIdeal.quotientDifferential`. -/
theorem quotientDifferential_def (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I] :
    quotientDifferential (𝒜 := 𝒜) (d := d) I =
      (I.asIdeal.restrictScalars R).mapQ (I.asIdeal.restrictScalars R) d
        (fun _ hx ↦ TwoSidedIdeal.mem_asIdeal.mpr
          (hI.map_mem (TwoSidedIdeal.mem_asIdeal.mp hx))) := rfl

/-- The quotient differential commutes with the canonical quotient map `Ideal.Quotient.mk`. -/
@[simp, grind =]
theorem quotientDifferential_mk (I : TwoSidedIdeal A) [IsDGIdeal 𝒜 d I] (a : A) :
    quotientDifferential (𝒜 := 𝒜) (d := d) I (Ideal.Quotient.mk I.asIdeal a) =
      Ideal.Quotient.mk I.asIdeal (d a) := rfl

/-- Linear-map intertwining identity for `quotientDifferential` and `Ideal.Quotient.mkₐ`. -/
theorem quotientDifferential_comp_mkₐ (I : TwoSidedIdeal A) [IsDGIdeal 𝒜 d I] :
    (quotientDifferential (𝒜 := 𝒜) (d := d) I).comp
      (Ideal.Quotient.mkₐ R I.asIdeal).toLinearMap =
      (Ideal.Quotient.mkₐ R I.asIdeal).toLinearMap.comp d :=
  LinearMap.ext fun _ ↦ rfl

/-- Uniqueness characterization of `IsDGIdeal.quotientDifferential`: an `R`-linear endomorphism
`q` of `A ⧸ I.asIdeal` equals `quotientDifferential I` if and only if
`q (Ideal.Quotient.mk I.asIdeal a) = Ideal.Quotient.mk I.asIdeal (d a)` for every `a : A`. -/
theorem eq_quotientDifferential_iff (I : TwoSidedIdeal A) [IsDGIdeal 𝒜 d I]
    {q : (A ⧸ I.asIdeal) →ₗ[R] (A ⧸ I.asIdeal)} :
    q = quotientDifferential (𝒜 := 𝒜) (d := d) I ↔
      ∀ a : A, q (Ideal.Quotient.mk I.asIdeal a) = Ideal.Quotient.mk I.asIdeal (d a) := by
  refine ⟨fun h a ↦ by rw [h, quotientDifferential_mk], fun h ↦ LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact h a

end IsDGIdeal

end IsDGIdealDef

/-! ### Quotient DG algebras, universal property, closure, and First Isomorphism Theorem -/

section QuotientAndClosure

variable {R : Type uR} {A : Type uA} {B : Type uB} [CommRing R] [Ring A] [Ring B]
  [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {d : A →ₗ[R] A} {dB : B →ₗ[R] B}

namespace IsDGIdeal

/-- The quotient `A ⧸ I.asIdeal` of `(A, 𝒜, d)` by a differential graded two-sided ideal `I`,
equipped with `GradedAlgebra.quotientPiece 𝒜 I.asIdeal` and `quotientDifferential I`, is a
differential graded `R`-algebra. -/
theorem isDGAlgebra_quotient (hA : IsDGAlgebra 𝒜 d) (I : TwoSidedIdeal A)
    [hI : IsDGIdeal 𝒜 d I] :
    let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
    IsDGAlgebra (GradedAlgebra.quotientPiece 𝒜 I.asIdeal)
      (quotientDifferential (𝒜 := 𝒜) (d := d) I) := by
  let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
  refine ⟨fun {p x} hx ↦ ?_, fun x ↦ ?_, fun {p x} hx y ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (GradedAlgebra.mem_quotientPiece_iff 𝒜 I.asIdeal).mp hx
    rw [quotientDifferential_mk]
    exact GradedAlgebra.mk_mem_quotientPiece 𝒜 I.asIdeal (hA.map_mem ha)
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [quotientDifferential_mk, quotientDifferential_mk, hA.sq_zero, map_zero]
  · obtain ⟨a, ha, rfl⟩ := (GradedAlgebra.mem_quotientPiece_iff 𝒜 I.asIdeal).mp hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, quotientDifferential_mk, hA.leibniz ha b, map_add, map_mul,
      quotientDifferential_mk, Units.smul_def, Units.smul_def, map_zsmul, map_mul,
      quotientDifferential_mk]

/-- The canonical quotient morphism `π_I : (A, d) → (A ⧸ I.asIdeal, d̄)` modulo a differential
graded two-sided ideal `I`. -/
noncomputable def quotientDGAlgHom (hA : IsDGAlgebra 𝒜 d) (I : TwoSidedIdeal A)
    [hI : IsDGIdeal 𝒜 d I] :
    let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
    DGAlgHom hA (isDGAlgebra_quotient hA I) :=
  let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
  { toGradedAlgHom :=
      { toAlgHom := Ideal.Quotient.mkₐ R I.asIdeal
        map_mem := fun ha ↦ GradedAlgebra.mk_mem_quotientPiece 𝒜 I.asIdeal ha }
    map_d' := fun _ ↦ rfl }

/-- Underlying `AlgHom` equality for `IsDGIdeal.quotientDGAlgHom`. -/
theorem quotientDGAlgHom_def (hA : IsDGAlgebra 𝒜 d) (I : TwoSidedIdeal A)
    [hI : IsDGIdeal 𝒜 d I] :
    (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
     (quotientDGAlgHom hA I).toGradedAlgHom.toAlgHom) = Ideal.Quotient.mkₐ R I.asIdeal := rfl

/-- Pointwise evaluation of `quotientDGAlgHom hA I` at `a` gives `Ideal.Quotient.mk I.asIdeal a`.
-/
@[simp, grind =]
theorem quotientDGAlgHom_apply (hA : IsDGAlgebra 𝒜 d) (I : TwoSidedIdeal A)
    [hI : IsDGIdeal 𝒜 d I] (a : A) :
    (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
     quotientDGAlgHom hA I a) = Ideal.Quotient.mk I.asIdeal a := rfl

/-- The canonical quotient morphism `quotientDGAlgHom hA I` is surjective. -/
theorem quotientDGAlgHom_surjective (hA : IsDGAlgebra 𝒜 d) (I : TwoSidedIdeal A)
    [hI : IsDGIdeal 𝒜 d I] :
    let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
    Function.Surjective (quotientDGAlgHom hA I) := by
  dsimp only; exact Ideal.Quotient.mk_surjective

/-- The two-sided kernel of `quotientDGAlgHom hA I` is `I`. -/
@[simp]
theorem ker_quotientDGAlgHom (hA : IsDGAlgebra 𝒜 d) (I : TwoSidedIdeal A)
    [hI : IsDGIdeal 𝒜 d I] :
    (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
     TwoSidedIdeal.ker (quotientDGAlgHom hA I)) = I := by
  ext a
  rw [TwoSidedIdeal.mem_ker, quotientDGAlgHom_apply, Ideal.Quotient.eq_zero_iff_mem,
    TwoSidedIdeal.mem_asIdeal]

/-- The `RingHom.ker` of `quotientDGAlgHom hA I` equals `I.asIdeal`. -/
theorem ringHomKer_quotientDGAlgHom (hA : IsDGAlgebra 𝒜 d) (I : TwoSidedIdeal A)
    [hI : IsDGIdeal 𝒜 d I] :
    (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
     RingHom.ker (quotientDGAlgHom hA I : A →+* A ⧸ I.asIdeal)) = I.asIdeal := by
  ext a; rw [RingHom.mem_ker]; exact Ideal.Quotient.eq_zero_iff_mem

/-- Universal quotient lift of a morphism `f : (A, d) → (B, d_B)` vanishing on a differential
graded two-sided ideal `I` (`I ≤ TwoSidedIdeal.ker f`). -/
noncomputable def quotientLift (hA : IsDGAlgebra 𝒜 d) {hB : IsDGAlgebra ℬ dB}
    (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I]
    (f : DGAlgHom hA hB) (hf : I ≤ TwoSidedIdeal.ker f) :
    let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
    DGAlgHom (isDGAlgebra_quotient hA I) hB :=
  let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
  { toGradedAlgHom :=
      { toAlgHom := Ideal.Quotient.liftₐ I.asIdeal f.toGradedAlgHom.toAlgHom
          fun _ ha ↦ (TwoSidedIdeal.mem_ker f).mp (hf (TwoSidedIdeal.mem_asIdeal.mp ha))
        map_mem := fun {_ _} hx ↦ by
          obtain ⟨a, ha, rfl⟩ := (GradedAlgebra.mem_quotientPiece_iff 𝒜 I.asIdeal).mp hx
          exact GradedFunLike.map_mem f ha }
    map_d' := fun x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; exact f.map_d a }

/-- Underlying `AlgHom` equality for `IsDGIdeal.quotientLift`. -/
theorem quotientLift_def (hA : IsDGAlgebra 𝒜 d) {hB : IsDGAlgebra ℬ dB}
    (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I]
    (f : DGAlgHom hA hB) (hf : I ≤ TwoSidedIdeal.ker f) :
    (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
     (quotientLift hA I f hf).toGradedAlgHom.toAlgHom) =
      Ideal.Quotient.liftₐ I.asIdeal f.toGradedAlgHom.toAlgHom
        (fun _ ha ↦ (TwoSidedIdeal.mem_ker f).mp (hf (TwoSidedIdeal.mem_asIdeal.mp ha))) := rfl

/-- Evaluation of `IsDGIdeal.quotientLift` on a quotient residue class `Ideal.Quotient.mk`. -/
@[simp, grind =]
theorem quotientLift_mk (hA : IsDGAlgebra 𝒜 d) {hB : IsDGAlgebra ℬ dB}
    (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I]
    (f : DGAlgHom hA hB) (hf : I ≤ TwoSidedIdeal.ker f) (a : A) :
    (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
     quotientLift hA I f hf (Ideal.Quotient.mk I.asIdeal a)) = f a := rfl

/-- Composing `quotientLift hA I f hf` with `quotientDGAlgHom hA I` recovers `f`. -/
@[simp]
theorem quotientLift_comp_quotientDGAlgHom (hA : IsDGAlgebra 𝒜 d) {hB : IsDGAlgebra ℬ dB}
    (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I]
    (f : DGAlgHom hA hB) (hf : I ≤ TwoSidedIdeal.ker f) :
    (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
     (quotientLift hA I f hf).comp (quotientDGAlgHom hA I)) = f := by
  let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
  ext a; rw [DGAlgHom.comp_apply, quotientDGAlgHom_apply, quotientLift_mk]

/-- Uniqueness of the universal quotient factorization: any morphism `g` from `A ⧸ I.asIdeal`
satisfying `g.comp (quotientDGAlgHom hA I) = f` coincides with `quotientLift hA I f hf`. -/
theorem quotientLift_unique (hA : IsDGAlgebra 𝒜 d) {hB : IsDGAlgebra ℬ dB}
    (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I]
    (f : DGAlgHom hA hB) (hf : I ≤ TwoSidedIdeal.ker f) :
    let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
    ∀ {g : DGAlgHom (isDGAlgebra_quotient hA I) hB},
      g.comp (quotientDGAlgHom hA I) = f → g = quotientLift hA I f hf := by
  dsimp only; let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
  intro g hg; ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa only [DGAlgHom.comp_apply, quotientDGAlgHom_apply, quotientLift_mk] using
    DFunLike.congr_fun hg a

/-- Universal property of the quotient differential graded algebra: for every morphism
`f : (A, d) → (B, d_B)` with `I ≤ TwoSidedIdeal.ker f`, there exists a unique morphism
`g : (A ⧸ I.asIdeal, d̄) → (B, d_B)` such that `g.comp (quotientDGAlgHom hA I) = f`. -/
theorem existsUnique_quotientDGAlgHom_comp (hA : IsDGAlgebra 𝒜 d) {hB : IsDGAlgebra ℬ dB}
    (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I]
    (f : DGAlgHom hA hB) (hf : I ≤ TwoSidedIdeal.ker f) :
    let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
    ∃! g : DGAlgHom (isDGAlgebra_quotient hA I) hB,
      g.comp (quotientDGAlgHom hA I) = f := by
  dsimp only; let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
  exact ⟨quotientLift hA I f hf, quotientLift_comp_quotientDGAlgHom hA I f hf,
    fun _ hg ↦ quotientLift_unique hA I f hf hg⟩

/-- `quotientLift hA I f hf` is injective if and only if `TwoSidedIdeal.ker f = I`. -/
theorem quotientLift_injective_iff (hA : IsDGAlgebra 𝒜 d) {hB : IsDGAlgebra ℬ dB}
    (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I]
    (f : DGAlgHom hA hB) (hf : I ≤ TwoSidedIdeal.ker f) :
    (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
     Function.Injective (quotientLift hA I f hf)) ↔ TwoSidedIdeal.ker f = I := by
  let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
  rw [injective_iff_map_eq_zero]
  refine ⟨fun hinj ↦ le_antisymm (fun a ha ↦ ?_) hf, fun hker x hx ↦ ?_⟩
  · have hmk : Ideal.Quotient.mk I.asIdeal a = 0 :=
      hinj _ ((quotientLift_mk hA I f hf a).trans ((TwoSidedIdeal.mem_ker f).mp ha))
    exact TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [quotientLift_mk] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (TwoSidedIdeal.mem_asIdeal.mpr (hker ▸ (TwoSidedIdeal.mem_ker f).mpr hx))

/-- `quotientLift hA I f hf` is surjective if and only if `f` is surjective. -/
theorem quotientLift_surjective_iff (hA : IsDGAlgebra 𝒜 d) {hB : IsDGAlgebra ℬ dB}
    (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I]
    (f : DGAlgHom hA hB) (hf : I ≤ TwoSidedIdeal.ker f) :
    (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
     Function.Surjective (quotientLift hA I f hf)) ↔ Function.Surjective f := by
  let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
  refine ⟨fun hsurj b ↦ ?_, fun hsurj b ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj b; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; exact ⟨a, rfl⟩
  · obtain ⟨a, rfl⟩ := hsurj b; exact ⟨Ideal.Quotient.mk I.asIdeal a, rfl⟩

/-- The zero two-sided ideal `⊥` is a differential graded two-sided ideal. -/
instance bot : IsDGIdeal 𝒜 d ⊥ where
  isHomogeneous := Ideal.IsHomogeneous.bot 𝒜
  map_mem x hx := by rw [TwoSidedIdeal.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- The improper two-sided ideal `⊤` is a differential graded two-sided ideal. -/
instance top : IsDGIdeal 𝒜 d ⊤ where
  isHomogeneous := Ideal.IsHomogeneous.top 𝒜
  map_mem _ _ := TwoSidedIdeal.mem_top A

/-- Binary sum `I ⊔ J` of differential graded two-sided ideals is a differential graded ideal. -/
instance sup (I J : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I] [hJ : IsDGIdeal 𝒜 d J] :
    IsDGIdeal 𝒜 d (I ⊔ J) where
  isHomogeneous p x hx := by
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_sup] at hx ⊢
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    refine ⟨(DirectSum.decompose 𝒜 y p : A), decompose_mem (𝒜 := 𝒜) (d := d) I p hy,
      (DirectSum.decompose 𝒜 z p : A), decompose_mem (𝒜 := 𝒜) (d := d) J p hz, ?_⟩
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  map_mem x hx := by
    rw [TwoSidedIdeal.mem_sup] at hx ⊢; obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact ⟨d y, hI.map_mem hy, d z, hJ.map_mem hz, (map_add d y z).symm⟩

/-- Binary intersection `I ⊓ J` of differential graded two-sided ideals is a DG ideal. -/
instance inf (I J : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I] [hJ : IsDGIdeal 𝒜 d J] :
    IsDGIdeal 𝒜 d (I ⊓ J) where
  isHomogeneous p _ hx :=
    ⟨decompose_mem (𝒜 := 𝒜) (d := d) I p hx.1, decompose_mem (𝒜 := 𝒜) (d := d) J p hx.2⟩
  map_mem _ hx := ⟨hI.map_mem hx.1, hJ.map_mem hx.2⟩

/-- Set infimum `sInf 𝒮` of differential graded two-sided ideals is a DG ideal. -/
theorem sInf {𝒮 : Set (TwoSidedIdeal A)} (h𝒮 : ∀ I ∈ 𝒮, IsDGIdeal 𝒜 d I) :
    IsDGIdeal 𝒜 d (sInf 𝒮) where
  isHomogeneous p x hx := by
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_sInf] at hx ⊢
    exact fun I hI ↦ @decompose_mem R A _ _ _ 𝒜 _ d I (h𝒮 I hI) p x (hx I hI)
  map_mem x hx := by
    rw [TwoSidedIdeal.mem_sInf] at hx ⊢; exact fun I hI ↦ (h𝒮 I hI).map_mem (hx I hI)

/-- Indexed infimum `⨅ i, I i` of differential graded two-sided ideals is a DG ideal. -/
instance iInf {ι : Type*} (I : ι → TwoSidedIdeal A) [h : ∀ i, IsDGIdeal 𝒜 d (I i)] :
    IsDGIdeal 𝒜 d (⨅ i, I i) where
  isHomogeneous p x hx := by
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_iInf] at hx ⊢
    exact fun i ↦ decompose_mem (𝒜 := 𝒜) (d := d) (I i) p (hx i)
  map_mem x hx := by rw [TwoSidedIdeal.mem_iInf] at hx ⊢; exact fun i ↦ (h i).map_mem (hx i)

end IsDGIdeal

namespace DGAlgHom

variable {hA : IsDGAlgebra 𝒜 d} {hB : IsDGAlgebra ℬ dB}

/-- Preimage `J.comap f` of a differential graded two-sided ideal `J ⊆ B` along a morphism
`f : (A, d) → (B, d_B)` is a differential graded two-sided ideal of `(A, d)`. -/
theorem isDGIdeal_comap (f : DGAlgHom hA hB) (J : TwoSidedIdeal B) [hJ : IsDGIdeal ℬ dB J] :
    IsDGIdeal 𝒜 d (J.comap f) where
  isHomogeneous p x hx := by
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap] at hx ⊢
    rw [DGAlgHom.map_decompose f p x]; exact IsDGIdeal.decompose_mem (𝒜 := ℬ) (d := dB) J p hx
  map_mem x hx := by rw [TwoSidedIdeal.mem_comap] at hx ⊢; rw [← f.map_d x]; exact hJ.map_mem hx

/-- The two-sided kernel `TwoSidedIdeal.ker f` of any morphism `f : (A, d) → (B, d_B)` of
differential graded `R`-algebras is a differential graded two-sided ideal of `(A, d)`. -/
theorem isDGIdeal_ker (f : DGAlgHom hA hB) : IsDGIdeal 𝒜 d (TwoSidedIdeal.ker f) := by
  have hker : TwoSidedIdeal.ker f = (⊥ : TwoSidedIdeal B).comap f :=
    TwoSidedIdeal.ext fun _ ↦ (TwoSidedIdeal.mem_ker f).trans
      ((TwoSidedIdeal.mem_bot B).symm.trans (TwoSidedIdeal.mem_comap f).symm)
  rw [hker]; exact f.isDGIdeal_comap ⊥

/-- Corestricting `f` to its range preserves the two-sided kernel. -/
@[simp]
theorem ker_rangeRestrict (f : DGAlgHom hA hB) :
    let hR := f.isDGSubalgebra_range; let _ := Subalgebra.gradedAlgebra hR.isHomogeneous
    TwoSidedIdeal.ker f.rangeRestrict = TwoSidedIdeal.ker f := by
  let hR := f.isDGSubalgebra_range; let _ := Subalgebra.gradedAlgebra hR.isHomogeneous; ext a
  rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker, Subtype.ext_iff, coe_rangeRestrict_apply,
    ZeroMemClass.coe_zero]

/-- **First Isomorphism Theorem for Differential Graded Algebras (range version)**: every morphism
`f : (A, d) → (B, d_B)` induces a canonical equivalence
`(A ⧸ (TwoSidedIdeal.ker f).asIdeal, d̄) ≃ (range f, d_B|_{range f})`. -/
noncomputable def quotientKerEquivRange (f : DGAlgHom hA hB) :
    let hI := f.isDGIdeal_ker; let _ :=
        GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
    let hR := f.isDGSubalgebra_range; let _ := Subalgebra.gradedAlgebra hR.isHomogeneous
    DGAlgEquiv (IsDGIdeal.isDGAlgebra_quotient hA (TwoSidedIdeal.ker f))
      (IsDGSubalgebra.isDGAlgebra hB f.toGradedAlgHom.toAlgHom.range) :=
  let hI := f.isDGIdeal_ker; let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
  let hR := f.isDGSubalgebra_range; let _ := Subalgebra.gradedAlgebra hR.isHomogeneous
  DGAlgEquiv.ofBijective
    (IsDGIdeal.quotientLift hA (TwoSidedIdeal.ker f) f.rangeRestrict
      (le_of_eq f.ker_rangeRestrict.symm))
    ⟨(IsDGIdeal.quotientLift_injective_iff hA (TwoSidedIdeal.ker f) f.rangeRestrict _).mpr
        f.ker_rangeRestrict,
      (IsDGIdeal.quotientLift_surjective_iff hA (TwoSidedIdeal.ker f) f.rangeRestrict _).mpr
        f.rangeRestrict_surjective⟩

/-- Evaluation of `f.quotientKerEquivRange` on a quotient class `⟦a⟧` equals `f.rangeRestrict a`.
-/
@[simp]
theorem quotientKerEquivRange_mk (f : DGAlgHom hA hB) (a : A) :
    let hI := f.isDGIdeal_ker; let _ :=
        GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
    let hR := f.isDGSubalgebra_range; let _ := Subalgebra.gradedAlgebra hR.isHomogeneous
    f.quotientKerEquivRange (Ideal.Quotient.mk (TwoSidedIdeal.ker f).asIdeal a) =
      f.rangeRestrict a := by
  let hI := f.isDGIdeal_ker; let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
  let hR := f.isDGSubalgebra_range; let _ := Subalgebra.gradedAlgebra hR.isHomogeneous
  exact DGAlgEquiv.ofBijective_apply _ _ (Ideal.Quotient.mk (TwoSidedIdeal.ker f).asIdeal a)

/-- Underlying value in `B` of `f.quotientKerEquivRange` on a quotient class `⟦a⟧`. -/
theorem coe_quotientKerEquivRange_mk (f : DGAlgHom hA hB) (a : A) :
    let hI := f.isDGIdeal_ker; let _ :=
        GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
    let hR := f.isDGSubalgebra_range; let _ := Subalgebra.gradedAlgebra hR.isHomogeneous
    (f.quotientKerEquivRange (Ideal.Quotient.mk (TwoSidedIdeal.ker f).asIdeal a) : B) = f a := by
  dsimp only; let hI := f.isDGIdeal_ker; let _ :=
      GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
  let hR := f.isDGSubalgebra_range; let _ := Subalgebra.gradedAlgebra hR.isHomogeneous
  rw [f.quotientKerEquivRange_mk a, f.coe_rangeRestrict_apply a]

/-- Composing `f.quotientKerEquivRange` with `quotientDGAlgHom` onto `A ⧸ ker(f)` recovers
`f.rangeRestrict`. -/
@[simp]
theorem toDGAlgHom_quotientKerEquivRange_comp_quotientDGAlgHom (f : DGAlgHom hA hB) :
    let hI := f.isDGIdeal_ker; let _ :=
        GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
    let hR := f.isDGSubalgebra_range; let _ := Subalgebra.gradedAlgebra hR.isHomogeneous
    f.quotientKerEquivRange.toDGAlgHom.comp
      (IsDGIdeal.quotientDGAlgHom hA (TwoSidedIdeal.ker f)) = f.rangeRestrict := by
  dsimp only; let hI := f.isDGIdeal_ker; let _ :=
      GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
  let hR := f.isDGSubalgebra_range; let _ := Subalgebra.gradedAlgebra hR.isHomogeneous
  ext a
  rw [DGAlgHom.comp_apply, DGAlgEquiv.toDGAlgHom_apply, IsDGIdeal.quotientDGAlgHom_apply,
    f.quotientKerEquivRange_mk a]

/-- Canonical three-stage factorization of `f` through `A ⧸ ker(f)` and `range(f)`. -/
theorem subtypeDGAlgHom_comp_quotientKerEquivRange_comp_quotientDGAlgHom (f : DGAlgHom hA hB) :
    let hI := f.isDGIdeal_ker; let _ :=
        GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
    let hR := f.isDGSubalgebra_range; let _ := Subalgebra.gradedAlgebra hR.isHomogeneous
    (IsDGSubalgebra.subtypeDGAlgHom hB f.toGradedAlgHom.toAlgHom.range).comp
      (f.quotientKerEquivRange.toDGAlgHom.comp
        (IsDGIdeal.quotientDGAlgHom hA (TwoSidedIdeal.ker f))) = f := by
  dsimp only; let hI := f.isDGIdeal_ker; let _ :=
      GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
  let hR := f.isDGSubalgebra_range; let _ := Subalgebra.gradedAlgebra hR.isHomogeneous
  rw [f.toDGAlgHom_quotientKerEquivRange_comp_quotientDGAlgHom,
    f.subtypeDGAlgHom_comp_rangeRestrict]

/-- **First Isomorphism Theorem for Differential Graded Algebras (surjective version)**: every
surjective morphism `f : (A, d) → (B, d_B)` induces a canonical equivalence
`(A ⧸ (TwoSidedIdeal.ker f).asIdeal, d̄) ≃ (B, d_B)`. -/
noncomputable def quotientKerEquivOfSurjective (f : DGAlgHom hA hB)
    (hf : Function.Surjective f) :
    let hI := f.isDGIdeal_ker; let _ :=
        GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
    DGAlgEquiv (IsDGIdeal.isDGAlgebra_quotient hA (TwoSidedIdeal.ker f)) hB :=
  let hI := f.isDGIdeal_ker; let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
  DGAlgEquiv.ofBijective
    (IsDGIdeal.quotientLift hA (TwoSidedIdeal.ker f) f le_rfl)
    ⟨(IsDGIdeal.quotientLift_injective_iff hA (TwoSidedIdeal.ker f) f le_rfl).mpr rfl,
      (IsDGIdeal.quotientLift_surjective_iff hA (TwoSidedIdeal.ker f) f le_rfl).mpr hf⟩

/-- Evaluation of `f.quotientKerEquivOfSurjective hf` on a quotient class `⟦a⟧` equals `f a`. -/
@[simp]
theorem quotientKerEquivOfSurjective_mk (f : DGAlgHom hA hB) (hf : Function.Surjective f)
    (a : A) :
    let hI := f.isDGIdeal_ker; let _ :=
        GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
    f.quotientKerEquivOfSurjective hf (Ideal.Quotient.mk (TwoSidedIdeal.ker f).asIdeal a) =
      f a := by
  let hI := f.isDGIdeal_ker; let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
  exact DGAlgEquiv.ofBijective_apply _ _ (Ideal.Quotient.mk (TwoSidedIdeal.ker f).asIdeal a)

/-- The inverse of `f.quotientKerEquivOfSurjective hf` maps `f a` back to the quotient class
`⟦a⟧`. -/
@[simp]
theorem quotientKerEquivOfSurjective_symm_apply (f : DGAlgHom hA hB)
    (hf : Function.Surjective f) (a : A) :
    let hI := f.isDGIdeal_ker; let _ :=
        GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
    (f.quotientKerEquivOfSurjective hf).symm (f a) =
      Ideal.Quotient.mk (TwoSidedIdeal.ker f).asIdeal a := by
  dsimp only; let hI := f.isDGIdeal_ker; let _ :=
      GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
  apply EquivLike.injective (f.quotientKerEquivOfSurjective hf)
  rw [DGAlgEquiv.apply_symm_apply, f.quotientKerEquivOfSurjective_mk hf a]

/-- Composing `f.quotientKerEquivOfSurjective hf` with `quotientDGAlgHom` recovers `f`. -/
@[simp]
theorem toDGAlgHom_quotientKerEquivOfSurjective_comp_quotientDGAlgHom (f : DGAlgHom hA hB)
    (hf : Function.Surjective f) :
    let hI := f.isDGIdeal_ker; let _ :=
        GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
    (f.quotientKerEquivOfSurjective hf).toDGAlgHom.comp
      (IsDGIdeal.quotientDGAlgHom hA (TwoSidedIdeal.ker f)) = f := by
  dsimp only; let hI := f.isDGIdeal_ker; let _ :=
      GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _ hI.isHomogeneous
  ext a
  rw [DGAlgHom.comp_apply, DGAlgEquiv.toDGAlgHom_apply, IsDGIdeal.quotientDGAlgHom_apply,
    f.quotientKerEquivOfSurjective_mk hf a]

end DGAlgHom

/-- For any augmentation `ε : (A, d) → R` of a differential graded `R`-algebra, the two-sided
augmentation ideal `ε.twoSidedIdeal = ker(ε)` is a differential graded two-sided ideal. -/
theorem DGAlgAugmentation.isDGIdeal_twoSidedIdeal {hA : IsDGAlgebra 𝒜 d}
    (ε : DGAlgAugmentation hA) : IsDGIdeal 𝒜 d ε.twoSidedIdeal := by
  have h_eq : ε.twoSidedIdeal = TwoSidedIdeal.ker ε :=
    TwoSidedIdeal.ext fun _ ↦ ε.mem_twoSidedIdeal.trans (TwoSidedIdeal.mem_ker ε).symm
  rw [h_eq]; exact DGAlgHom.isDGIdeal_ker ε

end QuotientAndClosure

/-! ### Sharp acyclicity characterization of quotient quasi-isomorphisms -/

section AcyclicQuotient

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

namespace IsDGIdeal

/-- Because `quotientDGAlgHom hA I` is always surjective, it is a trivial fibration if and only
if it is a quasi-isomorphism. -/
theorem isTrivialFibration_quotientDGAlgHom_iff_isQuasiIso (hA : IsDGAlgebra 𝒜 d)
    (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I] :
    (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
     DGAlgHom.IsTrivialFibration (quotientDGAlgHom hA I)) ↔
      (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
       DGAlgHom.IsQuasiIso (quotientDGAlgHom hA I)) := by
  let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
  rw [DGAlgHom.isTrivialFibration_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨quotientDGAlgHom_surjective hA I, h⟩⟩

private theorem isAcyclic_of_isQuasiIso_quotientDGAlgHom (hA : IsDGAlgebra 𝒜 d)
    (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I]
    (hq : let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
          DGAlgHom.IsQuasiIso (quotientDGAlgHom hA I)) : IsAcyclic d I := by
  let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
  have hbij : Function.Bijective (quotientDGAlgHom hA I).cohomologyMap := hq
  intro z hzI hdz
  let zc : hA.cycles := ⟨z, hA.mem_cycles.mpr hdz⟩
  have hπzc : (quotientDGAlgHom hA I).cyclesMap zc = 0 := Subtype.ext <| by
    rw [DGAlgHom.cyclesMap_apply_coe, quotientDGAlgHom_apply, Subalgebra.coe_zero,
      Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]; exact hzI
  have hclass : Ideal.Quotient.mk hA.boundaries.asIdeal zc = 0 := hbij.1 <| by
    rw [map_zero, DGAlgHom.cohomologyMap_mk, hπzc, map_zero]
  obtain ⟨a, ha⟩ := hA.mem_boundaries.mp (hA.quotientMk_eq_zero_iff.mp hclass)
  have hda : d a = z := ha
  have hmk_cycle : quotientDifferential (𝒜 := 𝒜) (d := d) I (Ideal.Quotient.mk _ a) = 0 := by
    rw [quotientDifferential_mk, hda, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
    exact hzI
  let ac : (isDGAlgebra_quotient hA I).cycles :=
    ⟨Ideal.Quotient.mk I.asIdeal a, (isDGAlgebra_quotient hA I).mem_cycles.mpr hmk_cycle⟩
  obtain ⟨cc_bar, hcc_bar⟩ :=
    hbij.2 (Ideal.Quotient.mk (isDGAlgebra_quotient hA I).boundaries.asIdeal ac)
  obtain ⟨cc, rfl⟩ := Ideal.Quotient.mk_surjective cc_bar
  have hsub_zero : Ideal.Quotient.mk (isDGAlgebra_quotient hA I).boundaries.asIdeal
      (ac - (quotientDGAlgHom hA I).cyclesMap cc) = 0 := by
    rw [map_sub, ← DGAlgHom.cohomologyMap_mk, hcc_bar, sub_self]
  obtain ⟨b_bar, hb_bar⟩ := (isDGAlgebra_quotient hA I).mem_boundaries.mp
    ((isDGAlgebra_quotient hA I).quotientMk_eq_zero_iff.mp hsub_zero)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.asIdeal) b_bar
  rw [quotientDifferential_mk, Subalgebra.coe_sub, DGAlgHom.cyclesMap_apply_coe,
    quotientDGAlgHom_apply] at hb_bar
  have hmk_eq : Ideal.Quotient.mk I.asIdeal (a - (cc : A) - d b) = 0 := by
    rw [map_sub, map_sub, hb_bar, sub_self]
  refine ⟨a - (cc : A) - d b,
    TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk_eq), ?_⟩
  rw [map_sub, map_sub, hda, hA.mem_cycles.mp cc.property, hA.sq_zero, sub_zero, sub_zero]

private theorem isQuasiIso_quotientDGAlgHom_of_isAcyclic (hA : IsDGAlgebra 𝒜 d)
    (I : TwoSidedIdeal A) [hI : IsDGIdeal 𝒜 d I] (hac : IsAcyclic d I) :
    let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
    DGAlgHom.IsQuasiIso (quotientDGAlgHom hA I) := by
  dsimp only; let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
  rw [DGAlgHom.isQuasiIso_iff]
  refine ⟨(injective_iff_map_eq_zero (quotientDGAlgHom hA I).cohomologyMap).mpr fun c hc ↦ ?_,
    fun c ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [DGAlgHom.cohomologyMap_mk, (isDGAlgebra_quotient hA I).quotientMk_eq_zero_iff,
      (isDGAlgebra_quotient hA I).mem_boundaries] at hc
    obtain ⟨x, hx⟩ := hc; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.asIdeal) x
    rw [quotientDifferential_mk, DGAlgHom.cyclesMap_apply_coe, quotientDGAlgHom_apply] at hx
    have hzda_mem : (z : A) - d a ∈ I := TwoSidedIdeal.mem_asIdeal.mp <|
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hx, sub_self])
    have hzda_d : d ((z : A) - d a) = 0 := by
      rw [map_sub, hA.mem_cycles.mp z.property, hA.sq_zero, sub_self]
    obtain ⟨y, _, hdy⟩ := hac hzda_mem hzda_d
    rw [hA.quotientMk_eq_zero_iff, hA.mem_boundaries]
    exact ⟨a + y, by rw [map_add, hdy, add_sub_cancel]⟩
  · obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective w.val
    have hdx_mem : d x ∈ I := TwoSidedIdeal.mem_asIdeal.mp <| Ideal.Quotient.eq_zero_iff_mem.mp <|
      by rw [← quotientDifferential_mk (𝒜 := 𝒜) (d := d) I x, hx]
         exact (isDGAlgebra_quotient hA I).mem_cycles.mp w.property
    obtain ⟨y, hyI, hdy⟩ := hac hdx_mem (hA.sq_zero x)
    let z : hA.cycles := ⟨x - y, hA.mem_cycles.mpr (by rw [map_sub, hdy, sub_self])⟩
    have hz_coe : (z : A) = x - y := rfl
    have hy0 : Ideal.Quotient.mk I.asIdeal y = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr hyI)
    refine ⟨Ideal.Quotient.mk hA.boundaries.asIdeal z, ?_⟩
    rw [← hw, DGAlgHom.cohomologyMap_mk]
    apply congrArg (Ideal.Quotient.mk _); apply Subtype.ext
    rw [DGAlgHom.cyclesMap_apply_coe, quotientDGAlgHom_apply, hz_coe, map_sub, hx, hy0, sub_zero]

/-- **Acyclic Differential Graded Ideal Quasi-Isomorphism Criterion**: for any differential graded
two-sided ideal `I` of `(A, 𝒜, d)`, the canonical quotient morphism
`π_I : (A, d) → (A ⧸ I.asIdeal, d̄)` is a quasi-isomorphism if and only if `I` is acyclic. -/
theorem isQuasiIso_quotientDGAlgHom_iff (hA : IsDGAlgebra 𝒜 d) (I : TwoSidedIdeal A)
    [hI : IsDGIdeal 𝒜 d I] :
    (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
     DGAlgHom.IsQuasiIso (quotientDGAlgHom hA I)) ↔ IsAcyclic d I :=
  ⟨isAcyclic_of_isQuasiIso_quotientDGAlgHom hA I,
    isQuasiIso_quotientDGAlgHom_of_isAcyclic hA I⟩

/-- **Acyclic Differential Graded Ideal Trivial-Fibration Criterion**: the canonical quotient
morphism `π_I : (A, d) → (A ⧸ I.asIdeal, d̄)` is a trivial fibration if and only if `I` is
acyclic. -/
theorem isTrivialFibration_quotientDGAlgHom_iff (hA : IsDGAlgebra 𝒜 d) (I : TwoSidedIdeal A)
    [hI : IsDGIdeal 𝒜 d I] :
    (let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
     DGAlgHom.IsTrivialFibration (quotientDGAlgHom hA I)) ↔ IsAcyclic d I :=
  (isTrivialFibration_quotientDGAlgHom_iff_isQuasiIso hA I).trans
    (isQuasiIso_quotientDGAlgHom_iff hA I)

/-- **Three-Way Equivalence for Acyclic Differential Graded Ideals**: for any differential graded
two-sided ideal `I` of `(A, 𝒜, d)`, the following three conditions are equivalent:
1. `I` is an acyclic differential graded ideal (`IsDGIdeal.IsAcyclic d I`);
2. the quotient morphism `quotientDGAlgHom hA I` is a quasi-isomorphism;
3. the quotient morphism `quotientDGAlgHom hA I` is a trivial fibration. -/
theorem tfae_isAcyclic_quotientDGAlgHom (hA : IsDGAlgebra 𝒜 d) (I : TwoSidedIdeal A)
    [hI : IsDGIdeal 𝒜 d I] :
    let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.asIdeal hI.isHomogeneous
    List.TFAE [IsAcyclic d I, DGAlgHom.IsQuasiIso (quotientDGAlgHom hA I),
      DGAlgHom.IsTrivialFibration (quotientDGAlgHom hA I)] := by
  dsimp only
  tfae_have 1 ↔ 2 := (isQuasiIso_quotientDGAlgHom_iff hA I).symm
  tfae_have 3 ↔ 2 := isTrivialFibration_quotientDGAlgHom_iff_isQuasiIso hA I
  tfae_finish

end IsDGIdeal

end AcyclicQuotient

/-! ### Nontrivial separation witnesses -/

section SeparationWitnesses

private abbrev idealWitnessCarrier (R : Type*) : Type _ := TrivSqZeroExt R (R × R)

private def idealWitnessPiece (R : Type*) [CommRing R] (p : ℤ) :
    Submodule R (idealWitnessCarrier R) :=
  if p = 0 then LinearMap.ker ((LinearMap.snd R R R).comp (TrivSqZeroExt.sndHom R (R × R)))
  else if p = 1 then
    LinearMap.ker (TrivSqZeroExt.fstHom R R (R × R)).toLinearMap ⊓
      LinearMap.ker ((LinearMap.fst R R R).comp (TrivSqZeroExt.sndHom R (R × R)))
  else ⊥

private lemma mem_idealWitnessPiece_zero (R : Type*) [CommRing R] {z : idealWitnessCarrier R} :
    z ∈ idealWitnessPiece R 0 ↔ z.snd.2 = 0 := by simp [idealWitnessPiece]

private lemma mem_idealWitnessPiece_one (R : Type*) [CommRing R] {z : idealWitnessCarrier R} :
    z ∈ idealWitnessPiece R 1 ↔ z.fst = 0 ∧ z.snd.1 = 0 := by simp [idealWitnessPiece]

private lemma idealWitnessPiece_eq_bot (R : Type*) [CommRing R] {p : ℤ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) : idealWitnessPiece R p = ⊥ := by
  simp [idealWitnessPiece, hp0, hp1]

private def idealWitnessProjZero (R : Type*) [CommRing R] :
    idealWitnessCarrier R →ₗ[R] ↥(idealWitnessPiece R 0) :=
  ((TrivSqZeroExt.inlAlgHom R R (R × R)).toLinearMap.comp
      (TrivSqZeroExt.fstHom R R (R × R)).toLinearMap +
    (TrivSqZeroExt.inrHom R (R × R)).comp
      ((LinearMap.inl R R R).comp
        ((LinearMap.fst R R R).comp (TrivSqZeroExt.sndHom R (R × R))))).codRestrict _
    fun z ↦ by rw [mem_idealWitnessPiece_zero]; simp

private def idealWitnessProjOne (R : Type*) [CommRing R] :
    idealWitnessCarrier R →ₗ[R] ↥(idealWitnessPiece R 1) :=
  ((TrivSqZeroExt.inrHom R (R × R)).comp
    ((LinearMap.inr R R R).comp
      ((LinearMap.snd R R R).comp (TrivSqZeroExt.sndHom R (R × R))))).codRestrict _
    fun z ↦ by rw [mem_idealWitnessPiece_one]; simp

@[instance_reducible]
private noncomputable def gradedAlgebraIdealWitnessPiece (R : Type*) [CommRing R] :
    GradedAlgebra (idealWitnessPiece R) := by
  let dec : idealWitnessCarrier R →ₗ[R] ⨁ p : ℤ, ↥(idealWitnessPiece R p) :=
    (DirectSum.lof R ℤ (fun p ↦ ↥(idealWitnessPiece R p)) 0).comp (idealWitnessProjZero R) +
      (DirectSum.lof R ℤ (fun p ↦ ↥(idealWitnessPiece R p)) 1).comp (idealWitnessProjOne R)
  refine
    { one_mem := by rw [mem_idealWitnessPiece_zero]; simp
      mul_mem := fun i j a b ha hb ↦ ?_
      decompose' := dec
      left_inv := fun z ↦ by
        ext <;> simp [dec, idealWitnessProjZero, idealWitnessProjOne, DirectSum.lof_eq_of]
      right_inv := fun w ↦ ?_ }
  · rcases eq_or_ne i 0 with rfl | hi0
    · rcases eq_or_ne j 0 with rfl | hj0
      · rw [zero_add, mem_idealWitnessPiece_zero]
        simp [TrivSqZeroExt.snd_mul, (mem_idealWitnessPiece_zero R).mp ha,
          (mem_idealWitnessPiece_zero R).mp hb]
      · rcases eq_or_ne j 1 with rfl | hj1
        · obtain ⟨hb1, hb2⟩ := (mem_idealWitnessPiece_one R).mp hb
          rw [zero_add, mem_idealWitnessPiece_one]
          simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hb1, hb2]
        · rw [(Submodule.eq_bot_iff _).mp (idealWitnessPiece_eq_bot R hj0 hj1) b hb, mul_zero]
          exact zero_mem _
    · rcases eq_or_ne i 1 with rfl | hi1
      · obtain ⟨ha1, ha2⟩ := (mem_idealWitnessPiece_one R).mp ha
        rcases eq_or_ne j 0 with rfl | hj0
        · rw [add_zero, mem_idealWitnessPiece_one]
          simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha1, ha2]
        · rcases eq_or_ne j 1 with rfl | hj1
          · obtain ⟨hb1, _⟩ := (mem_idealWitnessPiece_one R).mp hb
            have hab : a * b = 0 := by ext <;> simp [ha1, hb1]
            rw [hab]; exact zero_mem _
          · rw [(Submodule.eq_bot_iff _).mp (idealWitnessPiece_eq_bot R hj0 hj1) b hb, mul_zero]
            exact zero_mem _
      · rw [(Submodule.eq_bot_iff _).mp (idealWitnessPiece_eq_bot R hi0 hi1) a ha, zero_mul]
        exact zero_mem _
  · induction w using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of k x =>
      rcases eq_or_ne k 0 with rfl | hk0
      · have hx0 := (mem_idealWitnessPiece_zero R).mp x.property
        have hp0 : idealWitnessProjZero R x.val = x :=
          Subtype.ext (by ext <;> simp [idealWitnessProjZero, hx0])
        have hp1 : idealWitnessProjOne R x.val = 0 :=
          Subtype.ext (by ext <;> simp [idealWitnessProjOne, hx0])
        simp [dec, DirectSum.lof_eq_of, hp0, hp1]
      · rcases eq_or_ne k 1 with rfl | hk1
        · obtain ⟨hx1, hx2⟩ := (mem_idealWitnessPiece_one R).mp x.property
          have hp0 : idealWitnessProjZero R x.val = 0 :=
            Subtype.ext (by ext <;> simp [idealWitnessProjZero, hx1, hx2])
          have hp1 : idealWitnessProjOne R x.val = x :=
            Subtype.ext (by ext <;> simp [idealWitnessProjOne, hx1, hx2])
          simp [dec, DirectSum.lof_eq_of, hp0, hp1]
        · have hx_bot : x = 0 := Subtype.ext
            ((Submodule.eq_bot_iff _).mp (idealWitnessPiece_eq_bot R hk0 hk1) x.val x.property)
          subst hx_bot; simp

private def idealWitnessDiff (R : Type*) [CommRing R] :
    idealWitnessCarrier R →ₗ[R] idealWitnessCarrier R :=
  (TrivSqZeroExt.inrHom R (R × R)).comp
    ((LinearMap.inr R R R).comp ((LinearMap.fst R R R).comp (TrivSqZeroExt.sndHom R (R × R))))

private theorem isDGAlgebra_idealWitness (R : Type*) [CommRing R] :
    let _ := gradedAlgebraIdealWitnessPiece R
    IsDGAlgebra (idealWitnessPiece R) (idealWitnessDiff R) := by
  let _ := gradedAlgebraIdealWitnessPiece R
  refine ⟨fun {p a} ha ↦ ?_, fun _ ↦ by ext <;> simp [idealWitnessDiff],
    fun {p a} ha b ↦ ?_⟩
  · rcases eq_or_ne p 0 with rfl | hp0
    · rw [zero_add, mem_idealWitnessPiece_one]; simp [idealWitnessDiff]
    · rcases eq_or_ne p 1 with rfl | hp1
      · have hda : idealWitnessDiff R a = 0 := by
          ext <;> simp [idealWitnessDiff, ((mem_idealWitnessPiece_one R).mp ha).2]
        rw [hda]; exact zero_mem _
      · rw [(Submodule.eq_bot_iff _).mp (idealWitnessPiece_eq_bot R hp0 hp1) a ha, map_zero]
        exact zero_mem _
  · rcases eq_or_ne p 0 with rfl | hp0
    · ext <;> simp [idealWitnessDiff, mul_comm, add_comm]
    · rcases eq_or_ne p 1 with rfl | hp1
      · obtain ⟨ha1, ha2⟩ := (mem_idealWitnessPiece_one R).mp ha
        ext <;> simp [idealWitnessDiff, ha1, ha2]
      · rw [(Submodule.eq_bot_iff _).mp (idealWitnessPiece_eq_bot R hp0 hp1) a ha]; simp

private def mkSubmoduleIdealWitness {R : Type*} [CommRing R] (M : Submodule R (R × R)) :
    TwoSidedIdeal (idealWitnessCarrier R) :=
  TwoSidedIdeal.mk' {z : idealWitnessCarrier R | z.fst = 0 ∧ z.snd ∈ M} ⟨rfl, zero_mem M⟩
    (fun hx hy ↦ ⟨by simp [hx.1, hy.1], add_mem hx.2 hy.2⟩)
    (fun hx ↦ ⟨by simp [hx.1], neg_mem hx.2⟩)
    (fun {x _} hy ↦ ⟨by simp [TrivSqZeroExt.fst_mul, hy.1], by
      simpa [TrivSqZeroExt.snd_mul, hy.1] using M.smul_mem x.fst hy.2⟩)
    (fun {_ y} hx ↦ ⟨by simp [TrivSqZeroExt.fst_mul, hx.1], by
      simpa [TrivSqZeroExt.snd_mul, hx.1, MulOpposite.smul_eq_mul_unop] using
        M.smul_mem y.fst hx.2⟩)

private lemma mem_mkSubmoduleIdealWitness {R : Type*} [CommRing R] (M : Submodule R (R × R))
    {z : idealWitnessCarrier R} :
    z ∈ mkSubmoduleIdealWitness M ↔ z.fst = 0 ∧ z.snd ∈ M :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

private lemma mkSubmoduleIdealWitness_lt_top {R : Type*} [CommRing R] [Nontrivial R]
    (M : Submodule R (R × R)) : mkSubmoduleIdealWitness M < ⊤ :=
  lt_of_le_of_ne le_top fun h_eq ↦ by
    have h1 : (1 : idealWitnessCarrier R) ∈ mkSubmoduleIdealWitness M :=
      h_eq.symm ▸ TwoSidedIdeal.mem_top _
    exact one_ne_zero ((mem_mkSubmoduleIdealWitness M).mp h1).1

private lemma mkSubmoduleIdealWitness_ne_bot {R : Type*} [CommRing R]
    {M : Submodule R (R × R)} {p : R × R} (hp : p ∈ M) (hne : p ≠ 0) :
    mkSubmoduleIdealWitness M ≠ ⊥ := fun h_eq ↦ by
  have hmem : (TrivSqZeroExt.inr p : idealWitnessCarrier R) ∈ mkSubmoduleIdealWitness M :=
    (mem_mkSubmoduleIdealWitness M).mpr ⟨by simp, by simpa using hp⟩
  rw [h_eq, TwoSidedIdeal.mem_bot] at hmem
  exact hne (by simpa using congrArg TrivSqZeroExt.snd hmem)

private noncomputable def idealWitnessAug (R : Type*) [CommRing R] :
    let _ := gradedAlgebraIdealWitnessPiece R
    DGAlgAugmentation (isDGAlgebra_idealWitness R) :=
  let _ := gradedAlgebraIdealWitnessPiece R
  { toGradedAlgHom :=
      { toAlgHom := TrivSqZeroExt.fstHom R R (R × R)
        map_mem := fun {p a} ha ↦ by
          rcases eq_or_ne p 0 with rfl | hp0
          · exact (mem_trivialGrading_iff R R).mpr (Or.inl rfl)
          · rcases eq_or_ne p 1 with rfl | hp1
            · exact (mem_trivialGrading_iff R R).mpr
                (Or.inr ((mem_idealWitnessPiece_one R).mp ha).1)
            · rw [(Submodule.eq_bot_iff _).mp (idealWitnessPiece_eq_bot R hp0 hp1) a ha, map_zero]
              exact zero_mem _ }
    map_d' := fun _ ↦ rfl }

/-- Over any nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra `(A, 𝒜, d)` and a strictly proper (`⊥ < I ∧ I < ⊤`) homogeneous two-sided ideal `I`
of `A` that fails to be a differential graded ideal (`¬ IsDGIdeal 𝒜 d I`). -/
theorem exists_homogeneous_not_isDGIdeal (R : Type uR) [CommRing R] [Nontrivial R] :
    ∃ (A : Type uR) (instRing : Ring A) (instAlg : Algebra R A)
      (𝒜 : ℤ → @Submodule R A _ _ (@Algebra.toModule R A _ instRing.toSemiring instAlg))
      (instGrad : @GradedAlgebra ℤ R A _ _ _ instRing.toSemiring instAlg 𝒜)
      (d : @LinearMap R R _ _ (.id R) A A _ _
        (@Algebra.toModule R A _ instRing.toSemiring instAlg)
        (@Algebra.toModule R A _ instRing.toSemiring instAlg))
      (I : @TwoSidedIdeal A instRing.toNonAssocRing.toNonUnitalNonAssocRing),
      @Nontrivial A ∧ ⊥ < I ∧ I < ⊤ ∧ @IsDGAlgebra R A _ instRing instAlg 𝒜 instGrad d ∧
      @Ideal.IsHomogeneous ℤ
        (@Submodule R A _ _ (@Algebra.toModule R A _ instRing.toSemiring instAlg))
        A instRing.toSemiring _ _ 𝒜 _ _ instGrad (@TwoSidedIdeal.asIdeal A instRing I) ∧
      ¬ @IsDGIdeal R A _ instRing instAlg 𝒜 instGrad d I := by
  let _ : GradedAlgebra (idealWitnessPiece R) := gradedAlgebraIdealWitnessPiece R
  let I := mkSubmoduleIdealWitness (LinearMap.ker (LinearMap.snd R R R))
  have hmemI : ∀ {z : idealWitnessCarrier R}, z ∈ I ↔ z.fst = 0 ∧ z.snd.2 = 0 :=
    fun {_} ↦ mem_mkSubmoduleIdealWitness _
  have hbot_lt : ⊥ < I := lt_of_le_of_ne bot_le
    (mkSubmoduleIdealWitness_ne_bot (p := (1, 0)) rfl
      (fun h ↦ one_ne_zero (congrArg Prod.fst h))).symm
  have hhom : I.asIdeal.IsHomogeneous (idealWitnessPiece R) := fun p z hz ↦ by
    rw [TwoSidedIdeal.mem_asIdeal, hmemI] at hz ⊢
    have hz0 : z ∈ idealWitnessPiece R 0 := (mem_idealWitnessPiece_zero R).mpr hz.2
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [DirectSum.decompose_of_mem_same (idealWitnessPiece R) hz0]; exact hz
    · rw [DirectSum.decompose_of_mem_ne (idealWitnessPiece R) hz0 hp0.symm]; exact ⟨rfl, rfl⟩
  have hnot : ¬ IsDGIdeal (idealWitnessPiece R) (idealWitnessDiff R) I := fun hI ↦ by
    have hu : (TrivSqZeroExt.inr (1, 0) : idealWitnessCarrier R) ∈ I :=
      hmemI.mpr ⟨by simp, by simp⟩
    have hdu := (hmemI.mp (hI.map_mem hu)).2; simp [idealWitnessDiff] at hdu
  exact ⟨idealWitnessCarrier R, inferInstance, inferInstance, idealWitnessPiece R,
    gradedAlgebraIdealWitnessPiece R, idealWitnessDiff R, I, inferInstance, hbot_lt,
    mkSubmoduleIdealWitness_lt_top _, isDGAlgebra_idealWitness R, hhom, hnot⟩

/-- Over any nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra `(A, 𝒜, d)` and a nonzero (`I ≠ ⊥`) proper differential graded two-sided ideal `I` of
`(A, 𝒜, d)` that fails to be acyclic (`¬ IsDGIdeal.IsAcyclic d I`). -/
theorem exists_ne_bot_isDGIdeal_not_isAcyclic (R : Type uR) [CommRing R] [Nontrivial R] :
    ∃ (A : Type uR) (instRing : Ring A) (instAlg : Algebra R A)
      (𝒜 : ℤ → @Submodule R A _ _ (@Algebra.toModule R A _ instRing.toSemiring instAlg))
      (instGrad : @GradedAlgebra ℤ R A _ _ _ instRing.toSemiring instAlg 𝒜)
      (d : @LinearMap R R _ _ (.id R) A A _ _
        (@Algebra.toModule R A _ instRing.toSemiring instAlg)
        (@Algebra.toModule R A _ instRing.toSemiring instAlg))
      (I : @TwoSidedIdeal A instRing.toNonAssocRing.toNonUnitalNonAssocRing),
      @Nontrivial A ∧ I ≠ ⊥ ∧ I < ⊤ ∧ @IsDGAlgebra R A _ instRing instAlg 𝒜 instGrad d ∧
      @IsDGIdeal R A _ instRing instAlg 𝒜 instGrad d I ∧
      ¬ @IsDGIdeal.IsAcyclic R A _ instRing instAlg d I := by
  let _ : GradedAlgebra (idealWitnessPiece R) := gradedAlgebraIdealWitnessPiece R
  let I := mkSubmoduleIdealWitness (LinearMap.ker (LinearMap.fst R R R))
  have hmemI : ∀ {z : idealWitnessCarrier R}, z ∈ I ↔ z.fst = 0 ∧ z.snd.1 = 0 :=
    fun {_} ↦ mem_mkSubmoduleIdealWitness _
  have hne_bot : I ≠ ⊥ :=
    mkSubmoduleIdealWitness_ne_bot (p := (0, 1)) rfl (fun h ↦ one_ne_zero (congrArg Prod.snd h))
  have hI_dg : IsDGIdeal (idealWitnessPiece R) (idealWitnessDiff R) I :=
    { isHomogeneous := fun p z hz ↦ by
        rw [TwoSidedIdeal.mem_asIdeal, hmemI] at hz ⊢
        have hz1 : z ∈ idealWitnessPiece R 1 := (mem_idealWitnessPiece_one R).mpr hz
        rcases eq_or_ne p 1 with rfl | hp1
        · rw [DirectSum.decompose_of_mem_same (idealWitnessPiece R) hz1]; exact hz
        · rw [DirectSum.decompose_of_mem_ne (idealWitnessPiece R) hz1 hp1.symm]; exact ⟨rfl, rfl⟩
      map_mem := fun _ _ ↦ hmemI.mpr ⟨by simp [idealWitnessDiff], by simp [idealWitnessDiff]⟩ }
  have hnot_ac : ¬ IsDGIdeal.IsAcyclic (idealWitnessDiff R) I := fun hac ↦ by
    obtain ⟨y, hyI, hdy⟩ := hac (z := TrivSqZeroExt.inr (0, 1))
      (hmemI.mpr ⟨by simp, by simp⟩) (by ext <;> simp [idealWitnessDiff])
    have hy1 : y.snd.1 = 0 := (hmemI.mp hyI).2
    have hdy0 : (idealWitnessDiff R y).snd.2 = 0 := by simp [idealWitnessDiff, hy1]
    have hdy1 : (idealWitnessDiff R y).snd.2 = 1 := by rw [hdy]; simp
    exact one_ne_zero (hdy1.symm.trans hdy0)
  exact ⟨idealWitnessCarrier R, inferInstance, inferInstance, idealWitnessPiece R,
    gradedAlgebraIdealWitnessPiece R, idealWitnessDiff R, I, inferInstance, hne_bot,
    mkSubmoduleIdealWitness_lt_top _, isDGAlgebra_idealWitness R, hI_dg, hnot_ac⟩

/-- Over any nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra `(A, 𝒜, d)` and a strictly proper (`⊥ < I ∧ I < ⊤`) acyclic differential graded
two-sided ideal `I` of `(A, 𝒜, d)` whose quotient `A ⧸ I.asIdeal` is nontrivial and whose
canonical quotient morphism `quotientDGAlgHom hA I` is a trivial fibration. -/
theorem exists_proper_nontrivial_isAcyclic_isDGIdeal (R : Type uR) [CommRing R] [Nontrivial R] :
    ∃ (A : Type uR) (instRing : Ring A) (instAlg : Algebra R A)
      (𝒜 : ℤ → @Submodule R A _ _ (@Algebra.toModule R A _ instRing.toSemiring instAlg))
      (instGrad : @GradedAlgebra ℤ R A _ _ _ instRing.toSemiring instAlg 𝒜)
      (d : @LinearMap R R _ _ (.id R) A A _ _
        (@Algebra.toModule R A _ instRing.toSemiring instAlg)
        (@Algebra.toModule R A _ instRing.toSemiring instAlg))
      (hA : @IsDGAlgebra R A _ instRing instAlg 𝒜 instGrad d)
      (I : @TwoSidedIdeal A instRing.toNonAssocRing.toNonUnitalNonAssocRing)
      (hI : @IsDGIdeal R A _ instRing instAlg 𝒜 instGrad d I),
      @Nontrivial A ∧
      @Nontrivial (@HasQuotient.Quotient A (@Ideal A instRing.toSemiring)
        (@Ideal.instHasQuotient A instRing) (@TwoSidedIdeal.asIdeal A instRing I)) ∧
      ⊥ < I ∧ I < ⊤ ∧ @IsDGIdeal.IsAcyclic R A _ instRing instAlg d I ∧
      (let _ := @GradedAlgebra.gradedAlgebraQuotientPiece ℤ R A _ _ _ instRing instAlg
         𝒜 instGrad (@TwoSidedIdeal.asIdeal A instRing I)
         (@TwoSidedIdeal.instIsTwoSidedCoeOrderHomIdealAsIdeal A instRing I) hI.isHomogeneous
       DGAlgHom.IsTrivialFibration
         (@IsDGIdeal.quotientDGAlgHom R A _ instRing instAlg 𝒜 instGrad d hA I hI)) := by
  let _ : GradedAlgebra (idealWitnessPiece R) := gradedAlgebraIdealWitnessPiece R
  let hA : IsDGAlgebra (idealWitnessPiece R) (idealWitnessDiff R) := isDGAlgebra_idealWitness R
  let ε : DGAlgAugmentation hA := idealWitnessAug R
  let I : TwoSidedIdeal (idealWitnessCarrier R) := ε.twoSidedIdeal
  let hI : IsDGIdeal (idealWitnessPiece R) (idealWitnessDiff R) I := ε.isDGIdeal_twoSidedIdeal
  have hmemI : ∀ {z : idealWitnessCarrier R}, z ∈ I ↔ z.fst = 0 := fun {_} ↦ ε.mem_twoSidedIdeal
  have hbot_lt : ⊥ < I := lt_of_le_of_ne bot_le fun h_eq ↦ by
    have hu : (TrivSqZeroExt.inr (1, 0) : idealWitnessCarrier R) ∈ I := hmemI.mpr (by simp)
    rw [← h_eq, TwoSidedIdeal.mem_bot] at hu
    exact one_ne_zero (congrArg (fun z : idealWitnessCarrier R ↦ z.snd.1) hu)
  have hne_top_asIdeal : I.asIdeal ≠ ⊤ := fun h_eq ↦ by
    have h1 : (1 : idealWitnessCarrier R) ∈ I.asIdeal := h_eq ▸ Submodule.mem_top
    exact one_ne_zero (hmemI.mp (TwoSidedIdeal.mem_asIdeal.mp h1))
  have hlt_top : I < ⊤ := lt_of_le_of_ne le_top fun h ↦
    hne_top_asIdeal (by rw [h, TwoSidedIdeal.top_asIdeal])
  have hNontrivQ : Nontrivial (idealWitnessCarrier R ⧸ I.asIdeal) :=
    Ideal.Quotient.nontrivial_iff.mpr hne_top_asIdeal
  have hac : IsDGIdeal.IsAcyclic (idealWitnessDiff R) I := fun z hzI hdz ↦ by
    have hzfst : z.fst = 0 := hmemI.mp hzI
    have hzsnd1 : z.snd.1 = 0 := by
      simpa [idealWitnessDiff] using congrArg (fun w : idealWitnessCarrier R ↦ w.snd.2) hdz
    refine ⟨TrivSqZeroExt.inr (z.snd.2, 0), hmemI.mpr (by simp), ?_⟩
    ext <;> simp [idealWitnessDiff, hzfst, hzsnd1]
  have htriv := (IsDGIdeal.isTrivialFibration_quotientDGAlgHom_iff hA I).mpr hac
  exact ⟨idealWitnessCarrier R, inferInstance, inferInstance, idealWitnessPiece R,
    gradedAlgebraIdealWitnessPiece R, idealWitnessDiff R, hA, I, hI,
    inferInstance, hNontrivQ, hbot_lt, hlt_top, hac, htriv⟩

end SeparationWitnesses

end TauCeti
