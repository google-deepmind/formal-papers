module

public import PaperLib.Algebra.EvolutionAlgebra.Basic

/-!
# Two-Sided Ideals, Quotients, Jacobson Radical, Hull-Kernel Topology, and Semisimple Direct Sums

Ideal-theoretic, radical-theoretic, hull-kernel topological, and orthogonal direct-sum foundations
for non-unital non-associative `R`-algebras (`NonAssocAlgebra`).

## Main declarations

- **Ideals & quotients**: `NonAssocAlgebra.Ideal`, `Ideal.toSubmodule`, `Ideal.ofMulMem`,
  `Ideal.toNonUnitalSubalgebra`, `Ideal.subtype`, `Ideal.span`, `Ideal.gi`, `Ideal.comap`,
  `Ideal.mapOfSurjective`, `Ideal.ker`, `Ideal.mkQ`, `Ideal.liftQ`, `Ideal.quotientOrderIso`,
  `Ideal.quotientEquivOfIsCompl`, `Ideal.liftOfIsCompl`.
- **Maximal ideals, radical & hull-kernel topology**: `IsDecomposable`, `IsIndecomposable`,
  `Ideal.IsMaximal`, `MaximalIdeal`, `jacobsonRadical`, `maximalIdealQuotientEquiv`,
  `jacobsonRadical_quotient_eq_bot`, `hullKernelClosure`, `hullKernelClosure_union`,
  `closure_eq_hullKernelClosure`, `maximalIdealQuotientHomeomorph`.
- **Orthogonal direct sums & semisimplicity**: `OrthogonalSum`, `OrthogonalSum.single`,
  `OrthogonalSum.eval`, `OrthogonalSum.internalEquiv`, `idealOrderIsoSet`,
  `jacobsonRadical_eq_bot_of_isInternal`, `hullKernelClosure_eq_self_of_isInternal`,
  `discreteTopology_maximalIdeal_of_isInternal`.

## References

* Andrey Mamontov, Sergey Shpectorov, Victor Zhelyabin, *Radicals in primitive axial algebras*,
  arXiv:2602.11984 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum NonUnitalAlgEquiv

namespace NonAssocAlgebra

/-! ### 1. Bundled two-sided algebra ideals -/

/-- Bundled two-sided `R`-algebra ideals of a non-unital non-associative `R`-algebra `A`. -/
@[expose] def Ideal (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] :
    Type _ :=
  {I : Submodule R A // IsTwoSidedIdealSubmodule R I}

/-- Unfolding characterization of `NonAssocAlgebra.Ideal`. -/
theorem ideal_def (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] :
    Ideal R A = {I : Submodule R A // IsTwoSidedIdealSubmodule R I} := rfl

namespace Ideal

section Basic
variable {R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [NonUnitalNonAssocSemiring B] [Module R B]
/-- Underlying `R`-submodule of a bundled two-sided `R`-algebra ideal. -/
@[expose] def toSubmodule (I : Ideal R A) : Submodule R A := I.val

/-- Unfolding characterization of `Ideal.toSubmodule`. -/
theorem toSubmodule_def (I : Ideal R A) : I.toSubmodule = I.val := rfl

/-- `Ideal.toSubmodule` is injective. -/
theorem toSubmodule_injective : Function.Injective (toSubmodule : Ideal R A → Submodule R A) :=
  Subtype.val_injective

@[simp, grind =] theorem toSubmodule_inj {I J : Ideal R A} :
    I.toSubmodule = J.toSubmodule ↔ I = J := toSubmodule_injective.eq_iff

/-- Two-sided ideal property of `I.toSubmodule`. -/
theorem isTwoSidedIdealSubmodule_toSubmodule (I : Ideal R A) :
    IsTwoSidedIdealSubmodule R I.toSubmodule := I.property

/-- Coercion from `Ideal R A` to its underlying `Submodule R A`. -/
instance (priority := 1) instCoeSubmodule : CoeOut (Ideal R A) (Submodule R A) := ⟨toSubmodule⟩

/-- Construct a bundled `Ideal R A` from left and right multiplication absorption on `p`. -/
@[expose] def ofMulMem (p : Submodule R A) (hl : ∀ a, ∀ x ∈ p, a * x ∈ p)
    (hr : ∀ x ∈ p, ∀ a, x * a ∈ p) : Ideal R A :=
  ⟨p, (isTwoSidedIdealSubmodule_iff R p).mpr
    ⟨(isLeftIdealSubmodule_iff R p).mpr hl, (isRightIdealSubmodule_iff R p).mpr hr⟩⟩

@[simp, grind =] theorem toSubmodule_ofMulMem (p : Submodule R A) (hl : ∀ a, ∀ x ∈ p, a * x ∈ p)
    (hr : ∀ x ∈ p, ∀ a, x * a ∈ p) : (ofMulMem p hl hr).toSubmodule = p := rfl

/-- Set-like membership of elements of `A` in `Ideal R A`. -/
instance instSetLike : SetLike (Ideal R A) A where
  coe I := I.toSubmodule; coe_injective _ _ h := toSubmodule_injective (SetLike.coe_injective h)

@[simp, grind =] theorem mem_toSubmodule {I : Ideal R A} {x : A} : x ∈ I.toSubmodule ↔ x ∈ I := .rfl

@[simp] theorem coe_toSubmodule (I : Ideal R A) : (I.toSubmodule : Set A) = (I : Set A) := rfl

/-- Two two-sided `R`-algebra ideals are equal iff they contain the same elements. -/
@[ext] theorem ext {I J : Ideal R A} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

/-- Every two-sided ideal contains `0`. -/
theorem zero_mem (I : Ideal R A) : (0 : A) ∈ I := I.toSubmodule.zero_mem

/-- Two-sided ideals are closed under addition. -/
theorem add_mem {I : Ideal R A} {x y : A} (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I :=
  I.toSubmodule.add_mem hx hy

/-- Two-sided ideals are closed under `R`-scalar multiplication. -/
theorem smul_mem (I : Ideal R A) (r : R) {x : A} (hx : x ∈ I) : r • x ∈ I :=
  I.toSubmodule.smul_mem r hx

/-- Two-sided ideals absorb multiplication on the left by arbitrary elements of `A`. -/
theorem mul_mem_left (I : Ideal R A) (a : A) {x : A} (hx : x ∈ I) : a * x ∈ I :=
  ((isTwoSidedIdealSubmodule_iff R I.toSubmodule).mp I.property).1 a x hx

/-- Two-sided ideals absorb multiplication on the right by arbitrary elements of `A`. -/
theorem mul_mem_right (I : Ideal R A) {x : A} (hx : x ∈ I) (a : A) : x * a ∈ I :=
  ((isTwoSidedIdealSubmodule_iff R I.toSubmodule).mp I.property).2 x hx a

/-- `Ideal R A` forms a `NonUnitalSubsemiringClass` of `A`. -/
instance instNonUnitalSubsemiringClass : NonUnitalSubsemiringClass (Ideal R A) A where
  add_mem {I} := I.add_mem; zero_mem {I} := I.zero_mem; mul_mem {I _ b} ha _ := I.mul_mem_right ha b

/-- `Ideal R A` forms an `SMulMemClass` over `R`. -/
instance instSMulMemClass : SMulMemClass (Ideal R A) R A where
  smul_mem {I} r {_} hx := I.smul_mem r hx

/-- Underlying non-unital `R`-subalgebra of a two-sided `R`-algebra ideal. -/
@[expose] def toNonUnitalSubalgebra (I : Ideal R A) : NonUnitalSubalgebra R A := .ofClass I

@[simp, grind =] theorem mem_toNonUnitalSubalgebra {I : Ideal R A} {x : A} :
    x ∈ I.toNonUnitalSubalgebra ↔ x ∈ I := .rfl

@[simp] theorem coe_toNonUnitalSubalgebra (I : Ideal R A) :
    (I.toNonUnitalSubalgebra : Set A) = (I : Set A) := rfl

/-- Non-unital non-associative semiring structure on `↥I` for `I : Ideal R A`. -/
instance instNonUnitalNonAssocSemiringSubtype (I : Ideal R A) :
    NonUnitalNonAssocSemiring I :=
  inferInstance

/-- `R`-module structure on `↥I` for `I : Ideal R A`. -/
instance instModuleSubtype (I : Ideal R A) : Module R I :=
  SMulMemClass.toModule' _ R R A I

/-- Right scalar commutativity on `↥I` inherited from `A`. -/
instance instSMulCommClassSubtype [SMulCommClass R A A] (I : Ideal R A) : SMulCommClass R I I where
  smul_comm r x y := Subtype.ext <| smul_comm r (x : A) (y : A)

/-- Left scalar associativity on `↥I` inherited from `A`. -/
instance instIsScalarTowerSubtype [IsScalarTower R A A] (I : Ideal R A) : IsScalarTower R I I where
  smul_assoc r x y := Subtype.ext <| smul_assoc r (x : A) (y : A)

/-- Canonical non-unital `R`-algebra inclusion `I →ₙₐ[R] A` of a two-sided ideal. -/
@[expose] def subtype (I : Ideal R A) : I →ₙₐ[R] A := NonUnitalSubalgebraClass.subtype I

@[simp, grind =] theorem subtype_apply (I : Ideal R A) (x : I) : I.subtype x = (x : A) := rfl

/-- `Ideal.subtype I` is injective. -/
theorem subtype_injective (I : Ideal R A) : Function.Injective I.subtype := Subtype.val_injective

/-- Complete lattice structure on `Ideal R A` induced by submodule supremum and infimum. -/
instance instCompleteLattice : CompleteLattice (Ideal R A) where
  __ := PartialOrder.ofSetLike (Ideal R A)
  bot := ⟨⊥, isTwoSidedIdealSubmodule_bot R⟩; top := ⟨⊤, isTwoSidedIdealSubmodule_top R⟩
  sup I J := ofMulMem (I.toSubmodule ⊔ J.toSubmodule)
    (fun a x hx ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩; rw [mul_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (I.mul_mem_left a hy))
        (Submodule.mem_sup_right (J.mul_mem_left a hz)))
    fun x hx a ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩; rw [add_mul]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (I.mul_mem_right hy a))
        (Submodule.mem_sup_right (J.mul_mem_right hz a))
  inf I J := ofMulMem (I.toSubmodule ⊓ J.toSubmodule)
    (fun a _ hx ↦ ⟨I.mul_mem_left a hx.1, J.mul_mem_left a hx.2⟩)
    fun _ hx a ↦ ⟨I.mul_mem_right hx.1 a, J.mul_mem_right hx.2 a⟩
  sSup S := ⟨⨆ I ∈ S, I.toSubmodule, by
    have absorb (f : A → A) (hf0 : f 0 = 0) (hfa : ∀ y z, f (y + z) = f y + f z)
        (hfI : ∀ I ∈ S, ∀ y ∈ I, f y ∈ I) (x : A) (hx : x ∈ ⨆ I ∈ S, I.toSubmodule) :
        f x ∈ ⨆ I ∈ S, I.toSubmodule :=
      Submodule.iSup_induction (fun I ↦ ⨆ (_ : I ∈ S), I.toSubmodule)
        (motive := fun y ↦ f y ∈ ⨆ I ∈ S, I.toSubmodule) hx
        (fun I y hy ↦ by
          by_cases hIS : I ∈ S
          · rw [iSup_pos hIS] at hy
            exact Submodule.mem_iSup_of_mem I (Submodule.mem_iSup_of_mem hIS (hfI I hIS y hy))
          · simp [hIS] at hy; simp [hy, hf0])
        (by simp [hf0]) fun y z hy hz ↦ by rw [hfa]; exact Submodule.add_mem _ hy hz
    exact (ofMulMem _ (fun a ↦ absorb (a * ·) (mul_zero a) (mul_add a)
        fun I _ _ ↦ I.mul_mem_left a)
      fun x hx a ↦ absorb (· * a) (zero_mul a) (fun y z ↦ add_mul y z a)
        (fun I _ _ hy ↦ I.mul_mem_right hy a) x hx).property⟩
  sInf S := ofMulMem (⨅ I ∈ S, I.toSubmodule)
    (fun a x hx ↦ by
      simp only [Submodule.mem_iInf, mem_toSubmodule] at hx ⊢
      exact fun I hI ↦ I.mul_mem_left a (hx I hI))
    fun x hx a ↦ by
      simp only [Submodule.mem_iInf, mem_toSubmodule] at hx ⊢
      exact fun I hI ↦ I.mul_mem_right (hx I hI) a
  le_sup_left I J := le_sup_left (a := I.toSubmodule) (b := J.toSubmodule)
  le_sup_right I J := le_sup_right (a := I.toSubmodule) (b := J.toSubmodule)
  sup_le I J K hIK hJK := sup_le (a := I.toSubmodule) (b := J.toSubmodule) hIK hJK
  inf_le_left I J := inf_le_left (a := I.toSubmodule) (b := J.toSubmodule)
  inf_le_right I J := inf_le_right (a := I.toSubmodule) (b := J.toSubmodule)
  le_inf I J K hIJ hIK := show I.toSubmodule ≤ J.toSubmodule ⊓ K.toSubmodule from le_inf hIJ hIK
  isLUB_sSup S := ⟨fun I hI ↦
      show I.toSubmodule ≤ ⨆ J ∈ S, J.toSubmodule from le_iSup₂_of_le I hI le_rfl,
    fun K hI ↦ show (⨆ I ∈ S, I.toSubmodule) ≤ K.toSubmodule from iSup₂_le fun _ hJ ↦ hI hJ⟩
  isGLB_sInf S := ⟨fun I hI ↦
      show (⨅ J ∈ S, J.toSubmodule) ≤ I.toSubmodule from iInf₂_le I hI,
    fun K hI ↦ show K.toSubmodule ≤ ⨅ I ∈ S, I.toSubmodule from le_iInf₂ fun _ hJ ↦ hI hJ⟩
  le_top _ := le_top (a := Submodule.mk ..); bot_le _ := bot_le (a := Submodule.mk ..)

/-- Default inhabited two-sided ideal `⊥`. -/
instance instInhabited : Inhabited (Ideal R A) := ⟨⊥⟩

@[simp, grind =] theorem toSubmodule_le_toSubmodule {I J : Ideal R A} :
    I.toSubmodule ≤ J.toSubmodule ↔ I ≤ J := .rfl

@[simp, grind =] theorem toSubmodule_bot : (⊥ : Ideal R A).toSubmodule = ⊥ := rfl

@[simp, grind =] theorem toSubmodule_top : (⊤ : Ideal R A).toSubmodule = ⊤ := rfl

@[simp, grind =] theorem toSubmodule_sup (I J : Ideal R A) :
    (I ⊔ J).toSubmodule = I.toSubmodule ⊔ J.toSubmodule := rfl

@[simp, grind =] theorem toSubmodule_inf (I J : Ideal R A) :
    (I ⊓ J).toSubmodule = I.toSubmodule ⊓ J.toSubmodule := rfl

@[simp, grind =] theorem toSubmodule_sSup (S : Set (Ideal R A)) :
    (sSup S).toSubmodule = ⨆ I ∈ S, I.toSubmodule := rfl

@[simp, grind =] theorem toSubmodule_sInf (S : Set (Ideal R A)) :
    (sInf S).toSubmodule = ⨅ I ∈ S, I.toSubmodule := rfl

@[simp, grind =] theorem toSubmodule_iSup {ι : Sort*} (f : ι → Ideal R A) :
    (⨆ i, f i).toSubmodule = ⨆ i, (f i).toSubmodule := by
  rw [iSup, toSubmodule_sSup]; refine le_antisymm (iSup₂_le fun J ⟨i, h⟩ ↦ ?_)
    (iSup_le fun i ↦ le_iSup₂_of_le (f i) ⟨i, rfl⟩ le_rfl)
  exact h ▸ le_iSup (fun i ↦ (f i).toSubmodule) i

@[simp, grind =] theorem toSubmodule_iInf {ι : Sort*} (f : ι → Ideal R A) :
    (⨅ i, f i).toSubmodule = ⨅ i, (f i).toSubmodule := by
  rw [iInf, toSubmodule_sInf]; refine le_antisymm (le_iInf fun i ↦ iInf₂_le (f i) ⟨i, rfl⟩)
    (le_iInf₂ fun J ⟨i, h⟩ ↦ h ▸ iInf_le (fun i ↦ (f i).toSubmodule) i)

@[simp] theorem mem_bot {x : A} : x ∈ (⊥ : Ideal R A) ↔ x = 0 := Submodule.mem_bot R

@[simp] theorem mem_top (x : A) : x ∈ (⊤ : Ideal R A) := Submodule.mem_top

@[simp, grind =] theorem mem_inf {I J : Ideal R A} {x : A} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := .rfl

@[simp, grind =] theorem mem_sInf {S : Set (Ideal R A)} {x : A} : x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  rw [← mem_toSubmodule, toSubmodule_sInf]; simp only [Submodule.mem_iInf, mem_toSubmodule]

@[simp, grind =] theorem mem_iInf {ι : Sort*} {f : ι → Ideal R A} {x : A} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by
  rw [← mem_toSubmodule, toSubmodule_iInf, Submodule.mem_iInf]; rfl

variable (R) in
/-- The two-sided `R`-algebra ideal generated by a subset `s ⊆ A`. -/
@[expose] def span (s : Set A) : Ideal R A := sInf {I : Ideal R A | s ⊆ I}

/-- Unfolding characterization of `Ideal.span`. -/
theorem span_def (s : Set A) : Ideal.span R s = sInf {I : Ideal R A | s ⊆ I} := rfl

/-- Every generator in `s` belongs to `Ideal.span R s`. -/
theorem subset_span {s : Set A} : s ⊆ Ideal.span R s := fun _ hx ↦ mem_sInf.mpr fun _ hI ↦ hI hx

@[simp, grind =] theorem span_le {s : Set A} {I : Ideal R A} : Ideal.span R s ≤ I ↔ s ⊆ I :=
  ⟨fun h ↦ subset_span.trans h, fun h ↦ sInf_le h⟩

/-- Elimination principle for `x ∈ Ideal.span R s` by closure under `0`, `+`, scalar
multiplication, and left/right multiplication in `A`. -/
@[elab_as_elim]
theorem span_induction {s : Set A} {p : ∀ x, x ∈ Ideal.span R s → Prop}
    (mem : ∀ (x) (hx : x ∈ s), p x (subset_span hx))
    (zero : p 0 (Ideal.span R s).zero_mem)
    (add : ∀ x y hx hy, p x hx → p y hy → p (x + y) (add_mem hx hy))
    (smul : ∀ (r : R) x hx, p x hx → p (r • x) ((Ideal.span R s).smul_mem r hx))
    (mul_left : ∀ (a : A) x hx, p x hx → p (a * x) ((Ideal.span R s).mul_mem_left a hx))
    (mul_right : ∀ x (b : A) hx, p x hx → p (x * b) ((Ideal.span R s).mul_mem_right hx b))
    {x : A} (hx : x ∈ Ideal.span R s) : p x hx := by
  let pSub : Submodule R A :=
    { carrier := {y | ∃ hy : y ∈ Ideal.span R s, p y hy}
      zero_mem' := ⟨(Ideal.span R s).zero_mem, zero⟩
      add_mem' := fun ⟨hx₁, hp₁⟩ ⟨hx₂, hp₂⟩ ↦ ⟨add_mem hx₁ hx₂, add _ _ hx₁ hx₂ hp₁ hp₂⟩
      smul_mem' := fun r {_} ⟨hx₁, hp₁⟩ ↦
        ⟨(Ideal.span R s).smul_mem r hx₁, smul r _ hx₁ hp₁⟩ }
  let J : Ideal R A := ofMulMem pSub
    (fun a {_} ⟨hx₁, hp₁⟩ ↦ ⟨(Ideal.span R s).mul_mem_left a hx₁, mul_left a _ hx₁ hp₁⟩)
    (fun {_} ⟨hx₁, hp₁⟩ b ↦ ⟨(Ideal.span R s).mul_mem_right hx₁ b, mul_right _ b hx₁ hp₁⟩)
  have hle : Ideal.span R s ≤ J := span_le.mpr fun y hy ↦
    show ∃ hy' : y ∈ Ideal.span R s, p y hy' from ⟨subset_span hy, mem y hy⟩
  exact (show ∃ hx' : x ∈ Ideal.span R s, p x hx' from hle hx).2

variable (R A) in
/-- Galois insertion between `Ideal.span R` and coercion `Ideal R A → Set A`. -/
@[expose] def gi : GaloisInsertion (Ideal.span R : Set A → Ideal R A) SetLike.coe :=
  GaloisInsertion.monotoneIntro (fun _ _ h ↦ h) (fun _ _ h ↦ span_le.mpr (h.trans subset_span))
    (fun _ ↦ subset_span) fun _ ↦ le_antisymm (span_le.mpr Set.Subset.rfl) subset_span

/-- Underlying `R`-linear map of a non-unital `R`-algebra homomorphism `f : A →ₙₐ[R] B`. -/
@[expose] def homToLinearMap (f : A →ₙₐ[R] B) : A →ₗ[R] B where
  toFun := f; map_add' := map_add f; map_smul' := map_smul f

@[simp, grind =] theorem homToLinearMap_apply (f : A →ₙₐ[R] B) (a : A) :
    homToLinearMap f a = f a := rfl

/-- Pullback of a two-sided `R`-algebra ideal along `f : A →ₙₐ[R] B`. -/
@[expose] def comap (f : A →ₙₐ[R] B) (J : Ideal R B) : Ideal R A :=
  ofMulMem (J.toSubmodule.comap (homToLinearMap f))
    (fun a x hx ↦ by change f (a * x) ∈ J; rw [map_mul]; exact J.mul_mem_left (f a) hx)
    fun x hx a ↦ by change f (x * a) ∈ J; rw [map_mul]; exact J.mul_mem_right hx (f a)

@[simp, grind =] theorem toSubmodule_comap (f : A →ₙₐ[R] B) (J : Ideal R B) :
    (J.comap f).toSubmodule = J.toSubmodule.comap (homToLinearMap f) := rfl

@[simp, grind =] theorem mem_comap {f : A →ₙₐ[R] B} {J : Ideal R B} {x : A} :
    x ∈ J.comap f ↔ f x ∈ J := .rfl

/-- Pushforward of a two-sided `R`-algebra ideal along a surjective `f : A →ₙₐ[R] B`. -/
@[expose] def mapOfSurjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f) (I : Ideal R A) :
    Ideal R B :=
  ofMulMem (I.toSubmodule.map (homToLinearMap f))
    (fun b _ hy ↦ by
      obtain ⟨a, rfl⟩ := hf b; rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Submodule.mem_map.mpr ⟨a * x, I.mul_mem_left a hx, map_mul f a x⟩)
    fun _ hy b ↦ by
      obtain ⟨a, rfl⟩ := hf b; rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Submodule.mem_map.mpr ⟨x * a, I.mul_mem_right hx a, map_mul f x a⟩

@[simp, grind =] theorem toSubmodule_mapOfSurjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f)
    (I : Ideal R A) : (I.mapOfSurjective hf).toSubmodule = I.toSubmodule.map (homToLinearMap f) :=
  rfl

@[simp, grind =] theorem mem_mapOfSurjective {f : A →ₙₐ[R] B} {hf : Function.Surjective f}
    {I : Ideal R A} {y : B} : y ∈ I.mapOfSurjective hf ↔ ∃ x ∈ I, f x = y := Submodule.mem_map

/-- Two-sided ideal kernel of `f : A →ₙₐ[R] B`. -/
@[expose] def ker (f : A →ₙₐ[R] B) : Ideal R A := comap f ⊥

/-- Unfolding characterization of `Ideal.ker`. -/
theorem ker_def (f : A →ₙₐ[R] B) : ker f = comap f ⊥ := rfl

@[simp, grind =] theorem mem_ker {f : A →ₙₐ[R] B} {x : A} : x ∈ ker f ↔ f x = 0 := by
  rw [ker_def, mem_comap, mem_bot]

@[simp, grind =] theorem toSubmodule_ker (f : A →ₙₐ[R] B) :
    (ker f).toSubmodule = LinearMap.ker (homToLinearMap f) := by ext x; simp
end Basic

section RingSubtype
variable {R A : Type*} [CommRing R]
/-- `Ideal R A` forms a `NonUnitalSubringClass` of a non-associative ring `A`. -/
instance instNonUnitalSubringClass [NonUnitalNonAssocRing A] [Module R A] :
    NonUnitalSubringClass (Ideal R A) A :=
  { instNonUnitalSubsemiringClass with neg_mem {I _} hx := I.toSubmodule.neg_mem hx }

/-- Two-sided ideals are closed under negation. -/
theorem neg_mem [NonUnitalNonAssocRing A] [Module R A] {I : Ideal R A} {x : A} (hx : x ∈ I) :
    -x ∈ I := I.toSubmodule.neg_mem hx

/-- Two-sided ideals are closed under subtraction. -/
theorem sub_mem [NonUnitalNonAssocRing A] [Module R A] {I : Ideal R A} {x y : A} (hx : x ∈ I)
    (hy : y ∈ I) : x - y ∈ I := I.toSubmodule.sub_mem hx hy

/-- Non-unital non-associative ring structure on `↥I` for `I : Ideal R A`. -/
instance instNonUnitalNonAssocRingSubtype [NonUnitalNonAssocRing A] [Module R A]
    (I : Ideal R A) : NonUnitalNonAssocRing I := inferInstance

/-- Non-unital non-associative commutative ring structure on `↥I` for `I : Ideal R A`. -/
instance instNonUnitalNonAssocCommRingSubtype [NonUnitalNonAssocCommRing A] [Module R A]
    (I : Ideal R A) : NonUnitalNonAssocCommRing I where
  __ := instNonUnitalNonAssocRingSubtype I; mul_comm x y := Subtype.ext <| mul_comm (x : A) (y : A)

/-- Automatic left scalar associativity on `↥I` in a commutative algebra with `SMulCommClass`. -/
instance (priority := 100) instIsScalarTowerSubtypeOfComm [NonUnitalNonAssocCommRing A]
    [Module R A] [SMulCommClass R A A] (I : Ideal R A) : IsScalarTower R I I where
  smul_assoc r x y := Subtype.ext <| by
    change (r • (x : A)) * (y : A) = r • ((x : A) * (y : A)); rw [mul_comm, mul_smul_comm, mul_comm]
end RingSubtype

/-! ### 2. Quotient non-associative algebras and lattice correspondence -/

section Quotient
variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]
/-- Quotient of a non-associative `R`-algebra `A` by a two-sided `R`-algebra ideal `I`. -/
instance instHasQuotient : HasQuotient A (Ideal R A) where
  Quotient I := A ⧸ I.toSubmodule

/-- Multiplication on `A ⧸ I` descending from `A` via two-sided ideal absorption. -/
instance instMulQuotient (I : Ideal R A) : Mul (A ⧸ I) where
  mul := Quotient.lift₂ (fun x y : A ↦ Submodule.Quotient.mk (p := I.toSubmodule) (x * y))
    fun x₁ y₁ x₂ y₂ hx hy ↦ (Submodule.Quotient.eq I.toSubmodule).mpr <| by
      have hx' : x₁ - x₂ ∈ I := (Submodule.quotientRel_def I.toSubmodule).mp hx
      have hy' : y₁ - y₂ ∈ I := (Submodule.quotientRel_def I.toSubmodule).mp hy
      rw [show x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) by
        rw [sub_mul, mul_sub, sub_add_sub_cancel]]
      exact I.add_mem (I.mul_mem_right hx' y₁) (I.mul_mem_left x₂ hy')

/-- Non-unital non-associative ring structure on the quotient `A ⧸ I`. -/
instance instNonUnitalNonAssocRingQuotient (I : Ideal R A) :
    NonUnitalNonAssocRing (A ⧸ I) where
  __ := (inferInstance : AddCommGroup (A ⧸ I.toSubmodule))
  left_distrib := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact congrArg _ (mul_add x y z)
  right_distrib := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact congrArg _ (add_mul x y z)
  zero_mul := by rintro ⟨x⟩; exact congrArg _ (zero_mul x)
  mul_zero := by rintro ⟨x⟩; exact congrArg _ (mul_zero x)

/-- `R`-module structure on the quotient `A ⧸ I`. -/
instance instModuleQuotient (I : Ideal R A) : Module R (A ⧸ I) :=
  inferInstanceAs (Module R (A ⧸ I.toSubmodule))

/-- Right scalar commutativity on `A ⧸ I` inherited from `A`. -/
instance instSMulCommClassQuotient [SMulCommClass R A A] (I : Ideal R A) :
    SMulCommClass R (A ⧸ I) (A ⧸ I) where
  smul_comm r := by rintro ⟨x⟩ ⟨y⟩; exact congrArg _ (smul_comm r x y)

/-- Left scalar associativity on `A ⧸ I` inherited from `A`. -/
instance instIsScalarTowerQuotient [IsScalarTower R A A] (I : Ideal R A) :
    IsScalarTower R (A ⧸ I) (A ⧸ I) where
  smul_assoc r := by rintro ⟨x⟩ ⟨y⟩; exact congrArg _ (smul_assoc r x y)

/-- Canonical quotient non-unital `R`-algebra homomorphism `A →ₙₐ[R] A ⧸ I`. -/
@[expose] def mkQ (I : Ideal R A) : A →ₙₐ[R] A ⧸ I where
  toFun := I.toSubmodule.mkQ; map_mul' _ _ := rfl; map_zero' := map_zero I.toSubmodule.mkQ
  map_add' := map_add I.toSubmodule.mkQ; map_smul' := map_smul I.toSubmodule.mkQ

@[simp, grind =] theorem homToLinearMap_mkQ (I : Ideal R A) :
    homToLinearMap I.mkQ = I.toSubmodule.mkQ := rfl

/-- Evaluation of `I.mkQ` as the submodule quotient projection `Submodule.Quotient.mk`. -/
theorem mkQ_apply (I : Ideal R A) (x : A) :
    I.mkQ x = Submodule.Quotient.mk (p := I.toSubmodule) x := rfl

/-- The canonical quotient morphism `I.mkQ : A →ₙₐ[R] A ⧸ I` is surjective. -/
theorem mkQ_surjective (I : Ideal R A) : Function.Surjective I.mkQ :=
  Submodule.mkQ_surjective I.toSubmodule

@[simp, grind =] theorem mkQ_eq_zero_iff {I : Ideal R A} {x : A} : I.mkQ x = 0 ↔ x ∈ I :=
  Submodule.Quotient.mk_eq_zero (p := I.toSubmodule)

@[simp, grind =] theorem ker_mkQ (I : Ideal R A) : ker I.mkQ = I := by
  ext x; rw [mem_ker, mkQ_eq_zero_iff]

/-- Universal lift of `f : A →ₙₐ[R] B` vanishing on `I` to `A ⧸ I →ₙₐ[R] B`. -/
@[expose] def liftQ (I : Ideal R A) (f : A →ₙₐ[R] B) (h : I ≤ ker f) : (A ⧸ I) →ₙₐ[R] B :=
  let g := I.toSubmodule.liftQ (homToLinearMap f) (by rw [← toSubmodule_ker]; exact h)
  { toFun := g, map_zero' := map_zero g, map_add' := map_add g, map_smul' := map_smul g,
    map_mul' := by rintro ⟨x⟩ ⟨y⟩; exact map_mul f x y }

@[simp, grind =] theorem liftQ_mkQ (I : Ideal R A) (f : A →ₙₐ[R] B) (h : I ≤ ker f) (x : A) :
    I.liftQ f h (I.mkQ x) = f x := rfl

/-- Order isomorphism between ideals of `A` containing `I` and ideals of `A ⧸ I`. -/
@[expose] def quotientOrderIso (I : Ideal R A) : {J : Ideal R A // I ≤ J} ≃o Ideal R (A ⧸ I) where
  toFun J := J.val.mapOfSurjective I.mkQ_surjective
  invFun K := ⟨K.comap I.mkQ, fun x hx ↦ by
    rw [mem_comap, mkQ_eq_zero_iff.mpr hx]; exact K.zero_mem⟩
  left_inv J := by
    ext x; change I.toSubmodule.mkQ x ∈ (J.val.mapOfSurjective I.mkQ_surjective).toSubmodule ↔
        x ∈ J.val
    rw [toSubmodule_mapOfSurjective, homToLinearMap_mkQ, ← Submodule.mem_comap,
      Submodule.comap_map_mkQ, sup_eq_right.mpr (toSubmodule_le_toSubmodule.mpr J.property),
      mem_toSubmodule]
  right_inv K := by
    ext y; obtain ⟨x, rfl⟩ := I.mkQ_surjective y; simp only [mem_mapOfSurjective, mem_comap]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩
  map_rel_iff' {J₁ J₂} := by
    change J₁.val.mapOfSurjective I.mkQ_surjective ≤ J₂.val.mapOfSurjective I.mkQ_surjective ↔
      J₁.val ≤ J₂.val
    refine ⟨fun h x hx ↦ ?_, fun h _ hy ↦ ?_⟩
    · rcases mem_mapOfSurjective.mp (h (mem_mapOfSurjective.mpr ⟨x, hx, rfl⟩)) with ⟨z, hz, hzx⟩
      have hxz : x - z ∈ I := mkQ_eq_zero_iff.mp (by rw [map_sub, hzx, sub_self])
      simpa only [sub_add_cancel] using J₂.val.add_mem (J₂.property hxz) hz
    · rcases mem_mapOfSurjective.mp hy with ⟨x, hx, rfl⟩
      exact mem_mapOfSurjective.mpr ⟨x, h hx, rfl⟩

@[simp, grind =] theorem quotientOrderIso_apply (I : Ideal R A) (J : {J : Ideal R A // I ≤ J}) :
    quotientOrderIso I J = J.val.mapOfSurjective I.mkQ_surjective := rfl

@[simp, grind =] theorem quotientOrderIso_symm_apply_coe (I : Ideal R A) (K : Ideal R (A ⧸ I)) :
    ((quotientOrderIso I).symm K : Ideal R A) = K.comap I.mkQ := rfl

/-- Elements of complementary two-sided ideals annihilate one another. -/
theorem mul_eq_zero_of_isCompl {I J : Ideal R A} (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    {x y : A} (hx : x ∈ I) (hy : y ∈ J) : x * y = 0 := by
  have hmem : x * y ∈ I.toSubmodule ⊓ J.toSubmodule := ⟨I.mul_mem_right hx y, J.mul_mem_left x hy⟩
  rwa [hIJ.inf_eq_bot, Submodule.mem_bot] at hmem

/-- Direct-summand non-unital `R`-algebra isomorphism `(A ⧸ J) ≃ₙₐ[R] I` for `IsCompl`. -/
@[expose] noncomputable def quotientEquivOfIsCompl {I J : Ideal R A}
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) : (A ⧸ J) ≃ₙₐ[R] I :=
  let e := J.toSubmodule.quotientEquivOfIsCompl I.toSubmodule hIJ.symm
  { toFun := fun u ↦ ⟨(e u).val, (e u).property⟩, invFun := fun x ↦ J.mkQ (x : A),
    left_inv := fun u ↦ e.symm_apply_apply u,
    right_inv := fun x ↦ Subtype.ext <| congrArg Subtype.val
        (e.apply_symm_apply ⟨x.val, x.property⟩),
    map_add' := fun u v ↦ Subtype.ext <| congrArg Subtype.val (map_add e u v),
    map_smul' := fun r u ↦ Subtype.ext <| congrArg Subtype.val (map_smul e r u),
    map_mul' := fun u v ↦ by
      set x : I := ⟨(e u).val, (e u).property⟩; set y : I := ⟨(e v).val, (e v).property⟩
      rw [show u * v = J.mkQ ((x * y : I) : A) by
        rw [← (e.symm_apply_apply u : J.mkQ (x : A) = u),
          ← (e.symm_apply_apply v : J.mkQ (y : A) = v)]; rfl]
      exact Subtype.ext <| congrArg Subtype.val
        (e.apply_symm_apply ⟨(x * y : I).val, (x * y : I).property⟩) }

@[simp, grind =] theorem quotientEquivOfIsCompl_symm_apply {I J : Ideal R A}
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) (x : I) :
    (quotientEquivOfIsCompl hIJ).symm x = J.mkQ (x : A) := rfl

@[simp, grind =] theorem quotientEquivOfIsCompl_mkQ_coe {I J : Ideal R A}
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) (x : I) :
    quotientEquivOfIsCompl hIJ (J.mkQ (x : A)) = x :=
  (quotientEquivOfIsCompl hIJ).apply_symm_apply x

/-- Pushing `K₀ : Ideal R I` of a complementary summand `I` along `I.subtype` yields an ideal. -/
@[expose] def liftOfIsCompl {I J : Ideal R A} (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (K₀ : Ideal R I) : Ideal R A :=
  ofMulMem (K₀.toSubmodule.map (homToLinearMap I.subtype))
    (fun a _ hz ↦ by
      rcases Submodule.mem_map.mp hz with ⟨x, hx, rfl⟩
      rcases Submodule.mem_sup.mp (hIJ.sup_eq_top ▸ Submodule.mem_top : a ∈ _) with
        ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      change (a₁ + a₂) * (x : A) ∈ _
      rw [add_mul, mul_eq_zero_of_isCompl hIJ.symm ha₂ x.property, add_zero]
      exact Submodule.mem_map.mpr ⟨⟨a₁, ha₁⟩ * x, K₀.mul_mem_left ⟨a₁, ha₁⟩ hx, rfl⟩)
    fun _ hz a ↦ by
      rcases Submodule.mem_map.mp hz with ⟨x, hx, rfl⟩
      rcases Submodule.mem_sup.mp (hIJ.sup_eq_top ▸ Submodule.mem_top : a ∈ _) with
        ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      change (x : A) * (a₁ +
          a₂) ∈ _; rw [mul_add, mul_eq_zero_of_isCompl hIJ x.property ha₂, add_zero]
      exact Submodule.mem_map.mpr ⟨x * ⟨a₁, ha₁⟩, K₀.mul_mem_right hx ⟨a₁, ha₁⟩, rfl⟩

@[simp, grind =] theorem toSubmodule_liftOfIsCompl {I J : Ideal R A}
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) (K₀ : Ideal R I) :
    (liftOfIsCompl hIJ K₀).toSubmodule = K₀.toSubmodule.map (homToLinearMap I.subtype) := rfl

@[simp, grind =] theorem mem_liftOfIsCompl {I J : Ideal R A}
    {hIJ : IsCompl I.toSubmodule J.toSubmodule} {K₀ : Ideal R I} {z : A} :
    z ∈ liftOfIsCompl hIJ K₀ ↔ ∃ x ∈ K₀, (x : A) = z := by
  rw [← mem_toSubmodule, toSubmodule_liftOfIsCompl, Submodule.mem_map]; rfl

/-- Every lifted ideal `liftOfIsCompl hIJ K₀` is contained in the summand `I`. -/
theorem liftOfIsCompl_le {I J : Ideal R A} (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (K₀ : Ideal R I) : liftOfIsCompl hIJ K₀ ≤ I := by
  intro z hz; rcases mem_liftOfIsCompl.mp hz with ⟨x, _, rfl⟩; exact x.property
end Quotient

section CommQuotient
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
/-- Non-unital non-associative commutative ring structure on `A ⧸ I` when `A` is commutative. -/
instance instNonUnitalNonAssocCommRingQuotient (I : Ideal R A) :
    NonUnitalNonAssocCommRing (A ⧸ I) where
  __ := instNonUnitalNonAssocRingQuotient I
  mul_comm := by rintro ⟨x⟩ ⟨y⟩; exact congrArg _ (mul_comm x y)

/-- Left scalar associativity on `A ⧸ I` deduced from commutativity and `SMulCommClass R A A`. -/
instance (priority := 100) instIsScalarTowerQuotientOfComm [SMulCommClass R A A]
    (I : Ideal R A) : IsScalarTower R (A ⧸ I) (A ⧸ I) where
  smul_assoc r x y := by change (r • x) * y = r • (x * y); rw [mul_comm, mul_smul_comm, mul_comm]
end CommQuotient

end Ideal

/-! ### 3. Decomposability, maximal ideals, Jacobson radical, and hull-kernel topology -/

section DecomposableExplicit
variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
/-- `A` is decomposable if the supremum of all proper two-sided `R`-algebra ideals equals `⊤`. -/
@[expose] def IsDecomposable : Prop := (⨆ (I : Ideal R A) (_ : I < ⊤), I) = ⊤

/-- Unfolding characterization of `IsDecomposable`. -/
theorem isDecomposable_def : IsDecomposable R A = ((⨆ (I : Ideal R A) (_ : I < ⊤), I) = ⊤) := rfl

@[simp, grind =] theorem isDecomposable_iff :
    IsDecomposable R A ↔ (⨆ (I : Ideal R A) (_ : I < ⊤), I) = ⊤ := .rfl

/-- `A` is indecomposable if the supremum of its proper two-sided `R`-algebra ideals is `< ⊤`. -/
@[expose] def IsIndecomposable : Prop := ¬ IsDecomposable R A

/-- Unfolding characterization of `IsIndecomposable`. -/
theorem isIndecomposable_def : IsIndecomposable R A = ¬ IsDecomposable R A := rfl

@[simp, grind =] theorem isIndecomposable_iff :
    IsIndecomposable R A ↔ (⨆ (I : Ideal R A) (_ : I < ⊤), I) ≠ ⊤ := by
  rw [isIndecomposable_def, isDecomposable_iff]
end DecomposableExplicit

section MaximalImplicit
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
/-- A two-sided `R`-algebra ideal `I` is maximal if it is a coatom in `Ideal R A`. -/
@[expose] def Ideal.IsMaximal (I : Ideal R A) : Prop := IsCoatom I

/-- Unfolding characterization of `Ideal.IsMaximal`. -/
theorem Ideal.isMaximal_def (I : Ideal R A) : I.IsMaximal = IsCoatom I := rfl

@[simp, grind =] theorem Ideal.isMaximal_iff (I : Ideal R A) :
    I.IsMaximal ↔ I ≠ ⊤ ∧ ∀ J : Ideal R A, I < J → J = ⊤ := .rfl

/-- Every maximal two-sided ideal is strictly proper (`I ≠ ⊤`). -/
theorem Ideal.IsMaximal.ne_top {I : Ideal R A} (hI : I.IsMaximal) : I ≠ ⊤ := hI.1

/-- In an indecomposable `R`-algebra `A`, the supremum of all proper two-sided ideals is maximal. -/
theorem isMaximal_biSup_lt_top_of_isIndecomposable (h : IsIndecomposable R A) :
    (⨆ (I : Ideal R A) (_ : I < ⊤), I).IsMaximal := by
  rw [Ideal.isMaximal_iff]; refine ⟨(isIndecomposable_iff R A).mp h, fun J hJ ↦ ?_⟩
  by_contra hJtop; exact hJ.not_ge (le_iSup₂_of_le J (lt_top_iff_ne_top.mpr hJtop) le_rfl)

/-- In an indecomposable `R`-algebra `A`, `⨆ (I : Ideal R A) (_ : I < ⊤), I` is the unique
maximal two-sided ideal of `A`. -/
theorem existsUnique_isMaximal_of_isIndecomposable (h : IsIndecomposable R A) :
    ∃! M : Ideal R A, M.IsMaximal := by
  refine ⟨⨆ (I : Ideal R A) (_ : I < ⊤), I, isMaximal_biSup_lt_top_of_isIndecomposable h,
    fun M hM ↦ ?_⟩
  have hle : M ≤ ⨆ (I : Ideal R A) (_ : I < ⊤), I :=
    le_iSup₂_of_le M (lt_top_iff_ne_top.mpr hM.ne_top) le_rfl
  exact (eq_or_lt_of_le hle).elim id fun hlt ↦ ((isIndecomposable_iff R A).mp h (hM.2 _ hlt)).elim

variable (R A) in
/-- The type of maximal two-sided `R`-algebra ideals of `A`. -/
@[expose] def MaximalIdeal : Type _ := {I : Ideal R A // I.IsMaximal}

variable (R A) in
/-- Unfolding characterization of `MaximalIdeal`. -/
theorem maximalIdeal_def : MaximalIdeal R A = {I : Ideal R A // I.IsMaximal} := rfl

variable (R A) in
/-- The Jacobson radical of `A`: intersection of all maximal two-sided `R`-algebra ideals. -/
@[expose] def jacobsonRadical : Ideal R A := sInf {I : Ideal R A | I.IsMaximal}

variable (R A) in
/-- Unfolding characterization of `jacobsonRadical`. -/
theorem jacobsonRadical_def : jacobsonRadical R A = sInf {I : Ideal R A | I.IsMaximal} := rfl

/-- `jacobsonRadical R A` is contained in every maximal two-sided ideal of `A`. -/
theorem jacobsonRadical_le_of_isMaximal {I : Ideal R A} (hI : I.IsMaximal) :
    jacobsonRadical R A ≤ I := sInf_le hI

@[simp, grind =] theorem le_jacobsonRadical_iff {J : Ideal R A} :
    J ≤ jacobsonRadical R A ↔ ∀ I : Ideal R A, I.IsMaximal → J ≤ I := le_sInf_iff

variable (R A) in
/-- When `A` has no maximal two-sided ideals, `jacobsonRadical R A = ⊤`. -/
@[simp] theorem jacobsonRadical_eq_top_of_isEmpty [hE : IsEmpty (MaximalIdeal R A)] :
    jacobsonRadical R A = ⊤ := by
  rw [jacobsonRadical_def, show {I : Ideal R A | I.IsMaximal} = ∅ from
    Set.eq_empty_of_forall_notMem fun I hI ↦ hE.false (⟨I, hI⟩ : MaximalIdeal R A), sInf_empty]
end MaximalImplicit

section MaximalQuotientAndRadical
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
private theorem quotientOrderIso_self_toSubmodule (I : Ideal R A) :
    (I.quotientOrderIso ⟨I, le_rfl⟩).toSubmodule = ⊥ := by
  rw [Ideal.quotientOrderIso_apply, Ideal.toSubmodule_mapOfSurjective, Ideal.homToLinearMap_mkQ,
    Submodule.mkQ_map_self]

private theorem quotientOrderIso_top_toSubmodule (I : Ideal R A) :
    (I.quotientOrderIso ⟨⊤, le_top⟩).toSubmodule = ⊤ := by
  rw [Ideal.quotientOrderIso_apply, Ideal.toSubmodule_mapOfSurjective, Ideal.homToLinearMap_mkQ,
    Ideal.toSubmodule_top, Submodule.map_top, Submodule.range_mkQ]

/-- If `I` is maximal and `A²` is not contained in `I`, then `A ⧸ I` is a simple `R`-algebra. -/
theorem Ideal.isSimple_quotient_of_isMaximal {I : Ideal R A} (hI : I.IsMaximal)
    (hmul : ∃ x y : A, x * y ∉ I) : IsSimple R (A ⧸ I) := by
  rw [isSimple_iff, isNonZeroMul_iff]; refine ⟨?_, fun p hp ↦ ?_⟩
  · rcases hmul with ⟨x, y, hxy⟩
    exact ⟨I.mkQ x, I.mkQ y, by rw [← map_mul, ne_eq, Ideal.mkQ_eq_zero_iff]; exact hxy⟩
  · let K : Ideal R (A ⧸ I) := ⟨p, hp⟩; let J := (I.quotientOrderIso).symm K
    have hK : I.quotientOrderIso J = K := (I.quotientOrderIso).apply_symm_apply K
    rcases eq_or_lt_of_le J.property with hEq | hLt
    · left; rw [show J = ⟨I, le_rfl⟩ from Subtype.ext hEq.symm] at hK
      exact (congrArg Ideal.toSubmodule hK).symm.trans (quotientOrderIso_self_toSubmodule I)
    · right; rw [show J = ⟨⊤, le_top⟩ from Subtype.ext (hI.2 J.val hLt)] at hK
      exact (congrArg Ideal.toSubmodule hK).symm.trans (quotientOrderIso_top_toSubmodule I)

/-- In a perfect `R`-algebra `A`, every proper ideal fails to contain some product `x * y`. -/
theorem Ideal.exists_mul_notMem_of_ne_top_of_isPerfect (hperf : IsPerfect R A) {I : Ideal R A}
    (hI : I ≠ ⊤) : ∃ x y : A, x * y ∉ I := by
  by_contra hall; push Not at hall
  have hle : squareSubmodule R A ≤ I.toSubmodule := by
    rw [squareSubmodule_def, mulSubmodule_le_iff]; exact fun x _ y _ ↦ hall x y
  rw [(isPerfect_iff R A).mp hperf, top_le_iff, ← Ideal.toSubmodule_top, Ideal.toSubmodule_inj]
    at hle
  exact hI hle

/-- In a perfect `R`-algebra `A`, every maximal two-sided ideal `I` has simple quotient `A ⧸ I`. -/
theorem Ideal.isSimple_quotient_of_isMaximal_of_isPerfect (hperf : IsPerfect R A) {I : Ideal R A}
    (hI : I.IsMaximal) : IsSimple R (A ⧸ I) :=
  I.isSimple_quotient_of_isMaximal hI (I.exists_mul_notMem_of_ne_top_of_isPerfect hperf hI.ne_top)

/-- Whenever `A ⧸ I` is a simple `R`-algebra, `I` is a maximal two-sided ideal of `A`. -/
theorem Ideal.isMaximal_of_isSimple_quotient {I : Ideal R A} (hS : IsSimple R (A ⧸ I)) :
    I.IsMaximal := by
  rw [isSimple_iff, isNonZeroMul_iff] at hS; rw [Ideal.isMaximal_iff]
  refine ⟨?_, fun J hIJ ↦ ?_⟩
  · rintro rfl; rcases hS.1 with ⟨u, v, huv⟩
    exact huv (Subsingleton.elim (α := A ⧸ (⊤ : Submodule R A)) (u * v) 0)
  · let K : Ideal R (A ⧸ I) := I.quotientOrderIso ⟨J, hIJ.le⟩
    rcases hS.2 K.toSubmodule K.property with hbot | htop
    · have hK : K = I.quotientOrderIso ⟨I, le_rfl⟩ :=
        Ideal.toSubmodule_injective (hbot.trans (quotientOrderIso_self_toSubmodule I).symm)
      exact (hIJ.ne' (congrArg Subtype.val ((I.quotientOrderIso).injective hK))).elim
    · have hK : K = I.quotientOrderIso ⟨⊤, le_top⟩ :=
        Ideal.toSubmodule_injective (htop.trans (quotientOrderIso_top_toSubmodule I).symm)
      exact congrArg Subtype.val ((I.quotientOrderIso).injective hK)

/-- In a perfect `R`-algebra `A`, `A ⧸ I` is simple iff `I` is a maximal two-sided ideal. -/
theorem Ideal.isSimple_quotient_iff_isMaximal_of_isPerfect (hperf : IsPerfect R A)
    {I : Ideal R A} : IsSimple R (A ⧸ I) ↔ I.IsMaximal :=
  ⟨I.isMaximal_of_isSimple_quotient, I.isSimple_quotient_of_isMaximal_of_isPerfect hperf⟩

/-- Top element `⟨⊤, le_top⟩` on the upper set `{J : Ideal R A // I₀ ≤ J}`. -/
instance Ideal.instOrderTopSubtypeGe (I₀ : Ideal R A) :
    OrderTop {J : Ideal R A // I₀ ≤ J} where
  top := ⟨⊤, le_top⟩; le_top _ := le_top (a := Submodule.mk ..)

/-- `I₀.quotientOrderIso` preserves and reflects maximality of ideals containing `I₀`. -/
theorem Ideal.isMaximal_quotientOrderIso_iff {I₀ I : Ideal R A} (hI₀ : I₀ ≤ I) :
    (I₀.quotientOrderIso ⟨I, hI₀⟩).IsMaximal ↔ I.IsMaximal := by
  rw [Ideal.isMaximal_def, OrderIso.isCoatom_iff I₀.quotientOrderIso, IsCoatom,
    Ideal.isMaximal_iff]
  exact ⟨fun ⟨hne, hm⟩ ↦ ⟨fun h ↦ hne (Subtype.ext h),
      fun J hJ ↦ congrArg Subtype.val (hm ⟨J, hI₀.trans hJ.le⟩ hJ)⟩,
    fun ⟨hne, hm⟩ ↦ ⟨fun h ↦ hne (congrArg Subtype.val h), fun J hJ ↦ Subtype.ext (hm J.val hJ)⟩⟩

/-- Canonical bijection between maximal ideals of `A` and of `A ⧸ jacobsonRadical R A`. -/
@[expose] def maximalIdealQuotientEquiv :
    MaximalIdeal R A ≃ MaximalIdeal R (A ⧸ jacobsonRadical R A) :=
  let J₀ := jacobsonRadical R A; let e := J₀.quotientOrderIso
  { toFun := fun M ↦ ⟨e ⟨M.val, jacobsonRadical_le_of_isMaximal M.property⟩,
      (Ideal.isMaximal_quotientOrderIso_iff _).mpr M.property⟩
    invFun := fun N ↦ ⟨(e.symm N.val).val, (Ideal.isMaximal_quotientOrderIso_iff
        (e.symm N.val).property).mp
      (by rw [e.apply_symm_apply]; exact N.property)⟩
    left_inv := fun M ↦ Subtype.ext (congrArg (fun x : {J : Ideal R A // J₀ ≤ J} ↦ x.val)
      (e.symm_apply_apply ⟨M.val, jacobsonRadical_le_of_isMaximal M.property⟩))
    right_inv := fun N ↦ Subtype.ext (e.apply_symm_apply N.val) }

@[simp, grind =] theorem maximalIdealQuotientEquiv_apply_val (M : MaximalIdeal R A) :
    (maximalIdealQuotientEquiv M).val =
      M.val.mapOfSurjective (jacobsonRadical R A).mkQ_surjective := rfl

@[simp, grind =] theorem maximalIdealQuotientEquiv_symm_apply_val
    (N : MaximalIdeal R (A ⧸ jacobsonRadical R A)) :
    (maximalIdealQuotientEquiv.symm N).val = N.val.comap (jacobsonRadical R A).mkQ := rfl

/-- Quotienting `A` by `jacobsonRadical R A` kills the Jacobson radical. -/
theorem jacobsonRadical_quotient_eq_bot :
    jacobsonRadical R (A ⧸ jacobsonRadical R A) = ⊥ := by
  refine le_bot_iff.mp fun y hy ↦ ?_; obtain ⟨x, rfl⟩ := (jacobsonRadical R A).mkQ_surjective y
  rw [Ideal.mem_bot, Ideal.mkQ_eq_zero_iff, jacobsonRadical_def, Ideal.mem_sInf]; intro I hI
  let N := maximalIdealQuotientEquiv ⟨I, hI⟩
  have hEq : N.val.comap (jacobsonRadical R A).mkQ = I := by
    simpa [maximalIdealQuotientEquiv_symm_apply_val] using
      congrArg Subtype.val (maximalIdealQuotientEquiv.symm_apply_apply ⟨I, hI⟩)
  exact hEq ▸ Ideal.mem_comap.mpr (jacobsonRadical_le_of_isMaximal N.property hy)
end MaximalQuotientAndRadical

section HullKernel
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
/-- Hull-kernel closure of `S ⊆ MaximalIdeal R A`: maximal ideals containing `⨅ I ∈ S, I.1`. -/
@[expose] def hullKernelClosure (S : Set (MaximalIdeal R A)) : Set (MaximalIdeal R A) :=
  {J | (⨅ I ∈ S, I.val) ≤ J.val}

/-- Unfolding characterization of `hullKernelClosure`. -/
theorem hullKernelClosure_def (S : Set (MaximalIdeal R A)) :
    hullKernelClosure S = {J | (⨅ I ∈ S, I.val) ≤ J.val} := rfl

@[simp, grind =] theorem mem_hullKernelClosure_iff {S : Set (MaximalIdeal R A)}
    {J : MaximalIdeal R A} : J ∈ hullKernelClosure S ↔ (⨅ I ∈ S, I.val) ≤ J.val := .rfl

/-- Every set of maximal ideals is contained in its hull-kernel closure. -/
theorem subset_hullKernelClosure (S : Set (MaximalIdeal R A)) : S ⊆ hullKernelClosure S :=
  fun J hJ ↦ mem_hullKernelClosure_iff.mpr (iInf₂_le J hJ)

/-- `hullKernelClosure` is monotone under set inclusion. -/
@[gcongr, mono] theorem hullKernelClosure_mono {S₁ S₂ : Set (MaximalIdeal R A)} (h : S₁ ⊆ S₂) :
    hullKernelClosure S₁ ⊆ hullKernelClosure S₂ :=
  fun _ hJ ↦ mem_hullKernelClosure_iff.mpr ((biInf_mono h).trans (mem_hullKernelClosure_iff.mp hJ))

@[simp, grind =] theorem hullKernelClosure_empty :
    hullKernelClosure (∅ : Set (MaximalIdeal R A)) = ∅ := by
  ext J; simp [Ideal.IsMaximal.ne_top J.property]

@[simp, grind =] theorem hullKernelClosure_univ :
    hullKernelClosure (Set.univ : Set (MaximalIdeal R A)) = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_hullKernelClosure Set.univ)

@[simp, grind =] theorem hullKernelClosure_idem (S : Set (MaximalIdeal R A)) :
    hullKernelClosure (hullKernelClosure S) = hullKernelClosure S := by
  refine Set.Subset.antisymm (fun J hJ ↦ ?_) (subset_hullKernelClosure (hullKernelClosure S))
  rw [mem_hullKernelClosure_iff] at hJ ⊢
  have hle : (⨅ I ∈ S, I.val) ≤ ⨅ K ∈ hullKernelClosure S, K.val :=
    le_iInf₂ fun K hK ↦ mem_hullKernelClosure_iff.mp hK
  exact hle.trans hJ

/-- In a perfect non-associative `R`-algebra `A`, `hullKernelClosure` distributes over unions. -/
theorem hullKernelClosure_union (hA : IsPerfect R A) (S₁ S₂ : Set (MaximalIdeal R A)) :
    hullKernelClosure (S₁ ∪ S₂) = hullKernelClosure S₁ ∪ hullKernelClosure S₂ := by
  refine Set.Subset.antisymm (fun J hJ ↦ ?_)
    (Set.union_subset (hullKernelClosure_mono Set.subset_union_left)
      (hullKernelClosure_mono Set.subset_union_right))
  rw [mem_hullKernelClosure_iff, iInf_union] at hJ
  rw [Set.mem_union, mem_hullKernelClosure_iff, mem_hullKernelClosure_iff]
  by_contra hnot; push Not at hnot
  set K₁ : Ideal R A := ⨅ I ∈ S₁, I.val; set K₂ : Ideal R A := ⨅ I ∈ S₂, I.val
  have htop₁ : K₁.toSubmodule ⊔ J.val.toSubmodule = ⊤ := by
    simpa only [← Ideal.toSubmodule_sup, Ideal.toSubmodule_top] using congrArg Ideal.toSubmodule
      (J.property.2 _ (lt_of_le_of_ne le_sup_right fun h ↦ hnot.1 (le_sup_left.trans h.symm.le)))
  have htop₂ : K₂.toSubmodule ⊔ J.val.toSubmodule = ⊤ := by
    simpa only [← Ideal.toSubmodule_sup, Ideal.toSubmodule_top] using congrArg Ideal.toSubmodule
      (J.property.2 _ (lt_of_le_of_ne le_sup_right fun h ↦ hnot.2 (le_sup_left.trans h.symm.le)))
  have hsq : squareSubmodule R A ≤ J.val.toSubmodule := by
    rw [squareSubmodule_def, mulSubmodule_le_iff]; intro a _ b _
    rcases Submodule.mem_sup.mp (htop₁ ▸ Submodule.mem_top : a ∈ _) with ⟨u₁, hu₁, j₁, hj₁, rfl⟩
    rcases Submodule.mem_sup.mp (htop₂ ▸ Submodule.mem_top : b ∈ _) with ⟨u₂, hu₂, j₂, hj₂, rfl⟩
    rw [add_mul, mul_add, mul_add]
    have hu : u₁ * u₂ ∈ J.val := hJ ⟨K₁.mul_mem_right hu₁ u₂, K₂.mul_mem_left u₁ hu₂⟩
    exact J.val.add_mem (J.val.add_mem hu (J.val.mul_mem_left u₁ hj₂))
      (J.val.add_mem (J.val.mul_mem_right hj₁ u₂) (J.val.mul_mem_right hj₁ j₂))
  rw [(isPerfect_iff R A).mp hA, top_le_iff, ← Ideal.toSubmodule_top, Ideal.toSubmodule_inj] at hsq
  exact Ideal.IsMaximal.ne_top J.property hsq

/-- The hull-kernel (Jacobson) topology on `MaximalIdeal R A`. -/
instance instTopologicalSpaceMaximalIdeal : TopologicalSpace (MaximalIdeal R A) :=
  TopologicalSpace.generateFrom {U | hullKernelClosure Uᶜ = Uᶜ}

/-- Every hull-kernel closed set is topologically closed in `MaximalIdeal R A`. -/
theorem isClosed_of_hullKernelClosure_eq {F : Set (MaximalIdeal R A)}
    (hF : hullKernelClosure F = F) : IsClosed F := by
  rw [← isOpen_compl_iff]; apply TopologicalSpace.isOpen_generateFrom_of_mem
  change hullKernelClosure Fᶜᶜ = Fᶜᶜ; rwa [compl_compl]

/-- In a perfect `R`-algebra `A`, `F` is closed iff `hullKernelClosure F = F`. -/
theorem isClosed_iff_hullKernelClosure_eq (hA : IsPerfect R A) {F : Set (MaximalIdeal R A)} :
    IsClosed F ↔ hullKernelClosure F = F := by
  refine ⟨fun hF ↦ ?_, isClosed_of_hullKernelClosure_eq⟩
  suffices ∀ U : Set (MaximalIdeal R A),
      TopologicalSpace.GenerateOpen {V | hullKernelClosure Vᶜ = Vᶜ} U →
        hullKernelClosure Uᶜ = Uᶜ by
    simpa only [compl_compl] using this Fᶜ (isOpen_compl_iff.mpr hF)
  intro U hU; induction hU with
  | basic V hV => exact hV
  | univ => simp
  | inter V₁ V₂ _ _ ih₁ ih₂ => rw [Set.compl_inter, hullKernelClosure_union hA, ih₁, ih₂]
  | sUnion calV _ ih =>
    rw [Set.compl_sUnion]
    refine Set.Subset.antisymm (fun J hJ ↦ Set.mem_sInter.mpr fun W ⟨V, hV, hWV⟩ ↦ ?_)
      (subset_hullKernelClosure _)
    exact hWV ▸ ih V hV ▸
      hullKernelClosure_mono (Set.sInter_subset_of_mem (Set.mem_image_of_mem _ hV)) hJ

/-- In a perfect `R`-algebra `A`, topological closure on `MaximalIdeal R A` equals
`hullKernelClosure`. -/
theorem closure_eq_hullKernelClosure (hA : IsPerfect R A) (S : Set (MaximalIdeal R A)) :
    closure S = hullKernelClosure S :=
  Set.Subset.antisymm
    (closure_minimal (subset_hullKernelClosure S)
      (isClosed_of_hullKernelClosure_eq (hullKernelClosure_idem S)))
    (((isClosed_iff_hullKernelClosure_eq hA).mp (isClosed_closure (s := S))) ▸
      hullKernelClosure_mono subset_closure)
end HullKernel

section HullKernelQuotient
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
private theorem mkQ_mem_maximalIdealQuotientEquiv_iff (I : MaximalIdeal R A) (a : A) :
    (jacobsonRadical R A).mkQ a ∈ (maximalIdealQuotientEquiv I).val ↔ a ∈ I.val := by
  rw [← Ideal.mem_comap]
  have hval := congrArg Subtype.val (maximalIdealQuotientEquiv.symm_apply_apply I)
  rw [maximalIdealQuotientEquiv_symm_apply_val] at hval; rw [hval]

private theorem mem_hullKernelClosure_quotient_iff (S : Set (MaximalIdeal R A))
    (M : MaximalIdeal R A) :
    maximalIdealQuotientEquiv M ∈ hullKernelClosure (maximalIdealQuotientEquiv '' S) ↔
      M ∈ hullKernelClosure S := by
  simp only [mem_hullKernelClosure_iff, le_iff_mem_imp_mem, Ideal.mem_iInf, Set.forall_mem_image,
    (jacobsonRadical R A).mkQ_surjective.forall, mkQ_mem_maximalIdealQuotientEquiv_iff]

/-- `maximalIdealQuotientEquiv` is a homeomorphism for the hull-kernel topologies. -/
@[expose] def maximalIdealQuotientHomeomorph :
    MaximalIdeal R A ≃ₜ MaximalIdeal R (A ⧸ jacobsonRadical R A) where
  toEquiv := maximalIdealQuotientEquiv
  continuous_toFun := continuous_generateFrom_iff.mpr fun V hV ↦ by
    apply TopologicalSpace.isOpen_generateFrom_of_mem; ext M
    change M ∈ hullKernelClosure (maximalIdealQuotientEquiv ⁻¹' V)ᶜ ↔
      M ∈ (maximalIdealQuotientEquiv ⁻¹' V)ᶜ
    rw [← Set.preimage_compl]
    have hiff := mem_hullKernelClosure_quotient_iff (maximalIdealQuotientEquiv ⁻¹' Vᶜ) M
    rw [Equiv.image_preimage] at hiff
    exact hiff.symm.trans (Set.ext_iff.mp hV (maximalIdealQuotientEquiv M))
  continuous_invFun := continuous_generateFrom_iff.mpr fun U hU ↦ by
    apply TopologicalSpace.isOpen_generateFrom_of_mem; ext N
    obtain ⟨M, rfl⟩ := maximalIdealQuotientEquiv.surjective N
    change maximalIdealQuotientEquiv M ∈
      hullKernelClosure (maximalIdealQuotientEquiv.symm ⁻¹' U)ᶜ ↔
      maximalIdealQuotientEquiv M ∈ (maximalIdealQuotientEquiv.symm ⁻¹' U)ᶜ
    have hpre : (maximalIdealQuotientEquiv.symm ⁻¹' U)ᶜ = maximalIdealQuotientEquiv '' Uᶜ := by
      ext K; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_image]
      exact ⟨fun h ↦ ⟨maximalIdealQuotientEquiv.symm K, h,
          maximalIdealQuotientEquiv.apply_symm_apply K⟩,
        fun ⟨L, hL, hLK⟩ ↦ by rwa [← hLK, maximalIdealQuotientEquiv.symm_apply_apply]⟩
    rw [hpre, mem_hullKernelClosure_quotient_iff, Set.mem_image_equiv]
    change M ∈ hullKernelClosure Uᶜ ↔
      ¬ maximalIdealQuotientEquiv.symm (maximalIdealQuotientEquiv M) ∈ U
    rw [maximalIdealQuotientEquiv.symm_apply_apply]; exact Set.ext_iff.mp hU M

@[simp, grind =] theorem maximalIdealQuotientHomeomorph_apply (M : MaximalIdeal R A) :
    maximalIdealQuotientHomeomorph M = maximalIdealQuotientEquiv M := rfl

@[simp, grind =] theorem maximalIdealQuotientHomeomorph_symm_apply
    (N : MaximalIdeal R (A ⧸ jacobsonRadical R A)) :
    maximalIdealQuotientHomeomorph.symm N = maximalIdealQuotientEquiv.symm N := rfl
end HullKernelQuotient

/-! ### 4. External orthogonal direct sum and semisimple ideal lattice isomorphism -/

/-- External orthogonal direct sum of `A : J → Type*`, carried by `Π₀ j : J, A j`. -/
@[ext] structure OrthogonalSum (J : Type*) (A : J → Type*) [∀ j, Zero (A j)] where
  /-- Underlying finitely supported coordinate family. -/
  toDFinsupp : Π₀ j : J, A j

namespace OrthogonalSum

section AlgebraInstances
variable {R J : Type*} {A : J → Type*}
section Zero
variable [∀ j, Zero (A j)]
/-- `OrthogonalSum.toDFinsupp` is injective. -/
theorem toDFinsupp_injective : Function.Injective (toDFinsupp : OrthogonalSum J A → Π₀ j, A j) :=
  fun _ _ ↦ OrthogonalSum.ext

/-- Zero element of `OrthogonalSum J A`. -/
instance instZero : Zero (OrthogonalSum J A) := ⟨⟨0⟩⟩

@[simp, grind =] theorem toDFinsupp_zero : (0 : OrthogonalSum J A).toDFinsupp = 0 := rfl

/-- Coordinatewise scalar multiplication on `OrthogonalSum J A`. -/
instance instSMul [∀ j, SMulZeroClass R (A j)] : SMul R (OrthogonalSum J A) :=
  ⟨fun r x ↦ ⟨r • x.toDFinsupp⟩⟩

@[simp, grind =] theorem toDFinsupp_smul [∀ j, SMulZeroClass R (A j)] (r : R)
    (x : OrthogonalSum J A) : (r • x).toDFinsupp = r • x.toDFinsupp := rfl
end Zero
section AddZero
variable [∀ j, AddZeroClass (A j)]
/-- Coordinatewise addition on `OrthogonalSum J A`. -/
instance instAdd : Add (OrthogonalSum J A) :=
  ⟨fun x y ↦ ⟨x.toDFinsupp + y.toDFinsupp⟩⟩

@[simp, grind =] theorem toDFinsupp_add (x y : OrthogonalSum J A) :
    (x + y).toDFinsupp = x.toDFinsupp + y.toDFinsupp := rfl
end AddZero
section AddGroup
variable [∀ j, AddGroup (A j)]
/-- Coordinatewise negation on `OrthogonalSum J A`. -/
instance instNeg : Neg (OrthogonalSum J A) := ⟨fun x ↦ ⟨-x.toDFinsupp⟩⟩

/-- Coordinatewise subtraction on `OrthogonalSum J A`. -/
instance instSub : Sub (OrthogonalSum J A) :=
  ⟨fun x y ↦ ⟨x.toDFinsupp - y.toDFinsupp⟩⟩

@[simp, grind =] theorem toDFinsupp_neg (x : OrthogonalSum J A) :
    (-x).toDFinsupp = -x.toDFinsupp := rfl

@[simp, grind =] theorem toDFinsupp_sub (x y : OrthogonalSum J A) :
    (x - y).toDFinsupp = x.toDFinsupp - y.toDFinsupp := rfl
end AddGroup
section MulZero
variable [∀ j, MulZeroClass (A j)]
/-- Coordinatewise multiplication on `OrthogonalSum J A` via `DFinsupp.zipWith`. -/
instance instMul : Mul (OrthogonalSum J A) :=
  ⟨fun x y ↦ ⟨DFinsupp.zipWith (fun _ u v ↦ u * v) (fun _ ↦ zero_mul 0)
    x.toDFinsupp y.toDFinsupp⟩⟩

@[simp, grind =] theorem toDFinsupp_mul_apply (x y : OrthogonalSum J A) (j : J) :
    (x * y).toDFinsupp j = x.toDFinsupp j * y.toDFinsupp j := rfl

/-- Right scalar commutativity on `OrthogonalSum J A`. -/
instance instSMulCommClass [∀ j, SMulZeroClass R (A j)] [∀ j, SMulCommClass R (A j) (A j)] :
    SMulCommClass R (OrthogonalSum J A) (OrthogonalSum J A) where
  smul_comm r x y := by ext j; exact smul_comm r (x.toDFinsupp j) (y.toDFinsupp j)

/-- Left scalar associativity on `OrthogonalSum J A`. -/
instance instIsScalarTower [∀ j, SMulZeroClass R (A j)] [∀ j, IsScalarTower R (A j) (A j)] :
    IsScalarTower R (OrthogonalSum J A) (OrthogonalSum J A) where
  smul_assoc r x y := by ext j; exact smul_assoc r (x.toDFinsupp j) (y.toDFinsupp j)
end MulZero
/-- Additive commutative monoid structure on `OrthogonalSum J A`. -/
instance instAddCommMonoid [∀ j, AddCommMonoid (A j)] :
    AddCommMonoid (OrthogonalSum J A) :=
  toDFinsupp_injective.addCommMonoid toDFinsupp rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive commutative group structure on `OrthogonalSum J A`. -/
instance instAddCommGroup [∀ j, AddCommGroup (A j)] :
    AddCommGroup (OrthogonalSum J A) :=
  toDFinsupp_injective.addCommGroup toDFinsupp rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital non-associative semiring structure on `OrthogonalSum J A`. -/
instance instNonUnitalNonAssocSemiring [∀ j, NonUnitalNonAssocSemiring (A j)] :
    NonUnitalNonAssocSemiring (OrthogonalSum J A) where
  __ := instAddCommMonoid
  left_distrib _ _ _ := by ext; exact mul_add _ _ _
  right_distrib _ _ _ := by ext; exact add_mul _ _ _
  zero_mul _ := by ext; exact zero_mul _
  mul_zero _ := by ext; exact mul_zero _

/-- Non-unital non-associative ring structure on `OrthogonalSum J A`. -/
instance instNonUnitalNonAssocRing [∀ j, NonUnitalNonAssocRing (A j)] :
    NonUnitalNonAssocRing (OrthogonalSum J A) where
  __ := instAddCommGroup; __ := instNonUnitalNonAssocSemiring

/-- Non-unital non-associative commutative ring structure on `OrthogonalSum J A`. -/
instance instNonUnitalNonAssocCommRing [∀ j, NonUnitalNonAssocCommRing (A j)] :
    NonUnitalNonAssocCommRing (OrthogonalSum J A) where
  __ := instNonUnitalNonAssocRing; mul_comm _ _ := by ext; exact mul_comm _ _

/-- `R`-module structure on `OrthogonalSum J A`. -/
instance instModule [Semiring R] [∀ j, AddCommMonoid (A j)] [∀ j, Module R (A j)] :
    Module R (OrthogonalSum J A) :=
  Function.Injective.module R ⟨⟨toDFinsupp, rfl⟩, fun _ _ ↦ rfl⟩ toDFinsupp_injective fun _ _ ↦ rfl
end AlgebraInstances

section SingleAndEval
variable {R J : Type*} {A : J → Type*} [Semiring R]
  [∀ j, NonUnitalNonAssocSemiring (A j)] [∀ j, Module R (A j)]
variable (R) in
/-- Canonical `j`-th coordinate evaluation `OrthogonalSum J A →ₙₐ[R] A j`. -/
@[expose] def eval (j : J) : OrthogonalSum J A →ₙₐ[R] A j where
  toFun x := x.toDFinsupp j
  map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem eval_apply (j : J) (x : OrthogonalSum J A) :
    eval R j x = x.toDFinsupp j := rfl
section Decidable
variable [DecidableEq J]
variable (R) in
/-- Canonical `j`-th coordinate embedding `A j →ₙₐ[R] OrthogonalSum J A`. -/
@[expose] def single (j : J) : A j →ₙₐ[R] OrthogonalSum J A where
  toFun a := ⟨DFinsupp.single j a⟩
  map_mul' a b := OrthogonalSum.ext <|
    (DFinsupp.zipWith_single_single (fun _ u v ↦ u * v) (fun _ ↦ zero_mul 0) a b).symm
  map_zero' := OrthogonalSum.ext (DFinsupp.single_zero j)
  map_add' a b := OrthogonalSum.ext (DFinsupp.single_add j a b)
  map_smul' r a := OrthogonalSum.ext (DFinsupp.single_smul r a)

@[simp, grind =] theorem toDFinsupp_single (j : J) (a : A j) :
    (single R j a).toDFinsupp = DFinsupp.single j a := rfl

/-- `OrthogonalSum.single R j` is injective. -/
theorem single_injective (j : J) : Function.Injective (single R (A := A) j) :=
  fun _ _ h ↦ DFinsupp.single_injective (congrArg toDFinsupp h)

/-- Distinct coordinate embeddings into `OrthogonalSum J A` multiply to `0`. -/
@[simp, grind =] theorem single_mul_single_of_ne {j j' : J} (h : j ≠ j') (a : A j) (b : A j') :
    single R j a * single R j' b = 0 := by
  ext k; simp only [toDFinsupp_mul_apply, toDFinsupp_single, toDFinsupp_zero, DFinsupp.coe_zero,
    Pi.zero_apply]
  exact if hkj : k = j then by subst hkj; rw [DFinsupp.single_eq_of_ne h, mul_zero]
  else by rw [DFinsupp.single_eq_of_ne hkj, zero_mul]

/-- Same-coordinate embeddings multiply via the `j`-th algebra multiplication. -/
@[grind =] theorem single_mul_single_same (j : J) (a b : A j) :
    single R j a * single R j b = single R j (a * b) := (map_mul (single R j) a b).symm
end Decidable
/-- `OrthogonalSum.eval R j` is surjective for every coordinate `j : J`. -/
theorem eval_surjective (j : J) : Function.Surjective (eval R (A := A) j) := fun a ↦ by
  classical exact ⟨single R j a, DFinsupp.single_eq_same⟩
end SingleAndEval

section InternalEquiv
variable {R A C : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [DecidableEq C]
/-- Distinct summands in an internal direct sum of two-sided ideals annihilate one another. -/
theorem mul_eq_zero_of_isInternal_of_ne {I : C → Ideal R A}
    (hI : DirectSum.IsInternal fun c ↦ (I c).toSubmodule) {c c' : C} (hne : c ≠ c') {x y : A}
    (hx : x ∈ I c) (hy : y ∈ I c') : x * y = 0 :=
  (Submodule.mem_bot R).mp ((hI.submodule_iSupIndep.pairwiseDisjoint hne).le_bot
    ⟨(I c).mul_mem_right hx y, (I c').mul_mem_left x hy⟩)

/-- `R`-linear equivalence between `OrthogonalSum` and `DirectSum` of ideal carriers. -/
@[expose] def toDirectSumLinearEquiv (I : C → Ideal R A) :
    OrthogonalSum C (fun c ↦ ↥(I c)) ≃ₗ[R] ⨁ c, ↥(I c).toSubmodule :=
  { toFun := fun x ↦ DFinsupp.mapRange (fun c (y : ↥(I c)) ↦
      (⟨y.val, y.property⟩ : ↥(I c).toSubmodule))
      (fun _ ↦ rfl) x.toDFinsupp
    invFun := fun f ↦ ⟨DFinsupp.mapRange (fun c (y : ↥(I c).toSubmodule) ↦
        (⟨y.val, y.property⟩ : ↥(I c)))
      (fun _ ↦ rfl) f⟩
    left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl
    map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }

@[simp, grind =] theorem toDirectSumLinearEquiv_single (I : C → Ideal R A) (c : C) (x : ↥(I c)) :
    toDirectSumLinearEquiv I (single R c x) =
      DirectSum.of (fun c ↦ ↥(I c).toSubmodule) c ⟨x.val, x.property⟩ := by
  refine DFinsupp.ext fun d ↦ ?_
  change (DFinsupp.mapRange (fun c (y : ↥(I c)) ↦ (⟨y.val, y.property⟩ : ↥(I c).toSubmodule))
    (fun _ ↦ rfl) (DFinsupp.single c x)) d = _
  rw [DFinsupp.mapRange_apply, DirectSum.of, DFinsupp.singleAddHom_apply, DFinsupp.single_apply,
    DFinsupp.single_apply]
  split_ifs with h <;> subst_vars <;> rfl

/-- Canonical non-unital `R`-algebra isomorphism `OrthogonalSum C (fun c ↦ ↥(I c)) ≃ₙₐ[R] A`
for an internal direct sum `I : C → Ideal R A` of two-sided ideals. -/
@[expose] noncomputable def internalEquiv {I : C → Ideal R A}
    (hI : DirectSum.IsInternal fun c ↦ (I c).toSubmodule) :
    OrthogonalSum C (fun c ↦ ↥(I c)) ≃ₙₐ[R] A :=
  let e := (toDirectSumLinearEquiv I).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun c ↦ (I c).toSubmodule) hI)
  have he : ∀ (c : C) (x : ↥(I c)), e (single R c x) = (x : A) := fun c x ↦ by
    change DirectSum.coeLinearMap _ (toDirectSumLinearEquiv I (single R c x)) = (x : A)
    rw [toDirectSumLinearEquiv_single, DirectSum.coeLinearMap_of]
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add, map_smul' := e.map_smul,
    map_mul' := fun u ↦ by
      rcases u with ⟨fu⟩; induction fu using DFinsupp.induction with
      | h0 => intro v; change e (0 * v) = e 0 * e v; rw [zero_mul, map_zero, zero_mul]
      | @ha c x fu' _ _ ihu =>
        intro v; change e ((single R c x + ⟨fu'⟩) * v) = e (single R c x + ⟨fu'⟩) * e v
        rw [add_mul, map_add, map_add, add_mul, ihu v]; congr 1
        rcases v with ⟨fv⟩; induction fv using DFinsupp.induction with
        | h0 =>
          change e (single R c x * 0) = e (single R c x) * e 0; rw [mul_zero, map_zero, mul_zero]
        | @ha c' y fv' _ _ ihv =>
          change e (single R c x * (single R c' y + ⟨fv'⟩)) =
            e (single R c x) * e (single R c' y + ⟨fv'⟩)
          rw [mul_add, map_add, map_add, mul_add, ihv]; congr 1
          by_cases hcc : c = c'
          · subst hcc; rw [single_mul_single_same, he, he, he]; rfl
          · rw [single_mul_single_of_ne hcc, map_zero, he, he,
              mul_eq_zero_of_isInternal_of_ne hI hcc x.property y.property] }

@[simp, grind =] theorem internalEquiv_single {I : C → Ideal R A}
    (hI : DirectSum.IsInternal fun c ↦ (I c).toSubmodule) (c : C) (x : ↥(I c)) :
    internalEquiv hI (single R c x) = (x : A) := by
  change DirectSum.coeLinearMap _ (toDirectSumLinearEquiv I (single R c x)) = (x : A)
  rw [toDirectSumLinearEquiv_single, DirectSum.coeLinearMap_of]

/-- Coordinate evaluation of `(internalEquiv hI).symm` at the matching index `c`. -/
theorem internalEquiv_symm_apply_same {I : C → Ideal R A}
    (hI : DirectSum.IsInternal fun c ↦ (I c).toSubmodule) {c : C} {x : A} (hx : x ∈ I c) :
    ((internalEquiv hI).symm x).toDFinsupp c = ⟨x, hx⟩ :=
  Subtype.ext (congrArg Subtype.val (hI.ofBijective_coeLinearMap_of_mem (i := c) hx))

/-- Coordinate evaluation of `(internalEquiv hI).symm` at any distinct index `c' ≠ c`. -/
theorem internalEquiv_symm_apply_of_ne {I : C → Ideal R A}
    (hI : DirectSum.IsInternal fun c ↦ (I c).toSubmodule) {c c' : C} (hne : c ≠ c') {x : A}
    (hx : x ∈ I c) : ((internalEquiv hI).symm x).toDFinsupp c' = 0 :=
  Subtype.ext (congrArg Subtype.val (hI.ofBijective_coeLinearMap_of_mem_ne hne hx))
end InternalEquiv

end OrthogonalSum

section SemisimpleStructure
private theorem isCoatom_set_iff_exists_eq_compl_singleton {α : Type*} {S : Set α} :
    IsCoatom S ↔ ∃ c : α, S = {c}ᶜ := by
  constructor
  · rintro ⟨hne, hmax⟩
    obtain ⟨c, hc⟩ : ∃ c : α, c ∉ S := by
      by_contra hall; push Not at hall; exact hne (Set.eq_univ_of_forall hall)
    refine ⟨c, (eq_or_lt_of_le (show S ≤ {c}ᶜ from fun d hd hdc ↦ hc (hdc ▸ hd))).elim id
      fun hlt ↦ ?_⟩
    have huniv : ({c}ᶜ : Set α) = Set.univ := hmax {c}ᶜ hlt
    exact (Set.mem_compl_singleton_iff.mp (huniv.symm ▸ Set.mem_univ c) rfl).elim
  · rintro ⟨c, rfl⟩; refine ⟨fun h ↦ ?_, fun T hT ↦ Set.eq_univ_of_forall fun d ↦ ?_⟩
    · have huniv : ({c}ᶜ : Set α) = Set.univ := h
      exact Set.mem_compl_singleton_iff.mp (huniv.symm ▸ Set.mem_univ c) rfl
    · by_cases hdc : d = c
      · subst hdc; by_contra hcT; exact hT.not_ge fun x hx hxe ↦ hcT (hxe ▸ hx)
      · exact hT.le hdc

/-- Every simple non-associative `R`-algebra with compatible scalar multiplication has trivial
two-sided annihilator. -/
theorem IsSimple.annihilator_eq_bot {R B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] (hB : IsSimple R B) :
    annihilator R B = ⊥ := by
  rw [isSimple_iff, isNonZeroMul_iff] at hB
  have hAnn := (Ideal.ofMulMem (annihilator R B)
    (fun b x hx ↦ by rw [(mem_annihilator_iff.mp hx b).2]; exact (annihilator R B).zero_mem)
    fun x hx b ↦ by rw [(mem_annihilator_iff.mp hx b).1]; exact (annihilator R B).zero_mem).property
  refine (hB.2 (annihilator R B) hAnn).elim id fun htop ↦ ?_
  rcases hB.1 with ⟨x, y, hxy⟩
  exact (hxy ((mem_annihilator_iff.mp (htop ▸ Submodule.mem_top : x ∈ _) y).1)).elim

private theorem inf_eq_bot_or_le_of_isSimple_ideal {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] {J U : Ideal R A} (hJ : IsSimple R ↥J) :
    J ⊓ U = ⊥ ∨ J ≤ U := by
  rw [isSimple_iff] at hJ; let K₀ : Ideal R ↥J := U.comap J.subtype
  rcases hJ.2 K₀.toSubmodule K₀.property with hbot | htop
  · left; ext x; rw [Ideal.mem_inf, Ideal.mem_bot]
    refine ⟨fun ⟨hxJ, hxU⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨J.zero_mem, U.zero_mem⟩⟩
    have hmem : (⟨x, hxJ⟩ : ↥J) ∈ K₀.toSubmodule :=
      Ideal.mem_toSubmodule.mpr (Ideal.mem_comap.mpr hxU)
    rw [hbot, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem
  · right; intro x hxJ
    exact Ideal.mem_comap.mp (Ideal.mem_toSubmodule.mp (htop ▸ Submodule.mem_top : ⟨x, hxJ⟩ ∈ _))

section SemisimpleMain
variable {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [DecidableEq C] (I : C → Ideal R A) [∀ c, IsScalarTower R ↥(I c) ↥(I c)]
/-- In an internal direct sum of simple two-sided ideals, every two-sided ideal equals the
supremum of the simple summands it contains. -/
theorem biSup_le_eq_self_of_isInternal (hI : DirectSum.IsInternal fun c ↦ (I c).toSubmodule)
    (hS : ∀ c, IsSimple R ↥(I c)) (U : Ideal R A) : (⨆ c ∈ {c : C | I c ≤ U}, I c) = U := by
  refine le_antisymm (iSup₂_le fun _ hc ↦ hc) fun u hu ↦ ?_
  let w := (OrthogonalSum.internalEquiv hI).symm u
  have hsupp : ∀ c : C, w.toDFinsupp c ≠ 0 → I c ≤ U := fun c hne ↦ by
    refine (inf_eq_bot_or_le_of_isSimple_ideal (U := U) (hS c)).elim (fun hbot ↦ (hne ?_).elim) id
    have hann : w.toDFinsupp c ∈ annihilator R ↥(I c) := mem_annihilator_iff.mpr fun z ↦ by
      have huz : u * (z : A) = 0 := Ideal.mem_bot.mp
        (hbot ▸ Ideal.mem_inf.mpr ⟨(I c).mul_mem_left u z.property, U.mul_mem_right hu (z : A)⟩)
      have hzu : (z : A) * u = 0 := Ideal.mem_bot.mp
        (hbot ▸ Ideal.mem_inf.mpr ⟨(I c).mul_mem_right z.property u, U.mul_mem_left (z : A) hu⟩)
      have h₁ := congrArg (fun a ↦ ((OrthogonalSum.internalEquiv hI).symm a).toDFinsupp c) huz
      have h₂ := congrArg (fun a ↦ ((OrthogonalSum.internalEquiv hI).symm a).toDFinsupp c) hzu
      simp only [map_mul, map_zero, OrthogonalSum.toDFinsupp_mul_apply,
        OrthogonalSum.toDFinsupp_zero, DFinsupp.coe_zero, Pi.zero_apply,
        OrthogonalSum.internalEquiv_symm_apply_same hI z.property, Subtype.coe_eta] at h₁ h₂
      exact ⟨h₁, h₂⟩
    rwa [IsSimple.annihilator_eq_bot (hS c), Submodule.mem_bot] at hann
  suffices ∀ fw : Π₀ d : C, ↥(I d), (∀ d, fw d ≠ 0 → I d ≤ U) →
      OrthogonalSum.internalEquiv hI ⟨fw⟩ ∈ ⨆ c ∈ {c : C | I c ≤ U}, I c by
    have hmem := this w.toDFinsupp hsupp
    rwa [NonUnitalAlgEquiv.apply_symm_apply] at hmem
  intro fw; induction fw using DFinsupp.induction with
  | h0 =>
    intro _; change OrthogonalSum.internalEquiv hI 0 ∈ _; rw [map_zero]; exact Ideal.zero_mem _
  | @ha c x fw' hfc0 hx0 ih =>
    intro hf; have hcU : I c ≤ U := hf c (by simp [hfc0, hx0])
    have hf' : ∀ d : C, fw' d ≠ 0 → I d ≤ U := fun d hd ↦
      if hdc : d = c then (hd (hdc ▸ hfc0)).elim
      else hf d (by simpa [DFinsupp.single_eq_of_ne hdc] using hd)
    change OrthogonalSum.internalEquiv hI (OrthogonalSum.single R c x + ⟨fw'⟩) ∈ _
    rw [map_add, OrthogonalSum.internalEquiv_single]
    have hle : I c ≤ ⨆ d ∈ {d : C | I d ≤ U}, I d := le_iSup₂_of_le c hcU le_rfl
    exact Ideal.add_mem (hle x.property) (ih hf')

/-- Lattice isomorphism `Ideal R A ≃o Set C` for an internal direct sum of simple ideals. -/
@[expose] def idealOrderIsoSet (hI : DirectSum.IsInternal fun c ↦ (I c).toSubmodule)
    (hS : ∀ c, IsSimple R ↥(I c)) : Ideal R A ≃o Set C where
  toFun U := {c : C | I c ≤ U}; invFun S := ⨆ c ∈ S, I c
  left_inv U := biSup_le_eq_self_of_isInternal I hI hS U
  right_inv S := by
    refine Set.Subset.antisymm (fun c (hc : I c ≤ ⨆ d ∈ S, I d) ↦ ?_)
      fun c hc ↦ show I c ≤ ⨆ d ∈ S, I d from le_iSup₂_of_le c hc le_rfl
    by_contra hcS
    let ev : OrthogonalSum C (fun d ↦ ↥(I d)) →ₗ[R] ↥(I c) :=
      Ideal.homToLinearMap (OrthogonalSum.eval R (A := fun d ↦ ↥(I d)) c)
    let π : A →ₗ[R] ↥(I c) :=
      ev.comp (toLinearEquiv (OrthogonalSum.internalEquiv hI).symm).toLinearMap
    have hker : (⨆ d ∈ S, I d).toSubmodule ≤ LinearMap.ker π := by
      rw [Ideal.toSubmodule_iSup]; refine iSup_le fun d ↦ ?_
      rw [Ideal.toSubmodule_iSup]; refine iSup_le fun hdS y hy ↦ ?_
      exact OrthogonalSum.internalEquiv_symm_apply_of_ne hI (fun h : d = c ↦ hcS (h ▸ hdS)) hy
    have hzero : ∀ x : ↥(I c), x = 0 := fun x ↦ by
      have hπ : π (x : A) = 0 := LinearMap.mem_ker.mp (hker (hc x.property))
      exact (OrthogonalSum.internalEquiv_symm_apply_same hI x.property : π (x : A) =
          x).symm.trans hπ
    rcases ((isSimple_iff R ↥(I c)).mp (hS c)).1 with ⟨x, y, hxy⟩
    exact hxy (by rw [hzero x, zero_mul])
  map_rel_iff' {U₁ U₂} := by
    change {c : C | I c ≤ U₁} ⊆ {c : C | I c ≤ U₂} ↔ U₁ ≤ U₂
    refine ⟨fun h ↦ ?_, fun h c hc ↦ hc.trans h⟩
    rw [← biSup_le_eq_self_of_isInternal I hI hS U₁, ← biSup_le_eq_self_of_isInternal I hI hS U₂]
    exact biSup_mono h

@[simp, grind =] theorem idealOrderIsoSet_apply
    (hI : DirectSum.IsInternal fun c ↦ (I c).toSubmodule) (hS : ∀ c, IsSimple R ↥(I c))
    (U : Ideal R A) : idealOrderIsoSet I hI hS U = {c : C | I c ≤ U} := rfl

@[simp, grind =] theorem idealOrderIsoSet_symm_apply
    (hI : DirectSum.IsInternal fun c ↦ (I c).toSubmodule) (hS : ∀ c, IsSimple R ↥(I c))
    (S : Set C) : (idealOrderIsoSet I hI hS).symm S = ⨆ c ∈ S, I c := rfl

/-- Every internal direct sum of simple two-sided ideals has trivial Jacobson radical. -/
theorem jacobsonRadical_eq_bot_of_isInternal (hI : DirectSum.IsInternal fun c ↦ (I c).toSubmodule)
    (hS : ∀ c, IsSimple R ↥(I c)) : jacobsonRadical R A = ⊥ := by
  let e := idealOrderIsoSet I hI hS; apply e.injective; rw [map_bot]
  refine Set.eq_empty_of_forall_notMem fun c hc ↦ ?_
  have hmax : (e.symm {c}ᶜ).IsMaximal := by
    rw [Ideal.isMaximal_def, ← OrderIso.isCoatom_iff e, e.apply_symm_apply]
    exact isCoatom_set_iff_exists_eq_compl_singleton.mpr ⟨c, rfl⟩
  have hle := e.monotone (jacobsonRadical_le_of_isMaximal hmax)
  rw [e.apply_symm_apply] at hle; exact hle hc rfl

/-- On an internal direct sum of simple two-sided ideals, `hullKernelClosure S = S`. -/
theorem hullKernelClosure_eq_self_of_isInternal
    (hI : DirectSum.IsInternal fun c ↦ (I c).toSubmodule) (hS : ∀ c, IsSimple R ↥(I c))
    (S : Set (MaximalIdeal R A)) : hullKernelClosure S = S := by
  let e := idealOrderIsoSet I hI hS
  refine Set.Subset.antisymm (fun M hM ↦ ?_) (subset_hullKernelClosure S)
  rw [mem_hullKernelClosure_iff] at hM
  obtain ⟨c, hcM⟩ := isCoatom_set_iff_exists_eq_compl_singleton.mp
    ((OrderIso.isCoatom_iff e M.val).mpr M.property)
  have hnot : ¬ ∀ N ∈ S, c ∈ e N.val := fun hall ↦ by
    have hc_mem : c ∈ e M.val := (le_iInf₂ fun N hN ↦ hall N hN).trans hM
    rw [hcM] at hc_mem; exact hc_mem rfl
  push Not at hnot; rcases hnot with ⟨N, hNS, hcN⟩
  obtain ⟨d, hdN⟩ := isCoatom_set_iff_exists_eq_compl_singleton.mp
    ((OrderIso.isCoatom_iff e N.val).mpr N.property)
  have hcd : c = d := by rw [hdN, Set.mem_compl_singleton_iff, not_not] at hcN; exact hcN
  exact (Subtype.ext (e.injective (by rw [hdN, ← hcd, hcM])) : N = M) ▸ hNS

/-- On an internal direct sum of simple two-sided ideals, `MaximalIdeal R A` is discrete. -/
theorem discreteTopology_maximalIdeal_of_isInternal
    (hI : DirectSum.IsInternal fun c ↦ (I c).toSubmodule) (hS : ∀ c, IsSimple R ↥(I c)) :
    DiscreteTopology (MaximalIdeal R A) :=
  discreteTopology_iff_forall_isOpen.mpr fun U ↦
    TopologicalSpace.isOpen_generateFrom_of_mem (hullKernelClosure_eq_self_of_isInternal I hI hS Uᶜ)
end SemisimpleMain

end SemisimpleStructure

/-! ### 5. Concrete benchmark and hypothesis-sharpness witnesses -/

section Witnesses
/-- Boolean-indexed simple coordinate ideals of `ℚ × ℚ`: `ℚ × {0}` and `{0} × ℚ`. -/
@[expose] def ratProdCoordIdeal : Bool → Ideal ℚ (ℚ × ℚ)
  | false => Ideal.ker
      { toFun := Prod.snd, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  | true => Ideal.ker
      { toFun := Prod.fst, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- `ℚ × ℚ` is the internal direct sum of `ratProdCoordIdeal false` and `ratProdCoordIdeal true`. -/
theorem isInternal_ratProdCoordIdeal :
    DirectSum.IsInternal fun b : Bool ↦ (ratProdCoordIdeal b).toSubmodule := by
  rw [DirectSum.isInternal_submodule_iff_isCompl _ Bool.false_ne_true
    (by ext b; cases b <;> simp : (Set.univ : Set Bool) = {false, true})]
  refine IsCompl.of_eq ?_ ?_
  · ext x; simp only [Submodule.mem_inf, Submodule.mem_bot, Ideal.mem_toSubmodule,
      ratProdCoordIdeal, Ideal.mem_ker]
    exact ⟨fun ⟨h2, h1⟩ ↦ Prod.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
  · ext x; simp only [Submodule.mem_top, iff_true, Submodule.mem_sup, Ideal.mem_toSubmodule,
      ratProdCoordIdeal, Ideal.mem_ker]
    exact ⟨(x.1, 0), rfl, (0, x.2), rfl, by ext <;> simp⟩

/-- Each summand `ratProdCoordIdeal b` of `ℚ × ℚ` is a simple `ℚ`-algebra. -/
theorem isSimple_ratProdCoordIdeal (b : Bool) : IsSimple ℚ ↥(ratProdCoordIdeal b) := by
  cases b
  · let e : ℚ ≃ₙₐ[ℚ] ↥(ratProdCoordIdeal false) :=
      { toFun := fun q ↦ ⟨(q, 0), Ideal.mem_ker.mpr rfl⟩, invFun := fun x ↦ x.val.fst
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Subtype.ext (Prod.ext rfl (Ideal.mem_ker.mp x.property).symm)
        map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (mul_zero 0).symm)
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun r _ ↦ Subtype.ext (Prod.ext rfl (mul_zero r).symm) }
    exact (isSimple_congr e).mp isSimple_rat
  · let e : ℚ ≃ₙₐ[ℚ] ↥(ratProdCoordIdeal true) :=
      { toFun := fun q ↦ ⟨(0, q), Ideal.mem_ker.mpr rfl⟩, invFun := fun x ↦ x.val.snd
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Subtype.ext (Prod.ext (Ideal.mem_ker.mp x.property).symm rfl)
        map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_zero 0).symm rfl)
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
        map_smul' := fun r _ ↦ Subtype.ext (Prod.ext (mul_zero r).symm rfl) }
    exact (isSimple_congr e).mp isSimple_rat

/-- Semisimple witness: `MaximalIdeal ℚ (ℚ × ℚ)` is a discrete 2-point space and `ℚ × ℚ` has
trivial Jacobson radical. -/
theorem discreteTopology_and_card_maximalIdeal_ratProd :
    DiscreteTopology (MaximalIdeal ℚ (ℚ × ℚ)) ∧ Nonempty (MaximalIdeal ℚ (ℚ × ℚ) ≃ Bool) ∧
      jacobsonRadical ℚ (ℚ × ℚ) = ⊥ := by
  let e := idealOrderIsoSet ratProdCoordIdeal isInternal_ratProdCoordIdeal
    isSimple_ratProdCoordIdeal
  refine ⟨discreteTopology_maximalIdeal_of_isInternal ratProdCoordIdeal
      isInternal_ratProdCoordIdeal isSimple_ratProdCoordIdeal, ⟨{
        toFun := fun M ↦ by classical exact decide (true ∉ e M.val)
        invFun := fun b ↦ ⟨e.symm {b}ᶜ, by
          rw [Ideal.isMaximal_def, ← OrderIso.isCoatom_iff e, e.apply_symm_apply]
          exact isCoatom_set_iff_exists_eq_compl_singleton.mpr ⟨b, rfl⟩⟩
        left_inv := fun M ↦ by
          obtain ⟨b, hb⟩ := isCoatom_set_iff_exists_eq_compl_singleton.mp
            ((OrderIso.isCoatom_iff e M.val).mpr M.property)
          apply Subtype.ext; apply e.injective; rw [e.apply_symm_apply, hb]; cases b <;> simp [hb]
        right_inv := fun b ↦ by cases b <;> simp [e.apply_symm_apply] }⟩,
    jacobsonRadical_eq_bot_of_isInternal ratProdCoordIdeal
      isInternal_ratProdCoordIdeal isSimple_ratProdCoordIdeal⟩

private def zeroAlgIdeal (p : Submodule ℚ (TwoDimAlgebra.StructMatrix.zero ℚ).Alg) :
    Ideal ℚ (TwoDimAlgebra.StructMatrix.zero ℚ).Alg :=
  have hmul : ∀ u v : (TwoDimAlgebra.StructMatrix.zero ℚ).Alg, u * v = 0 := fun _ _ ↦ by
    ext <;> change 0 * _ + 0 * _ + 0 * _ + 0 * _ = 0 <;> ring
  Ideal.ofMulMem p (fun a x _ ↦ by rw [hmul]; exact p.zero_mem)
    fun x _ a ↦ by rw [hmul]; exact p.zero_mem

private theorem isMaximal_zeroAlgIdeal_of_finrank_eq_one
    (p : Submodule ℚ (TwoDimAlgebra.StructMatrix.zero ℚ).Alg) (hp1 : Module.finrank ℚ p = 1) :
    (zeroAlgIdeal p).IsMaximal := by
  let Z := TwoDimAlgebra.StructMatrix.zero ℚ
  have : Module.Finite ℚ Z.Alg := Module.Finite.of_basis Z.stdBasis
  rw [Ideal.isMaximal_iff]; refine ⟨fun htop ↦ ?_, fun J hJ ↦ ?_⟩
  · have hp : p = ⊤ := congrArg Ideal.toSubmodule htop
    rw [hp, finrank_top, Z.finrank_alg] at hp1; omega
  · apply Ideal.toSubmodule_injective; rw [Ideal.toSubmodule_top]
    have hlt := Submodule.finrank_lt_finrank_of_lt (show p < J.toSubmodule from hJ)
    have hle : Module.finrank ℚ J.toSubmodule ≤ 2 :=
      Z.finrank_alg ▸ Submodule.finrank_le J.toSubmodule
    exact Submodule.eq_top_of_finrank_eq (by rw [Z.finrank_alg]; omega)

/-- Sharpness witness for `hullKernelClosure_union`: on the non-perfect 2D zero-multiplication
algebra over `ℚ`, `hullKernelClosure` fails to distribute over binary unions. -/
theorem exists_hullKernelClosure_union_ne :
    ∃ S₁ S₂ : Set (MaximalIdeal ℚ (TwoDimAlgebra.StructMatrix.zero ℚ).Alg),
      hullKernelClosure (S₁ ∪ S₂) ≠ hullKernelClosure S₁ ∪ hullKernelClosure S₂ := by
  let Z := TwoDimAlgebra.StructMatrix.zero ℚ
  let mk1 (p : Submodule ℚ Z.Alg) (hp : Module.finrank ℚ p = 1) : MaximalIdeal ℚ Z.Alg :=
    ⟨zeroAlgIdeal p, isMaximal_zeroAlgIdeal_of_finrank_eq_one p hp⟩
  let M₀ := mk1 Z.spanE2 Z.finrank_spanE2; let M₁ := mk1 (Z.spanVec 0) (Z.finrank_spanVec 0)
  let M₂ := mk1 (Z.spanVec 1) (Z.finrank_spanVec 1)
  refine ⟨{M₀}, {M₁}, fun hEq ↦ ?_⟩
  have hmemU : M₂ ∈ hullKernelClosure ({M₀} ∪ {M₁}) := by
    rw [mem_hullKernelClosure_iff, iInf_union, iInf_singleton, iInf_singleton]; intro u ⟨hu₀, hu₁⟩
    have hf : u.fst = 0 := (Z.mem_spanE2_iff u).mp hu₀
    have hs : u.snd = 0 := by simpa using (Z.mem_spanVec_iff 0 u).mp hu₁
    rw [show u = 0 by ext <;> assumption]; exact M₂.val.zero_mem
  rcases (hEq ▸ hmemU : M₂ ∈ hullKernelClosure {M₀} ∪ hullKernelClosure {M₁}) with h₀ | h₁
  · rw [mem_hullKernelClosure_iff, iInf_singleton] at h₀
    have he₂ : Z.e₂ ∈ Z.spanVec 1 := h₀ (show Z.e₂ ∈ Z.spanE2 by simp); simp at he₂
  · rw [mem_hullKernelClosure_iff, iInf_singleton] at h₁
    have he₁ : Z.e₁ ∈ Z.spanVec 1 := h₁ (show Z.e₁ ∈ Z.spanVec 0 by simp); simp at he₁
end Witnesses

end NonAssocAlgebra
