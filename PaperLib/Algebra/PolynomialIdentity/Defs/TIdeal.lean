module

public import PaperLib.Algebra.PolynomialIdentity.Defs.Variety
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Verbal $T$-Ideals, Quotient Reciprocity, and Relatively Free Algebras

This module develops verbal $T$-ideals of associative algebras, endomorphism-invariant $T$-ideals
of `FreeAlgebra R X`, quotient reciprocity, and relatively free algebras `Algebra.RelFreeAlgebra`:

1. **Verbal ideals and $T$-ideals (`Algebra.tIdeal`, `FreeAlgebra.IsTIdeal`)**: the two-sided
   verbal ideal `Algebra.tIdeal R X A` of all identities satisfied by `A`, endomorphism invariance
   `FreeAlgebra.IsTIdeal`, complete-lattice `sInf`/`iInf` closure, and separating witnesses
   (`Algebra.tIdeal_freeAlgebra_self`, `FreeAlgebra.not_isTIdeal_span_ι_fin_two`).
2. **Quotient reciprocity (`Algebra.isTIdeal_iff_tIdeal_quotient_eq`)**: Galois reciprocity
   characterizing $T$-ideals by `tIdeal R X (FreeAlgebra R X ⧸ I.asIdeal) = I`.
3. **Relatively free algebras (`Algebra.RelFreeAlgebra`)**: quotient projection `mkAlgHom`,
   generators `ι`, universal lifting equivalence `liftEquiv`, injective residual evaluation
   `residualAlgHom` into `(X → A) → A`, and inheritance of `SatisfiesPoly` and `IsPI`.

## Main declarations

- `Algebra.tIdeal`, `Algebra.mem_tIdeal_iff`, `Algebra.tIdeal_freeAlgebra_self`.
- `FreeAlgebra.IsTIdeal`, `FreeAlgebra.IsTIdeal.sInf`, `FreeAlgebra.IsTIdeal.iInf`,
  `FreeAlgebra.not_isTIdeal_span_ι_fin_two`.
- `Algebra.isTIdeal_tIdeal`, `Algebra.tIdeal_quotient_le`,
  `Algebra.tIdeal_quotient_eq_self_of_isTIdeal`, `Algebra.isTIdeal_iff_tIdeal_quotient_eq`.
- `Algebra.RelFreeAlgebra`, `Algebra.RelFreeAlgebra.mkAlgHom`, `Algebra.RelFreeAlgebra.ι`,
  `Algebra.RelFreeAlgebra.tIdeal_relFreeAlgebra_eq`, `Algebra.RelFreeAlgebra.lift`,
  `Algebra.RelFreeAlgebra.liftEquiv`, `Algebra.RelFreeAlgebra.residualAlgHom`,
  `Algebra.RelFreeAlgebra.residualAlgHom_injective`,
  `Algebra.RelFreeAlgebra.satisfiesPoly_of_satisfiesPoly`, `Algebra.RelFreeAlgebra.instIsPI`.
-/

@[expose] public section

/-! ### Verbal $T$-ideals and relatively free algebras -/

namespace Algebra

/-- The **verbal $T$-ideal** `Algebra.tIdeal R X A : TwoSidedIdeal (FreeAlgebra R X)` of all
polynomial identities in variables `X` satisfied by an `R`-algebra `A`. -/
def tIdeal (R X A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    TwoSidedIdeal (FreeAlgebra R X) :=
  TwoSidedIdeal.mk'
    {f : FreeAlgebra R X | SatisfiesPoly R A f}
    satisfiesPoly_zero
    (fun hf hg ↦ hf.add hg)
    (fun hf ↦ hf.neg)
    (fun hf ↦ hf.mul_left _)
    (fun hf ↦ hf.mul_right _)

section TIdealBasic

variable {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Set-level characterization of `Algebra.tIdeal R X A` as the set of polynomials satisfied by
`A`. -/
theorem tIdeal_def :
    (tIdeal R X A : Set (FreeAlgebra R X)) = {f : FreeAlgebra R X | SatisfiesPoly R A f} :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership in `Algebra.tIdeal R X A` is equivalent to `Algebra.SatisfiesPoly R A f`. -/
@[simp, grind =]
theorem mem_tIdeal_iff {f : FreeAlgebra R X} :
    f ∈ tIdeal R X A ↔ SatisfiesPoly R A f := by simp [tIdeal]

/-- Membership in `(Algebra.tIdeal R X A).asIdeal` is equivalent to `SatisfiesPoly R A f`. -/
theorem mem_asIdeal_tIdeal_iff {f : FreeAlgebra R X} :
    f ∈ (tIdeal R X A).asIdeal ↔ SatisfiesPoly R A f := by simp

end TIdealBasic

/-- The verbal $T$-ideal of the free algebra `FreeAlgebra R X` in variables `X` is `⊥`. -/
@[simp]
theorem tIdeal_freeAlgebra_self (R X : Type*) [CommRing R] :
    tIdeal R X (FreeAlgebra R X) = ⊥ := by
  ext f
  simp only [mem_tIdeal_iff, TwoSidedIdeal.mem_bot]
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf ▸ satisfiesPoly_zero⟩
  have hid : FreeAlgebra.lift R (FreeAlgebra.ι R) f = f := by
    change (FreeAlgebra.lift R (AlgHom.id R (FreeAlgebra R X) ∘ FreeAlgebra.ι R)) f = f
    rw [FreeAlgebra.lift_comp_ι]; rfl
  exact hid.symm.trans (hf (FreeAlgebra.ι R))

end Algebra

namespace FreeAlgebra

section IsTIdeal

variable {R X : Type*} [CommRing R]

/-- A two-sided ideal `I : TwoSidedIdeal (FreeAlgebra R X)` is a **$T$-ideal** (verbal ideal) if it
is invariant under every `R`-algebra endomorphism `φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R X`. -/
def IsTIdeal (I : TwoSidedIdeal (FreeAlgebra R X)) : Prop :=
  ∀ φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R X, ∀ f ∈ I, φ f ∈ I

/-- Definitional equality expanding `FreeAlgebra.IsTIdeal`. -/
theorem isTIdeal_def (I : TwoSidedIdeal (FreeAlgebra R X)) :
    IsTIdeal I = ∀ φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R X, ∀ f ∈ I, φ f ∈ I := rfl

/-- Characterization of `FreeAlgebra.IsTIdeal I` as invariance under all `R`-algebra endomorphisms
of `FreeAlgebra R X`. -/
@[grind =]
theorem isTIdeal_iff {I : TwoSidedIdeal (FreeAlgebra R X)} :
    IsTIdeal I ↔ ∀ φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R X, ∀ f ∈ I, φ f ∈ I := Iff.rfl

/-- The zero two-sided ideal `⊥` of `FreeAlgebra R X` is a $T$-ideal. -/
@[simp]
theorem isTIdeal_bot : IsTIdeal (⊥ : TwoSidedIdeal (FreeAlgebra R X)) := by
  intro φ f hf; rw [TwoSidedIdeal.mem_bot] at hf ⊢; rw [hf, map_zero]

/-- The full two-sided ideal `⊤` of `FreeAlgebra R X` is a $T$-ideal. -/
@[simp]
theorem isTIdeal_top : IsTIdeal (⊤ : TwoSidedIdeal (FreeAlgebra R X)) := by
  intro _ _ _; simp

/-- Arbitrary intersections `sInf S` of $T$-ideals are $T$-ideals. -/
theorem IsTIdeal.sInf {S : Set (TwoSidedIdeal (FreeAlgebra R X))}
    (hS : ∀ I ∈ S, IsTIdeal I) : IsTIdeal (sInf S) := by
  intro φ f hf; rw [TwoSidedIdeal.mem_sInf] at hf ⊢; exact fun I hI ↦ hS I hI φ f (hf I hI)

/-- Indexed intersections `⨅ i, I i` of $T$-ideals are $T$-ideals. -/
theorem IsTIdeal.iInf {ι : Type*} {I : ι → TwoSidedIdeal (FreeAlgebra R X)}
    (hI : ∀ i, IsTIdeal (I i)) : IsTIdeal (⨅ i, I i) := by
  intro φ f hf; rw [TwoSidedIdeal.mem_iInf] at hf ⊢; exact fun i ↦ hI i φ f (hf i)

end IsTIdeal

/-- Non-$T$-ideal witness: the two-sided ideal of `FreeAlgebra ℤ (Fin 2)` generated by `X_0` is not
invariant under swapping `X_0` and `X_1`, hence is not a $T$-ideal. -/
theorem not_isTIdeal_span_ι_fin_two :
    ¬ IsTIdeal (TwoSidedIdeal.span {FreeAlgebra.ι ℤ (0 : Fin 2)}) := by
  intro hT
  let I : TwoSidedIdeal (FreeAlgebra ℤ (Fin 2)) :=
    TwoSidedIdeal.span {FreeAlgebra.ι ℤ (0 : Fin 2)}
  let swap : FreeAlgebra ℤ (Fin 2) →ₐ[ℤ] FreeAlgebra ℤ (Fin 2) := FreeAlgebra.rename ![1, 0]
  have h0_mem : FreeAlgebra.ι ℤ (0 : Fin 2) ∈ I :=
    TwoSidedIdeal.subset_span (Set.mem_singleton _)
  have hswap0 : swap (FreeAlgebra.ι ℤ (0 : Fin 2)) = FreeAlgebra.ι ℤ 1 := by simp [swap]
  have h1_mem : FreeAlgebra.ι ℤ (1 : Fin 2) ∈ I := hswap0 ▸ hT swap (FreeAlgebra.ι ℤ 0) h0_mem
  let ev : FreeAlgebra ℤ (Fin 2) →+* ℤ := (FreeAlgebra.lift ℤ ![0, 1]).toRingHom
  have hle : I ≤ TwoSidedIdeal.ker ev := by
    rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    simp [ev]
  have h1_ker : ev (FreeAlgebra.ι ℤ 1) = 0 := (TwoSidedIdeal.mem_ker ev).mp (hle h1_mem)
  simp [ev] at h1_ker

end FreeAlgebra

namespace Algebra

section QuotientReciprocity

variable {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Every verbal ideal `Algebra.tIdeal R X A` is a $T$-ideal. -/
theorem isTIdeal_tIdeal : FreeAlgebra.IsTIdeal (tIdeal R X A) :=
  fun φ _ hf ↦ mem_tIdeal_iff.mpr ((mem_tIdeal_iff.mp hf).comp_algHom φ)

/-- For any two-sided ideal `I` of `FreeAlgebra R X`, the verbal $T$-ideal of the quotient algebra
`FreeAlgebra R X ⧸ I.asIdeal` is contained in `I`. -/
theorem tIdeal_quotient_le (I : TwoSidedIdeal (FreeAlgebra R X)) :
    tIdeal R X (FreeAlgebra R X ⧸ I.asIdeal) ≤ I := by
  intro f hf
  rw [mem_tIdeal_iff] at hf
  let mk : FreeAlgebra R X →ₐ[R] FreeAlgebra R X ⧸ I.asIdeal := Ideal.Quotient.mkₐ R I.asIdeal
  have hmk : FreeAlgebra.lift R (mk ∘ FreeAlgebra.ι R) = mk := FreeAlgebra.lift_comp_ι mk
  have hzero : mk f = 0 := hmk ▸ hf (mk ∘ FreeAlgebra.ι R)
  exact TwoSidedIdeal.mem_asIdeal.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hzero)

/-- If `I` is a $T$-ideal of `FreeAlgebra R X`, the verbal $T$-ideal of the quotient algebra
`FreeAlgebra R X ⧸ I.asIdeal` equals `I`. -/
theorem tIdeal_quotient_eq_self_of_isTIdeal {I : TwoSidedIdeal (FreeAlgebra R X)}
    (hI : FreeAlgebra.IsTIdeal I) :
    tIdeal R X (FreeAlgebra R X ⧸ I.asIdeal) = I := by
  refine le_antisymm (tIdeal_quotient_le I) fun f hf ↦ ?_
  rw [mem_tIdeal_iff]
  intro v
  choose u hu using fun x ↦ Ideal.Quotient.mk_surjective (v x)
  let mk : FreeAlgebra R X →ₐ[R] FreeAlgebra R X ⧸ I.asIdeal := Ideal.Quotient.mkₐ R I.asIdeal
  have hcomp : mk.comp (FreeAlgebra.lift R u) = FreeAlgebra.lift R v := by
    ext x; simpa [mk] using hu x
  rw [← hcomp, AlgHom.comp_apply]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr
    (TwoSidedIdeal.mem_asIdeal.mpr (hI (FreeAlgebra.lift R u) f hf))

/-- Galois reciprocity between $T$-ideals and quotient algebras: `I` is a $T$-ideal if and only if
`tIdeal R X (FreeAlgebra R X ⧸ I.asIdeal) = I`. -/
theorem isTIdeal_iff_tIdeal_quotient_eq {I : TwoSidedIdeal (FreeAlgebra R X)} :
    FreeAlgebra.IsTIdeal I ↔ tIdeal R X (FreeAlgebra R X ⧸ I.asIdeal) = I :=
  ⟨tIdeal_quotient_eq_self_of_isTIdeal, fun h ↦ h ▸ isTIdeal_tIdeal⟩

end QuotientReciprocity

/-- The **relatively free algebra**
`Algebra.RelFreeAlgebra R X A := FreeAlgebra R X ⧸ (tIdeal R X A).asIdeal`
in generator set `X` for the variety generated by `A`. -/
abbrev RelFreeAlgebra (R X A : Type*) [CommRing R] [Ring A] [Algebra R A] :=
  FreeAlgebra R X ⧸ (tIdeal R X A).asIdeal

namespace RelFreeAlgebra

/-- The canonical quotient `R`-algebra homomorphism `FreeAlgebra R X →ₐ[R] RelFreeAlgebra R X A`. -/
def mkAlgHom (R X A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    FreeAlgebra R X →ₐ[R] RelFreeAlgebra R X A :=
  Ideal.Quotient.mkₐ R (tIdeal R X A).asIdeal

/-- The canonical generator map `X → RelFreeAlgebra R X A`. -/
def ι (R : Type*) {X : Type*} (A : Type*) [CommRing R] [Ring A] [Algebra R A] (x : X) :
    RelFreeAlgebra R X A :=
  mkAlgHom R X A (FreeAlgebra.ι R x)

section UniversalProperty

variable {R X A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Definitional characterization of `RelFreeAlgebra.mkAlgHom` via `Ideal.Quotient.mkₐ`. -/
theorem mkAlgHom_def :
    mkAlgHom R X A = Ideal.Quotient.mkₐ R (tIdeal R X A).asIdeal := rfl

/-- The quotient map `RelFreeAlgebra.mkAlgHom R X A` is surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom R X A) :=
  Ideal.Quotient.mk_surjective

/-- Definitional characterization of `RelFreeAlgebra.ι` via `RelFreeAlgebra.mkAlgHom` and
`FreeAlgebra.ι`. -/
theorem ι_def (x : X) :
    ι R A x = mkAlgHom R X A (FreeAlgebra.ι R x) := rfl

/-- The quotient map `RelFreeAlgebra.mkAlgHom` sends `FreeAlgebra.ι R x` to
`RelFreeAlgebra.ι R A x`. -/
@[simp, grind =]
theorem mkAlgHom_ι (x : X) :
    mkAlgHom R X A (FreeAlgebra.ι R x) = ι R A x := rfl

/-- A polynomial `f : FreeAlgebra R X` vanishes in `RelFreeAlgebra R X A` if and only if `A`
satisfies `f`. -/
@[simp, grind =]
theorem mkAlgHom_eq_zero_iff {f : FreeAlgebra R X} :
    mkAlgHom R X A f = 0 ↔ SatisfiesPoly R A f := by
  rw [mkAlgHom, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, mem_asIdeal_tIdeal_iff]

/-- Two `R`-algebra morphisms out of `RelFreeAlgebra R X A` agree if and only if they agree on all
relative generators `RelFreeAlgebra.ι R A x`. -/
@[ext high]
theorem hom_ext {C : Type*} [Semiring C] [Algebra R C]
    {φ ψ : RelFreeAlgebra R X A →ₐ[R] C}
    (h : ∀ x : X, φ (ι R A x) = ψ (ι R A x)) : φ = ψ := by
  have hcomp : φ.comp (mkAlgHom R X A) = ψ.comp (mkAlgHom R X A) := by ext x; exact h x
  ext z
  obtain ⟨f, rfl⟩ := mkAlgHom_surjective (R := R) (X := X) (A := A) z
  exact DFunLike.congr_fun hcomp f

/-- The verbal $T$-ideal of `RelFreeAlgebra R X A` in variables `X` equals `tIdeal R X A`. -/
@[simp]
theorem tIdeal_relFreeAlgebra_eq : tIdeal R X (RelFreeAlgebra R X A) = tIdeal R X A :=
  tIdeal_quotient_eq_self_of_isTIdeal (isTIdeal_tIdeal (R := R) (X := X) (A := A))

/-- Universal mapping property of `RelFreeAlgebra R X A`: if `tIdeal R X A ≤ tIdeal R X B`, every
set map `v : X → B` lifts uniquely to an `R`-algebra homomorphism `RelFreeAlgebra R X A →ₐ[R] B`. -/
def lift (h : tIdeal R X A ≤ tIdeal R X B) (v : X → B) :
    RelFreeAlgebra R X A →ₐ[R] B :=
  Ideal.Quotient.liftₐ (tIdeal R X A).asIdeal (FreeAlgebra.lift R v) fun _ hf ↦
    (mem_tIdeal_iff.mp (h (TwoSidedIdeal.mem_asIdeal.mp hf))) v

/-- Definitional characterization of `RelFreeAlgebra.lift` via `Ideal.Quotient.liftₐ`. -/
theorem lift_def (h : tIdeal R X A ≤ tIdeal R X B) (v : X → B) :
    lift h v =
      Ideal.Quotient.liftₐ (tIdeal R X A).asIdeal (FreeAlgebra.lift R v) (fun _ hf ↦
        (mem_tIdeal_iff.mp (h (TwoSidedIdeal.mem_asIdeal.mp hf))) v) := rfl

/-- Evaluating `RelFreeAlgebra.lift h v` on `mkAlgHom R X A f` equals `FreeAlgebra.lift R v f`. -/
@[simp, grind =]
theorem lift_mkAlgHom (h : tIdeal R X A ≤ tIdeal R X B) (v : X → B) (f : FreeAlgebra R X) :
    lift h v (mkAlgHom R X A f) = FreeAlgebra.lift R v f := rfl

/-- `RelFreeAlgebra.lift h v` sends generator `RelFreeAlgebra.ι R A x` to `v x`. -/
@[simp, grind =]
theorem lift_ι_apply (h : tIdeal R X A ≤ tIdeal R X B) (v : X → B) (x : X) :
    lift h v (ι R A x) = v x := by
  rw [← mkAlgHom_ι, lift_mkAlgHom, FreeAlgebra.lift_ι_apply]

/-- Lifting the restriction `φ ∘ RelFreeAlgebra.ι R A` of an `R`-algebra homomorphism `φ` recovers
`φ`. -/
@[simp]
theorem lift_comp_ι (h : tIdeal R X A ≤ tIdeal R X B) (φ : RelFreeAlgebra R X A →ₐ[R] B) :
    lift h (φ ∘ ι R A) = φ := by ext x; simp

/-- Bundled universal equivalence `(X → B) ≃ (RelFreeAlgebra R X A →ₐ[R] B)` when `B` satisfies all
polynomial identities of `A` in variables `X` (`tIdeal R X A ≤ tIdeal R X B`). -/
def liftEquiv (h : tIdeal R X A ≤ tIdeal R X B) :
    (X → B) ≃ (RelFreeAlgebra R X A →ₐ[R] B) where
  toFun := lift h
  invFun φ := φ ∘ ι R A
  left_inv v := by ext x; simp
  right_inv φ := lift_comp_ι h φ

/-- Forward application of `RelFreeAlgebra.liftEquiv` equals `RelFreeAlgebra.lift`. -/
@[simp]
theorem liftEquiv_apply (h : tIdeal R X A ≤ tIdeal R X B) (v : X → B) :
    liftEquiv h v = lift h v := rfl

/-- Inverse application of `RelFreeAlgebra.liftEquiv` restricts an `R`-algebra homomorphism along
`RelFreeAlgebra.ι`. -/
@[simp]
theorem liftEquiv_symm_apply (h : tIdeal R X A ≤ tIdeal R X B)
    (φ : RelFreeAlgebra R X A →ₐ[R] B) :
    (liftEquiv h).symm φ = φ ∘ ι R A := rfl

end UniversalProperty

/-- The canonical residual evaluation `R`-algebra homomorphism
`RelFreeAlgebra R X A →ₐ[R] ((X → A) → A)` sending the class of `f` to `fun v ↦ lift R v f`. -/
def residualAlgHom (R X A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    RelFreeAlgebra R X A →ₐ[R] ((X → A) → A) :=
  lift
    (fun _ hf ↦ mem_tIdeal_iff.mpr (satisfiesPoly_pi_iff.mpr fun _ ↦ mem_tIdeal_iff.mp hf))
    (fun x v ↦ v x)

section Residual

variable {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Definitional characterization of `RelFreeAlgebra.residualAlgHom` via `RelFreeAlgebra.lift`. -/
theorem residualAlgHom_def :
    residualAlgHom R X A =
      lift
        (fun _ hf ↦ mem_tIdeal_iff.mpr (satisfiesPoly_pi_iff.mpr fun _ ↦ mem_tIdeal_iff.mp hf))
        (fun x v ↦ v x) := rfl

/-- Evaluating `RelFreeAlgebra.residualAlgHom` on `mkAlgHom R X A f` at valuation `v` yields
`FreeAlgebra.lift R v f`. -/
@[simp, grind =]
theorem residualAlgHom_mkAlgHom_apply (f : FreeAlgebra R X) (v : X → A) :
    residualAlgHom R X A (mkAlgHom R X A f) v = FreeAlgebra.lift R v f := by
  have hproj :
      (Pi.evalAlgHom R (fun _ : X → A ↦ A) v).comp
        ((residualAlgHom R X A).comp (mkAlgHom R X A)) =
      FreeAlgebra.lift R v := by ext x; simp [residualAlgHom]
  exact DFunLike.congr_fun hproj f

/-- Evaluating `RelFreeAlgebra.residualAlgHom` on generator `RelFreeAlgebra.ι R A x` at valuation
`v` yields `v x`. -/
@[simp, grind =]
theorem residualAlgHom_ι_apply (x : X) (v : X → A) :
    residualAlgHom R X A (ι R A x) v = v x := by
  rw [← mkAlgHom_ι, residualAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `RelFreeAlgebra R X A` embeds residually into the product algebra `(X → A) → A` of polynomial
functions on `A`. -/
theorem residualAlgHom_injective : Function.Injective (residualAlgHom R X A) := by
  intro z₁ z₂ hz
  rw [← sub_eq_zero]
  obtain ⟨f, hf⟩ := mkAlgHom_surjective (R := R) (X := X) (A := A) (z₁ - z₂)
  rw [← hf, mkAlgHom_eq_zero_iff]
  intro v
  have hsub : residualAlgHom R X A (mkAlgHom R X A f) = 0 := by
    rw [hf, map_sub, hz, sub_self]
  simpa using congrFun hsub v

/-- Every polynomial identity of `A` on **any** alphabet `Y` is also satisfied by every relatively
free algebra `RelFreeAlgebra R X A`, since `RelFreeAlgebra R X A` embeds into `(X → A) → A`. -/
theorem satisfiesPoly_of_satisfiesPoly {Y : Type*} {f : FreeAlgebra R Y}
    (hf : SatisfiesPoly R A f) :
    SatisfiesPoly R (RelFreeAlgebra R X A) f :=
  (satisfiesPoly_pi_iff.mpr fun _ : X → A ↦ hf).of_injective
    (residualAlgHom R X A) residualAlgHom_injective

/-- If `A` is a `PI`-algebra, every relatively free algebra `RelFreeAlgebra R X A` is a
`PI`-algebra. -/
instance instIsPI [IsPI R A] : IsPI R (RelFreeAlgebra R X A) := by
  obtain ⟨f, hunit, hsat⟩ := IsPI.exists_satisfiesPoly (R := R) (A := A)
  exact ⟨⟨f, hunit, satisfiesPoly_of_satisfiesPoly hsat⟩⟩

end Residual

end RelFreeAlgebra

end Algebra
