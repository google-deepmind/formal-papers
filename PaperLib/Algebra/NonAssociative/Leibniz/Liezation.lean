module

public import PaperLib.Algebra.NonAssociative.Leibniz.Biderivation
public import PaperLib.Algebra.NonAssociative.Leibniz.RightIdeal
public import Mathlib.Algebra.Lie.Derivation.Basic

/-!
# Universal Lie-zation, Kernel Ideals, Derivations, and Lie-zation Modules

This module builds on `leibnizKernel R A` (from `Biderivation`) to construct the two-sided
Leibniz kernel ideal `leibnizKernelIdeal R A`, the universal Lie-zation quotient `Liezation R A`
with its universal mapping property for morphisms into Lie algebras, Lie structures on quotients
and disjoint subalgebras, induced Lie derivations on `Liezation R A`, and the canonical left Lie
module action of `Liezation R A` on `A` via `AsLiezationModule R A`, proved under standard Lean
axioms.

## Main declarations

- `RightLeibnizAlgebra.bracketBil`, `RightLeibnizAlgebra.leibnizKernelIdeal`,
  `RightLeibnizAlgebra.lie_mem_leibnizKernel_of_mem_left`,
  `RightLeibnizAlgebra.derivation_map_mem_leibnizKernel`,
  `RightLeibnizAlgebra.IsLocalDerivation.map_mem_leibnizKernel`,
  `RightLeibnizAlgebra.leibnizKernel_eq_bot_of_lieAlgebra`: bilinear bracket, the two-sided
  Leibniz kernel ideal, and invariance under global and local derivations.
- `RightLeibnizAlgebra.Liezation`, `RightLeibnizAlgebra.instLieRingLiezation`,
  `RightLeibnizAlgebra.instLieAlgebraLiezation`, `RightLeibnizAlgebra.mkLiezation`,
  `RightLeibnizAlgebra.liftLiezation`, `RightLeibnizAlgebra.liezationHomEquiv`: universal
  Lie-zation quotient and adjunction with Lie algebras.
- `RightLeibnizIdeal.Quotient.toLieRingOfQuotient`,
  `RightLeibnizIdeal.Quotient.toLieAlgebraOfQuotient`,
  `RightLeibnizSubalgebra.lie_self_eq_zero_of_disjoint`,
  `RightLeibnizSubalgebra.toLieRingOfDisjoint`,
  `RightLeibnizSubalgebra.toLieAlgebraOfDisjoint`: Lie structures on quotients containing the
  Leibniz kernel and subalgebras disjoint from it.
- `RightLeibnizDerivation.toLiezation`, `RightLeibnizAlgebra.AsLiezationModule`,
  `RightLeibnizAlgebra.AsLiezationModule.leibnizKernelLieSubmodule`: induced Lie derivations on
  the Lie-zation and the left `Liezation R A`-module structure on `A` via `g • x = -⁅x, g̃⁆`.

## References

* Ivan Kaygorodov, Karimbergen Kudaybergenov, Inomjon Yuldashev, *Local derivations of
  semisimple Leibniz algebras*, arXiv:2202.00305 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

universe u v w

/-! ### Leibniz kernel ideal and universal Lie-zation -/

namespace RightLeibnizAlgebra

section KernelAndLiezation

variable (R : Type u) (A : Type v) [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- The bracket of a right Leibniz algebra bundled as an `R`-bilinear map `A →ₗ[R] A →ₗ[R] A`. -/
def bracketBil : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) RightLeibnizRing.add_lie RightLeibnizAlgebra.smul_lie
    RightLeibnizRing.lie_add RightLeibnizAlgebra.lie_smul

@[simp] theorem bracketBil_apply (x y : A) : bracketBil R A x y = ⁅x, y⁆ := rfl

variable {R A}

/-- The Leibniz kernel is stable under right multiplication by `A`, hence is a two-sided ideal of
`A`. -/
theorem lie_mem_leibnizKernel_of_mem_left {u : A} (hu : u ∈ leibnizKernel R A) (z : A) :
    ⁅u, z⁆ ∈ leibnizKernel R A :=
  lie_mem_leibnizKernel_right hu z

/-- Every global derivation of a right Leibniz algebra preserves the Leibniz kernel. -/
theorem derivation_map_mem_leibnizKernel (D : RightLeibnizDerivation R A) {u : A}
    (hu : u ∈ leibnizKernel R A) : D u ∈ leibnizKernel R A := by
  induction hu using Submodule.span_induction with
  | mem _ ha =>
    rcases ha with ⟨x, rfl⟩
    rw [RightLeibnizDerivation.map_lie]
    exact lie_add_swap_mem_leibnizKernel (D x) x
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- Every local derivation of a right Leibniz algebra preserves the Leibniz kernel. -/
theorem IsLocalDerivation.map_mem_leibnizKernel {Δ : A →ₗ[R] A}
    (hΔ : IsLocalDerivation R A Δ) {u : A} (hu : u ∈ leibnizKernel R A) :
    Δ u ∈ leibnizKernel R A := by
  obtain ⟨D, hD⟩ := hΔ u
  rw [hD]
  exact derivation_map_mem_leibnizKernel D hu

variable (R) in
/-- The Leibniz kernel of any Lie algebra vanishes. -/
@[simp] theorem leibnizKernel_eq_bot_of_lieAlgebra (H : Type*) [LieRing H] [LieAlgebra R H] :
    leibnizKernel R H = ⊥ :=
  leibnizKernel_eq_bot_iff.mpr lie_self

variable (R A)

/-- The Leibniz kernel `leibnizKernel R A` bundled as a two-sided `RightLeibnizIdeal R A`. -/
def leibnizKernelIdeal : RightLeibnizIdeal R A where
  toSubmodule := leibnizKernel R A
  lie_mem_left' {x y} hx := lie_mem_leibnizKernel_of_mem_left hx y
  lie_mem_right' {x y} hy := by
    rw [lie_eq_zero_of_mem_leibnizKernel hy x]; exact Submodule.zero_mem _

@[simp] theorem leibnizKernelIdeal_toSubmodule :
    (leibnizKernelIdeal R A).toSubmodule = leibnizKernel R A := rfl

@[simp] theorem mem_leibnizKernelIdeal {x : A} :
    x ∈ leibnizKernelIdeal R A ↔ x ∈ leibnizKernel R A := Iff.rfl

/-- The universal Lie-zation quotient `A ⧸ leibnizKernel R A` of a right Leibniz `R`-algebra
`A`. -/
abbrev Liezation : Type v := A ⧸ leibnizKernel R A

/-- Induced `R`-bilinear bracket on `Liezation R A`. -/
def liezationBracketBil : Liezation R A →ₗ[R] Liezation R A →ₗ[R] Liezation R A :=
  Submodule.liftQ (leibnizKernel R A)
    { toFun := fun x ↦
        Submodule.liftQ (leibnizKernel R A)
          ((Submodule.mkQ (leibnizKernel R A)).comp (bracketBil R A x))
          (fun _ hu ↦ by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero, bracketBil_apply,
              lie_eq_zero_of_mem_leibnizKernel hu x]
            exact Submodule.zero_mem _)
      map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp }
    (fun _ hu ↦ by
      rw [LinearMap.mem_ker]
      exact Submodule.linearMap_qext _ <| LinearMap.ext fun z ↦ by
        simp [lie_mem_leibnizKernel_of_mem_left hu z])

/-- Bracket operation on `Liezation R A`. -/
instance instBracketLiezation : Bracket (Liezation R A) (Liezation R A) where
  bracket x y := liezationBracketBil R A x y

@[simp] theorem mk_liezation_bracket (x y : A) :
    (Submodule.Quotient.mk ⁅x, y⁆ : Liezation R A) =
      ⁅(Submodule.Quotient.mk x : Liezation R A), Submodule.Quotient.mk y⁆ := rfl

/-- `LieRing` instance on the universal Lie-zation `Liezation R A`. -/
instance instLieRingLiezation : LieRing (Liezation R A) where
  toAddCommGroup := inferInstanceAs (AddCommGroup (A ⧸ leibnizKernel R A))
  add_lie x y z := LinearMap.map_add₂ (liezationBracketBil R A) x y z
  lie_add x y z := map_add (liezationBracketBil R A x) y z
  lie_self x := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    rw [← mk_liezation_bracket, Submodule.Quotient.mk_eq_zero]
    exact lie_self_mem_leibnizKernel a
  leibniz_lie x y z := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    induction z using Submodule.Quotient.induction_on with | _ c =>
    let q : A → Liezation R A := Submodule.Quotient.mk
    have hswap : ⁅⁅q a, q c⁆, q b⁆ = -⁅q b, ⁅q a, q c⁆⁆ := by
      apply eq_neg_of_add_eq_zero_left
      simp only [q, ← mk_liezation_bracket,
        ← Submodule.Quotient.mk_add (R := R) (p := leibnizKernel R A),
        Submodule.Quotient.mk_eq_zero]
      exact lie_add_swap_mem_leibnizKernel ⁅a, c⁆ b
    have hleib : ⁅q a, ⁅q b, q c⁆⁆ = ⁅⁅q a, q b⁆, q c⁆ - ⁅⁅q a, q c⁆, q b⁆ := by
      simp only [q, ← mk_liezation_bracket,
        ← Submodule.Quotient.mk_sub (R := R) (p := leibnizKernel R A)]
      exact congrArg Submodule.Quotient.mk (RightLeibnizRing.lie_leibniz a b c)
    change ⁅q a, ⁅q b, q c⁆⁆ = ⁅⁅q a, q b⁆, q c⁆ + ⁅q b, ⁅q a, q c⁆⁆
    rw [hleib, hswap, sub_neg_eq_add]

/-- `LieAlgebra R` instance on the universal Lie-zation `Liezation R A`. -/
instance instLieAlgebraLiezation : LieAlgebra R (Liezation R A) where
  toModule := inferInstanceAs (Module R (A ⧸ leibnizKernel R A))
  lie_smul r x y := map_smul (liezationBracketBil R A x) r y

/-- The canonical quotient homomorphism `A → Liezation R A` of right Leibniz `R`-algebras. -/
def mkLiezation : RightLeibnizHom R A (Liezation R A) where
  toLinearMap := Submodule.mkQ (leibnizKernel R A)
  map_lie' _ _ := rfl

/-- The underlying `R`-linear map of `mkLiezation R A` is `Submodule.mkQ (leibnizKernel R A)`. -/
theorem mkLiezation_def :
    (mkLiezation R A : A →ₗ[R] Liezation R A) = Submodule.mkQ (leibnizKernel R A) := rfl

/-- Applying `mkLiezation R A` sends `x : A` to its quotient coset in `Liezation R A`. -/
theorem mkLiezation_apply (x : A) :
    mkLiezation R A x = (Submodule.Quotient.mk x : Liezation R A) := rfl

variable {R A}

/-- The canonical projection `mkLiezation R A` onto `Liezation R A` is surjective. -/
theorem mkLiezation_surjective : Function.Surjective (mkLiezation R A) :=
  Submodule.Quotient.mk_surjective (leibnizKernel R A)

/-- An element vanishes under `mkLiezation R A` if and only if it lies in `leibnizKernel R A`. -/
@[simp] theorem mkLiezation_eq_zero_iff {x : A} :
    mkLiezation R A x = 0 ↔ x ∈ leibnizKernel R A :=
  Submodule.Quotient.mk_eq_zero (leibnizKernel R A)

/-- The kernel of `mkLiezation R A` is `leibnizKernelIdeal R A`. -/
@[simp] theorem ker_mkLiezation :
    (mkLiezation R A).ker = leibnizKernelIdeal R A := by
  ext x; simp

/-- Every right Leibniz homomorphism from `A` into a Lie `R`-algebra `H` vanishes on
`leibnizKernel R A`. -/
theorem leibnizKernel_le_ker {H : Type w} [LieRing H] [LieAlgebra R H]
    (φ : RightLeibnizHom R A H) : leibnizKernel R A ≤ LinearMap.ker φ.toLinearMap := by
  rw [leibnizKernel_def, Submodule.span_le]; rintro _ ⟨x, rfl⟩; simp

/-- Universal lift of a right Leibniz algebra homomorphism `φ : A → H` into a Lie `R`-algebra
`H` to a Lie algebra homomorphism `Liezation R A →ₗ⁅R⁆ H`. -/
def liftLiezation {H : Type w} [LieRing H] [LieAlgebra R H]
    (φ : RightLeibnizHom R A H) : Liezation R A →ₗ⁅R⁆ H where
  toLinearMap := Submodule.liftQ (leibnizKernel R A) φ.toLinearMap (leibnizKernel_le_ker φ)
  map_lie' := fun {x y} ↦ by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    exact φ.map_lie a b

@[simp] theorem liftLiezation_mkLiezation {H : Type w} [LieRing H] [LieAlgebra R H]
    (φ : RightLeibnizHom R A H) (x : A) : liftLiezation φ (mkLiezation R A x) = φ x := rfl

@[simp] theorem liftLiezation_comp_mkLiezation {H : Type w} [LieRing H] [LieAlgebra R H]
    (φ : RightLeibnizHom R A H) :
    (liftLiezation φ).toRightLeibnizHom.comp (mkLiezation R A) = φ := by
  ext x; rfl

/-- Uniqueness of the Lie algebra homomorphism factoring a right Leibniz homomorphism through
`mkLiezation R A`. -/
theorem liftLiezation_unique {H : Type w} [LieRing H] [LieAlgebra R H]
    {φ : RightLeibnizHom R A H} {ψ : Liezation R A →ₗ⁅R⁆ H}
    (h : ∀ x : A, ψ (mkLiezation R A x) = φ x) : ψ = liftLiezation φ := by
  ext q; induction q using Submodule.Quotient.induction_on with | _ x => exact h x

variable (R A) in
/-- Universal property of `Liezation R A`: Lie `R`-algebra morphisms `Liezation R A →ₗ⁅R⁆ H`
correspond bijectively to right Leibniz `R`-algebra morphisms `RightLeibnizHom R A H` via
composition with `mkLiezation R A`. -/
def liezationHomEquiv (H : Type w) [LieRing H] [LieAlgebra R H] :
    (Liezation R A →ₗ⁅R⁆ H) ≃ RightLeibnizHom R A H where
  toFun ψ := ψ.toRightLeibnizHom.comp (mkLiezation R A)
  invFun := liftLiezation
  left_inv ψ := (liftLiezation_unique (ψ := ψ) fun _ ↦ rfl).symm
  right_inv := liftLiezation_comp_mkLiezation

@[simp] theorem liezationHomEquiv_apply {H : Type w} [LieRing H] [LieAlgebra R H]
    (ψ : Liezation R A →ₗ⁅R⁆ H) (x : A) :
    liezationHomEquiv R A H ψ x = ψ (mkLiezation R A x) := rfl

@[simp] theorem liezationHomEquiv_symm_apply {H : Type w} [LieRing H] [LieAlgebra R H]
    (φ : RightLeibnizHom R A H) : (liezationHomEquiv R A H).symm φ = liftLiezation φ := rfl

end KernelAndLiezation

end RightLeibnizAlgebra

/-! ### Lie structures on quotients, disjoint subalgebras, and induced derivations -/

namespace RightLeibnizIdeal.Quotient

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- If `leibnizKernel R A ≤ I.toSubmodule`, the quotient `A ⧸ I` is a Lie ring. -/
@[instance_reducible]
def toLieRingOfQuotient {I : RightLeibnizIdeal R A}
    (h : RightLeibnizAlgebra.leibnizKernel R A ≤ I.toSubmodule) : LieRing (A ⧸ I) :=
  RightLeibnizRing.toLieRingOfLieSelf fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | _ x =>
    change ⁅(mk x : A ⧸ I), mk x⁆ = 0
    rw [← mk_bracket, mk_eq_zero]
    exact h (RightLeibnizAlgebra.lie_self_mem_leibnizKernel x)

/-- If `leibnizKernel R A ≤ I.toSubmodule`, the quotient `A ⧸ I` is a Lie `R`-algebra. -/
@[instance_reducible]
def toLieAlgebraOfQuotient {I : RightLeibnizIdeal R A}
    (h : RightLeibnizAlgebra.leibnizKernel R A ≤ I.toSubmodule) :
    @LieAlgebra R (A ⧸ I) _ (toLieRingOfQuotient h) :=
  @LieAlgebra.mk R (A ⧸ I) _ (toLieRingOfQuotient h) (Quotient.module I)
    (fun r x y ↦ RightLeibnizAlgebra.lie_smul r x y)

end RightLeibnizIdeal.Quotient

namespace RightLeibnizSubalgebra

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- If a right Leibniz subalgebra `K` is disjoint from `leibnizKernel R A`, then every diagonal
bracket in `K` vanishes. -/
theorem lie_self_eq_zero_of_disjoint (K : RightLeibnizSubalgebra R A)
    (h : Disjoint (RightLeibnizAlgebra.leibnizKernel R A) K.toSubmodule) {x : A} (hx : x ∈ K) :
    ⁅x, x⁆ = 0 :=
  Submodule.disjoint_def.mp h _ (RightLeibnizAlgebra.lie_self_mem_leibnizKernel x)
    (K.lie_mem hx hx)

/-- If `K` is disjoint from `leibnizKernel R A`, then `↥K` carries a canonical `LieRing`
structure. -/
@[instance_reducible]
def toLieRingOfDisjoint (K : RightLeibnizSubalgebra R A)
    (h : Disjoint (RightLeibnizAlgebra.leibnizKernel R A) K.toSubmodule) : LieRing ↥K :=
  K.toLieRingOfLieSelf fun _ hx ↦ K.lie_self_eq_zero_of_disjoint h hx

/-- If `K` is disjoint from `leibnizKernel R A`, then `↥K` carries a canonical `LieAlgebra R`
structure. -/
@[instance_reducible]
def toLieAlgebraOfDisjoint (K : RightLeibnizSubalgebra R A)
    (h : Disjoint (RightLeibnizAlgebra.leibnizKernel R A) K.toSubmodule) :
    @LieAlgebra R ↥K _ (K.toLieRingOfDisjoint h) :=
  K.toLieAlgebraOfLieSelf fun _ hx ↦ K.lie_self_eq_zero_of_disjoint h hx

end RightLeibnizSubalgebra

namespace RightLeibnizDerivation

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- Induced Lie derivation on `Liezation R A` determined by a right Leibniz derivation of `A`. -/
def toLiezation (D : RightLeibnizDerivation R A) :
    LieDerivation R (RightLeibnizAlgebra.Liezation R A) (RightLeibnizAlgebra.Liezation R A) where
  toLinearMap := Submodule.mapQ (RightLeibnizAlgebra.leibnizKernel R A)
    (RightLeibnizAlgebra.leibnizKernel R A) D.toLinearMap
    fun _ hu ↦ RightLeibnizAlgebra.derivation_map_mem_leibnizKernel D hu
  leibniz' a b := by
    induction a using Submodule.Quotient.induction_on with | _ x =>
    induction b using Submodule.Quotient.induction_on with | _ y =>
    let f := Submodule.mapQ (RightLeibnizAlgebra.leibnizKernel R A)
      (RightLeibnizAlgebra.leibnizKernel R A) D.toLinearMap
      fun _ hu ↦ RightLeibnizAlgebra.derivation_map_mem_leibnizKernel D hu
    let q : A → RightLeibnizAlgebra.Liezation R A := Submodule.Quotient.mk
    change f ⁅q x, q y⁆ = ⁅q x, f (q y)⁆ - ⁅q y, f (q x)⁆
    have hxy : ⁅q x, q y⁆ = q ⁅x, y⁆ := (RightLeibnizAlgebra.mk_liezation_bracket R A x y).symm
    have hfx : f (q x) = q (D x) := rfl
    have hfy : f (q y) = q (D y) := rfl
    have hfxy : f (q ⁅x, y⁆) = q (D ⁅x, y⁆) := rfl
    rw [hxy, hfxy, hfx, hfy]
    simp only [q, D.map_lie,
      Submodule.Quotient.mk_add (R := R) (p := RightLeibnizAlgebra.leibnizKernel R A),
      RightLeibnizAlgebra.mk_liezation_bracket,
      ← lie_skew (Submodule.Quotient.mk y : RightLeibnizAlgebra.Liezation R A)
        (Submodule.Quotient.mk (D x))]
    abel

@[simp] theorem toLiezation_mkLiezation (D : RightLeibnizDerivation R A) (x : A) :
    D.toLiezation (RightLeibnizAlgebra.mkLiezation R A x) =
      RightLeibnizAlgebra.mkLiezation R A (D x) := rfl

end RightLeibnizDerivation

/-! ### Lie-zation module action on `A` -/

namespace RightLeibnizAlgebra

/-- Type synonym for a right Leibniz algebra `A` viewed as a left Lie module over `Liezation R A`
via `g • x = -⁅x, g̃⁆`. -/
structure AsLiezationModule (R : Type u) (A : Type v) where
  /-- The underlying element of `A`. -/
  val : A

namespace AsLiezationModule

@[ext]
theorem ext {R : Type u} {A : Type v} {x y : AsLiezationModule R A} (h : x.val = y.val) :
    x = y := by
  cases x; cases y; simpa using h

section ModuleStructure

variable {R : Type u} {A : Type v} [AddCommGroup A]

/-- Zero element of `AsLiezationModule R A`. -/
instance instZero : Zero (AsLiezationModule R A) := ⟨⟨0⟩⟩

/-- Addition on `AsLiezationModule R A`. -/
instance instAdd : Add (AsLiezationModule R A) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `AsLiezationModule R A`. -/
instance instNeg : Neg (AsLiezationModule R A) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `AsLiezationModule R A`. -/
instance instSub : Sub (AsLiezationModule R A) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- `AsLiezationModule R A` is inhabited by `0`. -/
instance instInhabited : Inhabited (AsLiezationModule R A) := ⟨0⟩

@[simp] theorem val_zero : (0 : AsLiezationModule R A).val = 0 := rfl

@[simp] theorem val_add (x y : AsLiezationModule R A) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : AsLiezationModule R A) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : AsLiezationModule R A) : (x - y).val = x.val - y.val := rfl

/-- `AddCommGroup` instance on `AsLiezationModule R A`. -/
instance instAddCommGroup : AddCommGroup (AsLiezationModule R A) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

variable [CommRing R] [Module R A]

/-- Scalar multiplication by `R` on `AsLiezationModule R A`. -/
instance instSMul : SMul R (AsLiezationModule R A) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

@[simp] theorem val_smul (r : R) (x : AsLiezationModule R A) : (r • x).val = r • x.val := rfl

/-- `Module R` instance on `AsLiezationModule R A`. -/
instance instModule : Module R (AsLiezationModule R A) where
  one_smul _ := ext (one_smul R _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul R _)

variable (R A) in
/-- `R`-linear equivalence between `AsLiezationModule R A` and `A`. -/
def linearEquiv : AsLiezationModule R A ≃ₗ[R] A where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearEquiv_apply (x : AsLiezationModule R A) : linearEquiv R A x = x.val := rfl

@[simp] theorem linearEquiv_symm_apply (x : A) : (linearEquiv R A).symm x = ⟨x⟩ := rfl

/-- Module finiteness transfers from `A` to `AsLiezationModule R A`. -/
instance instModuleFinite [Module.Finite R A] : Module.Finite R (AsLiezationModule R A) :=
  Module.Finite.equiv (linearEquiv R A).symm

end ModuleStructure

section LieAction

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

variable (R A) in
/-- Bilinear map `(g, x) ↦ -⁅x, g̃⁆` underlying the `Liezation R A`-module action on `A`. -/
def liezationActBil : Liezation R A →ₗ[R] A →ₗ[R] A :=
  Submodule.liftQ (leibnizKernel R A)
    { toFun := fun y ↦ -rightMul R A y
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.neg_apply, LinearMap.add_apply, rightMul_apply,
          RightLeibnizRing.lie_add]
        abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp [RightLeibnizAlgebra.lie_smul, smul_neg] }
    fun u hu ↦ by
      rw [LinearMap.mem_ker]
      exact LinearMap.ext fun x ↦ by simp [lie_eq_zero_of_mem_leibnizKernel hu x]

@[simp] theorem liezationActBil_mkLiezation (y x : A) :
    liezationActBil R A (mkLiezation R A y) x = -⁅x, y⁆ := rfl

/-- Left bracket action of `Liezation R A` on `AsLiezationModule R A`. -/
instance instBracket : Bracket (Liezation R A) (AsLiezationModule R A) where
  bracket g x := ⟨liezationActBil R A g x.val⟩

@[simp] theorem val_bracket (g : Liezation R A) (x : AsLiezationModule R A) :
    ⁅g, x⁆.val = liezationActBil R A g x.val := rfl

@[simp] theorem val_bracket_mkLiezation (y : A) (x : AsLiezationModule R A) :
    ⁅mkLiezation R A y, x⁆.val = -⁅x.val, y⁆ := rfl

/-- `LieRingModule` instance for `Liezation R A` acting on `AsLiezationModule R A`. -/
instance instLieRingModule : LieRingModule (Liezation R A) (AsLiezationModule R A) where
  add_lie _ _ _ := ext (by simp [map_add])
  lie_add _ _ _ := ext (by simp [map_add])
  leibniz_lie g₁ g₂ x := by
    obtain ⟨a, rfl⟩ := mkLiezation_surjective g₁
    obtain ⟨b, rfl⟩ := mkLiezation_surjective g₂
    ext
    change -⁅-⁅x.val, b⁆, a⁆ = -⁅x.val, ⁅a, b⁆⁆ + -⁅-⁅x.val, a⁆, b⁆
    simp only [RightLeibnizRing.neg_lie, neg_neg, RightLeibnizRing.lie_leibniz]
    abel

/-- `LieModule R` instance for `Liezation R A` acting on `AsLiezationModule R A`. -/
instance instLieModule : LieModule R (Liezation R A) (AsLiezationModule R A) where
  smul_lie _ _ _ := ext (by simp [map_smul])
  lie_smul _ _ _ := ext (by simp [map_smul])

variable (R A) in
/-- `leibnizKernel R A` viewed as a `LieSubmodule` of `AsLiezationModule R A`. -/
def leibnizKernelLieSubmodule : LieSubmodule R (Liezation R A) (AsLiezationModule R A) where
  toSubmodule := (leibnizKernel R A).map (linearEquiv R A).symm.toLinearMap
  lie_mem {g x} hx := by
    obtain ⟨y, rfl⟩ := mkLiezation_surjective g
    obtain ⟨u, hu, rfl⟩ := hx
    refine ⟨-⁅u, y⁆, neg_mem (lie_mem_leibnizKernel_of_mem_left hu y), ?_⟩
    ext; simp

@[simp] theorem mem_leibnizKernelLieSubmodule {x : AsLiezationModule R A} :
    x ∈ leibnizKernelLieSubmodule R A ↔ x.val ∈ leibnizKernel R A := by
  simp only [leibnizKernelLieSubmodule, LieSubmodule.mem_mk_iff', Submodule.mem_map,
    LinearEquiv.coe_toLinearMap, linearEquiv_symm_apply]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨x.val, hx, rfl⟩⟩

end LieAction

end AsLiezationModule

end RightLeibnizAlgebra
