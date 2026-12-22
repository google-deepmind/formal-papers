module

public import PaperLib.Algebra.NonAssociative.Leibniz.Bimodule
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Low-Degree Loday–Pirashvili Cohomology, Abelian Extensions, and Cyclic Witness

This module constructs the low-degree Loday–Pirashvili cochain differentials (`d0`, `d1`, `d2`)
and cohomology `R`-modules (`HL0`, `HL1`, `HL2`) of a left Leibniz algebra with coefficients in a
Leibniz bimodule, characterizes split abelian extensions via `2`-cocycles and shear equivalences,
and exhibits the canonical two-dimensional non-Lie cyclic Leibniz algebra `CyclicLeibniz R`.

## Main declarations

- `LeibnizBimodule.d0`, `LeibnizBimodule.d1`, `LeibnizBimodule.d2`, `LeibnizBimodule.HL0`,
  `LeibnizBimodule.HL1`, `LeibnizBimodule.Cocycle2`, `LeibnizBimodule.coboundary2Submodule`,
  `LeibnizBimodule.HL2`, `LeibnizBimodule.mkHL1`, `LeibnizBimodule.mkHL2`: low-degree
  Loday–Pirashvili differentials and cohomology `R`-modules.
- `LeibnizBimodule.AbelianExt`, `LeibnizBimodule.abelianExt_leibniz_iff`,
  `LeibnizBimodule.shearLinearEquiv`, `LeibnizBimodule.shear_map_lie_iff`,
  `LeibnizBimodule.CocycleExt`, `LeibnizBimodule.shearCocycleEquiv`: split abelian extensions and
  shear equivalences.
- `CyclicLeibniz`, `CyclicLeibniz.leibnizKernel_eq_inr_range`,
  `CyclicLeibniz.leibnizKernel_ne_bot`, `CyclicLeibniz.exists_lie_self_ne_zero`,
  `CyclicLeibniz.mul_notMem_range_d1`, `CyclicLeibniz.equivCocycleExtMul`: cyclic non-Lie left
  Leibniz algebra witness on `R × R`.

## References

* Yizheng Li, Dingguo Wang, *Cohomology and Deformation theory of Modified Rota-Baxter Leibniz
  algebras*, arXiv:2211.09991 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

/-! ### Low-degree Loday–Pirashvili cohomology and split abelian extensions -/

namespace LeibnizBimodule

section LodayPirashvili

variable {R : Type u} {L : Type v} {M : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M]

/-- Degree-`0` Loday–Pirashvili differential `δ⁰ : M →ₗ[R] (L →ₗ[R] M)` given by
`(B.d0 m) x = -B.ract m x`. -/
def d0 (B : LeibnizBimodule R L M) : M →ₗ[R] L →ₗ[R] M := -B.ract

/-- Definitional equality `B.d0 = -B.ract`. -/
theorem d0_def (B : LeibnizBimodule R L M) : B.d0 = -B.ract := rfl

/-- Evaluation formula `(B.d0 m) x = -B.ract m x` for the degree-`0` differential. -/
@[simp] theorem d0_apply (B : LeibnizBimodule R L M) (m : M) (x : L) : B.d0 m x = -B.ract m x := rfl

/-- Degree-`1` Loday–Pirashvili differential `δ¹ : (L →ₗ[R] M) →ₗ[R] (L →ₗ[R] L →ₗ[R] M)` given
by `(B.d1 f) x y = B.lact x (f y) + B.ract (f x) y - f ⁅x, y⁆`. -/
def d1 (B : LeibnizBimodule R L M) : (L →ₗ[R] M) →ₗ[R] L →ₗ[R] L →ₗ[R] M where
  toFun f := LinearMap.mk₂ R (fun x y ↦ B.lact x (f y) + B.ract (f x) y - f ⁅x, y⁆)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, LeftLeibnizRing.add_lie]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LeftLeibnizAlgebra.smul_lie, smul_sub, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, LeftLeibnizRing.lie_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LeftLeibnizAlgebra.lie_smul, smul_sub, smul_add])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_sub,
      smul_add]

/-- Evaluation formula for the degree-`1` Loday–Pirashvili differential `B.d1`. -/
@[simp] theorem d1_apply (B : LeibnizBimodule R L M) (f : L →ₗ[R] M) (x y : L) :
    B.d1 f x y = B.lact x (f y) + B.ract (f x) y - f ⁅x, y⁆ := rfl

/-- Degree-`2` Loday–Pirashvili differential
`δ² : (L →ₗ[R] L →ₗ[R] M) →ₗ[R] (L →ₗ[R] L →ₗ[R] L →ₗ[R] M)` given by
`(B.d2 ω) x y z = B.lact x (ω y z) - B.lact y (ω x z) - B.ract (ω x y) z - ω ⁅x, y⁆ z
  + ω x ⁅y, z⁆ - ω y ⁅x, z⁆`. -/
def d2 (B : LeibnizBimodule R L M) :
    (L →ₗ[R] L →ₗ[R] M) →ₗ[R] L →ₗ[R] L →ₗ[R] L →ₗ[R] M where
  toFun ω := LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z ↦
          B.lact x (ω y z) - B.lact y (ω x z) - B.ract (ω x y) z -
            ω ⁅x, y⁆ z + ω x ⁅y, z⁆ - ω y ⁅x, z⁆
        map_add' := fun _ _ ↦ by simp only [map_add, LeftLeibnizRing.lie_add]; abel
        map_smul' := fun _ _ ↦ by
          simp only [map_smul, LeftLeibnizAlgebra.lie_smul, RingHom.id_apply, smul_sub, smul_add] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
        LeftLeibnizRing.add_lie]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        LeftLeibnizAlgebra.smul_lie, smul_sub, smul_add])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
        LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, smul_sub, smul_add])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      map_smul, RingHom.id_apply, smul_sub, smul_add]

/-- Evaluation formula for the degree-`2` Loday–Pirashvili differential `B.d2`. -/
@[simp] theorem d2_apply (B : LeibnizBimodule R L M) (ω : L →ₗ[R] L →ₗ[R] M) (x y z : L) :
    B.d2 ω x y z = B.lact x (ω y z) - B.lact y (ω x z) - B.ract (ω x y) z -
      ω ⁅x, y⁆ z + ω x ⁅y, z⁆ - ω y ⁅x, z⁆ := rfl

/-- The Loday–Pirashvili cochain complex satisfies `δ¹ ∘ δ⁰ = 0`. -/
@[simp] theorem d1_d0 (B : LeibnizBimodule R L M) : B.d1.comp B.d0 = 0 := by
  ext m x y
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d1_apply, d0_apply, map_neg,
    LinearMap.neg_apply, B.ract_lie x y m]; abel

/-- Pointwise form of `δ¹ ∘ δ⁰ = 0`: `B.d1 (B.d0 m) = 0` for every `m : M`. -/
@[simp] theorem d1_d0_apply (B : LeibnizBimodule R L M) (m : M) : B.d1 (B.d0 m) = 0 :=
  DFunLike.congr_fun B.d1_d0 m

/-- The Loday–Pirashvili cochain complex satisfies `δ² ∘ δ¹ = 0`. -/
@[simp] theorem d2_d1 (B : LeibnizBimodule R L M) : B.d2.comp B.d1 = 0 := by
  ext f x y z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d2_apply, d1_apply, map_sub, map_add,
    LinearMap.sub_apply, LinearMap.add_apply, B.lact_lact x y (f z), B.lact_ract x z (f y),
    B.ract_lie y z (f x), leibniz_lie x y z]; abel

/-- Pointwise form of `δ² ∘ δ¹ = 0`: `B.d2 (B.d1 f) = 0` for every `f : L →ₗ[R] M`. -/
@[simp] theorem d2_d1_apply (B : LeibnizBimodule R L M) (f : L →ₗ[R] M) : B.d2 (B.d1 f) = 0 :=
  DFunLike.congr_fun B.d2_d1 f

/-- Every `1`-coboundary in the image of `B.d0` is a `1`-cocycle in `ker B.d1`. -/
theorem range_d0_le_ker_d1 (B : LeibnizBimodule R L M) :
    LinearMap.range B.d0 ≤ LinearMap.ker B.d1 := by rintro _ ⟨m, rfl⟩; exact B.d1_d0_apply m

/-- Every `2`-coboundary in the image of `B.d1` is a `2`-cocycle in `ker B.d2`. -/
theorem range_d1_le_ker_d2 (B : LeibnizBimodule R L M) :
    LinearMap.range B.d1 ≤ LinearMap.ker B.d2 := by rintro _ ⟨f, rfl⟩; exact B.d2_d1_apply f

/-- Zeroth Loday–Pirashvili cohomology `R`-module `HL⁰(L, M) = ker δ⁰`. -/
def HL0 (B : LeibnizBimodule R L M) : Type w := LinearMap.ker B.d0

/-- Additive group structure on `B.HL0`. -/
instance instAddCommGroupHL0 (B : LeibnizBimodule R L M) : AddCommGroup B.HL0 :=
  inferInstanceAs (AddCommGroup (LinearMap.ker B.d0))

/-- `R`-module structure on `B.HL0`. -/
instance instModuleHL0 (B : LeibnizBimodule R L M) : Module R B.HL0 :=
  inferInstanceAs (Module R (LinearMap.ker B.d0))

/-- First Loday–Pirashvili cohomology `R`-module `HL¹(L, M) = ker δ¹ / im δ⁰`. -/
def HL1 (B : LeibnizBimodule R L M) : Type (max v w) :=
  (LinearMap.ker B.d1) ⧸ (LinearMap.range B.d0).comap (LinearMap.ker B.d1).subtype

/-- Additive group structure on `B.HL1`. -/
instance instAddCommGroupHL1 (B : LeibnizBimodule R L M) : AddCommGroup B.HL1 :=
  Submodule.Quotient.addCommGroup _

/-- `R`-module structure on `B.HL1`. -/
instance instModuleHL1 (B : LeibnizBimodule R L M) : Module R B.HL1 := Submodule.Quotient.module _

/-- Space of Loday–Pirashvili `2`-cocycles `ker δ²`. -/
def Cocycle2 (B : LeibnizBimodule R L M) : Type (max v w) := LinearMap.ker B.d2

/-- Additive group structure on `B.Cocycle2`. -/
instance instAddCommGroupCocycle2 (B : LeibnizBimodule R L M) : AddCommGroup B.Cocycle2 :=
  Submodule.addCommGroup (LinearMap.ker B.d2)

/-- `R`-module structure on `B.Cocycle2`. -/
instance instModuleCocycle2 (B : LeibnizBimodule R L M) : Module R B.Cocycle2 :=
  Submodule.module (LinearMap.ker B.d2)

/-- Submodule of `2`-coboundaries `im δ¹` inside `B.Cocycle2`. -/
def coboundary2Submodule (B : LeibnizBimodule R L M) : Submodule R B.Cocycle2 :=
  (LinearMap.range B.d1).comap (LinearMap.ker B.d2).subtype

/-- Second Loday–Pirashvili cohomology `R`-module `HL²(L, M) = ker δ² / im δ¹`. -/
def HL2 (B : LeibnizBimodule R L M) : Type (max v w) := B.Cocycle2 ⧸ B.coboundary2Submodule

/-- Additive group structure on `B.HL2`. -/
instance instAddCommGroupHL2 (B : LeibnizBimodule R L M) : AddCommGroup B.HL2 :=
  Submodule.Quotient.addCommGroup B.coboundary2Submodule

/-- `R`-module structure on `B.HL2`. -/
instance instModuleHL2 (B : LeibnizBimodule R L M) : Module R B.HL2 :=
  Submodule.Quotient.module B.coboundary2Submodule

/-- Cohomology class in `B.HL1` of a `1`-cocycle `f` satisfying `B.d1 f = 0`. -/
def mkHL1 (B : LeibnizBimodule R L M) (f : L →ₗ[R] M) (hf : B.d1 f = 0) : B.HL1 :=
  Submodule.Quotient.mk ⟨f, hf⟩

/-- A `1`-cocycle represents `0` in `B.HL1` if and only if it lies in `LinearMap.range B.d0`. -/
@[simp] theorem mkHL1_eq_zero_iff (B : LeibnizBimodule R L M) (f : L →ₗ[R] M) (hf : B.d1 f = 0) :
    B.mkHL1 f hf = 0 ↔ f ∈ LinearMap.range B.d0 := Submodule.Quotient.mk_eq_zero _

/-- Cohomology class in `B.HL2` of a `2`-cocycle `ω` satisfying `B.d2 ω = 0`. -/
def mkHL2 (B : LeibnizBimodule R L M) (ω : L →ₗ[R] L →ₗ[R] M) (hω : B.d2 ω = 0) : B.HL2 :=
  Submodule.Quotient.mk (p := B.coboundary2Submodule)
    (⟨ω, LinearMap.mem_ker.mpr hω⟩ : B.Cocycle2)

/-- A `2`-cocycle represents `0` in `B.HL2` if and only if it lies in `LinearMap.range B.d1`. -/
@[simp] theorem mkHL2_eq_zero_iff (B : LeibnizBimodule R L M) (ω : L →ₗ[R] L →ₗ[R] M)
    (hω : B.d2 ω = 0) : B.mkHL2 ω hω = 0 ↔ ω ∈ LinearMap.range B.d1 :=
  Submodule.Quotient.mk_eq_zero B.coboundary2Submodule

/-- Two `2`-cocycles define the same cohomology class in `B.HL2` if and only if their difference
lies in the image of `B.d1`. -/
theorem mkHL2_eq_iff (B : LeibnizBimodule R L M)
    (ω ω' : L →ₗ[R] L →ₗ[R] M) (hω : B.d2 ω = 0) (hω' : B.d2 ω' = 0) :
    B.mkHL2 ω hω = B.mkHL2 ω' hω' ↔ ∃ h : L →ₗ[R] M, ω - ω' = B.d1 h :=
  (Submodule.Quotient.eq B.coboundary2Submodule).trans <|
    ⟨fun ⟨h, hh⟩ ↦ ⟨h, hh.symm⟩, fun ⟨h, hh⟩ ↦ ⟨h, hh.symm⟩⟩

/-- Underlying carrier `L × M` of the split abelian extension determined by a Leibniz bimodule `B`
and an `R`-bilinear cochain `ω : L →ₗ[R] L →ₗ[R] M`. -/
def AbelianExt : LeibnizBimodule R L M → (L →ₗ[R] L →ₗ[R] M) → Type (max v w) :=
  Function.const _ (Function.const _ (L × M))

/-- Additive commutative group structure on `B.AbelianExt ω`. -/
instance instAddCommGroupAbelianExt (B : LeibnizBimodule R L M) (ω : L →ₗ[R] L →ₗ[R] M) :
    AddCommGroup (B.AbelianExt ω) := inferInstanceAs (AddCommGroup (L × M))

/-- `R`-module structure on `B.AbelianExt ω`. -/
instance instModuleAbelianExt (B : LeibnizBimodule R L M) (ω : L →ₗ[R] L →ₗ[R] M) :
    Module R (B.AbelianExt ω) := inferInstanceAs (Module R (L × M))

/-- Twisted bracket `⁅(x, m), (y, n)⁆ = (⁅x, y⁆, B.lact x n + B.ract m y + ω x y)` on
`B.AbelianExt ω`. -/
instance instBracketAbelianExt (B : LeibnizBimodule R L M) (ω : L →ₗ[R] L →ₗ[R] M) :
    Bracket (B.AbelianExt ω) (B.AbelianExt ω) where
  bracket u v := (⁅u.1, v.1⁆, B.lact u.1 v.2 + B.ract u.2 v.1 + ω u.1 v.1)

/-- Explicit pair formula for the twisted bracket on `B.AbelianExt ω`. -/
theorem abelianExt_bracket_def (B : LeibnizBimodule R L M) (ω : L →ₗ[R] L →ₗ[R] M)
    (u v : B.AbelianExt ω) :
    (⁅u, v⁆ : B.AbelianExt ω) = (⁅u.1, v.1⁆, B.lact u.1 v.2 + B.ract u.2 v.1 + ω u.1 v.1) := rfl

/-- First coordinate of the twisted bracket on `B.AbelianExt ω`. -/
@[simp] theorem abelianExt_fst_lie (B : LeibnizBimodule R L M) (ω : L →ₗ[R] L →ₗ[R] M)
    (u v : B.AbelianExt ω) : (⁅u, v⁆ : B.AbelianExt ω).1 = ⁅u.1, v.1⁆ := rfl

/-- Second coordinate of the twisted bracket on `B.AbelianExt ω`. -/
@[simp] theorem abelianExt_snd_lie (B : LeibnizBimodule R L M) (ω : L →ₗ[R] L →ₗ[R] M)
    (u v : B.AbelianExt ω) :
    (⁅u, v⁆ : B.AbelianExt ω).2 = B.lact u.1 v.2 + B.ract u.2 v.1 + ω u.1 v.1 := rfl

/-- Cocycle criterion for split abelian extensions: `B.AbelianExt ω` satisfies the left Leibniz
identity for all triples if and only if `B.d2 ω = 0`. -/
theorem abelianExt_leibniz_iff (B : LeibnizBimodule R L M) (ω : L →ₗ[R] L →ₗ[R] M) :
    (∀ u v w : B.AbelianExt ω, ⁅u, ⁅v, w⁆⁆ = ⁅⁅u, v⁆, w⁆ + ⁅v, ⁅u, w⁆⁆) ↔ B.d2 ω = 0 := by
  constructor
  · intro h; ext x y z
    have hxyz := congrArg Prod.snd (h (x, 0) (y, 0) (z, 0))
    change B.lact x (B.lact y 0 + B.ract 0 z + ω y z) + B.ract 0 ⁅y, z⁆ + ω x ⁅y, z⁆ =
      (B.lact ⁅x, y⁆ 0 + B.ract (B.lact x 0 + B.ract 0 y + ω x y) z + ω ⁅x, y⁆ z) +
        (B.lact y (B.lact x 0 + B.ract 0 z + ω x z) + B.ract 0 ⁅x, z⁆ + ω y ⁅x, z⁆) at hxyz
    simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at hxyz
    rw [d2_apply, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      ← sub_eq_zero.mpr hxyz]
    abel
  · intro hω ⟨x₁, m₁⟩ ⟨x₂, m₂⟩ ⟨x₃, m₃⟩
    have hωxyz : B.d2 ω x₁ x₂ x₃ = 0 :=
      DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hω x₁) x₂) x₃
    rw [d2_apply] at hωxyz
    apply Prod.ext (leibniz_lie x₁ x₂ x₃)
    change B.lact x₁ (B.lact x₂ m₃ + B.ract m₂ x₃ + ω x₂ x₃) + B.ract m₁ ⁅x₂, x₃⁆ + ω x₁ ⁅x₂, x₃⁆ =
      (B.lact ⁅x₁, x₂⁆ m₃ + B.ract (B.lact x₁ m₂ + B.ract m₁ x₂ + ω x₁ x₂) x₃ + ω ⁅x₁, x₂⁆ x₃) +
        (B.lact x₂ (B.lact x₁ m₃ + B.ract m₁ x₃ + ω x₁ x₃) + B.ract m₂ ⁅x₁, x₃⁆ + ω x₂ ⁅x₁, x₃⁆)
    simp only [map_add, LinearMap.add_apply, B.lact_lact x₁ x₂ m₃, B.lact_ract x₁ x₃ m₂,
      B.ract_lie x₂ x₃ m₁]
    apply sub_eq_zero.mp
    rw [← hωxyz]; abel

/-- Shear `R`-linear equivalence `(x, m) ↦ (x, m + h x)` from `B.AbelianExt ω₁` to
`B.AbelianExt ω₂`. -/
def shearLinearEquiv (B : LeibnizBimodule R L M) (ω₁ ω₂ : L →ₗ[R] L →ₗ[R] M)
    (h : L →ₗ[R] M) : B.AbelianExt ω₁ ≃ₗ[R] B.AbelianExt ω₂ where
  toFun u := (u.1, u.2 + h u.1)
  invFun u := (u.1, u.2 - h u.1)
  map_add' u v := Prod.ext rfl <| by
    change (u.2 + v.2) + h (u.1 + v.1) = (u.2 + h u.1) + (v.2 + h v.1); rw [map_add]; abel
  map_smul' r u := Prod.ext rfl <| by
    change r • u.2 + h (r • u.1) = r • (u.2 + h u.1); rw [map_smul, smul_add]
  left_inv u := Prod.ext rfl (add_sub_cancel_right u.2 (h u.1))
  right_inv u := Prod.ext rfl (sub_add_cancel u.2 (h u.1))

/-- First coordinate of `B.shearLinearEquiv ω₁ ω₂ h u`. -/
@[simp] theorem shearLinearEquiv_fst (B : LeibnizBimodule R L M) (ω₁ ω₂ : L →ₗ[R] L →ₗ[R] M)
    (h : L →ₗ[R] M) (u : B.AbelianExt ω₁) : (B.shearLinearEquiv ω₁ ω₂ h u).1 = u.1 := rfl

/-- Second coordinate of `B.shearLinearEquiv ω₁ ω₂ h u`. -/
@[simp] theorem shearLinearEquiv_snd (B : LeibnizBimodule R L M) (ω₁ ω₂ : L →ₗ[R] L →ₗ[R] M)
    (h : L →ₗ[R] M) (u : B.AbelianExt ω₁) : (B.shearLinearEquiv ω₁ ω₂ h u).2 = u.2 + h u.1 := rfl

/-- First coordinate of `(B.shearLinearEquiv ω₁ ω₂ h).symm u`. -/
@[simp] theorem shearLinearEquiv_symm_fst (B : LeibnizBimodule R L M) (ω₁ ω₂ : L →ₗ[R] L →ₗ[R] M)
    (h : L →ₗ[R] M) (u : B.AbelianExt ω₂) : ((B.shearLinearEquiv ω₁ ω₂ h).symm u).1 = u.1 := rfl

/-- Second coordinate of `(B.shearLinearEquiv ω₁ ω₂ h).symm u`. -/
@[simp] theorem shearLinearEquiv_symm_snd (B : LeibnizBimodule R L M) (ω₁ ω₂ : L →ₗ[R] L →ₗ[R] M)
    (h : L →ₗ[R] M) (u : B.AbelianExt ω₂) :
    ((B.shearLinearEquiv ω₁ ω₂ h).symm u).2 = u.2 - h u.1 := rfl

/-- Shear coboundary criterion: the shear map `(x, m) ↦ (x, m + h x)` preserves brackets from
`B.AbelianExt ω₁` to `B.AbelianExt ω₂` if and only if `ω₁ - ω₂ = B.d1 h` (so from `B.AbelianExt ω'`
to `B.AbelianExt ω` iff `ω' - ω = B.d1 h`, equivalently `ω - ω' = B.d1 (-h)`). -/
theorem shear_map_lie_iff (B : LeibnizBimodule R L M) (ω₁ ω₂ : L →ₗ[R] L →ₗ[R] M)
    (h : L →ₗ[R] M) :
    (∀ u v : B.AbelianExt ω₁,
      B.shearLinearEquiv ω₁ ω₂ h ⁅u, v⁆ =
        ⁅B.shearLinearEquiv ω₁ ω₂ h u, B.shearLinearEquiv ω₁ ω₂ h v⁆) ↔
      ω₁ - ω₂ = B.d1 h := by
  constructor
  · intro hlie; ext x y
    have hxy := congrArg Prod.snd (hlie (x, 0) (y, 0))
    change (B.lact x 0 + B.ract 0 y + ω₁ x y) + h ⁅x, y⁆ =
      B.lact x (0 + h y) + B.ract (0 + h x) y + ω₂ x y at hxy
    simp only [map_zero, LinearMap.zero_apply, zero_add] at hxy
    rw [LinearMap.sub_apply, LinearMap.sub_apply, d1_apply]
    exact sub_eq_zero.mp (by rw [← sub_eq_zero.mpr hxy]; abel)
  · intro hh ⟨x, m⟩ ⟨y, n⟩
    have hxy : ω₁ x y - ω₂ x y = B.lact x (h y) + B.ract (h x) y - h ⁅x, y⁆ := by
      simpa [d1_apply] using DFunLike.congr_fun (DFunLike.congr_fun hh x) y
    refine Prod.ext rfl ?_
    change (B.lact x n + B.ract m y + ω₁ x y) + h ⁅x, y⁆ =
      B.lact x (n + h y) + B.ract (m + h x) y + ω₂ x y
    rw [map_add, LinearMap.map_add₂]
    exact sub_eq_zero.mp (by rw [← sub_eq_zero.mpr hxy]; abel)

/-- Two `2`-cocycles `ω, ω'` admit a bracket-preserving shear `(x, m) ↦ (x, m + h x)` from
`B.AbelianExt ω'` to `B.AbelianExt ω` if and only if they define the same class in `B.HL2`. -/
theorem exists_shear_map_lie_iff_mkHL2_eq (B : LeibnizBimodule R L M)
    (ω ω' : L →ₗ[R] L →ₗ[R] M) (hω : B.d2 ω = 0) (hω' : B.d2 ω' = 0) :
    (∃ h : L →ₗ[R] M, ∀ u v : B.AbelianExt ω',
      B.shearLinearEquiv ω' ω h ⁅u, v⁆ =
        ⁅B.shearLinearEquiv ω' ω h u, B.shearLinearEquiv ω' ω h v⁆) ↔
      B.mkHL2 ω hω = B.mkHL2 ω' hω' := by
  simp only [shear_map_lie_iff, mkHL2_eq_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨-h, by rw [map_neg, ← hh]; abel⟩,
    fun ⟨h, hh⟩ ↦ ⟨-h, by rw [map_neg, ← hh]; abel⟩⟩

/-- Split abelian extension carrier specialized to `2`-cocycles `ω : ker B.d2`, equipped globally
with `LeftLeibnizRing` and `LeftLeibnizAlgebra R`. -/
def CocycleExt (B : LeibnizBimodule R L M) (ω : LinearMap.ker B.d2) : Type (max v w) :=
  B.AbelianExt ω.val

/-- Additive group structure on `B.CocycleExt ω`. -/
instance instAddCommGroupCocycleExt (B : LeibnizBimodule R L M) (ω : LinearMap.ker B.d2) :
    AddCommGroup (B.CocycleExt ω) := inferInstanceAs (AddCommGroup (B.AbelianExt ω.val))

/-- `R`-module structure on `B.CocycleExt ω`. -/
instance instModuleCocycleExt (B : LeibnizBimodule R L M) (ω : LinearMap.ker B.d2) :
    Module R (B.CocycleExt ω) := inferInstanceAs (Module R (B.AbelianExt ω.val))

/-- Bracket operation on `B.CocycleExt ω`. -/
instance instBracketCocycleExt (B : LeibnizBimodule R L M) (ω : LinearMap.ker B.d2) :
    Bracket (B.CocycleExt ω) (B.CocycleExt ω) :=
  inferInstanceAs (Bracket (B.AbelianExt ω.val) (B.AbelianExt ω.val))

/-- `LeftLeibnizRing` instance on `B.CocycleExt ω` for any `2`-cocycle `ω : ker B.d2`. -/
instance instLeftLeibnizRingCocycleExt (B : LeibnizBimodule R L M) (ω : LinearMap.ker B.d2) :
    LeftLeibnizRing (B.CocycleExt ω) where
  add_lie u v w := Prod.ext (LeftLeibnizRing.add_lie u.1 v.1 w.1) <| by
    change B.lact (u.1 + v.1) w.2 + B.ract (u.2 + v.2) w.1 + ω.val (u.1 + v.1) w.1 =
      (B.lact u.1 w.2 + B.ract u.2 w.1 + ω.val u.1 w.1) +
        (B.lact v.1 w.2 + B.ract v.2 w.1 + ω.val v.1 w.1)
    simp only [map_add, LinearMap.add_apply]; abel
  lie_add u v w := Prod.ext (LeftLeibnizRing.lie_add u.1 v.1 w.1) <| by
    change B.lact u.1 (v.2 + w.2) + B.ract u.2 (v.1 + w.1) + ω.val u.1 (v.1 + w.1) =
      (B.lact u.1 v.2 + B.ract u.2 v.1 + ω.val u.1 v.1) +
        (B.lact u.1 w.2 + B.ract u.2 w.1 + ω.val u.1 w.1)
    simp only [map_add]; abel
  leibniz_lie := (B.abelianExt_leibniz_iff ω.val).mpr ω.property

/-- `LeftLeibnizAlgebra R` instance on `B.CocycleExt ω` for any `2`-cocycle `ω : ker B.d2`. -/
instance instLeftLeibnizAlgebraCocycleExt (B : LeibnizBimodule R L M) (ω : LinearMap.ker B.d2) :
    LeftLeibnizAlgebra R (B.CocycleExt ω) where
  smul_lie r u v := Prod.ext (LeftLeibnizAlgebra.smul_lie r u.1 v.1) <| by
    change B.lact (r • u.1) v.2 + B.ract (r • u.2) v.1 + ω.val (r • u.1) v.1 =
      r • (B.lact u.1 v.2 + B.ract u.2 v.1 + ω.val u.1 v.1)
    simp only [map_smul, LinearMap.smul_apply, smul_add]
  lie_smul r u v := Prod.ext (LeftLeibnizAlgebra.lie_smul r u.1 v.1) <| by
    change B.lact u.1 (r • v.2) + B.ract u.2 (r • v.1) + ω.val u.1 (r • v.1) =
      r • (B.lact u.1 v.2 + B.ract u.2 v.1 + ω.val u.1 v.1)
    simp only [map_smul, smul_add]

/-- Bundled left Leibniz `R`-algebra isomorphism `B.CocycleExt ω₁ ≃ B.CocycleExt ω₂` induced by
the shear `(x, m) ↦ (x, m + h x)` when `ω₁.1 - ω₂.1 = B.d1 h`. -/
def shearCocycleEquiv (B : LeibnizBimodule R L M) (ω₁ ω₂ : LinearMap.ker B.d2)
    (h : L →ₗ[R] M) (hh : ω₁.val - ω₂.val = B.d1 h) :
    LeibnizEquiv R (B.CocycleExt ω₁) (B.CocycleExt ω₂) where
  toLinearEquiv := B.shearLinearEquiv ω₁.val ω₂.val h
  map_lie' := (B.shear_map_lie_iff ω₁.val ω₂.val h).mpr hh

/-- First coordinate of `B.shearCocycleEquiv ω₁ ω₂ h hh u`. -/
@[simp] theorem shearCocycleEquiv_fst (B : LeibnizBimodule R L M) (ω₁ ω₂ : LinearMap.ker B.d2)
    (h : L →ₗ[R] M) (hh : ω₁.val - ω₂.val = B.d1 h) (u : B.CocycleExt ω₁) :
    (B.shearCocycleEquiv ω₁ ω₂ h hh u).1 = u.1 := rfl

/-- Second coordinate of `B.shearCocycleEquiv ω₁ ω₂ h hh u`. -/
@[simp] theorem shearCocycleEquiv_snd (B : LeibnizBimodule R L M) (ω₁ ω₂ : LinearMap.ker B.d2)
    (h : L →ₗ[R] M) (hh : ω₁.val - ω₂.val = B.d1 h) (u : B.CocycleExt ω₁) :
    (B.shearCocycleEquiv ω₁ ω₂ h hh u).2 = u.2 + h u.1 := rfl

end LodayPirashvili

end LeibnizBimodule

/-! ### Non-Lie cyclic two-dimensional Leibniz algebra witness -/

/-- The cyclic two-generator left Leibniz `R`-algebra on `R × R` with bracket
`⁅(a₁, b₁), (a₂, b₂)⁆ = (0, a₁ * a₂)`. -/
def CyclicLeibniz (R : Type u) : Type u := R × R

namespace CyclicLeibniz

section PairAPI

variable {R : Type u}

/-- Pair constructor on `CyclicLeibniz R`. -/
def mk (a b : R) : CyclicLeibniz R := (a, b)

/-- First coordinate of `CyclicLeibniz.mk a b`. -/
@[simp] theorem fst_mk (a b : R) : (mk a b).1 = a := rfl

/-- Second coordinate of `CyclicLeibniz.mk a b`. -/
@[simp] theorem snd_mk (a b : R) : (mk a b).2 = b := rfl

end PairAPI

section AlgebraStructure

variable {R : Type u} [CommRing R]

/-- Additive commutative group structure on `CyclicLeibniz R`. -/
instance instAddCommGroup : AddCommGroup (CyclicLeibniz R) := inferInstanceAs (AddCommGroup (R × R))

/-- `R`-module structure on `CyclicLeibniz R`. -/
instance instModule : Module R (CyclicLeibniz R) := inferInstanceAs (Module R (R × R))

variable (R) in
/-- Right-factor `R`-linear embedding `b ↦ (0, b)` into `CyclicLeibniz R`. -/
def inr : R →ₗ[R] CyclicLeibniz R := LinearMap.inr R R R

/-- Evaluation formula `inr R b = mk 0 b` for the right-factor embedding. -/
@[simp] theorem inr_apply (b : R) : inr R b = mk 0 b := rfl

/-- Bracket `⁅(a₁, b₁), (a₂, b₂)⁆ = (0, a₁ * a₂)` on `CyclicLeibniz R`. -/
instance instBracket : Bracket (CyclicLeibniz R) (CyclicLeibniz R) where
  bracket x y := mk 0 (x.1 * y.1)

/-- Explicit formula for the bracket on `CyclicLeibniz R`. -/
theorem bracket_def (x y : CyclicLeibniz R) : (⁅x, y⁆ : CyclicLeibniz R) = mk 0 (x.1 * y.1) := rfl

/-- First coordinate of a bracket in `CyclicLeibniz R` vanishes. -/
@[simp] theorem fst_lie (x y : CyclicLeibniz R) : (⁅x, y⁆ : CyclicLeibniz R).1 = 0 := rfl

/-- Second coordinate of a bracket in `CyclicLeibniz R` is the product of first coordinates. -/
@[simp] theorem snd_lie (x y : CyclicLeibniz R) : (⁅x, y⁆ : CyclicLeibniz R).2 = x.1 * y.1 := rfl

/-- Bracket of two explicit pairs `mk a₁ b₁` and `mk a₂ b₂` in `CyclicLeibniz R`. -/
@[simp] theorem mk_lie_mk (a₁ b₁ a₂ b₂ : R) : ⁅mk a₁ b₁, mk a₂ b₂⁆ = mk 0 (a₁ * a₂) := rfl

/-- `LeftLeibnizRing` instance on `CyclicLeibniz R`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (CyclicLeibniz R) where
  add_lie x y z := Prod.ext (add_zero 0).symm (add_mul x.1 y.1 z.1)
  lie_add x y z := Prod.ext (add_zero 0).symm (mul_add x.1 y.1 z.1)
  leibniz_lie x y _ := Prod.ext (add_zero 0).symm <| by change x.1 * 0 = 0 * _ + y.1 * 0; simp

/-- `LeftLeibnizAlgebra R` instance on `CyclicLeibniz R`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (CyclicLeibniz R) where
  smul_lie r x y := Prod.ext (smul_zero r).symm (smul_mul_assoc r x.1 y.1)
  lie_smul r x y := Prod.ext (smul_zero r).symm (mul_smul_comm r x.1 y.1)

variable (R) in
/-- For every commutative ring `R`, `leibnizKernel R (CyclicLeibniz R)` equals `{0} × R`, i.e.,
`LinearMap.range (CyclicLeibniz.inr R)`. -/
theorem leibnizKernel_eq_inr_range :
    LeftLeibnizAlgebra.leibnizKernel R (CyclicLeibniz R) = LinearMap.range (inr R) := by
  apply le_antisymm
  · rw [LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩; exact ⟨x.1 * x.1, rfl⟩
  · rintro _ ⟨b, rfl⟩
    have h10 : mk 0 (1 : R) ∈ LeftLeibnizAlgebra.leibnizKernel R (CyclicLeibniz R) := by
      simpa using LeftLeibnizAlgebra.lie_self_mem_leibnizKernel (R := R) (mk (1 : R) 0)
    have hb : b • mk 0 (1 : R) = inr R b := Prod.ext (smul_zero b) (mul_one b)
    rw [← hb]; exact Submodule.smul_mem _ b h10

/-- Over any nontrivial commutative ring `R`, `CyclicLeibniz R` has a nonzero diagonal bracket. -/
theorem exists_lie_self_ne_zero [Nontrivial R] : ∃ x : CyclicLeibniz R, ⁅x, x⁆ ≠ 0 := by
  refine ⟨mk 1 0, fun h ↦ one_ne_zero (α := R) ?_⟩
  have h1 : (1 : R) * 1 = 0 := congrArg Prod.snd h
  rwa [mul_one] at h1

/-- Over any nontrivial commutative ring `R`, `leibnizKernel R (CyclicLeibniz R) ≠ ⊥`, so
`CyclicLeibniz R` is not a Lie algebra. -/
theorem leibnizKernel_ne_bot [Nontrivial R] :
    LeftLeibnizAlgebra.leibnizKernel R (CyclicLeibniz R) ≠ ⊥ := by
  rw [ne_eq, LeftLeibnizAlgebra.leibnizKernel_eq_bot_iff, not_forall]
  exact exists_lie_self_ne_zero

end AlgebraStructure

section AbelianCocycleWitness

variable (R : Type u) [CommRing R]

attribute [local instance] LieRing.ofAssociativeRing

/-- On the abelian rank-`1` Lie algebra `R` with trivial symmetric bimodule `R`, the multiplication
bilinear form `LinearMap.mul R R` satisfies `d2 (LinearMap.mul R R) = 0`. -/
@[simp] theorem d2_mul_eq_zero :
    (LeibnizBimodule.trivial R R R).d2 (LinearMap.mul R R) = 0 := by
  apply LinearMap.ext; intro a₁; apply LinearMap.ext; intro a₂; apply LinearMap.ext; intro a₃
  have hcomm : ∀ x y : R, (⁅x, y⁆ : R) = 0 := fun x y ↦ sub_eq_zero.mpr (mul_comm x y)
  simp [LeibnizBimodule.d2_apply, hcomm]

/-- `LinearMap.mul R R` lies in `ker (LeibnizBimodule.trivial R R R).d2`. -/
theorem mul_mem_ker_d2 : LinearMap.mul R R ∈ LinearMap.ker (LeibnizBimodule.trivial R R R).d2 :=
  d2_mul_eq_zero R

/-- Over a nontrivial commutative ring `R`, the multiplication `2`-cocycle `LinearMap.mul R R` on
the abelian Lie algebra `R` with trivial bimodule `R` is not a `2`-coboundary (`∉ range d1`). -/
theorem mul_notMem_range_d1 [Nontrivial R] :
    LinearMap.mul R R ∉ LinearMap.range (LeibnizBimodule.trivial R R R).d1 := by
  rintro ⟨f, hf⟩
  have h11 : (LeibnizBimodule.trivial R R R).d1 f 1 1 = LinearMap.mul R R 1 1 :=
    DFunLike.congr_fun (DFunLike.congr_fun hf 1) 1
  have hcomm1 : (⁅(1 : R), (1 : R)⁆ : R) = 0 := sub_self (1 * 1)
  simp only [LeibnizBimodule.d1_apply, LeibnizBimodule.trivial_lact, LeibnizBimodule.trivial_ract,
    LinearMap.zero_apply, hcomm1, map_zero, add_zero, sub_zero, LinearMap.mul_apply', mul_one]
    at h11
  exact zero_ne_one h11

/-- Over a nontrivial commutative ring `R`, `LinearMap.mul R R` defines a nonzero cohomology class
in `(LeibnizBimodule.trivial R R R).HL2`. -/
theorem mkHL2_mul_ne_zero [Nontrivial R] :
    (LeibnizBimodule.trivial R R R).mkHL2 (LinearMap.mul R R) (d2_mul_eq_zero R) ≠ 0 :=
  fun h ↦ mul_notMem_range_d1 R ((LeibnizBimodule.mkHL2_eq_zero_iff _ _ _).mp h)

/-- `CyclicLeibniz R` is canonically isomorphic as a left Leibniz `R`-algebra to the split abelian
extension of `R` by the trivial symmetric bimodule `R` via the cocycle `LinearMap.mul R R`. -/
def equivCocycleExtMul :
    LeibnizEquiv R (CyclicLeibniz R)
      ((LeibnizBimodule.trivial R R R).CocycleExt ⟨LinearMap.mul R R, mul_mem_ker_d2 R⟩) where
  toLinearEquiv := LinearEquiv.refl R (R × R)
  map_lie' x y := Prod.ext (sub_eq_zero.mpr (mul_comm x.1 y.1)).symm <| by
    change x.1 * y.1 =
      (LeibnizBimodule.trivial R R R).lact x.1 y.2 +
        (LeibnizBimodule.trivial R R R).ract x.2 y.1 + LinearMap.mul R R x.1 y.1
    simp

/-- Underlying function of `equivCocycleExtMul R` is the identity on `R × R`. -/
@[simp] theorem equivCocycleExtMul_apply (x : CyclicLeibniz R) : equivCocycleExtMul R x = x := rfl

/-- Over any nontrivial commutative ring `R`, there exist symmetric non-antisymmetric and
antisymmetric non-symmetric Leibniz bimodules over `R`. -/
theorem exists_symmetric_and_antisymmetric_separation [Nontrivial R] :
    (∃ B : LeibnizBimodule R R R, B.IsSymmetric ∧ ¬ B.IsAntisymmetric) ∧
      (∃ B : LeibnizBimodule R R R, B.IsAntisymmetric ∧ ¬ B.IsSymmetric) := by
  have hcomm : ∀ x y : R, (⁅x, y⁆ : R) = 0 := fun x y ↦ sub_eq_zero.mpr (mul_comm x y)
  refine ⟨⟨{ lact := LinearMap.mul R R
             ract := -LinearMap.mul R R
             lact_lact := fun x y m ↦ by
               simp only [hcomm, LinearMap.mul_apply', map_zero, LinearMap.zero_apply, zero_add]
               exact mul_left_comm x y m
             lact_ract := fun x y m ↦ by
               simp only [hcomm, LinearMap.mul_apply', LinearMap.neg_apply, mul_neg, mul_zero,
                 neg_zero, add_zero, neg_inj]
               exact (mul_assoc x m y).symm
             ract_lie := fun x y m ↦ by
               simp only [hcomm, LinearMap.mul_apply', LinearMap.neg_apply, mul_zero, neg_zero,
                 neg_mul, neg_neg, mul_neg]
               rw [mul_comm m x, mul_assoc x m y, add_neg_cancel] },
      fun x m ↦ by
        change x * m + -(m * x) = 0
        rw [mul_comm m x, add_neg_cancel],
      fun hanti ↦ by simpa using hanti 1 1⟩,
    ⟨{ lact := LinearMap.mul R R
       ract := 0
       lact_lact := fun x y m ↦ by
         simp only [hcomm, LinearMap.mul_apply', map_zero, LinearMap.zero_apply, zero_add]
         exact mul_left_comm x y m
       lact_ract := fun _ _ _ ↦ by simp
       ract_lie := fun _ _ _ ↦ by simp [hcomm] },
      fun _ _ ↦ rfl, fun hsym ↦ by simpa using hsym 1 1⟩⟩

/-- Counterexample over `ℤ` showing that when `ω - ω' = B.d1 h` (with `h = LinearMap.id`, `ω' = 0`,
and `ω = LinearMap.mul ℤ ℤ` on the scalar antisymmetric `ℤ`-bimodule `ℤ` over abelian `ℤ`), the
positive shear `(x, m) ↦ (x, m + h x)` does not preserve brackets from `B.AbelianExt ω'` to
`B.AbelianExt ω`. -/
theorem shear_add_not_map_lie_of_sub_eq_d1_int :
    ∃ (B : LeibnizBimodule ℤ ℤ ℤ) (ω ω' : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ) (h : ℤ →ₗ[ℤ] ℤ),
      B.d2 ω = 0 ∧ B.d2 ω' = 0 ∧ ω - ω' = B.d1 h ∧
        ¬ ∀ u v : B.AbelianExt ω',
          B.shearLinearEquiv ω' ω h ⁅u, v⁆ =
            ⁅B.shearLinearEquiv ω' ω h u, B.shearLinearEquiv ω' ω h v⁆ := by
  have hcomm : ∀ x y : ℤ, (⁅x, y⁆ : ℤ) = 0 := fun x y ↦ sub_eq_zero.mpr (mul_comm x y)
  let B : LeibnizBimodule ℤ ℤ ℤ :=
    { lact := LinearMap.mul ℤ ℤ
      ract := 0
      lact_lact := fun x y m ↦ by
        simp only [hcomm, LinearMap.mul_apply', map_zero, LinearMap.zero_apply, zero_add]
        exact mul_left_comm x y m
      lact_ract := fun _ _ _ ↦ by simp
      ract_lie := fun _ _ _ ↦ by simp [hcomm] }
  refine ⟨B, LinearMap.mul ℤ ℤ, 0, LinearMap.id, ?_, map_zero B.d2, ?_, ?_⟩
  · have hd1 : B.d1 LinearMap.id = LinearMap.mul ℤ ℤ := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      simp [B, LeibnizBimodule.d1_apply, hcomm]
    rw [← hd1]; exact B.d2_d1_apply LinearMap.id
  · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    simp [B, LeibnizBimodule.d1_apply, hcomm]
  · intro hlie
    have h11 := congrArg Prod.snd (hlie ((1 : ℤ), (0 : ℤ)) ((1 : ℤ), (0 : ℤ)))
    have hc1 : (⁅(1 : ℤ), (1 : ℤ)⁆ : ℤ) = 0 := hcomm 1 1
    change ((0 : ℤ) + 0 + 0) + (⁅(1 : ℤ), (1 : ℤ)⁆ : ℤ) =
      (1 : ℤ) * (0 + 1) + 0 + 1 * 1 at h11
    rw [hc1] at h11; omega

end AbelianCocycleWitness

end CyclicLeibniz
