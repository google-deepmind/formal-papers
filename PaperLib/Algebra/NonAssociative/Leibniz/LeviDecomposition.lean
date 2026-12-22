/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.NonAssociative.Leibniz.Liezation
public import Mathlib.Algebra.Lie.Killing

import TauCeti.Algebra.Lie.LeviDecomposition.Solvable

/-!
# Hemisemidirect Products, Semisimplicity, and Barnes's Levi Decomposition

This module constructs the right Leibniz hemisemidirect product `SemiDirect R G V` (`G ⋉ V`) of a
Lie algebra `G` and a left `G`-module `V`, defines semisimplicity, simplicity, decomposability,
indecomposability, and the solvable radical of right Leibniz algebras, and proves Barnes's
splitting theorem for Killing Lie-zations, Barnes's Levi decomposition theorem for
finite-dimensional right Leibniz algebras over fields of characteristic zero, and the
characterization of semisimple hemisemidirect products, under standard Lean axioms.

## Main definitions

- `RightLeibnizAlgebra.SemiDirect`, `RightLeibnizAlgebra.SemiDirect.rightAct`,
  `RightLeibnizAlgebra.SemiDirect.linearEquiv`, `RightLeibnizAlgebra.SemiDirect.inl`,
  `RightLeibnizAlgebra.SemiDirect.inr`, `RightLeibnizAlgebra.SemiDirect.fstHom`,
  `RightLeibnizAlgebra.SemiDirect.sndLinear`: right hemisemidirect product `G ⋉ V` with bracket
  `⁅(g₁, v₁), (g₂, v₂)⁆ = (⁅g₁, g₂⁆, -⁅g₂, v₁⁆)`.
- `RightLeibnizAlgebra.IsSemisimple`, `RightLeibnizAlgebra.IsSimple`,
  `RightLeibnizAlgebra.IsDecomposable`, `RightLeibnizAlgebra.IsIndecomposable`,
  `RightLeibnizAlgebra.radical`: semisimplicity, simplicity, indecomposability, and solvable
  radical of right Leibniz algebras.
- `RightLeibnizSubalgebra.leibnizKernelLieRingModule`,
  `RightLeibnizSubalgebra.leibnizKernelLieModule`: Lie module action of a subalgebra disjoint from
  the Leibniz kernel on `leibnizKernel R A`.

## Main results

- `RightLeibnizAlgebra.IsSimple.isSemisimple`, `RightLeibnizAlgebra.IsSimple.isIndecomposable`,
  `RightLeibnizAlgebra.isSemisimple_iff_radical_eq_leibnizKernelIdeal`: basic properties of
  simplicity, semisimplicity, and the solvable radical.
- `RightLeibnizAlgebra.exists_isCompl_subalgebra_of_isKilling`,
  `RightLeibnizAlgebra.subalgebraLieEquivLiezationOfIsCompl`,
  `RightLeibnizAlgebra.semiDirectEquivOfIsCompl`,
  `RightLeibnizAlgebra.exists_semiDirectEquiv_of_isKilling`,
  `RightLeibnizAlgebra.exists_semiDirectEquiv_of_isSemisimple`,
  `RightLeibnizAlgebra.barnes_levi_decomposition`: Barnes's splitting and Levi decomposition
  theorems.
- `RightLeibnizAlgebra.leibnizKernel_semiDirect_eq_range_inr`,
  `RightLeibnizAlgebra.isSemisimple_semiDirect_iff`,
  `RightLeibnizAlgebra.isSemisimple_semiDirect_self`,
  `RightLeibnizAlgebra.leibnizKernel_semiDirect_self_ne_bot`,
  `RightLeibnizAlgebra.not_isSemisimple_rightLeibnizWitness`: semisimplicity of hemisemidirect
  products and non-Lie / nilpotent witnesses.

## References

- D. W. Barnes, *On Levi's theorem for Leibniz algebras*, Bull. Aust. Math. Soc. **86** (2012),
  no. 2, 184–185, doi:10.1017/S0004972711002954.
- J.-L. Loday, *Une version non commutative des algèbres de Lie: les algèbres de Leibniz*,
  Enseign. Math. (2) **39** (1993), no. 3–4, 269–293.
* Ivan Kaygorodov, Karimbergen Kudaybergenov, Inomjon Yuldashev, *Local derivations of
  semisimple Leibniz algebras*, arXiv:2202.00305 (2022) (source licensed under CC0 1.0).
-/

public section

universe u v w

namespace RightLeibnizAlgebra

/-! ### Right hemisemidirect product `G ⋉ V` -/

/-- The right Leibniz hemisemidirect product `G ⋉ V` of a Lie `R`-algebra `G` and a left
`G`-module `V`, with bracket `⁅(g₁, v₁), (g₂, v₂)⁆ = (⁅g₁, g₂⁆, -⁅g₂, v₁⁆)`. -/
structure SemiDirect (R : Type w) (G : Type u) (V : Type v) where
  /-- Component in the Lie algebra `G`. -/
  fst : G
  /-- Component in the module `V`. -/
  snd : V

namespace SemiDirect

/-- Extensionality for `SemiDirect R G V`. -/
@[ext]
theorem ext {R : Type w} {G : Type u} {V : Type v} {x y : SemiDirect R G V}
    (hfst : x.fst = y.fst) (hsnd : x.snd = y.snd) : x = y := by
  cases x; cases y; simp_all

section Defs

variable {G : Type u} {V : Type v}

/-- Right action `(v, g) ↦ -⁅g, v⁆` induced by a left `LieRingModule G V`. -/
@[expose]
def rightAct [Bracket G V] [Neg V] (v : V) (g : G) : V := -⁅g, v⁆

/-- Definitional formula for `SemiDirect.rightAct`. -/
theorem rightAct_def [Bracket G V] [Neg V] (v : V) (g : G) :
    rightAct v g = -⁅g, v⁆ := rfl

@[simp] theorem rightAct_self [LieRing G] (x g : G) : rightAct x g = ⁅x, g⁆ := by
  rw [rightAct_def, lie_skew]

variable (R : Type w) [AddCommGroup G] [AddCommGroup V]

/-- Zero element of `SemiDirect R G V`. -/
instance instZero : Zero (SemiDirect R G V) := ⟨⟨0, 0⟩⟩

/-- Componentwise addition on `SemiDirect R G V`. -/
instance instAdd : Add (SemiDirect R G V) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- Componentwise negation on `SemiDirect R G V`. -/
instance instNeg : Neg (SemiDirect R G V) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Componentwise subtraction on `SemiDirect R G V`. -/
instance instSub : Sub (SemiDirect R G V) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- `SemiDirect R G V` is inhabited by `0`. -/
instance instInhabited : Inhabited (SemiDirect R G V) := ⟨0⟩

@[simp] theorem zero_fst : (0 : SemiDirect R G V).fst = 0 := rfl

@[simp] theorem zero_snd : (0 : SemiDirect R G V).snd = 0 := rfl

@[simp] theorem add_fst (x y : SemiDirect R G V) : (x + y).fst = x.fst + y.fst := rfl

@[simp] theorem add_snd (x y : SemiDirect R G V) : (x + y).snd = x.snd + y.snd := rfl

@[simp] theorem neg_fst (x : SemiDirect R G V) : (-x).fst = -x.fst := rfl

@[simp] theorem neg_snd (x : SemiDirect R G V) : (-x).snd = -x.snd := rfl

@[simp] theorem sub_fst (x y : SemiDirect R G V) : (x - y).fst = x.fst - y.fst := rfl

@[simp] theorem sub_snd (x y : SemiDirect R G V) : (x - y).snd = x.snd - y.snd := rfl

/-- `AddCommGroup` instance on `SemiDirect R G V`. -/
instance instAddCommGroup : AddCommGroup (SemiDirect R G V) where
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

variable [CommRing R] [Module R G] [Module R V]

/-- Componentwise scalar multiplication by `R` on `SemiDirect R G V`. -/
instance instSMul : SMul R (SemiDirect R G V) := ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

@[simp] theorem smul_fst (r : R) (x : SemiDirect R G V) : (r • x).fst = r • x.fst := rfl

@[simp] theorem smul_snd (r : R) (x : SemiDirect R G V) : (r • x).snd = r • x.snd := rfl

/-- `Module R` instance on `SemiDirect R G V`. -/
instance instModule : Module R (SemiDirect R G V) where
  one_smul _ := ext (one_smul R _) (one_smul R _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul R _) (zero_smul R _)

end Defs

section LinearMaps

variable (R : Type w) (G : Type u) (V : Type v) [CommRing R]
  [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V]

/-- `R`-linear equivalence between `SemiDirect R G V` and `G × V`. -/
@[expose]
def linearEquiv : SemiDirect R G V ≃ₗ[R] G × V where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical inclusion `V →ₗ[R] SemiDirect R G V` of the module factor. -/
@[expose]
def inr : V →ₗ[R] SemiDirect R G V where
  toFun v := ⟨0, v⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Canonical linear projection `SemiDirect R G V →ₗ[R] V` onto the module factor. -/
@[expose]
def sndLinear : SemiDirect R G V →ₗ[R] V where
  toFun x := x.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R G V}

@[simp] theorem linearEquiv_apply (x : SemiDirect R G V) :
    linearEquiv R G V x = (x.fst, x.snd) := rfl

@[simp] theorem linearEquiv_symm_apply (p : G × V) :
    (linearEquiv R G V).symm p = ⟨p.1, p.2⟩ := rfl

/-- Module finiteness of `G` and `V` transfers to `SemiDirect R G V`. -/
instance instModuleFinite [Module.Finite R G] [Module.Finite R V] :
    Module.Finite R (SemiDirect R G V) :=
  Module.Finite.equiv (linearEquiv R G V).symm

@[simp] theorem inr_apply (v : V) : inr R G V v = ⟨0, v⟩ := rfl

@[simp] theorem sndLinear_apply (x : SemiDirect R G V) : sndLinear R G V x = x.snd := rfl

/-- The linear map `SemiDirect.inr R G V` is injective. -/
theorem inr_injective : Function.Injective (inr R G V) :=
  fun _ _ h ↦ congrArg SemiDirect.snd h

end LinearMaps

section AlgebraStructure

variable {R : Type w} {G : Type u} {V : Type v}
  [LieRing G] [AddCommGroup V] [LieRingModule G V]

/-- Right Leibniz bracket `⁅(g₁, v₁), (g₂, v₂)⁆ = (⁅g₁, g₂⁆, -⁅g₂, v₁⁆)` on
`SemiDirect R G V`. -/
instance instBracket : Bracket (SemiDirect R G V) (SemiDirect R G V) where
  bracket x y := ⟨⁅x.fst, y.fst⁆, rightAct x.snd y.fst⟩

/-- Definitional formula for the bracket on `SemiDirect R G V`. -/
theorem bracket_def (x y : SemiDirect R G V) :
    (⁅x, y⁆ : SemiDirect R G V) = ⟨⁅x.fst, y.fst⁆, rightAct x.snd y.fst⟩ := rfl

@[simp] theorem bracket_fst (x y : SemiDirect R G V) :
    (⁅x, y⁆ : SemiDirect R G V).fst = ⁅x.fst, y.fst⁆ := rfl

@[simp] theorem bracket_snd (x y : SemiDirect R G V) :
    (⁅x, y⁆ : SemiDirect R G V).snd = rightAct x.snd y.fst := rfl

/-- `RightLeibnizRing` instance on `SemiDirect R G V`. -/
instance instRightLeibnizRing : RightLeibnizRing (SemiDirect R G V) where
  add_lie _ _ _ := by
    ext; · simp [add_lie]
    · simp only [bracket_snd, add_snd, rightAct_def, lie_add]; abel
  lie_add _ _ _ := by
    ext; · simp [lie_add]
    · simp only [bracket_snd, add_fst, add_snd, rightAct_def, add_lie]; abel
  lie_leibniz x y z := by
    ext
    · simp only [bracket_fst, sub_fst]
      rw [leibniz_lie, ← lie_skew ⁅x.fst, z.fst⁆ y.fst, sub_neg_eq_add]
    · simp only [bracket_snd, bracket_fst, rightAct_def, sub_snd, lie_lie, lie_neg, neg_sub,
        neg_neg]

variable [CommRing R] [LieAlgebra R G] [Module R V] [LieModule R G V]

/-- `RightLeibnizAlgebra R` instance on `SemiDirect R G V`. -/
instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (SemiDirect R G V) where
  smul_lie _ _ _ := by ext <;> simp [rightAct_def, lie_smul]
  lie_smul _ _ _ := by ext <;> simp [rightAct_def, smul_lie]

variable (R G V)

/-- Canonical inclusion `G → SemiDirect R G V` as a homomorphism of right Leibniz algebras. -/
@[expose]
def inl : RightLeibnizHom R G (SemiDirect R G V) where
  toFun g := ⟨g, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_lie' _ _ := by ext <;> simp [rightAct_def]

/-- Canonical projection `SemiDirect R G V → G` as a homomorphism of right Leibniz algebras. -/
@[expose]
def fstHom : RightLeibnizHom R (SemiDirect R G V) G where
  toFun x := x.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' _ _ := rfl

variable {R G V}

@[simp] theorem inl_apply (g : G) : inl R G V g = ⟨g, 0⟩ := rfl

@[simp] theorem fstHom_apply (x : SemiDirect R G V) : fstHom R G V x = x.fst := rfl

/-- The projection `SemiDirect.fstHom R G V` is surjective. -/
theorem fstHom_surjective : Function.Surjective (fstHom R G V) := fun g ↦ ⟨⟨g, 0⟩, rfl⟩

/-- The kernel of `SemiDirect.fstHom R G V` equals `LinearMap.range (SemiDirect.inr R G V)`. -/
theorem ker_fstHom_toSubmodule :
    (fstHom R G V).ker.toSubmodule = LinearMap.range (inr R G V) := by
  ext x
  simp only [RightLeibnizHom.ker_toSubmodule, LinearMap.mem_ker, RightLeibnizHom.coe_toLinearMap,
    fstHom_apply, LinearMap.mem_range, inr_apply]
  refine ⟨fun hx ↦ ⟨x.snd, by ext <;> simp [hx]⟩, fun ⟨v, hv⟩ ↦ by simp [← hv]⟩

end AlgebraStructure

end SemiDirect

/-! ### Semisimplicity, simplicity, indecomposability, and radical -/

section SemisimplicityAndRadical

variable (R : Type u) (A : Type v) [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- A right Leibniz `R`-algebra `A` is semisimple if its Lie-zation `Liezation R A` is a
semisimple Lie algebra. -/
@[expose]
def IsSemisimple : Prop := LieAlgebra.IsSemisimple R (Liezation R A)

/-- A right Leibniz `R`-algebra `A` is simple if its Lie-zation is a simple Lie algebra and its
only two-sided ideals are `⊥`, `leibnizKernelIdeal R A`, and `⊤`. -/
@[expose]
def IsSimple : Prop :=
  LieAlgebra.IsSimple R (Liezation R A) ∧
    ∀ I : RightLeibnizIdeal R A, I = ⊥ ∨ I = leibnizKernelIdeal R A ∨ I = ⊤

/-- A right Leibniz `R`-algebra `A` is decomposable if it admits two nonzero two-sided ideals
whose underlying submodules are complementary. -/
@[expose]
def IsDecomposable : Prop :=
  ∃ I₁ I₂ : RightLeibnizIdeal R A,
    I₁ ≠ ⊥ ∧ I₂ ≠ ⊥ ∧ IsCompl I₁.toSubmodule I₂.toSubmodule

/-- A right Leibniz `R`-algebra `A` is indecomposable if it is nontrivial and not decomposable. -/
@[expose]
def IsIndecomposable : Prop := Nontrivial A ∧ ¬ IsDecomposable R A

/-- The solvable radical of a right Leibniz `R`-algebra `A`, defined as the preimage of
`LieAlgebra.radical R (Liezation R A)` under `mkLiezation R A`. -/
@[expose]
def radical : RightLeibnizIdeal R A where
  toSubmodule :=
    (LieAlgebra.radical R (Liezation R A)).toSubmodule.comap (mkLiezation R A).toLinearMap
  lie_mem_left' {x y} hx := by
    change mkLiezation R A ⁅x, y⁆ ∈ LieAlgebra.radical R (Liezation R A)
    rw [RightLeibnizHom.map_lie, ← lie_skew]
    exact neg_mem ((LieAlgebra.radical R (Liezation R A)).lie_mem hx)
  lie_mem_right' {x y} hy := by
    change mkLiezation R A ⁅x, y⁆ ∈ LieAlgebra.radical R (Liezation R A)
    rw [RightLeibnizHom.map_lie]
    exact (LieAlgebra.radical R (Liezation R A)).lie_mem hy

variable {R A}

/-- Definitional characterization of `RightLeibnizAlgebra.IsSemisimple`. -/
theorem isSemisimple_def : IsSemisimple R A = LieAlgebra.IsSemisimple R (Liezation R A) := rfl

@[simp] theorem isSemisimple_iff :
    IsSemisimple R A ↔ LieAlgebra.IsSemisimple R (Liezation R A) := Iff.rfl

/-- Definitional characterization of `RightLeibnizAlgebra.IsSimple`. -/
theorem isSimple_def :
    IsSimple R A = (LieAlgebra.IsSimple R (Liezation R A) ∧
      ∀ I : RightLeibnizIdeal R A, I = ⊥ ∨ I = leibnizKernelIdeal R A ∨ I = ⊤) := rfl

@[simp] theorem isSimple_iff :
    IsSimple R A ↔ LieAlgebra.IsSimple R (Liezation R A) ∧
      ∀ I : RightLeibnizIdeal R A, I = ⊥ ∨ I = leibnizKernelIdeal R A ∨ I = ⊤ := Iff.rfl

/-- Definitional characterization of `RightLeibnizAlgebra.IsDecomposable`. -/
theorem isDecomposable_def :
    IsDecomposable R A = (∃ I₁ I₂ : RightLeibnizIdeal R A,
      I₁ ≠ ⊥ ∧ I₂ ≠ ⊥ ∧ IsCompl I₁.toSubmodule I₂.toSubmodule) := rfl

@[simp] theorem isDecomposable_iff :
    IsDecomposable R A ↔ ∃ I₁ I₂ : RightLeibnizIdeal R A,
      I₁ ≠ ⊥ ∧ I₂ ≠ ⊥ ∧ IsCompl I₁.toSubmodule I₂.toSubmodule := Iff.rfl

/-- Definitional characterization of `RightLeibnizAlgebra.IsIndecomposable`. -/
theorem isIndecomposable_def : IsIndecomposable R A = (Nontrivial A ∧ ¬ IsDecomposable R A) := rfl

@[simp] theorem isIndecomposable_iff :
    IsIndecomposable R A ↔ Nontrivial A ∧ ¬ IsDecomposable R A := Iff.rfl

@[simp] theorem mem_radical_iff {x : A} :
    x ∈ radical R A ↔ mkLiezation R A x ∈ LieAlgebra.radical R (Liezation R A) := Iff.rfl

/-- The Leibniz kernel ideal is always contained in the radical. -/
theorem leibnizKernelIdeal_le_radical : leibnizKernelIdeal R A ≤ radical R A := fun u hu ↦ by
  rw [mem_radical_iff, mkLiezation_eq_zero_iff.mpr hu]; exact zero_mem _

/-- The underlying submodule of `leibnizKernel R A` is contained in `radical R A`. -/
theorem leibnizKernel_le_radical : leibnizKernel R A ≤ (radical R A).toSubmodule :=
  leibnizKernelIdeal_le_radical

/-- The radical equals `leibnizKernelIdeal R A` if and only if `Liezation R A` has trivial
radical. -/
theorem radical_eq_leibnizKernelIdeal_iff :
    radical R A = leibnizKernelIdeal R A ↔ LieAlgebra.HasTrivialRadical R (Liezation R A) := by
  refine ⟨fun h ↦ ⟨eq_bot_iff.mpr fun q hq ↦ ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := mkLiezation_surjective q
    change mkLiezation R A x = 0
    rw [mkLiezation_eq_zero_iff, ← mem_leibnizKernelIdeal, ← h]; exact hq
  · refine le_antisymm (fun x hx ↦ ?_) leibnizKernelIdeal_le_radical
    rw [mem_radical_iff, h.radical_eq_bot, LieSubmodule.mem_bot, mkLiezation_eq_zero_iff] at hx
    exact hx

/-- Every simple right Leibniz algebra is semisimple. -/
theorem IsSimple.isSemisimple (h : IsSimple R A) : IsSemisimple R A := by
  let _ := h.1
  exact isSemisimple_iff.mpr inferInstance

/-- Every simple right Leibniz algebra is indecomposable. -/
theorem IsSimple.isIndecomposable (h : IsSimple R A) : IsIndecomposable R A := by
  have _ : Nontrivial (Liezation R A) := @LieAlgebra.IsSimple.nontrivial R _ _ _ _ h.1
  obtain ⟨q₁, q₂, hq⟩ := exists_pair_ne (Liezation R A)
  obtain ⟨x₁, rfl⟩ := mkLiezation_surjective q₁
  obtain ⟨x₂, rfl⟩ := mkLiezation_surjective q₂
  have hntA : Nontrivial A := ⟨⟨x₁, x₂, fun hxy ↦ hq (congrArg (mkLiezation R A) hxy)⟩⟩
  refine ⟨hntA, fun ⟨I₁, I₂, hI₁, hI₂, hcompl⟩ ↦ ?_⟩
  rcases h.2 I₁ with rfl | hK₁ | rfl
  · exact hI₁ rfl
  · rcases h.2 I₂ with rfl | hK₂ | rfl
    · exact hI₂ rfl
    · exact hI₁ (RightLeibnizIdeal.toSubmodule_injective
        (by simpa [hK₁, hK₂] using hcompl.disjoint.eq_bot))
    · exact hI₁ (RightLeibnizIdeal.toSubmodule_injective
        (by simpa [RightLeibnizIdeal.top_toSubmodule] using hcompl.disjoint.eq_bot))
  · exact hI₂ (RightLeibnizIdeal.toSubmodule_injective
      (by simpa [RightLeibnizIdeal.top_toSubmodule] using hcompl.disjoint.eq_bot))

/-- Over a field of characteristic zero, a finite-dimensional right Leibniz algebra is semisimple
if and only if `radical K B = leibnizKernelIdeal K B`. -/
theorem isSemisimple_iff_radical_eq_leibnizKernelIdeal {K : Type u} {B : Type v} [Field K]
    [CharZero K] [RightLeibnizRing B] [RightLeibnizAlgebra K B] [FiniteDimensional K B] :
    IsSemisimple K B ↔ radical K B = leibnizKernelIdeal K B := by
  rw [radical_eq_leibnizKernelIdeal_iff, isSemisimple_iff]
  refine ⟨fun h ↦ by let _ := h; infer_instance, fun h ↦ ?_⟩
  let _ := h
  have : LieAlgebra.IsKilling K (Liezation K B) := inferInstance
  exact inferInstance

end SemisimplicityAndRadical

end RightLeibnizAlgebra

/-! ### Barnes's Levi theorem and hemisemidirect characterization -/

namespace RightLeibnizSubalgebra

/-- Every right Leibniz subalgebra of a finite-dimensional algebra over a field is
finite-dimensional. -/
instance instFiniteDimensional {K : Type u} {A : Type v} [Field K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    (S : RightLeibnizSubalgebra K A) : FiniteDimensional K ↥S :=
  inferInstanceAs (FiniteDimensional K ↥S.toSubmodule)

section KernelAction

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- When `S` is disjoint from `leibnizKernel R A`, `↥S` acts on `leibnizKernel R A` as a
`LieRingModule` via `s • u = -⁅(u : A), (s : A)⁆`. -/
@[expose, instance_reducible]
def leibnizKernelLieRingModule (S : RightLeibnizSubalgebra R A)
    (hdisj : Disjoint (RightLeibnizAlgebra.leibnizKernel R A) S.toSubmodule) :
    @LieRingModule ↥S (RightLeibnizAlgebra.leibnizKernel R A)
      (S.toLieRingOfDisjoint hdisj) _ :=
  let _ : LieRing ↥S := S.toLieRingOfDisjoint hdisj
  { bracket := fun s u ↦
      ⟨-⁅u.val, s.val⁆, neg_mem
          (RightLeibnizAlgebra.lie_mem_leibnizKernel_of_mem_left u.property s.val)⟩
    add_lie := fun s₁ s₂ u ↦ Subtype.ext <| by
      change -⁅u.val, s₁.val + s₂.val⁆ = -⁅u.val, s₁.val⁆ + -⁅u.val, s₂.val⁆
      rw [RightLeibnizRing.lie_add]; abel
    lie_add := fun s u₁ u₂ ↦ Subtype.ext <| by
      change -⁅u₁.val + u₂.val, s.val⁆ = -⁅u₁.val, s.val⁆ + -⁅u₂.val, s.val⁆
      rw [RightLeibnizRing.add_lie]; abel
    leibniz_lie := fun s₁ s₂ u ↦ Subtype.ext <| by
      change -⁅-⁅u.val, s₂.val⁆, s₁.val⁆ = -⁅u.val, ⁅s₁.val, s₂.val⁆⁆ + -⁅-⁅u.val, s₁.val⁆, s₂.val⁆
      simp only [RightLeibnizRing.neg_lie, neg_neg, RightLeibnizRing.lie_leibniz]
      abel }

/-- When `S` is disjoint from `leibnizKernel R A`, `↥S` acts on `leibnizKernel R A` as a
`LieModule R`. -/
theorem leibnizKernelLieModule (S : RightLeibnizSubalgebra R A)
    (hdisj : Disjoint (RightLeibnizAlgebra.leibnizKernel R A) S.toSubmodule) :
    @LieModule R ↥S (RightLeibnizAlgebra.leibnizKernel R A) _ (S.toLieRingOfDisjoint hdisj)
      (S.toLieAlgebraOfDisjoint hdisj) _ _ (S.leibnizKernelLieRingModule hdisj) :=
  let _ : LieRing ↥S := S.toLieRingOfDisjoint hdisj
  let _ : LieAlgebra R ↥S := S.toLieAlgebraOfDisjoint hdisj
  let _ : LieRingModule ↥S (RightLeibnizAlgebra.leibnizKernel R A) :=
    S.leibnizKernelLieRingModule hdisj
  { smul_lie := fun r s u ↦ Subtype.ext <| by
      change -⁅u.val, r • s.val⁆ =
          r • (-⁅u.val, s.val⁆); rw [RightLeibnizAlgebra.lie_smul, smul_neg]
    lie_smul := fun r s u ↦ Subtype.ext <| by
      change -⁅r • u.val, s.val⁆ =
          r • (-⁅u.val, s.val⁆); rw [RightLeibnizAlgebra.smul_lie, smul_neg] }

end KernelAction

end RightLeibnizSubalgebra

namespace RightLeibnizAlgebra

section BarnesLevi

private theorem lieEquiv_isSemisimple {K : Type u} {L₁ : Type v} {L₂ : Type w} [Field K]
    [CharZero K] [LieRing L₁] [LieAlgebra K L₁] [FiniteDimensional K L₁]
    [LieRing L₂] [LieAlgebra K L₂] [FiniteDimensional K L₂]
    (e : L₁ ≃ₗ⁅K⁆ L₂) (h₁ : LieAlgebra.IsSemisimple K L₁) : LieAlgebra.IsSemisimple K L₂ := by
  let _ := h₁
  have : LieAlgebra.IsKilling K L₁ := inferInstance
  have : LieAlgebra.IsKilling K L₂ := LieAlgebra.isKilling_of_equiv e
  exact inferInstance

private theorem exists_subalgebra_isCompl_of_isKilling_quotient {K : Type u} {A : Type v}
    [Field K] [CharZero K] [RightLeibnizRing A] [RightLeibnizAlgebra K A]
    [FiniteDimensional K A] (J : RightLeibnizIdeal K A)
    (hle : leibnizKernel K A ≤ J.toSubmodule)
    (hann : J.toSubmodule ≤ rightAnnihilator K A)
    (hk :
      let _ := RightLeibnizIdeal.Quotient.toLieRingOfQuotient hle
      let _ := RightLeibnizIdeal.Quotient.toLieAlgebraOfQuotient hle
      LieAlgebra.IsKilling K (A ⧸ J)) :
    ∃ S : RightLeibnizSubalgebra K A, IsCompl J.toSubmodule S.toSubmodule := by
  let _instLR : LieRing (A ⧸ J) := RightLeibnizIdeal.Quotient.toLieRingOfQuotient hle
  let _instLA : LieAlgebra K (A ⧸ J) := RightLeibnizIdeal.Quotient.toLieAlgebraOfQuotient hle
  let _instKill : LieAlgebra.IsKilling K (A ⧸ J) := hk
  let actBil : (A ⧸ J) →ₗ[K] A →ₗ[K] A :=
    Submodule.liftQ J.toSubmodule
      { toFun := fun y ↦ -rightMul K A y
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.neg_apply, LinearMap.add_apply, rightMul_apply,
            RightLeibnizRing.lie_add]; abel
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [RightLeibnizAlgebra.lie_smul] }
      fun u hu ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun x ↦ by
        change -⁅x, u⁆ = 0; rw [hann hu x, neg_zero]
  have hact (y x : A) : actBil (J.mkQ y) x = -⁅x, y⁆ := rfl
  let _instLRM : LieRingModule (A ⧸ J) (AsLiezationModule K A) :=
    { bracket := fun q x ↦ ⟨actBil q x.val⟩
      add_lie := fun _ _ _ ↦ AsLiezationModule.ext (by simp [map_add])
      lie_add := fun _ _ _ ↦ AsLiezationModule.ext (by simp [map_add])
      leibniz_lie := fun q₁ q₂ x ↦ by
        obtain ⟨a, rfl⟩ := J.mkQ_surjective q₁; obtain ⟨b, rfl⟩ := J.mkQ_surjective q₂; ext
        change -⁅-⁅x.val, b⁆, a⁆ = -⁅x.val, ⁅a, b⁆⁆ + -⁅-⁅x.val, a⁆, b⁆
        simp only [RightLeibnizRing.neg_lie, neg_neg, RightLeibnizRing.lie_leibniz]; abel }
  let _instLM : LieModule K (A ⧸ J) (AsLiezationModule K A) :=
    { smul_lie := fun r q x ↦ AsLiezationModule.ext
        (by change actBil (r • q) x.val = r • actBil q x.val; simp)
      lie_smul := fun r q x ↦ AsLiezationModule.ext
        (by change actBil q (r • x.val) = r • actBil q x.val; simp) }
  let J_mod : LieSubmodule K (A ⧸ J) (AsLiezationModule K A) :=
    { toSubmodule := J.toSubmodule.map (AsLiezationModule.linearEquiv K A).symm.toLinearMap
      lie_mem := fun {q x} hx ↦ by
        obtain ⟨y, rfl⟩ := J.mkQ_surjective q; obtain ⟨u, hu, rfl⟩ := hx
        exact ⟨-⁅u, y⁆, neg_mem (J.lie_mem_left hu), AsLiezationModule.ext (hact y u).symm⟩ }
  obtain ⟨S_mod, hcompl_mod⟩ := TauCeti.exists_isCompl_of_isKilling J_mod
  let S : RightLeibnizSubalgebra K A :=
    { toSubmodule := S_mod.toSubmodule.map (AsLiezationModule.linearEquiv K A).toLinearMap
      lie_mem' := fun {x y} hx hy ↦ by
        obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', _, rfl⟩ := hy
        refine ⟨-⁅J.mkQ y'.val, x'⁆, neg_mem (S_mod.lie_mem hx'), ?_⟩
        change -(actBil (J.mkQ y'.val) x'.val) = ⁅x'.val, y'.val⁆; rw [hact, neg_neg] }
  have hJ : J.toSubmodule =
      J_mod.toSubmodule.map (AsLiezationModule.linearEquiv K A).toLinearMap := by
    ext x; simp only [J_mod, Submodule.mem_map]
    exact ⟨fun hx ↦ ⟨⟨x⟩, ⟨x, hx, rfl⟩, rfl⟩, fun ⟨_, ⟨u, hu, rfl⟩, hux⟩ ↦ hux ▸ hu⟩
  exact ⟨S, hJ ▸ (OrderIso.isCompl_iff (Submodule.orderIsoMapComap
    (AsLiezationModule.linearEquiv K A))).mp (LieSubmodule.isCompl_toSubmodule.mpr hcompl_mod)⟩

/-- **Barnes's splitting theorem (Killing case).** Over a field of characteristic zero, if
`Liezation K A` has nondegenerate Killing form, then `leibnizKernel K A` admits a complementary
right Leibniz subalgebra `S`. -/
theorem exists_isCompl_subalgebra_of_isKilling {K : Type u} {A : Type v} [Field K] [CharZero K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    [LieAlgebra.IsKilling K (Liezation K A)] :
    ∃ S : RightLeibnizSubalgebra K A, IsCompl (leibnizKernel K A) S.toSubmodule := by
  obtain ⟨S_mod, hcompl_mod⟩ :=
    TauCeti.exists_isCompl_of_isKilling (AsLiezationModule.leibnizKernelLieSubmodule K A)
  let S : RightLeibnizSubalgebra K A :=
    { toSubmodule := S_mod.toSubmodule.map (AsLiezationModule.linearEquiv K A).toLinearMap
      lie_mem' := fun {x y} hx hy ↦ by
        obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', _, rfl⟩ := hy
        exact ⟨-⁅mkLiezation K A y'.val, x'⁆, neg_mem (S_mod.lie_mem hx'), by simp⟩ }
  have hK : leibnizKernel K A = (AsLiezationModule.leibnizKernelLieSubmodule K A).toSubmodule.map
      (AsLiezationModule.linearEquiv K A).toLinearMap := by
    ext x; simp only [Submodule.mem_map, LieSubmodule.mem_toSubmodule,
      AsLiezationModule.mem_leibnizKernelLieSubmodule, LinearEquiv.coe_toLinearMap,
      AsLiezationModule.linearEquiv_apply]
    exact ⟨fun hx ↦ ⟨⟨x⟩, hx, rfl⟩, fun ⟨_, hy, rfl⟩ ↦ hy⟩
  exact ⟨S, hK ▸ (OrderIso.isCompl_iff (Submodule.orderIsoMapComap
    (AsLiezationModule.linearEquiv K A))).mp (LieSubmodule.isCompl_toSubmodule.mpr hcompl_mod)⟩

/-- If a right Leibniz subalgebra `S` complements `leibnizKernel R A`, then `mkLiezation R A`
restricts to a Lie algebra equivalence `↥S ≃ₗ⁅R⁆ Liezation R A`. -/
@[expose]
noncomputable def subalgebraLieEquivLiezationOfIsCompl {R : Type u} {A : Type v} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] (S : RightLeibnizSubalgebra R A)
    (h : IsCompl (leibnizKernel R A) S.toSubmodule) :
    let _ := S.toLieRingOfDisjoint h.disjoint
    let _ := S.toLieAlgebraOfDisjoint h.disjoint
    ↥S ≃ₗ⁅R⁆ Liezation R A :=
  let _ := S.toLieRingOfDisjoint h.disjoint
  let _ := S.toLieAlgebraOfDisjoint h.disjoint
  { (Submodule.quotientEquivOfIsCompl (leibnizKernel R A) S.toSubmodule h).symm with
    map_lie' := fun {_ _} ↦ rfl }

@[simp] theorem subalgebraLieEquivLiezationOfIsCompl_apply {R : Type u} {A : Type v}
    [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    (S : RightLeibnizSubalgebra R A) (h : IsCompl (leibnizKernel R A) S.toSubmodule) (s : S) :
    subalgebraLieEquivLiezationOfIsCompl S h s = mkLiezation R A (s : A) := rfl

/-- If a right Leibniz subalgebra `S` complements `leibnizKernel R A`, then `A` is isomorphic as a
right Leibniz algebra to `SemiDirect R ↥S (leibnizKernel R A)`. -/
@[expose]
noncomputable def semiDirectEquivOfIsCompl {R : Type u} {A : Type v} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] (S : RightLeibnizSubalgebra R A)
    (h : IsCompl (leibnizKernel R A) S.toSubmodule) :
    @RightLeibnizEquiv R (SemiDirect R ↥S (leibnizKernel R A)) A _
      (@SemiDirect.instRightLeibnizRing R ↥S (leibnizKernel R A)
        (S.toLieRingOfDisjoint h.disjoint) _ (S.leibnizKernelLieRingModule h.disjoint))
      (@SemiDirect.instRightLeibnizAlgebra R ↥S (leibnizKernel R A)
        (S.toLieRingOfDisjoint h.disjoint) _ (S.leibnizKernelLieRingModule h.disjoint) _
        (S.toLieAlgebraOfDisjoint h.disjoint) _ (S.leibnizKernelLieModule h.disjoint))
      _ _ :=
  let _ := S.toLieRingOfDisjoint h.disjoint
  let _ := S.toLieAlgebraOfDisjoint h.disjoint
  let _ := S.leibnizKernelLieRingModule h.disjoint
  let _ := S.leibnizKernelLieModule h.disjoint
  let fLin : SemiDirect R ↥S (leibnizKernel R A) →ₗ[R] A :=
    { toFun := fun x ↦ (x.fst : A) + (x.snd : A)
      map_add' := fun _ _ ↦ by
        simp only [SemiDirect.add_fst, SemiDirect.add_snd, AddMemClass.coe_add]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add] }
  let eProd : SemiDirect R ↥S (leibnizKernel R A) ≃ₗ[R] A :=
    LinearEquiv.ofBijective fLin
      ⟨fun x y hxy ↦ by
        have hs : (x.fst : A) - (y.fst : A) = (y.snd : A) - (x.snd : A) :=
          sub_eq_sub_iff_add_eq_add.mpr (by
            change (x.fst : A) + x.snd = y.fst + y.snd at hxy; rw [hxy, add_comm])
        have h0 : (x.fst : A) - (y.fst : A) = 0 :=
          Submodule.disjoint_def.mp h.disjoint _ (hs ▸ sub_mem y.snd.property x.snd.property)
            (sub_mem x.fst.property y.fst.property)
        exact SemiDirect.ext (Subtype.ext (sub_eq_zero.mp h0))
          (Subtype.ext (sub_eq_zero.mp (hs ▸ h0)).symm),
       fun a ↦ by
        obtain ⟨u, hu, s, hs, hus⟩ :=
          Submodule.mem_sup.mp (h.codisjoint.eq_top ▸ Submodule.mem_top (x := a))
        exact ⟨⟨⟨s, hs⟩, ⟨u, hu⟩⟩, by change s + u = a; rw [add_comm, hus]⟩⟩
  { toLinearEquiv := eProd
    map_lie' := fun x y ↦ by
      change ((⁅x.fst, y.fst⁆ : ↥S) : A) + ((-⁅y.fst, x.snd⁆ : leibnizKernel R A) : A) =
        ⁅(x.fst : A) + (x.snd : A), (y.fst : A) + (y.snd : A)⁆
      have h1 : ⁅(x.fst : A), (y.snd : A)⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel y.snd.property _
      have h2 : ⁅(x.snd : A), (y.snd : A)⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel y.snd.property _
      have hneg : ((-⁅y.fst, x.snd⁆ : leibnizKernel R A) : A) = ⁅(x.snd : A), (y.fst : A)⁆ := by
        change -(-⁅(x.snd : A), (y.fst : A)⁆) = _; rw [neg_neg]
      rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add, h1, h2,
        add_zero, add_zero, hneg]
      rfl }

@[simp] theorem semiDirectEquivOfIsCompl_apply {R : Type u} {A : Type v} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] (S : RightLeibnizSubalgebra R A)
    (h : IsCompl (leibnizKernel R A) S.toSubmodule)
    (x : SemiDirect R ↥S (leibnizKernel R A)) :
    semiDirectEquivOfIsCompl S h x = (x.fst : A) + (x.snd : A) := rfl

/-- Over a field of characteristic zero, a finite-dimensional right Leibniz algebra whose
Lie-zation is Killing is isomorphic to `SemiDirect K ↥S (leibnizKernel K A)`. -/
theorem exists_semiDirectEquiv_of_isKilling {K : Type u} {A : Type v} [Field K] [CharZero K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    [LieAlgebra.IsKilling K (Liezation K A)] :
    ∃ S : RightLeibnizSubalgebra K A, ∃ h : IsCompl (leibnizKernel K A) S.toSubmodule,
      let _ := S.toLieRingOfDisjoint h.disjoint
      let _ := S.toLieAlgebraOfDisjoint h.disjoint
      let _ := S.leibnizKernelLieRingModule h.disjoint
      let _ := S.leibnizKernelLieModule h.disjoint
      Nonempty (RightLeibnizEquiv K (SemiDirect K ↥S (leibnizKernel K A)) A) := by
  obtain ⟨S, h⟩ := exists_isCompl_subalgebra_of_isKilling (K := K) (A := A)
  exact ⟨S, h, ⟨semiDirectEquivOfIsCompl S h⟩⟩

/-- Over a field of characteristic zero, any finite-dimensional semisimple right Leibniz algebra
is isomorphic to `SemiDirect K ↥S (leibnizKernel K A)` for a semisimple Lie subalgebra `S`. -/
theorem exists_semiDirectEquiv_of_isSemisimple {K : Type u} {A : Type v} [Field K] [CharZero K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    (hss : IsSemisimple K A) :
    ∃ S : RightLeibnizSubalgebra K A, ∃ h : IsCompl (leibnizKernel K A) S.toSubmodule,
      let _ := S.toLieRingOfDisjoint h.disjoint
      let _ := S.toLieAlgebraOfDisjoint h.disjoint
      let _ := S.leibnizKernelLieRingModule h.disjoint
      let _ := S.leibnizKernelLieModule h.disjoint
      LieAlgebra.IsSemisimple K ↥S ∧
        Nonempty (RightLeibnizEquiv K (SemiDirect K ↥S (leibnizKernel K A)) A) := by
  let _ := isSemisimple_iff.mp hss
  have : LieAlgebra.IsKilling K (Liezation K A) := inferInstance
  obtain ⟨S, h⟩ := exists_isCompl_subalgebra_of_isKilling (K := K) (A := A)
  let _ := S.toLieRingOfDisjoint h.disjoint
  let _ := S.toLieAlgebraOfDisjoint h.disjoint
  exact ⟨S, h, lieEquiv_isSemisimple (subalgebraLieEquivLiezationOfIsCompl S h).symm
    (isSemisimple_iff.mp hss), ⟨semiDirectEquivOfIsCompl S h⟩⟩

/-- **Barnes's Levi decomposition theorem.** Every finite-dimensional right Leibniz algebra `A`
over a field `K` of characteristic zero decomposes as `A = radical K A ⊕ S`, where `S` is a
right Leibniz subalgebra on which all diagonal brackets vanish and which forms a semisimple Lie
algebra. -/
theorem barnes_levi_decomposition {K : Type u} {A : Type v} [Field K] [CharZero K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A] :
    ∃ S : RightLeibnizSubalgebra K A,
      IsCompl (radical K A).toSubmodule S.toSubmodule ∧ (∀ s ∈ S, ⁅s, s⁆ = 0) ∧
        ∀ hdisj : Disjoint (leibnizKernel K A) S.toSubmodule,
          let _ := S.toLieRingOfDisjoint hdisj
          let _ := S.toLieAlgebraOfDisjoint hdisj
          LieAlgebra.IsSemisimple K ↥S := by
  -- Step 1: Take a Levi complement `Sbar` of `Liezation K A` and pull it back to `A₀`.
  obtain ⟨Sbar, hSbar⟩ := TauCeti.exists_leviComplement K (Liezation K A)
  let SbarSub : RightLeibnizSubalgebra K (Liezation K A) :=
    { toSubmodule := Sbar.toSubmodule, lie_mem' := fun hx hy ↦ Sbar.lie_mem hx hy }
  let A₀ : RightLeibnizSubalgebra K A := SbarSub.comap (mkLiezation K A)
  let J₀ : RightLeibnizIdeal K A₀ := (leibnizKernelIdeal K A).comap A₀.incl
  have hle : leibnizKernel K ↥A₀ ≤ J₀.toSubmodule :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x ↦ lie_self_mem_leibnizKernel (x : A))
  have hann : J₀.toSubmodule ≤ rightAnnihilator K A₀ := fun u hu x ↦
    Subtype.ext (lie_eq_zero_of_mem_leibnizKernel hu (x : A))
  let _instLR : LieRing (A₀ ⧸ J₀) := RightLeibnizIdeal.Quotient.toLieRingOfQuotient hle
  let _instLA : LieAlgebra K (A₀ ⧸ J₀) := RightLeibnizIdeal.Quotient.toLieAlgebraOfQuotient hle
  let φ₀ : A₀ →ₗ[K] ↥Sbar :=
    { toFun := fun x ↦ ⟨mkLiezation K A x.val, x.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (mkLiezation K A) _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul (mkLiezation K A) r _) }
  have hker₀ : J₀.toSubmodule ≤ LinearMap.ker φ₀ := fun x hx ↦ by
    rw [LinearMap.mem_ker]; ext; exact mkLiezation_eq_zero_iff.mpr hx
  let ψ : (A₀ ⧸ J₀) →ₗ⁅K⁆ ↥Sbar :=
    { toLinearMap := J₀.toSubmodule.liftQ φ₀ hker₀
      map_lie' := fun {x y} ↦ by
        induction x using Submodule.Quotient.induction_on with | _ a =>
        induction y using Submodule.Quotient.induction_on with | _ b =>
        ext; exact (mkLiezation K A).map_lie a.val b.val }
  have hψ_bij : Function.Bijective ψ :=
    ⟨by
      rw [← LieHom.ker_eq_bot, LieSubmodule.eq_bot_iff]; intro q hq
      obtain ⟨x, rfl⟩ := J₀.mkQ_surjective q
      change ψ (Submodule.Quotient.mk x) = 0 at hq
      rw [RightLeibnizIdeal.mkQ_apply, RightLeibnizIdeal.Quotient.mk_eq_zero]
      exact mkLiezation_eq_zero_iff.mp (congrArg Subtype.val hq),
     fun ⟨y, hy⟩ ↦ by obtain ⟨x, rfl⟩ := mkLiezation_surjective y; exact ⟨J₀.mkQ ⟨x, hy⟩, rfl⟩⟩
  let eQuotSbar : (A₀ ⧸ J₀) ≃ₗ⁅K⁆ ↥Sbar := LieEquiv.ofBijective ψ hψ_bij
  let eRadSbar : (Liezation K A ⧸ LieAlgebra.radical K (Liezation K A)) ≃ₗ⁅K⁆ ↥Sbar :=
    (LieAlgebra.radical K (Liezation K A)).quotientEquivOfIsCompl Sbar hSbar
  have hKillQuot : LieAlgebra.IsKilling K (A₀ ⧸ J₀) := by
    have : LieAlgebra.IsKilling K (Liezation K A ⧸ LieAlgebra.radical K (Liezation K A)) :=
      inferInstance
    have : LieAlgebra.IsKilling K ↥Sbar := LieAlgebra.isKilling_of_equiv eRadSbar
    exact LieAlgebra.isKilling_of_equiv eQuotSbar.symm
  -- Step 2: Split `J₀` inside `A₀` via Killing complete reducibility and push forward to `A`.
  obtain ⟨S₀, hS₀⟩ := exists_subalgebra_isCompl_of_isKilling_quotient J₀ hle hann hKillQuot
  let S : RightLeibnizSubalgebra K A := S₀.map A₀.incl
  -- Step 3: Verify `A = radical K A ⊕ S` as `K`-submodules.
  have hcompl : IsCompl (radical K A).toSubmodule S.toSubmodule := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxR hxS ↦ ?_,
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦ ?_)⟩
    · obtain ⟨⟨a, ha⟩, haS₀, rfl⟩ := hxS
      have hbar : mkLiezation K A a = 0 := Submodule.disjoint_def.mp hSbar.disjoint _ hxR ha
      have haJ₀ : (⟨a, ha⟩ : A₀) ∈ J₀ := mkLiezation_eq_zero_iff.mp hbar
      exact congrArg Subtype.val (Submodule.disjoint_def.mp hS₀.disjoint _ haJ₀ haS₀)
    · obtain ⟨rbar, hrbar, sbar, hsbar, hrs⟩ :=
        Submodule.mem_sup.mp (hSbar.codisjoint.eq_top ▸ Submodule.mem_top (x := mkLiezation K A x))
      obtain ⟨r, rfl⟩ := mkLiezation_surjective rbar
      obtain ⟨a, rfl⟩ := mkLiezation_surjective sbar
      have hu : x - (r + a) ∈ leibnizKernel K A := by
        rw [← mkLiezation_eq_zero_iff, map_sub, map_add, hrs, sub_self]
      have hu₀ : x - (r + a) ∈ A₀ := by
        change mkLiezation K A (x - (r + a)) ∈ Sbar
        rw [mkLiezation_eq_zero_iff.mpr hu]; exact zero_mem _
      obtain ⟨j, hj, s₀, hs₀, hjs⟩ :=
        Submodule.mem_sup.mp (hS₀.codisjoint.eq_top ▸ Submodule.mem_top
          (x := (⟨a, hsbar⟩ : A₀) + (⟨x - (r + a), hu₀⟩ : A₀)))
      have hrj : r + j.val ∈ (radical K A).toSubmodule :=
        Submodule.add_mem _ hrbar (leibnizKernel_le_radical hj)
      have hsS : (s₀ : A) ∈ S.toSubmodule :=
        (RightLeibnizSubalgebra.mem_map A₀.incl S₀).mpr ⟨s₀, hs₀, rfl⟩
      have hx_eq : r + j.val + s₀.val = x := by
        have hval : j.val + s₀.val = a + (x - (r + a)) := congrArg Subtype.val hjs
        rw [add_assoc, hval]; abel
      exact hx_eq ▸ Submodule.add_mem_sup hrj hsS
  -- Step 4: Transfer Killingness and semisimplicity along `S ≃ S₀ ≃ A₀ ⧸ J₀`.
  have hdisj0 : Disjoint (leibnizKernel K A) S.toSubmodule :=
    hcompl.disjoint.mono_left leibnizKernel_le_radical
  refine ⟨S, hcompl, fun s hs ↦ S.lie_self_eq_zero_of_disjoint hdisj0 hs, fun hdisj ↦ ?_⟩
  let _ : LieRing ↥S := S.toLieRingOfDisjoint hdisj
  let _ : LieAlgebra K ↥S := S.toLieAlgebraOfDisjoint hdisj
  have hdisjS₀ : Disjoint (leibnizKernel K ↥A₀) S₀.toSubmodule := hS₀.disjoint.mono_left hle
  let _ : LieRing ↥S₀ := S₀.toLieRingOfDisjoint hdisjS₀
  let _ : LieAlgebra K ↥S₀ := S₀.toLieAlgebraOfDisjoint hdisjS₀
  let fS₀S : ↥S₀ →ₗ⁅K⁆ ↥S :=
    { toFun := fun x ↦ ⟨x.val.val,
        (RightLeibnizSubalgebra.mem_map A₀.incl S₀).mpr ⟨x.val, x.property, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := rfl }
  let eS₀S : ↥S₀ ≃ₗ⁅K⁆ ↥S := LieEquiv.ofBijective fS₀S
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥S → A) h)),
     fun ⟨_, hy⟩ ↦ let ⟨a, ha, hya⟩ := (RightLeibnizSubalgebra.mem_map A₀.incl S₀).mp hy
       ⟨⟨a, ha⟩, Subtype.ext hya⟩⟩
  let fS₀Quot : ↥S₀ →ₗ⁅K⁆ (A₀ ⧸ J₀) :=
    { toFun := fun x ↦ J₀.mkQ x.val
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := rfl }
  let eS₀Quot : ↥S₀ ≃ₗ⁅K⁆ (A₀ ⧸ J₀) := LieEquiv.ofBijective fS₀Quot
    ⟨fun x y hxy ↦ Subtype.ext <| by
      have hsub : x.val - y.val ∈ J₀ := by
        rw [← RightLeibnizIdeal.mkQ_eq_zero_iff, map_sub]; exact sub_eq_zero.mpr hxy
      exact sub_eq_zero.mp (Submodule.disjoint_def.mp hS₀.disjoint _ hsub
          (sub_mem x.property y.property)),
     fun q ↦ by
      obtain ⟨a, rfl⟩ := J₀.mkQ_surjective q
      obtain ⟨j, hj, s₀, hs₀, hjs⟩ :=
        Submodule.mem_sup.mp (hS₀.codisjoint.eq_top ▸ Submodule.mem_top (x := a))
      refine ⟨⟨s₀, hs₀⟩, ?_⟩
      change J₀.mkQ s₀ = J₀.mkQ a
      rw [← sub_eq_zero, ← map_sub, RightLeibnizIdeal.mkQ_eq_zero_iff]
      rw [show s₀ - a = -j from eq_neg_of_add_eq_zero_left (by rw [← hjs]; abel)]
      exact neg_mem hj⟩
  have : LieAlgebra.IsKilling K ↥S₀ := LieAlgebra.isKilling_of_equiv eS₀Quot.symm
  exact lieEquiv_isSemisimple eS₀S inferInstance

end BarnesLevi

section SemiDirectSemisimple

variable {K : Type u} {G : Type v} {V : Type w} [Field K] [CharZero K]
  [LieRing G] [LieAlgebra K G] [FiniteDimensional K G]
  [AddCommGroup V] [Module K V] [LieRingModule G V] [LieModule K G V] [FiniteDimensional K V]

omit [CharZero K] [FiniteDimensional K G] [FiniteDimensional K V] in
private theorem leibnizKernel_semiDirect_le_range_inr :
    leibnizKernel K (SemiDirect K G V) ≤ LinearMap.range (SemiDirect.inr K G V) := by
  rw [leibnizKernel_def, Submodule.span_le]
  rintro _ ⟨⟨g, v⟩, rfl⟩
  refine ⟨-⁅g, v⁆, ?_⟩
  ext <;> simp [SemiDirect.rightAct_def]

private theorem lieIdeal_oper_top_eq_top_of_isSemisimple [LieAlgebra.IsSemisimple K G]
    (hV : LieModule.maxTrivSubmodule K G V = ⊥) :
    (⁅(⊤ : LieIdeal K G), (⊤ : LieSubmodule K G V)⁆ : LieSubmodule K G V) = ⊤ := by
  have : LieAlgebra.IsKilling K G := inferInstance
  let W : LieSubmodule K G V := ⁅(⊤ : LieIdeal K G), (⊤ : LieSubmodule K G V)⁆
  obtain ⟨W', hW'⟩ := TauCeti.exists_isCompl_of_isKilling W
  have hle : W' ≤ LieModule.maxTrivSubmodule K G V := fun w' hw' g ↦ by
    have hwW : ⁅g, w'⁆ ∈ W := by
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span']
      exact Submodule.subset_span ⟨g, trivial, w', trivial, rfl⟩
    have hwW' : ⁅g, w'⁆ ∈ W' := W'.lie_mem hw'
    exact (LieSubmodule.mem_bot _).mp (hW'.disjoint.le_bot ⟨hwW, hwW'⟩)
  rw [hV, le_bot_iff] at hle
  simpa [hle] using hW'.codisjoint.eq_top

/-- When `G` is semisimple over a characteristic-zero field and `V` has no nonzero `G`-invariants,
the Leibniz kernel of `SemiDirect K G V` equals `LinearMap.range (SemiDirect.inr K G V)`. -/
theorem leibnizKernel_semiDirect_eq_range_inr [LieAlgebra.IsSemisimple K G]
    (hV : LieModule.maxTrivSubmodule K G V = ⊥) :
    leibnizKernel K (SemiDirect K G V) = LinearMap.range (SemiDirect.inr K G V) := by
  refine le_antisymm leibnizKernel_semiDirect_le_range_inr ?_
  rintro _ ⟨v, rfl⟩
  have hv : v ∈ ((⁅(⊤ : LieIdeal K G), (⊤ : LieSubmodule K G V)⁆ :
      LieSubmodule K G V) : Submodule K V) := by
    rw [lieIdeal_oper_top_eq_top_of_isSemisimple hV]; trivial
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, _, w, _, rfl⟩ := h
    have heq : SemiDirect.inr K G V ⁅g, w⁆ = -⁅(⟨g, w⟩ : SemiDirect K G V), ⟨g, w⟩⁆ := by
      ext <;> simp [SemiDirect.rightAct_def]
    rw [heq]; exact neg_mem (lie_self_mem_leibnizKernel _)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- Over a field of characteristic zero, the hemisemidirect product `SemiDirect K G V` of
finite-dimensional `G` and `V` is semisimple if and only if `G` is semisimple and `V` has no
nonzero `G`-invariant vectors. -/
theorem isSemisimple_semiDirect_iff :
    IsSemisimple K (SemiDirect K G V) ↔
      LieAlgebra.IsSemisimple K G ∧ LieModule.maxTrivSubmodule K G V = ⊥ := by
  let φ : Liezation K (SemiDirect K G V) →ₗ⁅K⁆ G := liftLiezation (SemiDirect.fstHom K G V)
  have hφ_surj : Function.Surjective φ := fun g ↦ ⟨mkLiezation K _ ⟨g, 0⟩, rfl⟩
  constructor
  · -- Step 1: When `G ⋉ V` is semisimple, `φ.ker` is an abelian ideal, forcing `φ` bijective.
    intro hss
    let _ := isSemisimple_iff.mp hss
    have hker_abel : IsLieAbelian φ.ker := ⟨fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ by
      ext
      obtain ⟨x₁, rfl⟩ := mkLiezation_surjective q₁
      obtain ⟨x₂, rfl⟩ := mkLiezation_surjective q₂
      have hx₁ : x₁.fst = 0 := hq₁
      have hx₂ : x₂.fst = 0 := hq₂
      change mkLiezation K (SemiDirect K G V) ⁅x₁, x₂⁆ = 0
      rw [mkLiezation_eq_zero_iff]
      have h0 : ⁅x₁, x₂⁆ = 0 := by ext <;> simp [hx₁, hx₂, SemiDirect.rightAct_def]
      rw [h0]; exact zero_mem _⟩
    have hker_bot : φ.ker = ⊥ :=
      (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals (R := K)
        (L := Liezation K (SemiDirect K G V))).mp inferInstance φ.ker hker_abel
    have hφ_bij : Function.Bijective φ := ⟨(LieHom.ker_eq_bot φ).mp hker_bot, hφ_surj⟩
    have hGss : LieAlgebra.IsSemisimple K G :=
      lieEquiv_isSemisimple (LieEquiv.ofBijective φ hφ_bij) (isSemisimple_iff.mp hss)
    -- Step 2: Split `maxTrivSubmodule` via complete reducibility and force it to vanish.
    have : LieAlgebra.IsKilling K G := inferInstance
    obtain ⟨M', hM'⟩ := TauCeti.exists_isCompl_of_isKilling (LieModule.maxTrivSubmodule K G V)
    have hM'c : IsCompl (LieModule.maxTrivSubmodule K G V).toSubmodule M'.toSubmodule :=
      LieSubmodule.isCompl_toSubmodule.mpr hM'
    have hker_le_leib :
        LinearMap.range (SemiDirect.inr K G V) ≤ leibnizKernel K (SemiDirect K G V) := by
      rintro _ ⟨v, rfl⟩
      have hv_ker : mkLiezation K (SemiDirect K G V) (SemiDirect.inr K G V v) ∈ φ.ker := rfl
      rw [hker_bot, LieSubmodule.mem_bot, mkLiezation_eq_zero_iff] at hv_ker
      exact hv_ker
    have hrange_le : ∀ v : V, v ∈ M' := fun v ↦ by
      have hinr : SemiDirect.inr K G V v ∈ leibnizKernel K (SemiDirect K G V) :=
        hker_le_leib ⟨v, rfl⟩
      have hspan :
          leibnizKernel K (SemiDirect K G V) ≤ (M'.toSubmodule).map (SemiDirect.inr K G V) := by
        rw [leibnizKernel_def, Submodule.span_le]
        rintro _ ⟨⟨g, w⟩, rfl⟩
        obtain ⟨w₀, hw₀, w₁, hw₁, hw_eq⟩ :=
          Submodule.mem_sup.mp (hM'c.codisjoint.eq_top ▸ Submodule.mem_top (x := w))
        have hgw₀ : ⁅g, w₀⁆ = 0 := (LieModule.mem_maxTrivSubmodule K G V w₀).mp hw₀ g
        refine ⟨-⁅g, w₁⁆, neg_mem (M'.lie_mem hw₁), ?_⟩
        ext <;> simp [SemiDirect.rightAct_def, ← hw_eq, lie_add, hgw₀]
      obtain ⟨m, hm, hm_eq⟩ := hspan hinr
      exact SemiDirect.inr_injective hm_eq ▸ hm
    have hM'_top : M' = ⊤ := eq_top_iff.mpr fun v _ ↦ hrange_le v
    exact ⟨hGss, by simpa [hM'_top] using hM'.disjoint.eq_bot⟩
  · -- Step 3: Conversely, `leibnizKernel` equals `range inr`, so `φ` is an isomorphism.
    rintro ⟨hGss, hV⟩
    have hleib := leibnizKernel_semiDirect_eq_range_inr (K := K) (G := G) (V := V) hV
    have hφ_inj : Function.Injective φ := by
      rw [← LieHom.ker_eq_bot, LieSubmodule.eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := mkLiezation_surjective q
      have hker : x ∈ (SemiDirect.fstHom K G V).ker := hq
      rw [← RightLeibnizIdeal.mem_toSubmodule, SemiDirect.ker_fstHom_toSubmodule, ← hleib] at hker
      exact mkLiezation_eq_zero_iff.mpr hker
    exact lieEquiv_isSemisimple (LieEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm hGss

/-- For any semisimple Lie algebra `G` over a characteristic-zero field, the adjoint
hemisemidirect product `SemiDirect K G G` is a semisimple right Leibniz algebra. -/
theorem isSemisimple_semiDirect_self [LieAlgebra.IsSemisimple K G] :
    IsSemisimple K (SemiDirect K G G) := by
  refine isSemisimple_semiDirect_iff.mpr ⟨inferInstance, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  exact (LieAlgebra.center_le_radical K G |>.trans
    LieAlgebra.HasTrivialRadical.radical_eq_bot.le) (hx : x ∈ LieAlgebra.center K G)

/-- For any nontrivial semisimple Lie algebra `G` over a characteristic-zero field, the Leibniz
kernel of `SemiDirect K G G` is nonzero, so `SemiDirect K G G` is a non-Lie semisimple right
Leibniz algebra. -/
theorem leibnizKernel_semiDirect_self_ne_bot [LieAlgebra.IsSemisimple K G] [Nontrivial G] :
    leibnizKernel K (SemiDirect K G G) ≠ ⊥ := by
  have htriv : LieModule.maxTrivSubmodule K G G = ⊥ :=
    eq_bot_iff.mpr (LieAlgebra.center_le_radical K G |>.trans
      LieAlgebra.HasTrivialRadical.radical_eq_bot.le)
  rw [leibnizKernel_semiDirect_eq_range_inr htriv, ne_eq, LinearMap.range_eq_bot]
  intro h0
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  exact hg (congrArg SemiDirect.snd (DFunLike.congr_fun h0 g))

/-- Over any field `F`, the 2-dimensional nilpotent witness `RightLeibnizWitness F` is not
semisimple. -/
theorem not_isSemisimple_rightLeibnizWitness {F : Type u} [Field F] :
    ¬ IsSemisimple F (RightLeibnizWitness F) := by
  intro hss
  have hab : IsLieAbelian (Liezation F (RightLeibnizWitness F)) := ⟨fun q₁ q₂ ↦ by
    obtain ⟨x₁, rfl⟩ := mkLiezation_surjective q₁
    obtain ⟨x₂, rfl⟩ := mkLiezation_surjective q₂
    change mkLiezation F (RightLeibnizWitness F) ⁅x₁, x₂⁆ = 0
    rw [mkLiezation_eq_zero_iff]
    have hbr : ⁅x₁, x₂⁆ = (x₁.fst * x₂.fst) • ⁅(⟨1, 0⟩ : RightLeibnizWitness F), ⟨1, 0⟩⁆ := by
      ext <;> simp
    rw [hbr]; exact Submodule.smul_mem _ _ (lie_self_mem_leibnizKernel _)⟩
  let _ : LieAlgebra.IsSemisimple F (Liezation F (RightLeibnizWitness F)) :=
    isSemisimple_iff.mp hss
  let _ : IsLieAbelian (Liezation F (RightLeibnizWitness F)) := hab
  have hsub : Subsingleton (Liezation F (RightLeibnizWitness F)) :=
    LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian F
      (Liezation F (RightLeibnizWitness F))
  have h01 : (⟨1, 0⟩ : RightLeibnizWitness F) ∈ leibnizKernel F (RightLeibnizWitness F) :=
    mkLiezation_eq_zero_iff.mp (Subsingleton.elim _ _)
  have hfst : ∀ w ∈ leibnizKernel F (RightLeibnizWitness F), w.fst = 0 := fun w hw ↦ by
    rw [leibnizKernel_def] at hw
    induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨y, rfl⟩ := h; rfl
    | zero => rfl
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul _ _ _ ha => simp [ha]
  exact one_ne_zero (hfst _ h01)

end SemiDirectSemisimple

end RightLeibnizAlgebra
