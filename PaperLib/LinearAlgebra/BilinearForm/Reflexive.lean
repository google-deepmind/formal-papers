module

public import PaperLib.LinearAlgebra.BilinearMap.Multilinear
public import PaperLib.LinearAlgebra.SymmetricPower.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
public import TauCeti.LinearAlgebra.BilinearForm.Squares

import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Skew-Symmetric Bilinear Maps, Artin's Reflexivity Theorem, and Symmetric Squares

This module develops skew-symmetric bilinear maps and forms, Artin's classification of reflexive
bilinear forms over integral domains, zero-divisor counterexamples and normal-form dichotomies,
and the universal isomorphism between symmetric-square linear maps and symmetric bilinear maps.

## Main declarations

* `LinearMap.BilinMap.IsSkewSymm`, `LinearMap.BilinForm.IsSkewSymm`,
  `LinearMap.BilinMap.skewSymmSubmodule`: skew-symmetry predicates and `R`-submodule.
* `LinearMap.IsAlt.isSkewSymm`, `LinearMap.BilinMap.altSubmodule_le_skewSymmSubmodule`,
  `LinearMap.BilinMap.isAlt_iff_isSkewSymm_of_two_nsmul_eq_zero`,
  `LinearMap.BilinMap.altSubmodule_eq_skewSymmSubmodule`,
  `LinearMap.BilinForm.isAlt_iff_isSkewSymm_of_isLeftRegular`: alternating/skew-symmetric bridges.
* `LinearMap.BilinMap.isCompl_symmSubmodule_altSubmodule`,
  `LinearMap.BilinMap.symmProdAltEquiv`, `LinearMap.BilinMap.symmProdAltEquivOfIsUnit`:
  symmetrization/alternation direct-sum decomposition when `2` is invertible.
* `LinearMap.BilinForm.IsRefl.mul_apply_eq_mul_apply`, `LinearMap.BilinForm.IsRefl.isSymm_or_isAlt`,
  `LinearMap.BilinForm.isRefl_iff_isSymm_or_isAlt`: three-vector identity and Artin's theorem.
* `LinearMap.BilinForm.reflNonSymmNonAltIntProd`,
  `LinearMap.BilinForm.exists_isRefl_and_not_isSymm_and_not_isAlt_int_prod`,
  `LinearMap.BilinForm.IsRefl.exists_basis_toMatrix_eq_J_or_toMatrix_eq_one`: `ℤ × ℤ`
  counterexample and normal-form dichotomy.
* `MultilinearMap.symmBilinSubmoduleEquiv`, `SymmetricPower.symmBilinSubmoduleEquiv`,
  `SymmetricPower.symmBilinSubmoduleEquivULift`, `SymmetricPower.symmBilinFormDualEquiv`:
  universal symmetric-square `R`-linear equivalences.
-/

@[expose] public section

open scoped TensorProduct
namespace LinearMap.BilinMap
section SkewSymm

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- An `R`-bilinear map `B : LinearMap.BilinMap R M N` is skew-symmetric if `B x y = -B y x` for
all `x, y : M`. -/
def IsSkewSymm (B : LinearMap.BilinMap R M N) : Prop := ∀ x y, B x y = -B y x

/-- Explicit definition of `LinearMap.BilinMap.IsSkewSymm`. -/
theorem isSkewSymm_def (B : LinearMap.BilinMap R M N) :
    B.IsSkewSymm = ∀ x y, B x y = -B y x := rfl

/-- Pointwise characterization of `LinearMap.BilinMap.IsSkewSymm`. -/
@[grind =] theorem isSkewSymm_iff {B : LinearMap.BilinMap R M N} :
    B.IsSkewSymm ↔ ∀ x y, B x y = -B y x := Iff.rfl

/-- An `R`-bilinear map `B` is skew-symmetric if and only if `B.flip = -B`. -/
theorem isSkewSymm_iff_flip_eq_neg {B : LinearMap.BilinMap R M N} :
    B.IsSkewSymm ↔ B.flip = -B := by
  rw [isSkewSymm_iff, LinearMap.ext_iff₂]
  exact forall₂_congr fun x y ↦ by
    simp only [LinearMap.flip_apply, LinearMap.neg_apply]
    exact ⟨fun h ↦ neg_eq_iff_eq_neg.mp h.symm, fun h ↦ (neg_eq_iff_eq_neg.mpr h).symm⟩

/-- Evaluating a skew-symmetric bilinear map swaps arguments at the cost of a negation. -/
theorem IsSkewSymm.eq {B : LinearMap.BilinMap R M N} (hB : B.IsSkewSymm) (x y : M) :
    B x y = -B y x := hB x y

/-- Negating the value of a skew-symmetric bilinear map swaps its arguments. -/
theorem IsSkewSymm.neg_eq {B : LinearMap.BilinMap R M N} (hB : B.IsSkewSymm) (x y : M) :
    -B x y = B y x := neg_eq_iff_eq_neg.mpr (hB x y)

/-- A skew-symmetric bilinear map satisfies `B.flip = -B`. -/
theorem IsSkewSymm.flip_eq_neg {B : LinearMap.BilinMap R M N} (hB : B.IsSkewSymm) :
    B.flip = -B := isSkewSymm_iff_flip_eq_neg.mp hB

/-- The zero bilinear map is skew-symmetric. -/
theorem isSkewSymm_zero : (0 : LinearMap.BilinMap R M N).IsSkewSymm := fun _ _ ↦ by simp

/-- The sum of two skew-symmetric bilinear maps is skew-symmetric. -/
protected theorem IsSkewSymm.add {B₁ B₂ : LinearMap.BilinMap R M N}
    (h₁ : B₁.IsSkewSymm) (h₂ : B₂.IsSkewSymm) : (B₁ + B₂).IsSkewSymm :=
  fun x y ↦ by simp [h₁ x y, h₂ x y, neg_add_rev, add_comm]

/-- Negating a skew-symmetric bilinear map preserves skew-symmetry. -/
protected theorem IsSkewSymm.neg {B : LinearMap.BilinMap R M N} (hB : B.IsSkewSymm) :
    (-B).IsSkewSymm := fun x y ↦ by simp [hB x y]

/-- `-B` is skew-symmetric if and only if `B` is skew-symmetric. -/
theorem isSkewSymm_neg {B : LinearMap.BilinMap R M N} : (-B).IsSkewSymm ↔ B.IsSkewSymm :=
  ⟨fun h ↦ neg_neg B ▸ h.neg, IsSkewSymm.neg⟩

/-- The difference of two skew-symmetric bilinear maps is skew-symmetric. -/
protected theorem IsSkewSymm.sub {B₁ B₂ : LinearMap.BilinMap R M N}
    (h₁ : B₁.IsSkewSymm) (h₂ : B₂.IsSkewSymm) : (B₁ - B₂).IsSkewSymm :=
  fun x y ↦ by simp [h₁ x y, h₂ x y, sub_eq_add_neg, add_comm]

/-- Scalar multiplication by any commuting action preserves skew-symmetry. -/
protected theorem IsSkewSymm.smul {S : Type*} [Monoid S] [DistribMulAction S N]
    [SMulCommClass R S N] (c : S) {B : LinearMap.BilinMap R M N} (hB : B.IsSkewSymm) :
    (c • B).IsSkewSymm := fun x y ↦ by simp [hB x y]

/-- Flipping the arguments of a skew-symmetric bilinear map preserves skew-symmetry. -/
protected theorem IsSkewSymm.flip {B : LinearMap.BilinMap R M N} (hB : B.IsSkewSymm) :
    IsSkewSymm B.flip := fun x y ↦ hB y x

/-- `B.flip` is skew-symmetric if and only if `B` is skew-symmetric. -/
theorem isSkewSymm_flip {B : LinearMap.BilinMap R M N} : IsSkewSymm B.flip ↔ B.IsSkewSymm :=
  ⟨fun h ↦ B.flip_flip ▸ h.flip, IsSkewSymm.flip⟩

/-- Symmetric precomposition (`B.compl₁₂ f f`) preserves skew-symmetry. -/
theorem IsSkewSymm.compl₁₂ {M' : Type*} [AddCommMonoid M'] [Module R M']
    {B : LinearMap.BilinMap R M N} (hB : B.IsSkewSymm) (f : M' →ₗ[R] M) :
    IsSkewSymm (B.compl₁₂ f f) := fun x y ↦ hB (f x) (f y)

/-- Precomposing both arguments with an `R`-linear equivalence `e` preserves and reflects
skew-symmetry. -/
theorem isSkewSymm_compl₁₂_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    {B : LinearMap.BilinMap R M N} (e : M' ≃ₗ[R] M) :
    IsSkewSymm (B.compl₁₂ e.toLinearMap e.toLinearMap) ↔ B.IsSkewSymm :=
  ⟨fun h x y ↦ by simpa using h (e.symm x) (e.symm y), fun h ↦ h.compl₁₂ e.toLinearMap⟩

variable (R M N) in
/-- The `R`-submodule of skew-symmetric `R`-bilinear maps `M →ₗ[R] M →ₗ[R] N`. -/
def skewSymmSubmodule : Submodule R (LinearMap.BilinMap R M N) where
  carrier := {B | B.IsSkewSymm}
  zero_mem' := isSkewSymm_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

variable (R M N) in
/-- Explicit carrier characterization of `LinearMap.BilinMap.skewSymmSubmodule`. -/
theorem skewSymmSubmodule_def :
    (skewSymmSubmodule R M N : Set (LinearMap.BilinMap R M N)) = {B | B.IsSkewSymm} := rfl

/-- A bilinear map belongs to `skewSymmSubmodule R M N` if and only if it is skew-symmetric. -/
@[simp, grind =] theorem mem_skewSymmSubmodule_iff {B : LinearMap.BilinMap R M N} :
    B ∈ skewSymmSubmodule R M N ↔ B.IsSkewSymm := Iff.rfl

/-- Membership in `LinearMap.BilinMap.skewSymmSubmodule` is equivalent to `B.flip = -B`. -/
theorem mem_skewSymmSubmodule_iff_flip {B : LinearMap.BilinMap R M N} :
    B ∈ skewSymmSubmodule R M N ↔ B.flip = -B := isSkewSymm_iff_flip_eq_neg

/-- Every alternating `R`-bilinear map into an additive commutative group is skew-symmetric. -/
theorem _root_.LinearMap.IsAlt.isSkewSymm {B : LinearMap.BilinMap R M N} (hB : B.IsAlt) :
    B.IsSkewSymm := fun x y ↦ neg_eq_iff_eq_neg.mp (hB.neg x y)

/-- The alternating submodule `altSubmodule R M N` is contained in `skewSymmSubmodule R M N`. -/
theorem altSubmodule_le_skewSymmSubmodule : altSubmodule R M N ≤ skewSymmSubmodule R M N :=
  fun _ hB ↦ hB.isSkewSymm

/-- Every skew-symmetric `R`-bilinear map satisfies `(2 : ℕ) • B x x = 0` on the diagonal. -/
theorem IsSkewSymm.two_nsmul_self {B : LinearMap.BilinMap R M N} (hB : B.IsSkewSymm) (x : M) :
    (2 : ℕ) • B x x = 0 := by rw [two_nsmul, add_eq_zero_iff_eq_neg]; exact hB x x

/-- Every skew-symmetric `R`-bilinear map satisfies `(2 : R) • B x x = 0` on the diagonal. -/
theorem IsSkewSymm.two_smul_self {B : LinearMap.BilinMap R M N} (hB : B.IsSkewSymm) (x : M) :
    (2 : R) • B x x = 0 := by rw [← Nat.cast_two, Nat.cast_smul_eq_nsmul]; exact hB.two_nsmul_self x

/-- Every skew-symmetric `R`-bilinear map is reflexive (`B x y = 0 → B y x = 0`). -/
theorem IsSkewSymm.isRefl {B : LinearMap.BilinMap R M N} (hB : B.IsSkewSymm) : B.IsRefl :=
  fun x y h ↦ by rw [hB y x, h, neg_zero]

/-- When `2`-torsion vanishes in `N`, an `R`-bilinear map into `N` is alternating iff it is
skew-symmetric. -/
theorem isAlt_iff_isSkewSymm_of_two_nsmul_eq_zero
    (h2 : ∀ n : N, (2 : ℕ) • n = 0 → n = 0) {B : LinearMap.BilinMap R M N} :
    B.IsAlt ↔ B.IsSkewSymm :=
  ⟨LinearMap.IsAlt.isSkewSymm, fun hB x ↦ h2 (B x x) (hB.two_nsmul_self x)⟩

/-- When `2`-torsion vanishes in `N`, `altSubmodule R M N` equals `skewSymmSubmodule R M N`. -/
theorem altSubmodule_eq_skewSymmSubmodule_of_two_nsmul_eq_zero
    (h2 : ∀ n : N, (2 : ℕ) • n = 0 → n = 0) : altSubmodule R M N = skewSymmSubmodule R M N :=
  Submodule.ext fun _ ↦ isAlt_iff_isSkewSymm_of_two_nsmul_eq_zero h2

/-- Over an `ℕ`-torsion-free target `N`, an `R`-bilinear map is alternating iff skew-symmetric. -/
theorem isAlt_iff_isSkewSymm_of_noZeroSMulDivisors [NoZeroSMulDivisors ℕ N]
    {B : LinearMap.BilinMap R M N} : B.IsAlt ↔ B.IsSkewSymm :=
  isAlt_iff_isSkewSymm_of_two_nsmul_eq_zero fun _ h ↦ (smul_eq_zero.mp h).resolve_left (by decide)

/-- Over an `ℕ`-torsion-free target `N`, `altSubmodule R M N = skewSymmSubmodule R M N`. -/
theorem altSubmodule_eq_skewSymmSubmodule_of_noZeroSMulDivisors [NoZeroSMulDivisors ℕ N] :
    altSubmodule R M N = skewSymmSubmodule R M N :=
  altSubmodule_eq_skewSymmSubmodule_of_two_nsmul_eq_zero fun _ h ↦
    (smul_eq_zero.mp h).resolve_left (by decide)

/-- When `[Invertible (2 : R)]`, an `R`-bilinear map is alternating iff it is skew-symmetric. -/
theorem isAlt_iff_isSkewSymm [Invertible (2 : R)] {B : LinearMap.BilinMap R M N} :
    B.IsAlt ↔ B.IsSkewSymm :=
  isAlt_iff_isSkewSymm_of_two_nsmul_eq_zero fun _ h ↦ by
    rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_two] at h
    simpa [invOf_smul_smul] using congr_arg (fun y : N ↦ ⅟(2 : R) • y) h

/-- When `[Invertible (2 : R)]`, `altSubmodule R M N = skewSymmSubmodule R M N`. -/
theorem altSubmodule_eq_skewSymmSubmodule [Invertible (2 : R)] :
    altSubmodule R M N = skewSymmSubmodule R M N := Submodule.ext fun _ ↦ isAlt_iff_isSkewSymm

/-- When `IsUnit (2 : R)`, an `R`-bilinear map is alternating if and only if it is skew-symmetric.
-/
theorem isAlt_iff_isSkewSymm_of_isUnit (h2 : IsUnit (2 : R)) {B : LinearMap.BilinMap R M N} :
    B.IsAlt ↔ B.IsSkewSymm := let _ := h2.invertible; isAlt_iff_isSkewSymm

/-- When `IsUnit (2 : R)`, `altSubmodule R M N` equals `skewSymmSubmodule R M N`. -/
theorem altSubmodule_eq_skewSymmSubmodule_of_isUnit (h2 : IsUnit (2 : R)) :
    altSubmodule R M N = skewSymmSubmodule R M N :=
  let _ := h2.invertible; altSubmodule_eq_skewSymmSubmodule

end SkewSymm
section SymmAltDecomp

variable {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]

/-- When `[Invertible (2 : R)]`, `⅟(2 : R) • (B + B.flip)` belongs to `symmSubmodule R M N`. -/
theorem invOf_two_smul_add_flip_mem_symmSubmodule [Invertible (2 : R)]
    (B : LinearMap.BilinMap R M N) : ⅟(2 : R) • (B + B.flip) ∈ symmSubmodule R M N := by
  rw [mem_symmSubmodule_iff]; intro x y; simp [add_comm]

/-- When `[Invertible (2 : R)]`, `⅟(2 : R) • (B - B.flip)` belongs to `altSubmodule R M N`. -/
theorem invOf_two_smul_sub_flip_mem_altSubmodule [Invertible (2 : R)]
    (B : LinearMap.BilinMap R M N) : ⅟(2 : R) • (B - B.flip) ∈ altSubmodule R M N := by
  rw [mem_altSubmodule_iff]; intro x; simp

/-- When `[Invertible (2 : R)]`, `⅟(2 : R) • (B - B.flip)` belongs to `skewSymmSubmodule R M N`.
-/
theorem invOf_two_smul_sub_flip_mem_skewSymmSubmodule [Invertible (2 : R)]
    (B : LinearMap.BilinMap R M N) : ⅟(2 : R) • (B - B.flip) ∈ skewSymmSubmodule R M N :=
  altSubmodule_eq_skewSymmSubmodule (R := R) (M := M) (N := N) ▸
    invOf_two_smul_sub_flip_mem_altSubmodule B

/-- When `[Invertible (2 : R)]`, symmetrization and alternation sum to `B`. -/
theorem invOf_two_smul_add_flip_add_invOf_two_smul_sub_flip [Invertible (2 : R)]
    (B : LinearMap.BilinMap R M N) :
    ⅟(2 : R) • (B + B.flip) + ⅟(2 : R) • (B - B.flip) = B := by
  rw [← smul_add, add_add_sub_cancel, ← two_smul R B, smul_smul, invOf_mul_self, one_smul]

/-- When `[Invertible (2 : R)]`, `symmSubmodule R M N` and `altSubmodule R M N` are
complementary `R`-submodules of `LinearMap.BilinMap R M N`. -/
theorem isCompl_symmSubmodule_altSubmodule [Invertible (2 : R)] :
    IsCompl (symmSubmodule R M N) (altSubmodule R M N) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; intro B hB
    rcases Submodule.mem_inf.mp hB with ⟨hsymm, halt⟩
    rw [mem_symmSubmodule_iff] at hsymm; rw [mem_altSubmodule_iff] at halt
    rw [Submodule.mem_bot]; ext x y
    have hself : B x y = -B x y := (halt.isSkewSymm x y).trans (congr_arg Neg.neg (hsymm y x))
    have h2 : (2 : R) • B x y = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg]; exact hself
    simpa [invOf_smul_smul] using congr_arg (fun n : N ↦ ⅟(2 : R) • n) h2
  · rw [eq_top_iff]; intro B _
    rw [← invOf_two_smul_add_flip_add_invOf_two_smul_sub_flip B]
    exact Submodule.add_mem_sup (invOf_two_smul_add_flip_mem_symmSubmodule B)
      (invOf_two_smul_sub_flip_mem_altSubmodule B)

/-- When `[Invertible (2 : R)]`, `symmSubmodule R M N` and `skewSymmSubmodule R M N` are
complementary `R`-submodules of `LinearMap.BilinMap R M N`. -/
theorem isCompl_symmSubmodule_skewSymmSubmodule [Invertible (2 : R)] :
    IsCompl (symmSubmodule R M N) (skewSymmSubmodule R M N) :=
  altSubmodule_eq_skewSymmSubmodule (R := R) (M := M) (N := N) ▸ isCompl_symmSubmodule_altSubmodule

/-- When `IsUnit (2 : R)`, `symmSubmodule R M N` and `altSubmodule R M N` are complementary
`R`-submodules of `LinearMap.BilinMap R M N`. -/
theorem isCompl_symmSubmodule_altSubmodule_of_isUnit (h2 : IsUnit (2 : R)) :
    IsCompl (symmSubmodule R M N) (altSubmodule R M N) :=
  let _ := h2.invertible; isCompl_symmSubmodule_altSubmodule

variable (R M N) in
/-- Canonical `R`-linear direct-sum equivalence
`(symmSubmodule R M N × altSubmodule R M N) ≃ₗ[R] LinearMap.BilinMap R M N` sending `(C, D)` to
`C.1 + D.1` and `B` to `(⅟2 • (B + B.flip), ⅟2 • (B - B.flip))` when `[Invertible (2 : R)]`. -/
def symmProdAltEquiv [Invertible (2 : R)] :
    (symmSubmodule R M N × altSubmodule R M N) ≃ₗ[R] LinearMap.BilinMap R M N where
  toFun p := p.1.val + p.2.val
  map_add' _ _ := by simp only [Prod.fst_add, Submodule.coe_add, Prod.snd_add]; abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst, SetLike.val_smul, Prod.smul_snd, RingHom.id_apply, smul_add]
  invFun B :=
    (⟨⅟(2 : R) • (B + B.flip), invOf_two_smul_add_flip_mem_symmSubmodule B⟩,
     ⟨⅟(2 : R) • (B - B.flip), invOf_two_smul_sub_flip_mem_altSubmodule B⟩)
  left_inv := fun ⟨⟨C, hC⟩, ⟨D, hD⟩⟩ ↦ by
    have hCs : C.flip = C := hC
    have hDs : D.flip = -D := isSkewSymm_iff_flip_eq_neg.mp hD.isSkewSymm
    have hflip : (C + D).flip = C - D := LinearMap.ext₂ fun x y ↦ by
      have hCx : C y x = C x y := congr($hCs x y)
      have hDx : D y x = -D x y := congr($hDs x y)
      simp [hCx, hDx, sub_eq_add_neg]
    exact Prod.ext
      (Subtype.ext <| by
        dsimp only
        rw [hflip, add_add_sub_cancel, ← two_smul R C, smul_smul, invOf_mul_self, one_smul])
      (Subtype.ext <| by
        dsimp only
        rw [hflip, add_sub_sub_cancel, ← two_smul R D, smul_smul, invOf_mul_self, one_smul])
  right_inv := invOf_two_smul_add_flip_add_invOf_two_smul_sub_flip

/-- Applying `symmProdAltEquiv R M N` adds the symmetric and alternating components. -/
@[simp, grind =] theorem symmProdAltEquiv_apply [Invertible (2 : R)]
    (p : symmSubmodule R M N × altSubmodule R M N) :
    symmProdAltEquiv R M N p = (p.1 : LinearMap.BilinMap R M N) + p.2 := rfl

/-- First projection of `(symmProdAltEquiv R M N).symm B` is `⅟(2 : R) • (B + B.flip)`. -/
@[simp, grind =] theorem coe_symmProdAltEquiv_symm_apply_fst [Invertible (2 : R)]
    (B : LinearMap.BilinMap R M N) :
    (((symmProdAltEquiv R M N).symm B).1 : LinearMap.BilinMap R M N) = ⅟(2 : R) • (B + B.flip) :=
  rfl

/-- Second projection of `(symmProdAltEquiv R M N).symm B` is `⅟(2 : R) • (B - B.flip)`. -/
@[simp, grind =] theorem coe_symmProdAltEquiv_symm_apply_snd [Invertible (2 : R)]
    (B : LinearMap.BilinMap R M N) :
    (((symmProdAltEquiv R M N).symm B).2 : LinearMap.BilinMap R M N) = ⅟(2 : R) • (B - B.flip) :=
  rfl

variable (M N) in
/-- `IsUnit (2 : R)` variant of `(symmSubmodule R M N × altSubmodule R M N) ≃ₗ[R]
LinearMap.BilinMap R M N`. -/
noncomputable def symmProdAltEquivOfIsUnit (h2 : IsUnit (2 : R)) :
    (symmSubmodule R M N × altSubmodule R M N) ≃ₗ[R] LinearMap.BilinMap R M N :=
  let _ : Invertible (2 : R) := h2.unit.invertible.copy (2 : R) h2.unit_spec.symm
  symmProdAltEquiv R M N

/-- Applying `symmProdAltEquivOfIsUnit M N h2` adds the symmetric and alternating components. -/
@[simp, grind =] theorem symmProdAltEquivOfIsUnit_apply (h2 : IsUnit (2 : R))
    (p : symmSubmodule R M N × altSubmodule R M N) :
    symmProdAltEquivOfIsUnit M N h2 p = (p.1 : LinearMap.BilinMap R M N) + p.2 := rfl

/-- First projection of `(symmProdAltEquivOfIsUnit M N h2).symm B`. -/
@[simp, grind =] theorem coe_symmProdAltEquivOfIsUnit_symm_apply_fst (h2 : IsUnit (2 : R))
    (B : LinearMap.BilinMap R M N) :
    (((symmProdAltEquivOfIsUnit M N h2).symm B).1 : LinearMap.BilinMap R M N) =
      (↑h2.unit⁻¹ : R) • (B + B.flip) := rfl

/-- Second projection of `(symmProdAltEquivOfIsUnit M N h2).symm B`. -/
@[simp, grind =] theorem coe_symmProdAltEquivOfIsUnit_symm_apply_snd (h2 : IsUnit (2 : R))
    (B : LinearMap.BilinMap R M N) :
    (((symmProdAltEquivOfIsUnit M N h2).symm B).2 : LinearMap.BilinMap R M N) =
      (↑h2.unit⁻¹ : R) • (B - B.flip) := rfl

end SymmAltDecomp
end LinearMap.BilinMap
namespace LinearMap.BilinForm
section SkewSymm

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- An `R`-bilinear form `B : LinearMap.BilinForm R M` over a commutative ring `R` is
skew-symmetric if `B x y = -B y x` for all `x, y : M`. -/
def IsSkewSymm (B : LinearMap.BilinForm R M) : Prop := LinearMap.BilinMap.IsSkewSymm B

/-- Explicit definition of `LinearMap.BilinForm.IsSkewSymm`. -/
theorem isSkewSymm_def (B : LinearMap.BilinForm R M) :
    B.IsSkewSymm = LinearMap.BilinMap.IsSkewSymm B := rfl

/-- Pointwise characterization of `LinearMap.BilinForm.IsSkewSymm`. -/
@[grind =] theorem isSkewSymm_iff {B : LinearMap.BilinForm R M} :
    B.IsSkewSymm ↔ ∀ x y, B x y = -B y x := Iff.rfl

/-- A bilinear form belongs to `skewSymmSubmodule R M R` if and only if it is skew-symmetric. -/
theorem mem_skewSymmSubmodule_self_iff_isSkewSymm {B : LinearMap.BilinForm R M} :
    B ∈ LinearMap.BilinMap.skewSymmSubmodule R M R ↔ B.IsSkewSymm := Iff.rfl

/-- An `R`-bilinear form `B` is skew-symmetric if and only if `B.flip = -B`. -/
theorem isSkewSymm_iff_flip_eq_neg {B : LinearMap.BilinForm R M} :
    B.IsSkewSymm ↔ B.flip = -B := LinearMap.BilinMap.isSkewSymm_iff_flip_eq_neg

/-- Evaluating a skew-symmetric bilinear form swaps arguments at the cost of a negation. -/
theorem IsSkewSymm.eq {B : LinearMap.BilinForm R M} (hB : B.IsSkewSymm) (x y : M) :
    B x y = -B y x := hB x y

/-- Negating the value of a skew-symmetric bilinear form swaps its arguments. -/
theorem IsSkewSymm.neg_eq {B : LinearMap.BilinForm R M} (hB : B.IsSkewSymm) (x y : M) :
    -B x y = B y x := LinearMap.BilinMap.IsSkewSymm.neg_eq hB x y

/-- The zero bilinear form is skew-symmetric. -/
theorem isSkewSymm_zero : (0 : LinearMap.BilinForm R M).IsSkewSymm :=
  LinearMap.BilinMap.isSkewSymm_zero

/-- The sum of two skew-symmetric bilinear forms is skew-symmetric. -/
protected theorem IsSkewSymm.add {B₁ B₂ : LinearMap.BilinForm R M}
    (h₁ : B₁.IsSkewSymm) (h₂ : B₂.IsSkewSymm) : (B₁ + B₂).IsSkewSymm :=
  LinearMap.BilinMap.IsSkewSymm.add h₁ h₂

/-- Negating a skew-symmetric bilinear form preserves skew-symmetry. -/
protected theorem IsSkewSymm.neg {B : LinearMap.BilinForm R M} (hB : B.IsSkewSymm) :
    (-B).IsSkewSymm := LinearMap.BilinMap.IsSkewSymm.neg hB

/-- `-B` is skew-symmetric if and only if `B` is skew-symmetric. -/
theorem isSkewSymm_neg {B : LinearMap.BilinForm R M} : (-B).IsSkewSymm ↔ B.IsSkewSymm :=
  LinearMap.BilinMap.isSkewSymm_neg

/-- The difference of two skew-symmetric bilinear forms is skew-symmetric. -/
protected theorem IsSkewSymm.sub {B₁ B₂ : LinearMap.BilinForm R M}
    (h₁ : B₁.IsSkewSymm) (h₂ : B₂.IsSkewSymm) : (B₁ - B₂).IsSkewSymm :=
  LinearMap.BilinMap.IsSkewSymm.sub h₁ h₂

/-- Scalar multiplication by any commuting action preserves skew-symmetry of bilinear forms. -/
protected theorem IsSkewSymm.smul {S : Type*} [Monoid S] [DistribMulAction S R]
    [SMulCommClass R S R] (c : S) {B : LinearMap.BilinForm R M} (hB : B.IsSkewSymm) :
    (c • B).IsSkewSymm := LinearMap.BilinMap.IsSkewSymm.smul c hB

/-- Flipping the arguments of a skew-symmetric bilinear form preserves skew-symmetry. -/
protected theorem IsSkewSymm.flip {B : LinearMap.BilinForm R M} (hB : B.IsSkewSymm) :
    IsSkewSymm B.flip := LinearMap.BilinMap.IsSkewSymm.flip hB

/-- `B.flip` is skew-symmetric if and only if `B` is skew-symmetric. -/
theorem isSkewSymm_flip {B : LinearMap.BilinForm R M} : IsSkewSymm B.flip ↔ B.IsSkewSymm :=
  LinearMap.BilinMap.isSkewSymm_flip

/-- Precomposing both arguments of a skew-symmetric bilinear form (`B.comp f f`) preserves
skew-symmetry. -/
theorem IsSkewSymm.comp {M' : Type*} [AddCommMonoid M'] [Module R M']
    {B : LinearMap.BilinForm R M} (hB : B.IsSkewSymm) (f : M' →ₗ[R] M) :
    (B.comp f f).IsSkewSymm := LinearMap.BilinMap.IsSkewSymm.compl₁₂ hB f

/-- Restricting a skew-symmetric bilinear form to a submodule preserves skew-symmetry. -/
theorem IsSkewSymm.restrict {B : LinearMap.BilinForm R M} (hB : B.IsSkewSymm)
    (W : Submodule R M) : (B.restrict W).IsSkewSymm := fun x y ↦ hB x y

/-- Congruence along a linear equivalence preserves and reflects skew-symmetry. -/
theorem isSkewSymm_congr_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {B : LinearMap.BilinForm R M} :
    (B.congr e).IsSkewSymm ↔ B.IsSkewSymm :=
  LinearMap.BilinMap.isSkewSymm_compl₁₂_equiv_iff e.symm

/-- Every alternating `R`-bilinear form over a commutative ring is skew-symmetric. -/
theorem IsAlt.isSkewSymm {B : LinearMap.BilinForm R M} (hB : B.IsAlt) : B.IsSkewSymm :=
  LinearMap.IsAlt.isSkewSymm hB

/-- Every skew-symmetric `R`-bilinear form satisfies `2 * B x x = 0` for all `x : M`. -/
theorem IsSkewSymm.two_mul_self {B : LinearMap.BilinForm R M} (hB : B.IsSkewSymm) (x : M) :
    2 * B x x = 0 := by
  simpa only [smul_eq_mul] using LinearMap.BilinMap.IsSkewSymm.two_smul_self hB x

/-- Every skew-symmetric `R`-bilinear form is reflexive. -/
theorem IsSkewSymm.isRefl {B : LinearMap.BilinForm R M} (hB : B.IsSkewSymm) : B.IsRefl :=
  LinearMap.BilinMap.IsSkewSymm.isRefl hB

/-- When `2` is left-regular in `R`, an `R`-bilinear form is alternating iff skew-symmetric. -/
theorem isAlt_iff_isSkewSymm_of_isLeftRegular (h2 : IsLeftRegular (2 : R))
    {B : LinearMap.BilinForm R M} : B.IsAlt ↔ B.IsSkewSymm :=
  ⟨IsAlt.isSkewSymm, fun hB x ↦ h2 ((hB.two_mul_self x).trans (mul_zero 2).symm)⟩

/-- When `[Invertible (2 : R)]`, an `R`-bilinear form is alternating iff skew-symmetric. -/
theorem isAlt_iff_isSkewSymm [Invertible (2 : R)] {B : LinearMap.BilinForm R M} :
    B.IsAlt ↔ B.IsSkewSymm := LinearMap.BilinMap.isAlt_iff_isSkewSymm

end SkewSymm
section Witnesses

variable (R : Type*) [CommRing R]

/-- Standard two-dimensional alternating/skew-symmetric determinant form on `Fin 2 → R`. -/
def skewSymmFinTwo : LinearMap.BilinForm R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun x y : Fin 2 → R ↦ x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

/-- Explicit `LinearMap.mk₂` definition of `skewSymmFinTwo R`. -/
theorem skewSymmFinTwo_def :
    skewSymmFinTwo R =
      LinearMap.mk₂ R (fun x y : Fin 2 → R ↦ x 0 * y 1 - x 1 * y 0)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring) := rfl

/-- Evaluating `skewSymmFinTwo R` on `x, y : Fin 2 → R` gives `x 0 * y 1 - x 1 * y 0`. -/
@[simp, grind =] theorem skewSymmFinTwo_apply (x y : Fin 2 → R) :
    skewSymmFinTwo R x y = x 0 * y 1 - x 1 * y 0 := rfl

/-- `skewSymmFinTwo R` is alternating over every commutative ring `R`. -/
theorem isAlt_skewSymmFinTwo : (skewSymmFinTwo R).IsAlt := fun _ ↦ by simp [mul_comm]

/-- `skewSymmFinTwo R` is skew-symmetric over every commutative ring `R`. -/
theorem isSkewSymm_skewSymmFinTwo : (skewSymmFinTwo R).IsSkewSymm :=
  (isAlt_skewSymmFinTwo R).isSkewSymm

/-- Over `[Nontrivial R]`, `skewSymmFinTwo R` is nonzero. -/
theorem skewSymmFinTwo_ne_zero [Nontrivial R] : skewSymmFinTwo R ≠ 0 := fun h0 ↦ by
  have h1 : skewSymmFinTwo R ![1, 0] ![0, 1] = 0 := by rw [h0]; rfl
  simp at h1

/-- Non-vacuity witness: over `[Nontrivial R]`, `Fin 2 → R` has a nonzero skew-symmetric form. -/
theorem exists_isSkewSymm_ne_zero [Nontrivial R] :
    ∃ B : LinearMap.BilinForm R (Fin 2 → R), B.IsSkewSymm ∧ B ≠ 0 :=
  ⟨skewSymmFinTwo R, isSkewSymm_skewSymmFinTwo R, skewSymmFinTwo_ne_zero R⟩

/-- Non-tautology witness: over `[Nontrivial R]`, `Fin 2 → R` carries a non-skew-symmetric form. -/
theorem exists_not_isSkewSymm [Nontrivial R] :
    ∃ B : LinearMap.BilinForm R (Fin 2 → R), ¬ B.IsSkewSymm :=
  ⟨(MultilinearMap.asymBilinearFinTwo R).toBilinMap, fun h ↦ by simpa using h ![1, 0] ![0, 1]⟩

/-- Over `ZMod 2`, `LinearMap.mul (ZMod 2) (ZMod 2)` is symmetric. -/
theorem isSymm_mul_zmod_two :
    LinearMap.BilinForm.IsSymm (LinearMap.mul (ZMod 2) (ZMod 2)) := ⟨fun x y ↦ mul_comm x y⟩

/-- Over `ZMod 2`, `LinearMap.mul (ZMod 2) (ZMod 2)` is skew-symmetric (`x * y = -(y * x)`). -/
theorem isSkewSymm_mul_zmod_two :
    LinearMap.BilinForm.IsSkewSymm (LinearMap.mul (ZMod 2) (ZMod 2)) := by
  rw [isSkewSymm_iff]; decide

/-- Over `ZMod 2`, `LinearMap.mul (ZMod 2) (ZMod 2)` is not alternating (`1 * 1 = 1 ≠ 0`). -/
theorem not_isAlt_mul_zmod_two :
    ¬ LinearMap.BilinForm.IsAlt (LinearMap.mul (ZMod 2) (ZMod 2)) := fun h ↦ by
  have h1 : LinearMap.mul (ZMod 2) (ZMod 2) 1 1 = 0 := h 1; revert h1; decide

/-- Characteristic-`2` separation witness: over `ZMod 2`, `LinearMap.mul (ZMod 2) (ZMod 2)` is
both symmetric and skew-symmetric, yet not alternating. -/
theorem exists_isSymm_and_isSkewSymm_and_not_isAlt_zmod_two :
    ∃ B : LinearMap.BilinForm (ZMod 2) (ZMod 2), B.IsSymm ∧ B.IsSkewSymm ∧ ¬ B.IsAlt :=
  ⟨LinearMap.mul (ZMod 2) (ZMod 2), isSymm_mul_zmod_two, isSkewSymm_mul_zmod_two,
    not_isAlt_mul_zmod_two⟩

end Witnesses
section ArtinReflexive

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Three-vector identity for reflexive bilinear forms**: if `B : LinearMap.BilinForm R M` is
reflexive over a commutative ring `R`, then `B x y * B z x = B x z * B y x` for `x, y, z : M`. -/
theorem IsRefl.mul_apply_eq_mul_apply {B : LinearMap.BilinForm R M} (hB : B.IsRefl)
    (x y z : M) : B x y * B z x = B x z * B y x := by
  have hw : B x (B x y • z - B x z • y) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, mul_comm (B x y) (B x z), sub_self]
  simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    sub_eq_zero] using hB x _ hw

/-- For any reflexive `R`-bilinear form `B`, `B x x * (B x y - B y x) = 0` for all `x, y : M`. -/
theorem IsRefl.apply_self_mul_sub_apply_eq_zero {B : LinearMap.BilinForm R M} (hB : B.IsRefl)
    (x y : M) : B x x * (B x y - B y x) = 0 := by
  rw [mul_sub, mul_comm (B x x) (B x y)]
  exact sub_eq_zero.mpr (hB.mul_apply_eq_mul_apply x y x)

variable [IsDomain R]

/-- Over an integral domain `R`, any `x` with `B x x ≠ 0` pairs symmetrically with every `y : M`. -/
theorem IsRefl.apply_eq_of_apply_self_ne_zero {B : LinearMap.BilinForm R M} (hB : B.IsRefl)
    {x : M} (hx : B x x ≠ 0) (y : M) : B x y = B y x :=
  sub_eq_zero.mp ((mul_eq_zero.mp (hB.apply_self_mul_sub_apply_eq_zero x y)).resolve_left hx)

/-- **Artin's theorem on reflexive bilinear forms** (implication): over an integral domain `R`,
every reflexive `R`-bilinear form on an arbitrary `R`-module `M` (requiring no finiteness,
freeness, or nondegeneracy) is either symmetric or alternating. -/
theorem IsRefl.isSymm_or_isAlt {B : LinearMap.BilinForm R M} (hB : B.IsRefl) :
    B.IsSymm ∨ B.IsAlt := by
  by_cases halt : B.IsAlt
  · exact Or.inr halt
  · refine Or.inl ⟨fun x y ↦ ?_⟩
    obtain ⟨u, hu⟩ : ∃ u, B u u ≠ 0 := by by_contra! h; exact halt h
    by_cases hxx : B x x ≠ 0
    · exact hB.apply_eq_of_apply_self_ne_zero hxx y
    push Not at hxx
    by_cases hyy : B y y ≠ 0
    · exact (hB.apply_eq_of_apply_self_ne_zero hyy x).symm
    push Not at hyy
    have hux : B u x = B x u := hB.apply_eq_of_apply_self_ne_zero hu x
    have huy : B u y = B y u := hB.apply_eq_of_apply_self_ne_zero hu y
    by_cases hux_self : B (u + x) (u + x) ≠ 0
    · have huxy := hB.apply_eq_of_apply_self_ne_zero hux_self y
      simp only [map_add, LinearMap.add_apply, huy] at huxy
      exact add_left_cancel huxy
    · push Not at hux_self
      have hux_ne : B u x ≠ 0 := fun h0 ↦ hu <| by
        have hexp : B (u + x) (u + x) = B u u + (B u x + B x u) + B x x := by
          simp only [map_add, LinearMap.add_apply]; ring
        rw [hux_self, h0, ← hux, h0, hxx] at hexp; linear_combination -hexp
      have htriple := hB.mul_apply_eq_mul_apply x u y
      rw [← hux, mul_comm (B x y) (B u x)] at htriple
      exact (mul_left_cancel₀ hux_ne htriple).symm

/-- **Artin's classification of reflexive bilinear forms**: over an integral domain `R`, an
`R`-bilinear form `B : LinearMap.BilinForm R M` on an arbitrary `R`-module `M` is reflexive if
and only if `B` is symmetric or `B` is alternating. -/
theorem isRefl_iff_isSymm_or_isAlt {B : LinearMap.BilinForm R M} :
    B.IsRefl ↔ B.IsSymm ∨ B.IsAlt :=
  ⟨IsRefl.isSymm_or_isAlt, fun h ↦ h.elim IsSymm.isRefl IsAlt.isRefl⟩

end ArtinReflexive
section CounterexampleAndDichotomy

/-- Explicit `(ℤ × ℤ)`-bilinear form on `Fin 2 → ℤ × ℤ` acting as the dot product on the first
`ℤ`-coordinate and as the alternating determinant form on the second `ℤ`-coordinate. -/
def reflNonSymmNonAltIntProd : LinearMap.BilinForm (ℤ × ℤ) (Fin 2 → ℤ × ℤ) :=
  LinearMap.mk₂ (ℤ × ℤ)
    (fun x y : Fin 2 → ℤ × ℤ ↦
      ((x 0).1 * (y 0).1 + (x 1).1 * (y 1).1, (x 0).2 * (y 1).2 - (x 1).2 * (y 0).2))
    (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)

/-- Explicit `LinearMap.mk₂` definition of `reflNonSymmNonAltIntProd`. -/
theorem reflNonSymmNonAltIntProd_def :
    reflNonSymmNonAltIntProd =
      LinearMap.mk₂ (ℤ × ℤ)
        (fun x y : Fin 2 → ℤ × ℤ ↦
          ((x 0).1 * (y 0).1 + (x 1).1 * (y 1).1, (x 0).2 * (y 1).2 - (x 1).2 * (y 0).2))
        (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
        (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring) := rfl

/-- Evaluating `reflNonSymmNonAltIntProd` on `x, y : Fin 2 → ℤ × ℤ`. -/
@[simp, grind =] theorem reflNonSymmNonAltIntProd_apply (x y : Fin 2 → ℤ × ℤ) :
    reflNonSymmNonAltIntProd x y =
      ((x 0).1 * (y 0).1 + (x 1).1 * (y 1).1, (x 0).2 * (y 1).2 - (x 1).2 * (y 0).2) := rfl

/-- `LinearMap.BilinForm.reflNonSymmNonAltIntProd` is reflexive over `ℤ × ℤ`. -/
theorem isRefl_reflNonSymmNonAltIntProd : reflNonSymmNonAltIntProd.IsRefl := fun x y h ↦ by
  rw [reflNonSymmNonAltIntProd_apply, Prod.mk_eq_zero] at h ⊢
  exact ⟨by linear_combination h.1, by linear_combination -h.2⟩

/-- `LinearMap.BilinForm.reflNonSymmNonAltIntProd` is not symmetric. -/
theorem not_isSymm_reflNonSymmNonAltIntProd : ¬ reflNonSymmNonAltIntProd.IsSymm := fun h ↦ by
  have h1 := h.eq ![(1, 1), (0, 0)] ![(0, 0), (1, 1)]; simp [reflNonSymmNonAltIntProd_apply] at h1

/-- `LinearMap.BilinForm.reflNonSymmNonAltIntProd` is not alternating. -/
theorem not_isAlt_reflNonSymmNonAltIntProd : ¬ reflNonSymmNonAltIntProd.IsAlt := fun h ↦ by
  have h1 := h ![(1, 1), (0, 0)]; simp [reflNonSymmNonAltIntProd_apply] at h1

/-- **Failure of Artin's dichotomy over rings with zero divisors**: over `ℤ × ℤ`, `Fin 2 → ℤ × ℤ`
admits a reflexive bilinear form that is neither symmetric nor alternating. -/
theorem exists_isRefl_and_not_isSymm_and_not_isAlt_int_prod :
    ∃ B : LinearMap.BilinForm (ℤ × ℤ) (Fin 2 → ℤ × ℤ),
      B.IsRefl ∧ ¬ B.IsSymm ∧ ¬ B.IsAlt :=
  ⟨reflNonSymmNonAltIntProd, isRefl_reflNonSymmNonAltIntProd,
    not_isSymm_reflNonSymmNonAltIntProd, not_isAlt_reflNonSymmNonAltIntProd⟩

/-- **Normal-form dichotomy for nondegenerate reflexive bilinear forms** over a field `K` in which
every element is a square: on a finite-dimensional `K`-vector space `V`, any nondegenerate
reflexive bilinear form `B` is either alternating with Gram matrix `Matrix.J (Fin m) K` in a
symplectic basis, or symmetric and non-alternating with Gram matrix `1` in an orthonormal basis. -/
theorem IsRefl.exists_basis_toMatrix_eq_J_or_toMatrix_eq_one
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hsq : ∀ a : K, IsSquare a) (hB : B.IsRefl)
    (hnd : B.Nondegenerate) :
    (B.IsAlt ∧
        ∃ (m : ℕ) (b : Module.Basis (Fin m ⊕ Fin m) K V),
          BilinForm.toMatrix b B = Matrix.J (Fin m) K) ∨
      (B.IsSymm ∧ ¬ B.IsAlt ∧
        ∃ b : Module.Basis (Fin (Module.finrank K V)) K V, BilinForm.toMatrix b B = 1) := by
  have h_or : B.IsSymm ∨ B.IsAlt := hB.isSymm_or_isAlt
  rcases hnd.exists_basis_toMatrix_eq_J_or_toMatrix_eq_one hsq h_or.symm with h1 | ⟨halt, hb⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h_or.resolve_right halt, halt, hb⟩

end CounterexampleAndDichotomy
end LinearMap.BilinForm
namespace MultilinearMap
section SymmBilin

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

private theorem perm_fin_two_eq_one_or_swap :
    ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide

/-- `(LinearMap.BilinMap.toMultilinearMap B).IsSymmetric` holds iff `B` belongs to
`LinearMap.BilinMap.symmSubmodule R M N`. -/
theorem isSymmetric_toMultilinearMap_iff {B : LinearMap.BilinMap R M N} :
    (LinearMap.BilinMap.toMultilinearMap B).IsSymmetric ↔
      B ∈ LinearMap.BilinMap.symmSubmodule R M N := by
  rw [isSymmetric_def, LinearMap.BilinMap.mem_symmSubmodule_iff_flip]
  refine ⟨fun h ↦ ?_, fun h σ ↦ ?_⟩
  · rw [← LinearMap.BilinMap.toBilinMap_toMultilinearMap B.flip,
      LinearMap.BilinMap.toMultilinearMap_flip, h (Equiv.swap 0 1),
      LinearMap.BilinMap.toBilinMap_toMultilinearMap]
  · rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
    · rfl
    · rw [← LinearMap.BilinMap.toMultilinearMap_flip, h]

/-- `m.toBilinMap` lies in `symmSubmodule R M N` if and only if `m` is symmetric. -/
theorem toBilinMap_mem_symmSubmodule_iff
    {m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ M) N} :
    m.toBilinMap ∈ LinearMap.BilinMap.symmSubmodule R M N ↔ m.IsSymmetric := by
  rw [← isSymmetric_toMultilinearMap_iff, LinearMap.BilinMap.toMultilinearMap_toBilinMap]

variable (R M N) in
/-- Canonical `R`-linear equivalence between `MultilinearMap.symmetricSubmodule R (Fin 2) M N` and
`LinearMap.BilinMap.symmSubmodule R M N`. -/
def symmBilinSubmoduleEquiv :
    symmetricSubmodule R (Fin 2) M N ≃ₗ[R] LinearMap.BilinMap.symmSubmodule R M N where
  toFun m := ⟨m.val.toBilinMap, toBilinMap_mem_symmSubmodule_iff.mpr m.property⟩
  map_add' _ _ := by ext x y; simp
  map_smul' _ _ := by ext x y; simp
  invFun B := ⟨LinearMap.BilinMap.toMultilinearMap B.val, isSymmetric_toMultilinearMap_iff.mpr
      B.property⟩
  left_inv m := Subtype.ext (LinearMap.BilinMap.toMultilinearMap_toBilinMap m.val)
  right_inv B := Subtype.ext (LinearMap.BilinMap.toBilinMap_toMultilinearMap B.val)

/-- Coercing `MultilinearMap.symmBilinSubmoduleEquiv R M N m` to `BilinMap` returns
`m.1.toBilinMap`. -/
@[simp, grind =] theorem coe_symmBilinSubmoduleEquiv_apply (m : symmetricSubmodule R (Fin 2) M N) :
    (symmBilinSubmoduleEquiv R M N m : LinearMap.BilinMap R M N) = m.val.toBilinMap := rfl

/-- Coercing `(MultilinearMap.symmBilinSubmoduleEquiv R M N).symm B` to a multilinear map returns
`LinearMap.BilinMap.toMultilinearMap B.1`. -/
@[simp, grind =] theorem coe_symmBilinSubmoduleEquiv_symm_apply
    (B : LinearMap.BilinMap.symmSubmodule R M N) :
    ((symmBilinSubmoduleEquiv R M N).symm B : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ M) N) =
      LinearMap.BilinMap.toMultilinearMap B.val := rfl

end SymmBilin
end MultilinearMap
namespace SymmetricPower
section SymmSquareEquiv

universe v w
variable (R : Type) (M : Type v) (N : Type w)
variable [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- **Universal `R`-linear equivalence between symmetric-square linear maps and symmetric bilinear
maps**: precomposing `ψ : Sym[R]^2 M →ₗ[R] N` with `(x, y) ↦ tprod R ![x, y]` identifies
`Sym[R]^2 M →ₗ[R] N` `R`-linearly with `LinearMap.BilinMap.symmSubmodule R M N`. -/
noncomputable def symmBilinSubmoduleEquiv :
    (SymmetricPower R (Fin 2) M →ₗ[R] N) ≃ₗ[R] LinearMap.BilinMap.symmSubmodule R M N :=
  (liftLinearEquiv (R := R) (ι := Fin 2) (M := M) (N := N)).symm.trans
    (MultilinearMap.symmBilinSubmoduleEquiv R M N)

/-- Structural factorization of `SymmetricPower.symmBilinSubmoduleEquiv`. -/
theorem symmBilinSubmoduleEquiv_def :
    symmBilinSubmoduleEquiv R M N =
      (liftLinearEquiv (R := R) (ι := Fin 2) (M := M) (N := N)).symm.trans
        (MultilinearMap.symmBilinSubmoduleEquiv R M N) := rfl
variable {R M N}

/-- Evaluating `SymmetricPower.symmBilinSubmoduleEquiv R M N ψ` on `(x, y)` gives
`ψ (tprod R ![x, y])`. -/
@[simp, grind =] theorem coe_symmBilinSubmoduleEquiv_apply
    (ψ : SymmetricPower R (Fin 2) M →ₗ[R] N) (x y : M) :
    (symmBilinSubmoduleEquiv R M N ψ : LinearMap.BilinMap R M N) x y = ψ (tprod R ![x, y]) := by
  simp [symmBilinSubmoduleEquiv_def]

/-- Evaluating `(SymmetricPower.symmBilinSubmoduleEquiv R M N).symm B` on a pure symmetric tensor
`⨂ₛ[R] i, v i` recovers `(B : LinearMap.BilinMap R M N) (v 0) (v 1)`. -/
@[simp, grind =] theorem symmBilinSubmoduleEquiv_symm_apply_tprod
    (B : LinearMap.BilinMap.symmSubmodule R M N) (v : Fin 2 → M) :
    (symmBilinSubmoduleEquiv R M N).symm B (⨂ₛ[R] i, v i) =
      (B : LinearMap.BilinMap R M N) (v 0) (v 1) := by simp [symmBilinSubmoduleEquiv_def]

variable (R M) in
/-- Canonical `R`-linear equivalence `Module.Dual R (SymmetricPower R (Fin 2) M) ≃ₗ[R]
LinearMap.BilinMap.symmSubmodule R M R`. -/
noncomputable def symmBilinFormDualEquiv :
    Module.Dual R (SymmetricPower R (Fin 2) M) ≃ₗ[R] LinearMap.BilinMap.symmSubmodule R M R :=
  symmBilinSubmoduleEquiv R M R

variable (R M) in
/-- Explicit identification of `symmBilinFormDualEquiv R M` with `symmBilinSubmoduleEquiv R M R`. -/
theorem symmBilinFormDualEquiv_def :
    symmBilinFormDualEquiv R M = symmBilinSubmoduleEquiv R M R := rfl

/-- Coercing `SymmetricPower.symmBilinFormDualEquiv R M ψ` to `LinearMap.BilinForm R M` agrees
with `TauCeti.BilinForm.ofSymmetricSquareDual ψ`. -/
@[simp, grind =] theorem coe_symmBilinFormDualEquiv_eq_ofSymmetricSquareDual
    (ψ : Module.Dual R (SymmetricPower R (Fin 2) M)) :
    (symmBilinFormDualEquiv R M ψ : LinearMap.BilinForm R M) =
      TauCeti.BilinForm.ofSymmetricSquareDual ψ := by ext x y; simp [symmBilinFormDualEquiv_def]

/-- Evaluating `(SymmetricPower.symmBilinFormDualEquiv R M).symm B` on `⨂ₛ[R] i, v i` recovers
`(B : LinearMap.BilinForm R M) (v 0) (v 1)`. -/
@[simp, grind =] theorem symmBilinFormDualEquiv_symm_apply_tprod
    (B : LinearMap.BilinMap.symmSubmodule R M R) (v : Fin 2 → M) :
    (symmBilinFormDualEquiv R M).symm B (⨂ₛ[R] i, v i) =
      (B : LinearMap.BilinForm R M) (v 0) (v 1) := by simp [symmBilinFormDualEquiv_def]

end SymmSquareEquiv
section SymmSquareULift

universe u v w
variable (R : Type u) (M : Type v) (N : Type w)
variable [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Universe-polymorphic `R`-linear equivalence between symmetric multilinear maps indexed by
`ULift.{u} (Fin 2)` and `Fin 2`. -/
def symmetricSubmoduleULiftEquiv :
    MultilinearMap.symmetricSubmodule R (ULift.{u} (Fin 2)) M N ≃ₗ[R]
      MultilinearMap.symmetricSubmodule R (Fin 2) M N where
  toFun m := ⟨m.val.domDomCongr Equiv.ulift, m.property.domDomCongr Equiv.ulift⟩
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp
  invFun m := ⟨m.val.domDomCongr Equiv.ulift.symm, m.property.domDomCongr Equiv.ulift.symm⟩
  left_inv _ := Subtype.ext <| MultilinearMap.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext <| MultilinearMap.ext fun _ ↦ rfl

/-- Coercing `symmetricSubmoduleULiftEquiv R M N m` to a multilinear map returns
`m.1.domDomCongr Equiv.ulift`. -/
@[simp, grind =] theorem coe_symmetricSubmoduleULiftEquiv_apply
    (m : MultilinearMap.symmetricSubmodule R (ULift.{u} (Fin 2)) M N) :
    (symmetricSubmoduleULiftEquiv R M N m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ M) N) =
      m.val.domDomCongr Equiv.ulift := rfl

/-- Coercing `(symmetricSubmoduleULiftEquiv R M N).symm m` to a multilinear map returns
`m.1.domDomCongr Equiv.ulift.symm`. -/
@[simp, grind =] theorem coe_symmetricSubmoduleULiftEquiv_symm_apply
    (m : MultilinearMap.symmetricSubmodule R (Fin 2) M N) :
    ((symmetricSubmoduleULiftEquiv R M N).symm m :
        MultilinearMap (RingHom.id R) (fun _ : ULift.{u} (Fin 2) ↦ M) N) =
      m.val.domDomCongr Equiv.ulift.symm := rfl

/-- Universe-polymorphic `R`-linear equivalence between linear maps out of
`SymmetricPower R (ULift.{u} (Fin 2)) M` and `LinearMap.BilinMap.symmSubmodule R M N`. -/
noncomputable def symmBilinSubmoduleEquivULift :
    (SymmetricPower R (ULift.{u} (Fin 2)) M →ₗ[R] N) ≃ₗ[R] LinearMap.BilinMap.symmSubmodule R M N :=
  (liftLinearEquiv (R := R) (ι := ULift.{u} (Fin 2)) (M := M) (N := N)).symm.trans
    ((symmetricSubmoduleULiftEquiv R M N).trans (MultilinearMap.symmBilinSubmoduleEquiv R M N))

/-- Structural factorization of `SymmetricPower.symmBilinSubmoduleEquivULift`. -/
theorem symmBilinSubmoduleEquivULift_def :
    symmBilinSubmoduleEquivULift R M N =
      (liftLinearEquiv (R := R) (ι := ULift.{u} (Fin 2)) (M := M) (N := N)).symm.trans
        ((symmetricSubmoduleULiftEquiv R M N).trans
          (MultilinearMap.symmBilinSubmoduleEquiv R M N)) := rfl
variable {R M N}

/-- Evaluating `SymmetricPower.symmBilinSubmoduleEquivULift R M N ψ` on `(x, y)` gives
`ψ (⨂ₛ[R] i : ULift.{u} (Fin 2), ![x, y] i.down)`. -/
@[simp, grind =] theorem coe_symmBilinSubmoduleEquivULift_apply
    (ψ : SymmetricPower R (ULift.{u} (Fin 2)) M →ₗ[R] N) (x y : M) :
    (symmBilinSubmoduleEquivULift R M N ψ : LinearMap.BilinMap R M N) x y =
      ψ (⨂ₛ[R] i : ULift.{u} (Fin 2), ![x, y] i.down) := by
  simp [symmBilinSubmoduleEquivULift_def]

/-- Evaluating `(SymmetricPower.symmBilinSubmoduleEquivULift R M N).symm B` on `⨂ₛ[R] i, v i`
recovers `(B : LinearMap.BilinMap R M N) (v (ULift.up 0)) (v (ULift.up 1))`. -/
@[simp, grind =] theorem symmBilinSubmoduleEquivULift_symm_apply_tprod
    (B : LinearMap.BilinMap.symmSubmodule R M N) (v : ULift.{u} (Fin 2) → M) :
    (symmBilinSubmoduleEquivULift R M N).symm B (⨂ₛ[R] i, v i) =
      (B : LinearMap.BilinMap R M N) (v (ULift.up 0)) (v (ULift.up 1)) := by
  simp [symmBilinSubmoduleEquivULift_def]

end SymmSquareULift
end SymmetricPower
