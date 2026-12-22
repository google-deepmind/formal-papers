module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.ZMod.Basic

/-!
# Equivariant $\mathbb{F}_2$-Chain Complexes and the Chain-Level Borsuk--Ulam Obstruction

This module develops the homological algebra of $\mathbb{N}$-indexed augmented chain complexes over
`ZMod 2` equipped with an augmentation-preserving chain involution
(`AlgebraicTopology.ZModTwoAugComplex`), the associated norm operator `ν = id + T`
(`AlgebraicTopology.ZModTwoAugComplex.normOp`), equivariant augmentation-preserving chain maps
(`AlgebraicTopology.ZModTwoAugComplexHom`), and the algebraic chain-level Borsuk--Ulam obstruction
(the $\mathbb{Z}/2\mathbb{Z}$-case of Dold's chain-level theorem), together with concrete
`[Nontrivial]` cellular sphere witnesses and hypothesis-sharpness counterexamples.

## Main declarations

- **Augmented $\mathbb{F}_2$-complexes with involution and norm operators**:
  `AlgebraicTopology.ZModTwoAugComplex`, `AlgebraicTopology.ZModTwoAugComplex.normOp`,
  `AlgebraicTopology.ZModTwoAugComplex.normOp_def`,
  `AlgebraicTopology.ZModTwoAugComplex.normOp_apply`,
  `AlgebraicTopology.ZModTwoAugComplex.normOp_comp_normOp`,
  `AlgebraicTopology.ZModTwoAugComplex.d_comp_normOp`,
  `AlgebraicTopology.ZModTwoAugComplex.aug_comp_normOp`,
  `AlgebraicTopology.ZModTwoAugComplex.range_normOp_le_ker_normOp`,
  `AlgebraicTopology.ZModTwoAugComplex.ker_normOp_eq_range_iff`.
- **Equivariant augmentation-preserving chain maps**:
  `AlgebraicTopology.ZModTwoAugComplexHom`, `AlgebraicTopology.ZModTwoAugComplexHom.id`,
  `AlgebraicTopology.ZModTwoAugComplexHom.comp`,
  `AlgebraicTopology.ZModTwoAugComplexHom.comm_normOp`.
- **Chain-level Borsuk--Ulam obstruction**:
  `AlgebraicTopology.no_equivariant_aug_chainMap` (unbundled chain map),
  `AlgebraicTopology.ZModTwoAugComplexHom.isEmpty_of_exact` (bundled `IsEmpty` theorem).
- **Cellular sphere and sharpness witnesses**:
  `AlgebraicTopology.sphereSubmodule`, `AlgebraicTopology.sphereCellularComplex`,
  `AlgebraicTopology.isEmpty_sphereCellularComplexHom`,
  `AlgebraicTopology.isEmpty_sphereCellularComplexHom_zero`,
  `AlgebraicTopology.isEmpty_sphereCellularComplexHom_one`,
  `AlgebraicTopology.pointSubmodule`, `AlgebraicTopology.pointCellularComplex`,
  `AlgebraicTopology.toPointCellularComplex`,
  `AlgebraicTopology.sharpness_normExact_fixedPoint_zero`,
  `AlgebraicTopology.intervalSubmodule`, `AlgebraicTopology.intervalCellularComplex`,
  `AlgebraicTopology.sphereTwoToIntervalHom`,
  `AlgebraicTopology.sharpness_normExact_fixedCell_one`,
  `AlgebraicTopology.sharpness_sourceExact_one`,
  `AlgebraicTopology.sharpness_augExact_zero`,
  `AlgebraicTopology.sharpness_vanish_zero`,
  `AlgebraicTopology.zeroAugSubmodule`, `AlgebraicTopology.zeroAugComplex`,
  `AlgebraicTopology.sharpness_augSurj_zero`.

## References

* Hehui Wu, Ningyuan Yang, *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
  Antipodal-Coloring Conjecture*, arXiv:2607.19276 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

namespace AlgebraicTopology

private lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma zmod2_add_eq_zero_iff {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {x y : M} :
    x + y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zmod2_add_self x⟩
  calc
    x = x + (y + y) := by rw [zmod2_add_self, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

private lemma zmod2_eq_add_of_add_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {x y z : M} (h : x = y + z) : y = x + z := by
  rw [h, add_assoc, zmod2_add_self, add_zero]

private lemma dite_eq_then {α : Sort*} {P : Prop} [Decidable P] (h : P)
    {a : P → α} {b : ¬ P → α} :
    (if h' : P then a h' else b h') = a h := by
  split_ifs
  rfl

private lemma dite_eq_else {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P)
    {a : P → α} {b : ¬ P → α} :
    (if h' : P then a h' else b h') = b h := by
  split_ifs
  rfl

/-! ### 1. Augmented `ZMod 2`-Chain Complexes with Involution and Norm Operators -/

section Complex

/-- An `ℕ`-indexed augmented chain complex over `ZMod 2` equipped with an augmentation-preserving
chain involution `inv`. -/
@[ext]
structure ZModTwoAugComplex (C : ℕ → Type u)
    [∀ i, AddCommGroup (C i)] [∀ i, Module (ZMod 2) (C i)] where
  /-- The degree-`i` differential `C (i + 1) →ₗ[ZMod 2] C i`. -/
  d : ∀ i : ℕ, C (i + 1) →ₗ[ZMod 2] C i
  /-- The augmentation map `C 0 →ₗ[ZMod 2] ZMod 2`. -/
  aug : C 0 →ₗ[ZMod 2] ZMod 2
  /-- The degree-`i` chain involution `C i →ₗ[ZMod 2] C i`. -/
  inv : ∀ i : ℕ, C i →ₗ[ZMod 2] C i
  /-- Consecutive differentials compose to zero: `d i ∘ d (i + 1) = 0`. -/
  d_comp_d : ∀ i : ℕ, (d i).comp (d (i + 1)) = 0
  /-- The augmentation vanishes on `1`-boundaries: `aug ∘ d 0 = 0`. -/
  aug_comp_d : aug.comp (d 0) = 0
  /-- The differential intertwines the involution: `d i ∘ inv (i + 1) = inv i ∘ d i`. -/
  d_comp_inv : ∀ i : ℕ, (d i).comp (inv (i + 1)) = (inv i).comp (d i)
  /-- The involution squares to the identity in every degree: `inv i ∘ inv i = id`. -/
  inv_comp_inv : ∀ i : ℕ, (inv i).comp (inv i) = LinearMap.id
  /-- The augmentation is invariant under the degree-`0` involution: `aug ∘ inv 0 = aug`. -/
  aug_comp_inv : aug.comp (inv 0) = aug

namespace ZModTwoAugComplex

variable {C : ℕ → Type u} [∀ i, AddCommGroup (C i)] [∀ i, Module (ZMod 2) (C i)]

attribute [simp] d_comp_d aug_comp_d inv_comp_inv aug_comp_inv

/-- Elementwise differential-square-zero identity `K.d i (K.d (i + 1) x) = 0`. -/
@[simp, grind =]
theorem d_comp_d_apply (K : ZModTwoAugComplex C) (i : ℕ) (x : C (i + 2)) :
    K.d i (K.d (i + 1) x) = 0 := by
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun (K.d_comp_d i) x

/-- Elementwise augmentation-differential vanishing `K.aug (K.d 0 x) = 0`. -/
@[simp, grind =]
theorem aug_comp_d_apply (K : ZModTwoAugComplex C) (x : C 1) :
    K.aug (K.d 0 x) = 0 := by
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun K.aug_comp_d x

/-- Elementwise equivariance of the differential:
`K.d i (K.inv (i + 1) x) = K.inv i (K.d i x)`. -/
theorem d_comp_inv_apply (K : ZModTwoAugComplex C) (i : ℕ) (x : C (i + 1)) :
    K.d i (K.inv (i + 1) x) = K.inv i (K.d i x) := by
  simpa only [LinearMap.comp_apply] using DFunLike.congr_fun (K.d_comp_inv i) x

/-- Elementwise involutivity `K.inv i (K.inv i x) = x`. -/
@[simp, grind =]
theorem inv_comp_inv_apply (K : ZModTwoAugComplex C) (i : ℕ) (x : C i) :
    K.inv i (K.inv i x) = x := by
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
    DFunLike.congr_fun (K.inv_comp_inv i) x

/-- Elementwise invariance of the augmentation: `K.aug (K.inv 0 x) = K.aug x`. -/
@[simp, grind =]
theorem aug_comp_inv_apply (K : ZModTwoAugComplex C) (x : C 0) :
    K.aug (K.inv 0 x) = K.aug x := by
  simpa only [LinearMap.comp_apply] using DFunLike.congr_fun K.aug_comp_inv x

/-- The norm operator `ν_i = id + inv_i : C_i →ₗ[ZMod 2] C_i` associated to a `ZMod 2`-augmented
chain complex with involution. -/
def normOp (K : ZModTwoAugComplex C) (i : ℕ) : C i →ₗ[ZMod 2] C i :=
  LinearMap.id + K.inv i

/-- Definitional equation for `ZModTwoAugComplex.normOp`. -/
theorem normOp_def (K : ZModTwoAugComplex C) (i : ℕ) :
    K.normOp i = LinearMap.id + K.inv i := rfl

/-- Elementwise evaluation of `ZModTwoAugComplex.normOp`. -/
@[simp, grind =]
theorem normOp_apply (K : ZModTwoAugComplex C) (i : ℕ) (x : C i) :
    K.normOp i x = x + K.inv i x := rfl

/-- Over `ZMod 2`, the norm operator squares to zero: `(K.normOp i).comp (K.normOp i) = 0`. -/
@[simp]
theorem normOp_comp_normOp (K : ZModTwoAugComplex C) (i : ℕ) :
    (K.normOp i).comp (K.normOp i) = 0 := by
  ext x
  simp only [LinearMap.comp_apply, normOp_apply, map_add, inv_comp_inv_apply, LinearMap.zero_apply]
  rw [add_comm (K.inv i x) x, add_add_add_comm, zmod2_add_self, zmod2_add_self, add_zero]

/-- Elementwise square-zero property of the norm operator: `K.normOp i (K.normOp i x) = 0`. -/
@[grind =]
theorem normOp_normOp_apply (K : ZModTwoAugComplex C) (i : ℕ) (x : C i) :
    K.normOp i (K.normOp i x) = 0 := by
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun (K.normOp_comp_normOp i) x

/-- The differential commutes with the norm operator:
`(K.d i).comp (K.normOp (i + 1)) = (K.normOp i).comp (K.d i)`. -/
theorem d_comp_normOp (K : ZModTwoAugComplex C) (i : ℕ) :
    (K.d i).comp (K.normOp (i + 1)) = (K.normOp i).comp (K.d i) := by
  ext x
  simp only [LinearMap.comp_apply, normOp_apply, map_add, d_comp_inv_apply]

/-- Elementwise commutation of the differential with the norm operator. -/
theorem d_normOp_apply (K : ZModTwoAugComplex C) (i : ℕ) (x : C (i + 1)) :
    K.d i (K.normOp (i + 1) x) = K.normOp i (K.d i x) := by
  simpa only [LinearMap.comp_apply] using DFunLike.congr_fun (K.d_comp_normOp i) x

/-- Over `ZMod 2`, the augmentation vanishes on the norm operator:
`K.aug.comp (K.normOp 0) = 0`. -/
@[simp]
theorem aug_comp_normOp (K : ZModTwoAugComplex C) :
    K.aug.comp (K.normOp 0) = 0 := by
  ext x
  simp only [LinearMap.comp_apply, normOp_apply, map_add, aug_comp_inv_apply,
    zmod2_add_self, LinearMap.zero_apply]

/-- Elementwise vanishing of the augmentation on the norm operator: `K.aug (K.normOp 0 x) = 0`. -/
@[grind =]
theorem aug_normOp_apply (K : ZModTwoAugComplex C) (x : C 0) :
    K.aug (K.normOp 0 x) = 0 := by
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun K.aug_comp_normOp x

/-- The involution acts trivially on the left of the norm operator. -/
@[simp]
theorem inv_comp_normOp (K : ZModTwoAugComplex C) (i : ℕ) :
    (K.inv i).comp (K.normOp i) = K.normOp i := by
  ext x
  simp only [LinearMap.comp_apply, normOp_apply, map_add, inv_comp_inv_apply, add_comm]

/-- The involution acts trivially on the right of the norm operator. -/
@[simp]
theorem normOp_comp_inv (K : ZModTwoAugComplex C) (i : ℕ) :
    (K.normOp i).comp (K.inv i) = K.normOp i := by
  ext x
  simp only [LinearMap.comp_apply, normOp_apply, inv_comp_inv_apply, add_comm]

/-- Since `(K.normOp i)^2 = 0`, the range of `K.normOp i` is always contained in its kernel. -/
theorem range_normOp_le_ker_normOp (K : ZModTwoAugComplex C) (i : ℕ) :
    LinearMap.range (K.normOp i) ≤ LinearMap.ker (K.normOp i) := by
  rintro _ ⟨x, rfl⟩
  simp only [LinearMap.mem_ker, normOp_normOp_apply]

/-- Characterization of exactness of `K.normOp i` in terms of lifting norm-cocycles. -/
theorem ker_normOp_eq_range_iff (K : ZModTwoAugComplex C) (i : ℕ) :
    LinearMap.ker (K.normOp i) = LinearMap.range (K.normOp i) ↔
      ∀ y : C i, K.normOp i y = 0 → ∃ z : C i, K.normOp i z = y := by
  refine ⟨fun h y hy ↦ ?_, fun h ↦ le_antisymm ?_ (K.range_normOp_le_ker_normOp i)⟩
  · have hy' : y ∈ LinearMap.range (K.normOp i) := h ▸ LinearMap.mem_ker.mpr hy
    exact hy'
  · intro y hy
    exact h y (LinearMap.mem_ker.mp hy)

end ZModTwoAugComplex

end Complex

/-! ### 2. Equivariant Augmentation-Preserving Chain Maps -/

section Hom

variable {C : ℕ → Type u} [∀ i, AddCommGroup (C i)] [∀ i, Module (ZMod 2) (C i)]
variable {D : ℕ → Type v} [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod 2) (D i)]
variable {E : ℕ → Type w} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod 2) (E i)]

/-- An equivariant, augmentation-preserving chain map between two augmented `ZMod 2`-chain
complexes with involutions. -/
@[ext]
structure ZModTwoAugComplexHom (K : ZModTwoAugComplex C) (L : ZModTwoAugComplex D) where
  /-- The degree-`i` `ZMod 2`-linear component `C i →ₗ[ZMod 2] D i`. -/
  f : ∀ i : ℕ, C i →ₗ[ZMod 2] D i
  /-- Chain-map condition: `L.d i ∘ f (i + 1) = f i ∘ K.d i`. -/
  comm_d : ∀ i : ℕ, (L.d i).comp (f (i + 1)) = (f i).comp (K.d i)
  /-- Augmentation preservation: `L.aug ∘ f 0 = K.aug`. -/
  comm_aug : L.aug.comp (f 0) = K.aug
  /-- Involution equivariance: `L.inv i ∘ f i = f i ∘ K.inv i`. -/
  comm_inv : ∀ i : ℕ, (L.inv i).comp (f i) = (f i).comp (K.inv i)

namespace ZModTwoAugComplexHom

/-- The identity equivariant augmentation-preserving chain map on `K`. -/
def id (K : ZModTwoAugComplex C) : ZModTwoAugComplexHom K K where
  f _ := LinearMap.id
  comm_d _ := by ext; simp
  comm_aug := by ext; simp
  comm_inv _ := by ext; simp

/-- Definitional equation for `ZModTwoAugComplexHom.id`. -/
theorem id_def (K : ZModTwoAugComplex C) :
    id K =
      { f := fun _ ↦ LinearMap.id
        comm_d := fun _ ↦ by ext; simp
        comm_aug := by ext; simp
        comm_inv := fun _ ↦ by ext; simp } := rfl

/-- The degree-`i` component of `ZModTwoAugComplexHom.id K` is `LinearMap.id`. -/
@[simp, grind =]
theorem id_f (K : ZModTwoAugComplex C) (i : ℕ) : (id K).f i = LinearMap.id := rfl

/-- Composition of equivariant augmentation-preserving chain maps. -/
def comp {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D} {M : ZModTwoAugComplex E}
    (g : ZModTwoAugComplexHom L M) (φ : ZModTwoAugComplexHom K L) :
    ZModTwoAugComplexHom K M where
  f i := (g.f i).comp (φ.f i)
  comm_d i := by
    rw [← LinearMap.comp_assoc, g.comm_d i, LinearMap.comp_assoc, φ.comm_d i,
      ← LinearMap.comp_assoc]
  comm_aug := by
    rw [← LinearMap.comp_assoc, g.comm_aug, φ.comm_aug]
  comm_inv i := by
    rw [← LinearMap.comp_assoc, g.comm_inv i, LinearMap.comp_assoc, φ.comm_inv i,
      ← LinearMap.comp_assoc]

/-- Definitional equation for `ZModTwoAugComplexHom.comp`. -/
theorem comp_def {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D} {M : ZModTwoAugComplex E}
    (g : ZModTwoAugComplexHom L M) (φ : ZModTwoAugComplexHom K L) (i : ℕ) :
    (g.comp φ).f i = (g.f i).comp (φ.f i) := rfl

/-- The degree-`i` component of `g.comp φ` is `(g.f i).comp (φ.f i)`. -/
@[simp, grind =]
theorem comp_f {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D} {M : ZModTwoAugComplex E}
    (g : ZModTwoAugComplexHom L M) (φ : ZModTwoAugComplexHom K L) (i : ℕ) :
    (g.comp φ).f i = (g.f i).comp (φ.f i) := rfl

/-- Left identity law for `ZModTwoAugComplexHom.comp`. -/
@[simp]
theorem id_comp {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D}
    (φ : ZModTwoAugComplexHom K L) : (id L).comp φ = φ := by
  ext i x
  simp

/-- Right identity law for `ZModTwoAugComplexHom.comp`. -/
@[simp]
theorem comp_id {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D}
    (φ : ZModTwoAugComplexHom K L) : φ.comp (id K) = φ := by
  ext i x
  simp

/-- Associativity of `ZModTwoAugComplexHom.comp`. -/
@[simp]
theorem comp_assoc {N : ℕ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod 2) (N i)]
    {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D}
    {M : ZModTwoAugComplex E} {P : ZModTwoAugComplex N}
    (h : ZModTwoAugComplexHom M P) (g : ZModTwoAugComplexHom L M)
    (φ : ZModTwoAugComplexHom K L) :
    (h.comp g).comp φ = h.comp (g.comp φ) := by
  ext i x
  simp

/-- Elementwise chain-map compatibility: `L.d i (φ.f (i + 1) x) = φ.f i (K.d i x)`. -/
theorem comm_d_apply {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D}
    (φ : ZModTwoAugComplexHom K L) (i : ℕ) (x : C (i + 1)) :
    L.d i (φ.f (i + 1) x) = φ.f i (K.d i x) := by
  simpa only [LinearMap.comp_apply] using DFunLike.congr_fun (φ.comm_d i) x

/-- Elementwise augmentation preservation: `L.aug (φ.f 0 x) = K.aug x`. -/
@[simp, grind =]
theorem comm_aug_apply {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D}
    (φ : ZModTwoAugComplexHom K L) (x : C 0) :
    L.aug (φ.f 0 x) = K.aug x := by
  simpa only [LinearMap.comp_apply] using DFunLike.congr_fun φ.comm_aug x

/-- Elementwise involution equivariance: `L.inv i (φ.f i x) = φ.f i (K.inv i x)`. -/
theorem comm_inv_apply {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D}
    (φ : ZModTwoAugComplexHom K L) (i : ℕ) (x : C i) :
    L.inv i (φ.f i x) = φ.f i (K.inv i x) := by
  simpa only [LinearMap.comp_apply] using DFunLike.congr_fun (φ.comm_inv i) x

/-- Every equivariant chain map commutes with the norm operators:
`(L.normOp i).comp (φ.f i) = (φ.f i).comp (K.normOp i)`. -/
theorem comm_normOp {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D}
    (φ : ZModTwoAugComplexHom K L) (i : ℕ) :
    (L.normOp i).comp (φ.f i) = (φ.f i).comp (K.normOp i) := by
  ext x
  simp only [LinearMap.comp_apply, ZModTwoAugComplex.normOp_apply, map_add, comm_inv_apply]

/-- Elementwise commutation of an equivariant chain map with the norm operators. -/
theorem comm_normOp_apply {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D}
    (φ : ZModTwoAugComplexHom K L) (i : ℕ) (x : C i) :
    L.normOp i (φ.f i x) = φ.f i (K.normOp i x) := by
  simpa only [LinearMap.comp_apply] using DFunLike.congr_fun (φ.comm_normOp i) x

end ZModTwoAugComplexHom

end Hom

/-! ### 3. Algebraic Chain-Level Borsuk--Ulam Obstruction -/

section Obstruction

private lemma exists_normChain_upTo
    {C : ℕ → Type u} [∀ i, AddCommGroup (C i)] [∀ i, Module (ZMod 2) (C i)]
    (K : ZModTwoAugComplex C) (d : ℕ)
    (h_aug_surj : LinearMap.range K.aug = ⊤)
    (h_aug_exact : LinearMap.ker K.aug = LinearMap.range (K.d 0))
    (h_exact : ∀ k : ℕ, k + 1 ≤ d → LinearMap.ker (K.d k) = LinearMap.range (K.d (k + 1))) :
    ∀ n : ℕ, n ≤ d + 1 →
      ∃ x : ∀ i : ℕ, C i,
        K.aug (x 0) = 1 ∧
        ∀ k : ℕ, k + 1 ≤ n → K.d k (x (k + 1)) = K.normOp k (x k) := by
  intro n
  induction n with
  | zero =>
    intro _
    have h1 : (1 : ZMod 2) ∈ LinearMap.range K.aug := by
      rw [h_aug_surj]
      exact Submodule.mem_top
    rcases h1 with ⟨x₀, hx₀⟩
    refine ⟨fun i ↦ match i with | 0 => x₀ | _ + 1 => 0, hx₀, ?_⟩
    intro k hk
    omega
  | succ n ih =>
    intro hn
    obtain ⟨x, hx0, hxd⟩ := ih (Nat.le_of_succ_le hn)
    have hmem : K.normOp n (x n) ∈ LinearMap.range (K.d n) := by
      cases n with
      | zero =>
        rw [← h_aug_exact, LinearMap.mem_ker, K.aug_normOp_apply]
      | succ m =>
        have hm : m + 1 ≤ d := by omega
        rw [← h_exact m hm, LinearMap.mem_ker, K.d_normOp_apply, hxd m le_rfl,
          K.normOp_normOp_apply]
    rcases hmem with ⟨x_next, hx_next⟩
    let x' : ∀ i : ℕ, C i := fun i ↦ if h : i = n + 1 then h ▸ x_next else x i
    refine ⟨x', ?_, ?_⟩
    · dsimp only [x']
      rw [dite_eq_else (Nat.zero_ne_add_one n)]
      exact hx0
    · intro k hk
      by_cases hkn : k = n
      · subst hkn
        have hlhs : x' (k + 1) = x_next := by
          dsimp only [x']
          exact dite_eq_then rfl
        have hrhs : x' k = x k := by
          dsimp only [x']
          exact dite_eq_else (Nat.ne_of_lt (Nat.lt_succ_self k))
        rw [hlhs, hrhs, hx_next]
      · have hklt : k + 1 ≤ n := by omega
        have hlhs : x' (k + 1) = x (k + 1) := by
          dsimp only [x']
          exact dite_eq_else (by omega)
        have hrhs : x' k = x k := by
          dsimp only [x']
          exact dite_eq_else (by omega)
        rw [hlhs, hrhs, hxd k hklt]

private lemma exists_normDecomp_downFrom
    {D : ℕ → Type v} [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod 2) (D i)]
    (L : ZModTwoAugComplex D) (d : ℕ)
    (h_vanish : ∀ i : ℕ, d < i → Subsingleton (D i))
    (h_norm_exact : ∀ i : ℕ, i ≤ d → LinearMap.ker (L.normOp i) = LinearMap.range (L.normOp i))
    (y : ∀ i : ℕ, D i)
    (hy_diff : ∀ i : ℕ, i ≤ d → L.d i (y (i + 1)) = L.normOp i (y i)) :
    ∀ k : ℕ, k ≤ d →
      ∃ z : ∀ i : ℕ, D i,
        z (d + 1) = 0 ∧
        ∀ j : ℕ, d - k ≤ j → j ≤ d → y j = L.d j (z (j + 1)) + L.normOp j (z j) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hytop : y (d + 1) = 0 :=
      (h_vanish (d + 1) (Nat.lt_succ_self d)).elim (y (d + 1)) 0
    have hyker : y d ∈ LinearMap.ker (L.normOp d) := by
      rw [LinearMap.mem_ker, ← hy_diff d le_rfl, hytop, map_zero]
    rw [h_norm_exact d le_rfl] at hyker
    rcases hyker with ⟨z_d, hz_d⟩
    let z : ∀ i : ℕ, D i := fun i ↦ if h : i = d then h ▸ z_d else 0
    refine ⟨z, ?_, ?_⟩
    · dsimp only [z]
      exact dite_eq_else (Nat.ne_of_gt (Nat.lt_succ_self d))
    · intro j hj0 hjd
      have hj_eq : j = d := by omega
      subst hj_eq
      have hztop : z (j + 1) = 0 := by
        dsimp only [z]
        exact dite_eq_else (Nat.ne_of_gt (Nat.lt_succ_self j))
      have hzcur : z j = z_d := by
        dsimp only [z]
        exact dite_eq_then rfl
      rw [hztop, hzcur, map_zero, zero_add, hz_d]
  | succ k ih =>
    intro hk
    obtain ⟨z, hztop, hz⟩ := ih (Nat.le_of_succ_le hk)
    let m : ℕ := d - (k + 1)
    have hm_le : m ≤ d := Nat.sub_le d (k + 1)
    have hm1_le : m + 1 ≤ d := by omega
    have hnorm_zero : L.normOp m (y m + L.d m (z (m + 1))) = 0 := by
      calc
        L.normOp m (y m + L.d m (z (m + 1)))
          = L.normOp m (y m) + L.normOp m (L.d m (z (m + 1))) := map_add _ _ _
        _ = L.d m (y (m + 1)) + L.d m (L.normOp (m + 1) (z (m + 1))) := by
          rw [← hy_diff m hm_le, L.d_normOp_apply]
        _ = L.d m (y (m + 1) + L.normOp (m + 1) (z (m + 1))) := (map_add _ _ _).symm
        _ = L.d m (L.d (m + 1) (z (m + 2))) := by
          have hz_succ : y (m + 1) = L.d (m + 1) (z (m + 2)) + L.normOp (m + 1) (z (m + 1)) :=
            hz (m + 1) (by omega) hm1_le
          rw [hz_succ, add_assoc, zmod2_add_self, add_zero]
        _ = 0 := L.d_comp_d_apply m (z (m + 2))
    have hmem : y m + L.d m (z (m + 1)) ∈ LinearMap.range (L.normOp m) := by
      rw [← h_norm_exact m hm_le, LinearMap.mem_ker]
      exact hnorm_zero
    rcases hmem with ⟨z_m, hz_m⟩
    have hy_m : y m = L.d m (z (m + 1)) + L.normOp m z_m :=
      (zmod2_eq_add_of_add_eq hz_m).trans (add_comm _ _)
    let z' : ∀ i : ℕ, D i := fun i ↦ if h : i = m then h ▸ z_m else z i
    refine ⟨z', ?_, ?_⟩
    · dsimp only [z']
      rw [dite_eq_else (by omega)]
      exact hztop
    · intro j hjm hjd
      by_cases hjm_eq : j = m
      · cases hjm_eq
        have hz1 : z' (m + 1) = z (m + 1) := by
          dsimp only [z']
          exact dite_eq_else (Nat.ne_of_gt (Nat.lt_succ_self m))
        have hz0 : z' m = z_m := by
          dsimp only [z']
          exact dite_eq_then rfl
        rw [hz1, hz0]
        exact hy_m
      · have hj_ge : d - k ≤ j := by omega
        have hz1 : z' (j + 1) = z (j + 1) := by
          dsimp only [z']
          exact dite_eq_else (by omega)
        have hz0 : z' j = z j := by
          dsimp only [z']
          exact dite_eq_else hjm_eq
        rw [hz1, hz0]
        exact hz j hj_ge hjd

/-- **Unbundled chain-level Borsuk--Ulam obstruction (Dold's chain theorem over `ZMod 2`)**:
there is no equivariant, augmentation-preserving family of `ZMod 2`-linear chain maps
`f i : C i →ₗ[ZMod 2] D i` from an augmented complex `K` that is exact through degree `d` to an
augmented complex `L` that is trivial above degree `d` and norm-exact in degrees `≤ d`. -/
theorem no_equivariant_aug_chainMap
    {C : ℕ → Type u} [∀ i, AddCommGroup (C i)] [∀ i, Module (ZMod 2) (C i)]
    {D : ℕ → Type v} [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod 2) (D i)]
    (K : ZModTwoAugComplex C) (L : ZModTwoAugComplex D) (d : ℕ)
    (h_aug_surj : LinearMap.range K.aug = ⊤)
    (h_aug_exact : LinearMap.ker K.aug = LinearMap.range (K.d 0))
    (h_exact : ∀ k : ℕ, k + 1 ≤ d → LinearMap.ker (K.d k) = LinearMap.range (K.d (k + 1)))
    (h_vanish : ∀ i : ℕ, d < i → Subsingleton (D i))
    (h_norm_exact : ∀ i : ℕ, i ≤ d → LinearMap.ker (L.normOp i) = LinearMap.range (L.normOp i))
    (f : ∀ i : ℕ, C i →ₗ[ZMod 2] D i)
    (hf_d : ∀ i : ℕ, (L.d i).comp (f (i + 1)) = (f i).comp (K.d i))
    (hf_aug : L.aug.comp (f 0) = K.aug)
    (hf_inv : ∀ i : ℕ, (L.inv i).comp (f i) = (f i).comp (K.inv i)) :
    False := by
  obtain ⟨x, hx0, hxd⟩ := exists_normChain_upTo K d h_aug_surj h_aug_exact h_exact (d + 1) le_rfl
  let y : ∀ i : ℕ, D i := fun i ↦ f i (x i)
  have hy_aug : L.aug (y 0) = 1 := by
    have haug : L.aug (f 0 (x 0)) = K.aug (x 0) := by
      simpa only [LinearMap.comp_apply] using DFunLike.congr_fun hf_aug (x 0)
    rw [← hx0]
    exact haug
  have hy_diff : ∀ i : ℕ, i ≤ d → L.d i (y (i + 1)) = L.normOp i (y i) := by
    intro i hi
    have hfd : L.d i (f (i + 1) (x (i + 1))) = f i (K.d i (x (i + 1))) := by
      simpa only [LinearMap.comp_apply] using DFunLike.congr_fun (hf_d i) (x (i + 1))
    have hfi : L.inv i (f i (x i)) = f i (K.inv i (x i)) := by
      simpa only [LinearMap.comp_apply] using DFunLike.congr_fun (hf_inv i) (x i)
    calc
      L.d i (y (i + 1)) = f i (K.d i (x (i + 1))) := hfd
      _ = f i (K.normOp i (x i)) := by rw [hxd i (Nat.succ_le_succ hi)]
      _ = f i (x i) + f i (K.inv i (x i)) := map_add _ _ _
      _ = f i (x i) + L.inv i (f i (x i)) := by rw [hfi]
      _ = L.normOp i (y i) := rfl
  obtain ⟨z, _, hz⟩ := exists_normDecomp_downFrom L d h_vanish h_norm_exact y hy_diff d le_rfl
  have hy0 : y 0 = L.d 0 (z 1) + L.normOp 0 (z 0) :=
    hz 0 (by omega) (Nat.zero_le d)
  have hzero : L.aug (y 0) = 0 := by
    rw [hy0, map_add, L.aug_comp_d_apply, L.aug_normOp_apply, add_zero]
  have h10 : (1 : ZMod 2) = 0 := hy_aug.symm.trans hzero
  exact one_ne_zero h10

/-- **Bundled chain-level Borsuk--Ulam obstruction (Dold's chain theorem over `ZMod 2`)**:
the type `ZModTwoAugComplexHom K L` of equivariant augmentation-preserving chain maps is empty
whenever `K` has surjective augmentation and is exact through degree `d`, while `L` vanishes above
degree `d` and has `ker (L.normOp i) = range (L.normOp i)` for all `i ≤ d`. -/
theorem ZModTwoAugComplexHom.isEmpty_of_exact
    {C : ℕ → Type u} [∀ i, AddCommGroup (C i)] [∀ i, Module (ZMod 2) (C i)]
    {D : ℕ → Type v} [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod 2) (D i)]
    (K : ZModTwoAugComplex C) (L : ZModTwoAugComplex D) (d : ℕ)
    (h_aug_surj : LinearMap.range K.aug = ⊤)
    (h_aug_exact : LinearMap.ker K.aug = LinearMap.range (K.d 0))
    (h_exact : ∀ k : ℕ, k + 1 ≤ d → LinearMap.ker (K.d k) = LinearMap.range (K.d (k + 1)))
    (h_vanish : ∀ i : ℕ, d < i → Subsingleton (D i))
    (h_norm_exact : ∀ i : ℕ, i ≤ d → LinearMap.ker (L.normOp i) = LinearMap.range (L.normOp i)) :
    IsEmpty (ZModTwoAugComplexHom K L) :=
  ⟨fun φ ↦ no_equivariant_aug_chainMap K L d h_aug_surj h_aug_exact h_exact h_vanish
    h_norm_exact φ.f φ.comm_d φ.comm_aug φ.comm_inv⟩

end Obstruction

/-! ### 4. Concrete `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

/-- Degree-`i` chain submodule of the standard antipodal cellular decomposition of the `n`-sphere
over `ZMod 2`: `⊤ ≤ ZMod 2 × ZMod 2` for `i ≤ n` and `⊥` for `n < i`. -/
def sphereSubmodule (n i : ℕ) : Submodule (ZMod 2) (ZMod 2 × ZMod 2) :=
  if i ≤ n then ⊤ else ⊥

/-- Definitional equation for `sphereSubmodule`. -/
theorem sphereSubmodule_def (n i : ℕ) :
    sphereSubmodule n i = if i ≤ n then (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) else ⊥ := rfl

/-- When `i ≤ n`, `sphereSubmodule n i` is `⊤`. -/
@[simp]
theorem sphereSubmodule_of_le {n i : ℕ} (h : i ≤ n) : sphereSubmodule n i = ⊤ := by
  rw [sphereSubmodule_def]
  split_ifs
  rfl

/-- When `n < i`, `sphereSubmodule n i` is `⊥`. -/
@[simp]
theorem sphereSubmodule_of_lt {n i : ℕ} (h : n < i) : sphereSubmodule n i = ⊥ := by
  rw [sphereSubmodule_def]
  split_ifs with hle
  · omega
  · rfl

/-- When `i ≤ n`, the degree-`i` cellular chain space of `Sⁿ` is nontrivial. -/
theorem nontrivial_sphereSubmodule_of_le {n i : ℕ} (h : i ≤ n) :
    Nontrivial (sphereSubmodule n i) := by
  refine ⟨⟨⟨(1, 0), by simp [h]⟩, ⟨(0, 0), by simp [h]⟩, fun heq ↦ ?_⟩⟩
  have h10 : (1 : ZMod 2) = 0 := congrArg (fun z : sphereSubmodule n i ↦ z.val.1) heq
  exact one_ne_zero h10

/-- When `n < i`, the degree-`i` cellular chain space of `Sⁿ` is a subsingleton. -/
theorem subsingleton_sphereSubmodule_of_lt {n i : ℕ} (h : n < i) :
    Subsingleton (sphereSubmodule n i) := by
  rw [sphereSubmodule_of_lt h]
  infer_instance

/-- The standard antipodal cellular `ZMod 2`-augmented chain complex of the `n`-sphere `Sⁿ`,
having two antipodal `i`-cells in each degree `0 ≤ i ≤ n` with boundary
`∂(a, b) = (a + b, a + b)` and swap involution `(a, b) ↦ (b, a)`. -/
def sphereCellularComplex (n : ℕ) :
    ZModTwoAugComplex (fun i ↦ ↥(sphereSubmodule n i)) where
  d i :=
    { toFun := fun x ↦ ⟨(x.val.1 + x.val.2, x.val.1 + x.val.2), by
        by_cases hi : i ≤ n
        · simp [hi]
        · have hx : x.val = (0, 0) := (Submodule.mem_bot (R := ZMod 2)).mp
            (by simpa [show n < i + 1 by omega] using x.property)
          have hbot : (x.val.1 + x.val.2, x.val.1 + x.val.2) = (0, 0) := by simp [hx]
          simpa [show n < i by omega] using hbot⟩
      map_add' := fun x y ↦ Subtype.ext (Prod.ext (add_add_add_comm _ _ _ _)
        (add_add_add_comm _ _ _ _))
      map_smul' := fun c x ↦ Subtype.ext (by ext <;> simp [mul_add]) }
  aug :=
    { toFun := fun x ↦ x.val.1 + x.val.2
      map_add' := fun x y ↦ add_add_add_comm _ _ _ _
      map_smul' := fun c x ↦ by simp [mul_add] }
  inv i :=
    { toFun := fun x ↦ ⟨(x.val.2, x.val.1), by
        by_cases hi : i ≤ n
        · simp [hi]
        · have hx : x.val = (0, 0) := (Submodule.mem_bot (R := ZMod 2)).mp
            (by simpa [show n < i by omega] using x.property)
          have hbot : (x.val.2, x.val.1) = (0, 0) := by simp [hx]
          simpa [show n < i by omega] using hbot⟩
      map_add' := fun x y ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun c x ↦ Subtype.ext (by ext <;> simp) }
  d_comp_d i := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    ext <;> simp [zmod2_add_self]
  aug_comp_d := by
    apply LinearMap.ext
    intro x
    simp [zmod2_add_self]
  d_comp_inv i := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    ext <;> simp [add_comm]
  inv_comp_inv i := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    ext <;> simp
  aug_comp_inv := by
    apply LinearMap.ext
    intro x
    simp [add_comm]

/-- Evaluation of the differential on `sphereCellularComplex n`. -/
@[simp]
theorem sphereCellularComplex_d_apply (n i : ℕ) (x : sphereSubmodule n (i + 1)) :
    ((sphereCellularComplex n).d i x).val = (x.val.1 + x.val.2, x.val.1 + x.val.2) := rfl

/-- Evaluation of the augmentation on `sphereCellularComplex n`. -/
@[simp]
theorem sphereCellularComplex_aug_apply (n : ℕ) (x : sphereSubmodule n 0) :
    (sphereCellularComplex n).aug x = x.val.1 + x.val.2 := rfl

/-- Evaluation of the involution on `sphereCellularComplex n`. -/
@[simp]
theorem sphereCellularComplex_inv_apply (n i : ℕ) (x : sphereSubmodule n i) :
    ((sphereCellularComplex n).inv i x).val = (x.val.2, x.val.1) := rfl

/-- Evaluation of the norm operator on `sphereCellularComplex n`. -/
theorem sphereCellularComplex_normOp_apply (n i : ℕ) (x : sphereSubmodule n i) :
    ((sphereCellularComplex n).normOp i x).val = (x.val.1 + x.val.2, x.val.2 + x.val.1) := rfl

/-- The augmentation of `sphereCellularComplex n` is surjective for every `n`. -/
theorem range_aug_sphereCellularComplex (n : ℕ) :
    LinearMap.range (sphereCellularComplex n).aug = ⊤ := by
  rw [eq_top_iff]
  intro c _
  refine ⟨⟨(c, 0), by simp⟩, by simp⟩

/-- When `1 ≤ n`, `sphereCellularComplex n` is exact at the augmentation:
`ker aug = range (d 0)`. -/
theorem ker_aug_sphereCellularComplex {n : ℕ} (hn : 1 ≤ n) :
    LinearMap.ker (sphereCellularComplex n).aug =
      LinearMap.range ((sphereCellularComplex n).d 0) := by
  apply le_antisymm
  · intro ⟨⟨a, b⟩, _⟩ hx
    rw [LinearMap.mem_ker, sphereCellularComplex_aug_apply] at hx
    have hab : a = b := zmod2_add_eq_zero_iff.mp hx
    refine ⟨⟨(a, 0), by simp [hn]⟩, Subtype.ext ?_⟩
    simp [hab]
  · rintro _ ⟨x, rfl⟩
    simp

/-- For `k + 1 < n`, `sphereCellularComplex n` is exact in degree `k + 1`:
`ker (d k) = range (d (k + 1))`. -/
theorem ker_d_sphereCellularComplex_of_lt {n k : ℕ} (hk : k + 1 < n) :
    LinearMap.ker ((sphereCellularComplex n).d k) =
      LinearMap.range ((sphereCellularComplex n).d (k + 1)) := by
  apply le_antisymm
  · intro ⟨⟨a, b⟩, _⟩ hx
    rw [LinearMap.mem_ker] at hx
    have hsum : a + b = 0 := congrArg (fun z : sphereSubmodule n k ↦ z.val.1) hx
    have hab : a = b := zmod2_add_eq_zero_iff.mp hsum
    refine ⟨⟨(a, 0), by simp [show k + 2 ≤ n by omega]⟩, Subtype.ext ?_⟩
    simp [hab]
  · rintro _ ⟨x, rfl⟩
    simp

/-- For `i ≤ n`, the norm operator on `sphereCellularComplex n` satisfies
`ker (normOp i) = range (normOp i)`. -/
theorem ker_normOp_sphereCellularComplex_of_le {n i : ℕ} (hi : i ≤ n) :
    LinearMap.ker ((sphereCellularComplex n).normOp i) =
      LinearMap.range ((sphereCellularComplex n).normOp i) := by
  rw [ZModTwoAugComplex.ker_normOp_eq_range_iff]
  intro ⟨⟨a, b⟩, _⟩ hy
  have hsum : a + b = 0 := congrArg (fun z : sphereSubmodule n i ↦ z.val.1) hy
  have hab : a = b := zmod2_add_eq_zero_iff.mp hsum
  refine ⟨⟨(a, 0), by simp [hi]⟩, Subtype.ext ?_⟩
  simp [hab]

/-- **General positive Borsuk--Ulam witness**: for every `d : ℕ`, there is no equivariant
augmentation-preserving chain map from the cellular chain complex of `S^{d+1}` to that of `S^d`.
Both source and target are `[Nontrivial]` in all degrees `≤ d` (and source is also `[Nontrivial]`
in degree `d + 1`). -/
theorem isEmpty_sphereCellularComplexHom (d : ℕ) :
    IsEmpty (ZModTwoAugComplexHom (sphereCellularComplex (d + 1)) (sphereCellularComplex d)) :=
  ZModTwoAugComplexHom.isEmpty_of_exact
    (sphereCellularComplex (d + 1)) (sphereCellularComplex d) d
    (range_aug_sphereCellularComplex (d + 1))
    (ker_aug_sphereCellularComplex (by omega))
    (fun k hk ↦ ker_d_sphereCellularComplex_of_lt (by omega))
    (fun i hi ↦ subsingleton_sphereSubmodule_of_lt hi)
    (fun i hi ↦ ker_normOp_sphereCellularComplex_of_le hi)

/-- Concrete `d = 0` positive witness: no equivariant augmentation-preserving chain map from
cellular `S¹` to cellular `S⁰` (both `[Nontrivial]` in degrees `0`). -/
theorem isEmpty_sphereCellularComplexHom_zero :
    Nontrivial (sphereSubmodule 1 0) ∧
    Nontrivial (sphereSubmodule 1 1) ∧
    Nontrivial (sphereSubmodule 0 0) ∧
    IsEmpty (ZModTwoAugComplexHom (sphereCellularComplex 1) (sphereCellularComplex 0)) :=
  ⟨nontrivial_sphereSubmodule_of_le (by omega),
   nontrivial_sphereSubmodule_of_le (by omega),
   nontrivial_sphereSubmodule_of_le (by omega),
   isEmpty_sphereCellularComplexHom 0⟩

/-- Concrete `d = 1` positive witness: no equivariant augmentation-preserving chain map from
cellular `S²` to cellular `S¹` (both `[Nontrivial]` in degrees `0` and `1`). -/
theorem isEmpty_sphereCellularComplexHom_one :
    Nontrivial (sphereSubmodule 2 1) ∧
    Nontrivial (sphereSubmodule 2 2) ∧
    Nontrivial (sphereSubmodule 1 1) ∧
    IsEmpty (ZModTwoAugComplexHom (sphereCellularComplex 2) (sphereCellularComplex 1)) :=
  ⟨nontrivial_sphereSubmodule_of_le (by omega),
   nontrivial_sphereSubmodule_of_le (by omega),
   nontrivial_sphereSubmodule_of_le (by omega),
   isEmpty_sphereCellularComplexHom 1⟩

/-! #### Sharpness Witnesses -/

/-- Chain submodules for a single fixed point in degree `0`: `⊤ ≤ ZMod 2` at `i = 0` and `⊥` for
`i ≥ 1`. -/
def pointSubmodule (i : ℕ) : Submodule (ZMod 2) (ZMod 2) :=
  if i = 0 then ⊤ else ⊥

/-- Definitional equation for `pointSubmodule`. -/
theorem pointSubmodule_def (i : ℕ) :
    pointSubmodule i = if i = 0 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥ := rfl

/-- Degree `0` of `pointSubmodule` equals `⊤`. -/
@[simp]
theorem pointSubmodule_zero : pointSubmodule 0 = ⊤ := rfl

/-- Positive degrees of `pointSubmodule` equal `⊥`. -/
@[simp]
theorem pointSubmodule_succ (i : ℕ) : pointSubmodule (i + 1) = ⊥ := rfl

/-- Degree `0` of `pointSubmodule` is nontrivial. -/
theorem nontrivial_pointSubmodule_zero : Nontrivial (pointSubmodule 0) :=
  ⟨⟨⟨1, trivial⟩, ⟨0, trivial⟩, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩

private lemma pointSubmodule_succ_subsingleton (i : ℕ) : Subsingleton (pointSubmodule (i + 1)) := by
  rw [pointSubmodule_succ]
  infer_instance

/-- The augmented chain complex of a single fixed point over `ZMod 2`, with trivial involution
`id` in degree `0`. -/
def pointCellularComplex : ZModTwoAugComplex (fun i ↦ ↥(pointSubmodule i)) where
  d _ := 0
  aug :=
    { toFun := fun x ↦ x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  inv _ := LinearMap.id
  d_comp_d _ := rfl
  aug_comp_d := LinearMap.comp_zero _
  d_comp_inv _ := rfl
  inv_comp_inv _ := rfl
  aug_comp_inv := rfl

/-- Evaluation of the augmentation on `pointCellularComplex`. -/
theorem pointCellularComplex_aug_apply (x : pointSubmodule 0) :
    pointCellularComplex.aug x = x.val := rfl

/-- Evaluation of the norm operator on `pointCellularComplex` (identically `0`). -/
@[simp]
theorem pointCellularComplex_normOp_eq_zero (i : ℕ) :
    pointCellularComplex.normOp i = 0 := by
  ext x
  simp [ZModTwoAugComplex.normOp_apply, pointCellularComplex, zmod2_add_self]

/-- Every `ZModTwoAugComplex` admits an equivariant augmentation-preserving chain map to
`pointCellularComplex` via its augmentation in degree `0` and `0` above degree `0`. -/
def toPointCellularComplex {C : ℕ → Type u} [∀ i, AddCommGroup (C i)] [∀ i, Module (ZMod 2) (C i)]
    (K : ZModTwoAugComplex C) :
    ZModTwoAugComplexHom K pointCellularComplex where
  f i := match i with
    | 0 =>
      { toFun := fun x ↦ ⟨K.aug x, trivial⟩
        map_add' := fun x y ↦ Subtype.ext (map_add K.aug x y)
        map_smul' := fun c x ↦ Subtype.ext (map_smul K.aug c x) }
    | _ + 1 => 0
  comm_d i := by
    cases i with
    | zero =>
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (0 : ZMod 2) = K.aug (K.d 0 x)
      rw [K.aug_comp_d_apply]
    | succ m =>
      apply LinearMap.ext
      intro x
      exact (pointSubmodule_succ_subsingleton m).elim _ _
  comm_aug := by
    apply LinearMap.ext
    intro x
    rfl
  comm_inv i := by
    cases i with
    | zero =>
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change K.aug x = K.aug (K.inv 0 x)
      rw [K.aug_comp_inv_apply]
    | succ m =>
      apply LinearMap.ext
      intro x
      exact (pointSubmodule_succ_subsingleton m).elim _ _

/-- **Sharpness witness 1 (`h_norm_exact` fails via fixed point at `i = 0`)**: for every `d : ℕ`,
`sphereCellularComplex (d + 1)` satisfies all source hypotheses, `pointCellularComplex` is
`[Nontrivial]` in degree `0`, vanishes above degree `d`, fails `ker (normOp 0) = range (normOp 0)`,
and admits an equivariant augmentation-preserving chain map from `sphereCellularComplex (d + 1)`. -/
theorem sharpness_normExact_fixedPoint_zero (d : ℕ) :
    Nontrivial (pointSubmodule 0) ∧
    (∀ i : ℕ, d < i → Subsingleton (pointSubmodule i)) ∧
    LinearMap.ker (pointCellularComplex.normOp 0) ≠
      LinearMap.range (pointCellularComplex.normOp 0) ∧
    Nonempty (ZModTwoAugComplexHom (sphereCellularComplex (d + 1)) pointCellularComplex) := by
  refine ⟨nontrivial_pointSubmodule_zero, ?_, ?_,
    ⟨toPointCellularComplex (sphereCellularComplex (d + 1))⟩⟩
  · intro i hi
    cases i with
    | zero => omega
    | succ m => exact pointSubmodule_succ_subsingleton m
  · intro h
    have hmem : (⟨1, trivial⟩ : pointSubmodule 0) ∈
        LinearMap.ker (pointCellularComplex.normOp 0) := by
      rw [LinearMap.mem_ker, pointCellularComplex_normOp_eq_zero, LinearMap.zero_apply]
    rw [h, pointCellularComplex_normOp_eq_zero, LinearMap.range_zero, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Subtype.val hmem)

/-- Chain submodules for the antipodally reflected interval `[-1, 1]` over `ZMod 2`:
`⊤` in degree `0` (vertices `±1`), diagonal `ker (p ↦ p.1 - p.2)` in degree `1` (a single fixed
`1`-cell), and `⊥` in degrees `≥ 2`. -/
def intervalSubmodule (i : ℕ) : Submodule (ZMod 2) (ZMod 2 × ZMod 2) :=
  match i with
  | 0 => ⊤
  | 1 => LinearMap.ker
      ({ toFun := fun p : ZMod 2 × ZMod 2 ↦ p.1 - p.2
         map_add' := fun _ _ ↦ add_sub_add_comm _ _ _ _
         map_smul' := fun c p ↦ by simp [mul_sub] } :
        ZMod 2 × ZMod 2 →ₗ[ZMod 2] ZMod 2)
  | _ + 2 => ⊥

/-- Definitional characterization of `intervalSubmodule 0`. -/
@[simp]
theorem intervalSubmodule_zero : intervalSubmodule 0 = ⊤ := rfl

/-- Characterization of membership in `intervalSubmodule 1`. -/
@[simp]
theorem mem_intervalSubmodule_one (p : ZMod 2 × ZMod 2) :
    p ∈ intervalSubmodule 1 ↔ p.1 = p.2 := by
  change p.1 - p.2 = 0 ↔ p.1 = p.2
  exact sub_eq_zero

/-- Degrees `≥ 2` of `intervalSubmodule` equal `⊥`. -/
@[simp]
theorem intervalSubmodule_add_two (i : ℕ) : intervalSubmodule (i + 2) = ⊥ := rfl

/-- Degrees `0` and `1` of `intervalSubmodule` are nontrivial. -/
theorem nontrivial_intervalSubmodule_zero_one :
    Nontrivial (intervalSubmodule 0) ∧ Nontrivial (intervalSubmodule 1) := by
  refine ⟨⟨⟨⟨(1, 0), trivial⟩, ⟨(0, 0), trivial⟩, fun h ↦ ?_⟩⟩,
    ⟨⟨⟨(1, 1), by simp⟩, ⟨(0, 0), by simp⟩, fun h ↦ ?_⟩⟩⟩
  · exact one_ne_zero (congrArg (fun z : intervalSubmodule 0 ↦ z.val.1) h)
  · exact one_ne_zero (congrArg (fun z : intervalSubmodule 1 ↦ z.val.1) h)

/-- The cellular `ZMod 2`-augmented chain complex of the reflected interval `[-1, 1]`, whose
involution swaps the two endpoints in degree `0` and fixes the `1`-cell in degree `1`. -/
def intervalCellularComplex : ZModTwoAugComplex (fun i ↦ ↥(intervalSubmodule i)) where
  d i := match i with
    | 0 =>
      { toFun := fun x ↦ ⟨x.val, trivial⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    | _ + 1 => 0
  aug :=
    { toFun := fun x ↦ x.val.1 + x.val.2
      map_add' := fun _ _ ↦ add_add_add_comm _ _ _ _
      map_smul' := fun c x ↦ by
        change c * x.val.1 + c * x.val.2 = c * (x.val.1 + x.val.2)
        rw [mul_add] }
  inv i :=
    { toFun := fun x ↦ ⟨(x.val.2, x.val.1), by
        cases i with
        | zero => simp
        | succ j =>
          cases j with
          | zero =>
            have hx : x.val.1 = x.val.2 := (mem_intervalSubmodule_one x.val).mp x.property
            simp [hx.symm]
          | succ m =>
            have hx : x.val = (0, 0) :=
              (Submodule.mem_bot (R := ZMod 2)).mp (by simpa using x.property)
            simp [hx]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  d_comp_d i := by
    cases i with
    | zero =>
      apply LinearMap.ext
      intro x
      rfl
    | succ m =>
      rfl
  aug_comp_d := by
    apply LinearMap.ext
    intro x
    have hx : x.val.1 = x.val.2 := (mem_intervalSubmodule_one x.val).mp x.property
    change x.val.1 + x.val.2 = 0
    rw [hx, zmod2_add_self]
  d_comp_inv i := by
    cases i with
    | zero =>
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (x.val.2, x.val.1) = (x.val.2, x.val.1)
      rfl
    | succ m =>
      rw [LinearMap.zero_comp, LinearMap.comp_zero]
  inv_comp_inv i := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    ext <;> simp
  aug_comp_inv := by
    apply LinearMap.ext
    intro x
    change x.val.2 + x.val.1 = x.val.1 + x.val.2
    rw [add_comm]

/-- Evaluation of the degree-`0` differential on `intervalCellularComplex`. -/
theorem intervalCellularComplex_d_zero_apply (x : intervalSubmodule 1) :
    (intervalCellularComplex.d 0 x).val = x.val := rfl

/-- Evaluation of the augmentation on `intervalCellularComplex`. -/
theorem intervalCellularComplex_aug_apply (x : intervalSubmodule 0) :
    intervalCellularComplex.aug x = x.val.1 + x.val.2 := rfl

/-- Evaluation of the involution on `intervalCellularComplex`. -/
@[simp]
theorem intervalCellularComplex_inv_apply (i : ℕ) (x : intervalSubmodule i) :
    (intervalCellularComplex.inv i x).val = (x.val.2, x.val.1) := rfl

/-- Evaluation of the norm operator on `intervalCellularComplex`. -/
theorem intervalCellularComplex_normOp_apply (i : ℕ) (x : intervalSubmodule i) :
    (intervalCellularComplex.normOp i x).val = (x.val.1 + x.val.2, x.val.2 + x.val.1) := rfl

/-- Equivariant augmentation-preserving chain map from cellular `S²` to `intervalCellularComplex`
induced by the projection `(x, y, z) ↦ z` onto `[-1, 1]`. -/
def sphereTwoToIntervalHom :
    ZModTwoAugComplexHom (sphereCellularComplex 2) intervalCellularComplex where
  f i := match i with
    | 0 =>
      { toFun := fun x ↦ ⟨x.val, trivial⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    | 1 =>
      { toFun := fun x ↦ ⟨(x.val.1 + x.val.2, x.val.1 + x.val.2), by simp⟩
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_add_add_comm _ _ _ _)
          (add_add_add_comm _ _ _ _))
        map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp [mul_add]) }
    | _ + 2 => 0
  comm_d i := by
    cases i with
    | zero =>
      apply LinearMap.ext
      intro x
      rfl
    | succ m =>
      cases m with
      | zero =>
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (0 : ZMod 2 × ZMod 2) =
          ((x.val.1 + x.val.2) + (x.val.1 + x.val.2), (x.val.1 + x.val.2) + (x.val.1 + x.val.2))
        rw [zmod2_add_self]
        rfl
      | succ k =>
        apply LinearMap.ext
        intro x
        have hsub : Subsingleton (intervalSubmodule (k + 2)) := by
          rw [intervalSubmodule_add_two]
          infer_instance
        exact hsub.elim _ _
  comm_aug := by
    apply LinearMap.ext
    intro x
    rfl
  comm_inv i := by
    cases i with
    | zero =>
      apply LinearMap.ext
      intro x
      rfl
    | succ m =>
      cases m with
      | zero =>
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (x.val.1 + x.val.2, x.val.1 + x.val.2) = (x.val.2 + x.val.1, x.val.2 + x.val.1)
        simp [add_comm]
      | succ k =>
        apply LinearMap.ext
        intro x
        have hsub : Subsingleton (intervalSubmodule (k + 2)) := by
          rw [intervalSubmodule_add_two]
          infer_instance
        exact hsub.elim _ _

/-- **Sharpness witness 2 (`h_norm_exact` fails only in degree `1`)**: for `d = 1`,
`intervalCellularComplex` is `[Nontrivial]` in degrees `0` and `1`, vanishes in degrees `> 1`,
satisfies `ker (normOp 0) = range (normOp 0)` at `i = 0`, fails `ker (normOp 1) = range (normOp 1)`
at `i = 1` via its fixed `1`-cell, and admits a `ZModTwoAugComplexHom` from cellular `S²`. -/
theorem sharpness_normExact_fixedCell_one :
    Nontrivial (intervalSubmodule 0) ∧
    Nontrivial (intervalSubmodule 1) ∧
    (∀ i : ℕ, 1 < i → Subsingleton (intervalSubmodule i)) ∧
    LinearMap.ker (intervalCellularComplex.normOp 0) =
      LinearMap.range (intervalCellularComplex.normOp 0) ∧
    LinearMap.ker (intervalCellularComplex.normOp 1) ≠
      LinearMap.range (intervalCellularComplex.normOp 1) ∧
    Nonempty (ZModTwoAugComplexHom (sphereCellularComplex 2) intervalCellularComplex) := by
  refine ⟨nontrivial_intervalSubmodule_zero_one.1, nontrivial_intervalSubmodule_zero_one.2,
    ?_, ?_, ?_, ⟨sphereTwoToIntervalHom⟩⟩
  · intro i hi
    rcases i with _ | _ | k
    · omega
    · omega
    · rw [intervalSubmodule_add_two]
      infer_instance
  · rw [ZModTwoAugComplex.ker_normOp_eq_range_iff]
    intro ⟨⟨a, b⟩, _⟩ hy
    have hsum : a + b = 0 := congrArg (fun z : intervalSubmodule 0 ↦ z.val.1) hy
    have hab : a = b := zmod2_add_eq_zero_iff.mp hsum
    refine ⟨⟨(a, 0), trivial⟩, Subtype.ext ?_⟩
    rw [intervalCellularComplex_normOp_apply]
    simp [hab]
  · intro h
    have hmem : (⟨(1, 1), by simp⟩ : intervalSubmodule 1) ∈
        LinearMap.ker (intervalCellularComplex.normOp 1) := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      rw [intervalCellularComplex_normOp_apply]
      simp [zmod2_add_self]
    rw [h] at hmem
    rcases hmem with ⟨z, hz⟩
    have hz_eq : z.val.1 = z.val.2 := (mem_intervalSubmodule_one z.val).mp z.property
    have hz_val : (1 : ZMod 2) = 0 := by
      have hfst := congrArg (fun w : intervalSubmodule 1 ↦ w.val.1) hz
      simpa [hz_eq, zmod2_add_self] using hfst.symm
    exact one_ne_zero hz_val

/-- **Sharpness witness 3 (`h_exact` fails at `d = 1`)**: taking `K = L = sphereCellularComplex 1`
at `d = 1` satisfies `h_aug_surj`, `h_aug_exact`, `h_vanish`, and `h_norm_exact`, fails only
`ker (K.d 0) = range (K.d 1)`, and `ZModTwoAugComplexHom.id` witnesses an equivariant
augmentation-preserving chain map. -/
theorem sharpness_sourceExact_one :
    LinearMap.range (sphereCellularComplex 1).aug = ⊤ ∧
    LinearMap.ker (sphereCellularComplex 1).aug =
      LinearMap.range ((sphereCellularComplex 1).d 0) ∧
    LinearMap.ker ((sphereCellularComplex 1).d 0) ≠
      LinearMap.range ((sphereCellularComplex 1).d 1) ∧
    (∀ i : ℕ, 1 < i → Subsingleton (sphereSubmodule 1 i)) ∧
    (∀ i : ℕ, i ≤ 1 → LinearMap.ker ((sphereCellularComplex 1).normOp i) =
      LinearMap.range ((sphereCellularComplex 1).normOp i)) ∧
    Nonempty (ZModTwoAugComplexHom (sphereCellularComplex 1) (sphereCellularComplex 1)) := by
  refine ⟨range_aug_sphereCellularComplex 1, ker_aug_sphereCellularComplex le_rfl, ?_,
    fun i hi ↦ subsingleton_sphereSubmodule_of_lt hi,
    fun i hi ↦ ker_normOp_sphereCellularComplex_of_le hi,
    ⟨ZModTwoAugComplexHom.id (sphereCellularComplex 1)⟩⟩
  intro h
  have hmem : (⟨(1, 1), by simp⟩ : sphereSubmodule 1 1) ∈
      LinearMap.ker ((sphereCellularComplex 1).d 0) := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    ext <;> simp [zmod2_add_self]
  rw [h] at hmem
  rcases hmem with ⟨z, hz⟩
  have hz0 : z.val = (0, 0) :=
    (Submodule.mem_bot (R := ZMod 2)).mp (by simpa using z.property)
  have h10 : (1 : ZMod 2) = 0 := by
    have hfst := congrArg (fun w : sphereSubmodule 1 1 ↦ w.val.1) hz
    simpa [hz0] using hfst.symm
  exact one_ne_zero h10

/-- **Sharpness witness 4 (`h_aug_exact` fails at `d = 0`)**: taking
`K = L = sphereCellularComplex 0` at `d = 0` satisfies `h_aug_surj`, `h_exact` (vacuously),
`h_vanish`, and `h_norm_exact`, fails only `ker K.aug = range (K.d 0)`, and
`ZModTwoAugComplexHom.id` witnesses an equivariant augmentation-preserving chain map. -/
theorem sharpness_augExact_zero :
    LinearMap.range (sphereCellularComplex 0).aug = ⊤ ∧
    LinearMap.ker (sphereCellularComplex 0).aug ≠
      LinearMap.range ((sphereCellularComplex 0).d 0) ∧
    (∀ i : ℕ, 0 < i → Subsingleton (sphereSubmodule 0 i)) ∧
    LinearMap.ker ((sphereCellularComplex 0).normOp 0) =
      LinearMap.range ((sphereCellularComplex 0).normOp 0) ∧
    Nonempty (ZModTwoAugComplexHom (sphereCellularComplex 0) (sphereCellularComplex 0)) := by
  refine ⟨range_aug_sphereCellularComplex 0, ?_,
    fun i hi ↦ subsingleton_sphereSubmodule_of_lt hi,
    ker_normOp_sphereCellularComplex_of_le le_rfl,
    ⟨ZModTwoAugComplexHom.id (sphereCellularComplex 0)⟩⟩
  intro h
  have hmem : (⟨(1, 1), by simp⟩ : sphereSubmodule 0 0) ∈
      LinearMap.ker (sphereCellularComplex 0).aug := by
    rw [LinearMap.mem_ker]
    simp [zmod2_add_self]
  rw [h] at hmem
  rcases hmem with ⟨z, hz⟩
  have hz0 : z.val = (0, 0) :=
    (Submodule.mem_bot (R := ZMod 2)).mp (by simpa using z.property)
  have h10 : (1 : ZMod 2) = 0 := by
    have hfst := congrArg (fun w : sphereSubmodule 0 0 ↦ w.val.1) hz
    simpa [hz0] using hfst.symm
  exact one_ne_zero h10

/-- **Sharpness witness 5 (`h_vanish` fails at `d = 0`)**: taking
`K = L = sphereCellularComplex 1` at `d = 0` satisfies `h_aug_surj`, `h_aug_exact`,
`h_exact` (vacuously), and `h_norm_exact` at `i = 0`, fails only `h_vanish`
(since degree `1` is nontrivial), and admits `ZModTwoAugComplexHom.id`. -/
theorem sharpness_vanish_zero :
    LinearMap.range (sphereCellularComplex 1).aug = ⊤ ∧
    LinearMap.ker (sphereCellularComplex 1).aug =
      LinearMap.range ((sphereCellularComplex 1).d 0) ∧
    Nontrivial (sphereSubmodule 1 1) ∧
    LinearMap.ker ((sphereCellularComplex 1).normOp 0) =
      LinearMap.range ((sphereCellularComplex 1).normOp 0) ∧
    Nonempty (ZModTwoAugComplexHom (sphereCellularComplex 1) (sphereCellularComplex 1)) :=
  ⟨range_aug_sphereCellularComplex 1,
   ker_aug_sphereCellularComplex le_rfl,
   nontrivial_sphereSubmodule_of_le le_rfl,
   ker_normOp_sphereCellularComplex_of_le (Nat.zero_le 1),
   ⟨ZModTwoAugComplexHom.id (sphereCellularComplex 1)⟩⟩

/-- Chain submodules for the zero-augmentation sharpness witness: `⊤ ≤ ZMod 2` in degrees `0`
and `1`, and `⊥` in degrees `≥ 2`. -/
def zeroAugSubmodule (i : ℕ) : Submodule (ZMod 2) (ZMod 2) :=
  if i ≤ 1 then ⊤ else ⊥

/-- Definitional equation for `zeroAugSubmodule`. -/
theorem zeroAugSubmodule_def (i : ℕ) :
    zeroAugSubmodule i = if i ≤ 1 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥ := rfl

/-- Degree `0` of `zeroAugSubmodule` equals `⊤`. -/
@[simp]
theorem zeroAugSubmodule_zero : zeroAugSubmodule 0 = ⊤ := rfl

/-- Degree `1` of `zeroAugSubmodule` equals `⊤`. -/
@[simp]
theorem zeroAugSubmodule_one : zeroAugSubmodule 1 = ⊤ := rfl

/-- Degrees `≥ 2` of `zeroAugSubmodule` equal `⊥`. -/
@[simp]
theorem zeroAugSubmodule_add_two (i : ℕ) : zeroAugSubmodule (i + 2) = ⊥ := by
  rw [zeroAugSubmodule_def]
  split_ifs with h
  · omega
  · rfl

/-- Degrees `0` and `1` of `zeroAugSubmodule` are nontrivial. -/
theorem nontrivial_zeroAugSubmodule_zero : Nontrivial (zeroAugSubmodule 0) :=
  ⟨⟨⟨1, trivial⟩, ⟨0, trivial⟩, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩

/-- Complex with trivial augmentation `aug = 0`, identity `d 0 : C 1 → C 0`, and trivial
involution `id`, satisfying `ker aug = range (d 0)` while failing `range aug = ⊤`. -/
def zeroAugComplex : ZModTwoAugComplex (fun i ↦ ↥(zeroAugSubmodule i)) where
  d i := match i with
    | 0 =>
      { toFun := fun x ↦ ⟨x.val, trivial⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    | _ + 1 => 0
  aug := 0
  inv _ := LinearMap.id
  d_comp_d i := by
    cases i with
    | zero =>
      apply LinearMap.ext
      intro x
      rfl
    | succ m => rfl
  aug_comp_d := LinearMap.zero_comp _
  d_comp_inv i := by
    cases i with
    | zero =>
      apply LinearMap.ext
      intro x
      rfl
    | succ m =>
      rw [LinearMap.zero_comp, LinearMap.comp_zero]
  inv_comp_inv _ := rfl
  aug_comp_inv := LinearMap.zero_comp _

/-- **Sharpness witness 6 (`h_aug_surj` fails at `d = 0`)**: taking `K = zeroAugComplex` and
`L = sphereCellularComplex 0` at `d = 0` satisfies `h_aug_exact`, `h_exact` (vacuously),
`h_vanish`, and `h_norm_exact`, fails only `range K.aug = ⊤`, and admits the zero chain map. -/
theorem sharpness_augSurj_zero :
    Nontrivial (zeroAugSubmodule 0) ∧
    LinearMap.range zeroAugComplex.aug ≠ ⊤ ∧
    LinearMap.ker zeroAugComplex.aug = LinearMap.range (zeroAugComplex.d 0) ∧
    (∀ i : ℕ, 0 < i → Subsingleton (sphereSubmodule 0 i)) ∧
    LinearMap.ker ((sphereCellularComplex 0).normOp 0) =
      LinearMap.range ((sphereCellularComplex 0).normOp 0) ∧
    Nonempty (ZModTwoAugComplexHom zeroAugComplex (sphereCellularComplex 0)) := by
  refine ⟨nontrivial_zeroAugSubmodule_zero, ?_, ?_,
    fun i hi ↦ subsingleton_sphereSubmodule_of_lt hi,
    ker_normOp_sphereCellularComplex_of_le le_rfl,
    ⟨ZModTwoAugComplexHom.mk (fun _ ↦ 0)
      (fun _ ↦ by rw [LinearMap.comp_zero, LinearMap.zero_comp]) rfl
      (fun _ ↦ by rw [LinearMap.comp_zero, LinearMap.zero_comp])⟩⟩
  · intro h
    have h1 : (1 : ZMod 2) ∈ LinearMap.range zeroAugComplex.aug := h ▸ Submodule.mem_top
    rcases h1 with ⟨x, hx⟩
    exact one_ne_zero hx.symm
  · apply le_antisymm
    · intro x _
      refine ⟨⟨x.val, trivial⟩, rfl⟩
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      rfl

end Witnesses

end AlgebraicTopology
