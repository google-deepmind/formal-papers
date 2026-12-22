module

public import PaperLib.Geometry.Diffeology.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Diffeological Groups, Rings, Modules, Quotients, and Irrational Tori

Algebraic structures compatible with a diffeology, built on
`Mathlib.Geometry.Diffeology.Basic`, `TauCeti.Geometry.Diffeology`, and
`PaperLib.Geometry.Diffeology.Basic`:

1. **Diffeological algebraic typeclasses**: `DSmoothMul`, `DSmoothAdd`, `DSmoothInv`,
   `DSmoothNeg`, `IsDiffeologicalGroup`, `IsDiffeologicalAddGroup`, `IsDiffeologicalRing`,
   `DSmoothSMul`, and `IsDiffeologicalModule`, together with characterizing `_iff` bridges.
2. **Smoothness of derived operations and translation diffeomorphisms**: smooth division,
   subtraction, natural and integer powers/multiples, left and right translations, and the
   self-diffeomorphisms `DDiffeomorph.inv`, `DDiffeomorph.neg`, `DDiffeomorph.mulLeft`,
   `DDiffeomorph.addLeft`, `DDiffeomorph.mulRight`, `DDiffeomorph.addRight`, and
   `DDiffeomorph.conj`.
3. **Normed spaces and permanence properties**: every smooth-compatible real normed space `E` is
   a diffeological `ℝ`-module and `ℝ` is a diffeological ring; diffeological monoids, groups,
   rings, actions, and modules pass to binary products `X × Y`, indexed products `∀ i, X i`, and
   algebraic subobjects (`Submonoid`, `AddSubmonoid`, `Subgroup`, `AddSubgroup`, `Subring`,
   `Submodule`) with the subspace diffeology.
4. **Quotient diffeological groups and modules**: quotient diffeologies and `D`-topology
   compatibility on `G ⧸ N`, `A ⧸ H`, and `M ⧸ W`, subduction of canonical projections, and
   descent of smooth group and module operations along finite products of subductions.
5. **Dense subgroup quotients of `ℝ`, irrational tori, and separation witnesses**: characterization
   of indiscreteness of `dTopology` on `ℝ ⧸ Γ` via density of `Γ`, nontriviality and
   non-discreteness/non-coarseness for countable subgroups `Γ ≤ ℝ`, the diffeological torus
   `DiffeologicalTorus α = ℝ ⧸ (ℤ + αℤ)` (`dTopology = ⊤ ↔ Irrational α`), and `[Nontrivial]`
   negative witnesses on `ℝ` separating `DSmoothAdd` and `DSmoothNeg`.

## Main declarations

* `Diffeology.DSmoothMul`, `Diffeology.DSmoothAdd`, `Diffeology.DSmoothInv`,
  `Diffeology.DSmoothNeg`, `Diffeology.IsDiffeologicalGroup`,
  `Diffeology.IsDiffeologicalAddGroup`, `Diffeology.IsDiffeologicalRing`,
  `Diffeology.DSmoothSMul`, `Diffeology.IsDiffeologicalModule`.
* `Diffeology.DDiffeomorph.inv`, `Diffeology.DDiffeomorph.neg`,
  `Diffeology.DDiffeomorph.mulLeft`, `Diffeology.DDiffeomorph.addLeft`,
  `Diffeology.DDiffeomorph.mulRight`, `Diffeology.DDiffeomorph.addRight`,
  `Diffeology.DDiffeomorph.conj`.
* `Diffeology.instIsDiffeologicalModuleRealOfIsContDiffCompatible`,
  `Diffeology.instIsDiffeologicalRingReal`.
* `Diffeology.instDiffeologicalSpaceQuotientGroup`,
  `Diffeology.instDiffeologicalSpaceQuotientAddGroup`,
  `Diffeology.instDiffeologicalSpaceSubmoduleQuotient`,
  `Diffeology.instIsDiffeologicalGroupQuotient`,
  `Diffeology.instIsDiffeologicalAddGroupQuotient`,
  `Diffeology.instIsDiffeologicalModuleQuotient`.
* `Diffeology.dTopology_quotient_real_eq`, `Diffeology.dTopology_quotient_real_eq_top_iff`,
  `Diffeology.not_isDiscreteDiffeology_quotient_real_of_countable`,
  `Diffeology.not_isCoarseDiffeology_quotient_real_of_countable`,
  `Diffeology.DiffeologicalTorus`, `Diffeology.dTopology_diffeologicalTorus_eq_top_iff`,
  `Diffeology.exists_diffeology_not_dSmoothAdd_real`,
  `Diffeology.exists_diffeology_not_dSmoothNeg_real`.

## References

* Enrique Macías-Virgós, Reihaneh Mehrabi, *Relative De Rham cohomology in diffeological
  spaces*, arXiv:2306.06478 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function Set TauCeti.Diffeology
open scoped ContDiff Topology Pointwise

namespace Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

/-! ### 1. Diffeological algebraic typeclasses -/

/-- Typeclass asserting that multiplication `(x, y) ↦ x * y` on `M × M` is smooth with respect to
the product diffeology. -/
class DSmoothMul (M : Type*) [DiffeologicalSpace M] [Mul M] : Prop where
  /-- Multiplication `M × M → M` is smooth. -/
  dSmooth_mul : DSmooth fun p : M × M ↦ p.1 * p.2

/-- Typeclass asserting that addition `(x, y) ↦ x + y` on `A × A` is smooth with respect to the
product diffeology. -/
class DSmoothAdd (A : Type*) [DiffeologicalSpace A] [Add A] : Prop where
  /-- Addition `A × A → A` is smooth. -/
  dSmooth_add : DSmooth fun p : A × A ↦ p.1 + p.2

/-- Typeclass asserting that inversion `g ↦ g⁻¹` on `G` is smooth. -/
class DSmoothInv (G : Type*) [DiffeologicalSpace G] [Inv G] : Prop where
  /-- Inversion `G → G` is smooth. -/
  dSmooth_inv : DSmooth (Inv.inv : G → G)

/-- Typeclass asserting that negation `x ↦ -x` on `A` is smooth. -/
class DSmoothNeg (A : Type*) [DiffeologicalSpace A] [Neg A] : Prop where
  /-- Negation `A → A` is smooth. -/
  dSmooth_neg : DSmooth (Neg.neg : A → A)

/-- A diffeological group is a group `G` equipped with a diffeology for which both multiplication
`G × G → G` and inversion `G → G` are smooth. -/
class IsDiffeologicalGroup (G : Type*) [DiffeologicalSpace G] [Group G] : Prop
    extends DSmoothMul G, DSmoothInv G

/-- A diffeological additive group is an additive group `A` equipped with a diffeology for which
both addition `A × A → A` and negation `A → A` are smooth. -/
class IsDiffeologicalAddGroup (A : Type*) [DiffeologicalSpace A] [AddGroup A] : Prop
    extends DSmoothAdd A, DSmoothNeg A

/-- A diffeological ring is a ring `R` equipped with a diffeology for which `(R, +)` is a
diffeological additive group and multiplication `R × R → R` is smooth. -/
class IsDiffeologicalRing (R : Type*) [DiffeologicalSpace R] [Ring R] : Prop
    extends IsDiffeologicalAddGroup R, DSmoothMul R

/-- Typeclass asserting that scalar multiplication `(m, x) ↦ m • x` on `M × X` is smooth with
respect to the product diffeology. -/
class DSmoothSMul (M X : Type*) [DiffeologicalSpace M] [DiffeologicalSpace X] [SMul M X] :
    Prop where
  /-- Scalar multiplication `M × X → X` is smooth. -/
  dSmooth_smul : DSmooth fun p : M × X ↦ p.1 • p.2

/-- A diffeological `R`-module is a module `M` over a ring `R`, both equipped with diffeologies,
such that `(M, +)` is a diffeological additive group and scalar multiplication `R × M → M` is
smooth. -/
class IsDiffeologicalModule (R M : Type*) [Ring R] [DiffeologicalSpace R] [AddCommGroup M]
    [Module R M] [DiffeologicalSpace M] : Prop
    extends IsDiffeologicalAddGroup M, DSmoothSMul R M

/-- `DSmoothMul M` holds if and only if multiplication `M × M → M` is smooth. -/
@[grind =] theorem dSmoothMul_iff {M : Type*} [DiffeologicalSpace M] [Mul M] :
    DSmoothMul M ↔ DSmooth fun p : M × M ↦ p.1 * p.2 :=
  ⟨fun h ↦ h.dSmooth_mul, fun h ↦ ⟨h⟩⟩

/-- `DSmoothAdd A` holds if and only if addition `A × A → A` is smooth. -/
@[grind =] theorem dSmoothAdd_iff {A : Type*} [DiffeologicalSpace A] [Add A] :
    DSmoothAdd A ↔ DSmooth fun p : A × A ↦ p.1 + p.2 :=
  ⟨fun h ↦ h.dSmooth_add, fun h ↦ ⟨h⟩⟩

/-- `DSmoothInv G` holds if and only if inversion `G → G` is smooth. -/
@[grind =] theorem dSmoothInv_iff {G : Type*} [DiffeologicalSpace G] [Inv G] :
    DSmoothInv G ↔ DSmooth (Inv.inv : G → G) :=
  ⟨fun h ↦ h.dSmooth_inv, fun h ↦ ⟨h⟩⟩

/-- `DSmoothNeg A` holds if and only if negation `A → A` is smooth. -/
@[grind =] theorem dSmoothNeg_iff {A : Type*} [DiffeologicalSpace A] [Neg A] :
    DSmoothNeg A ↔ DSmooth (Neg.neg : A → A) :=
  ⟨fun h ↦ h.dSmooth_neg, fun h ↦ ⟨h⟩⟩

/-- `IsDiffeologicalGroup G` holds if and only if both `DSmoothMul G` and `DSmoothInv G` hold. -/
@[grind =] theorem isDiffeologicalGroup_iff {G : Type*} [DiffeologicalSpace G] [Group G] :
    IsDiffeologicalGroup G ↔ DSmoothMul G ∧ DSmoothInv G :=
  ⟨fun h ↦ ⟨h.toDSmoothMul, h.toDSmoothInv⟩,
   fun ⟨hm, hi⟩ ↦ { toDSmoothMul := hm, toDSmoothInv := hi }⟩

/-- `IsDiffeologicalAddGroup A` holds if and only if both `DSmoothAdd A` and `DSmoothNeg A` hold. -/
@[grind =] theorem isDiffeologicalAddGroup_iff {A : Type*} [DiffeologicalSpace A] [AddGroup A] :
    IsDiffeologicalAddGroup A ↔ DSmoothAdd A ∧ DSmoothNeg A :=
  ⟨fun h ↦ ⟨h.toDSmoothAdd, h.toDSmoothNeg⟩,
   fun ⟨ha, hn⟩ ↦ { toDSmoothAdd := ha, toDSmoothNeg := hn }⟩

/-- `IsDiffeologicalRing R` holds if and only if `IsDiffeologicalAddGroup R` and `DSmoothMul R`
hold. -/
@[grind =] theorem isDiffeologicalRing_iff {R : Type*} [DiffeologicalSpace R] [Ring R] :
    IsDiffeologicalRing R ↔ IsDiffeologicalAddGroup R ∧ DSmoothMul R :=
  ⟨fun h ↦ ⟨h.toIsDiffeologicalAddGroup, h.toDSmoothMul⟩,
   fun ⟨ha, hm⟩ ↦ { toIsDiffeologicalAddGroup := ha, toDSmoothMul := hm }⟩

/-- `DSmoothSMul M X` holds if and only if scalar multiplication `M × X → X` is smooth. -/
@[grind =] theorem dSmoothSMul_iff {M X : Type*} [DiffeologicalSpace M] [DiffeologicalSpace X]
    [SMul M X] : DSmoothSMul M X ↔ DSmooth fun p : M × X ↦ p.1 • p.2 :=
  ⟨fun h ↦ h.dSmooth_smul, fun h ↦ ⟨h⟩⟩

/-- `IsDiffeologicalModule R M` holds if and only if `IsDiffeologicalAddGroup M` and
`DSmoothSMul R M` hold. -/
@[grind =] theorem isDiffeologicalModule_iff {R M : Type*} [Ring R] [DiffeologicalSpace R]
    [AddCommGroup M] [Module R M] [DiffeologicalSpace M] :
    IsDiffeologicalModule R M ↔ IsDiffeologicalAddGroup M ∧ DSmoothSMul R M :=
  ⟨fun h ↦ ⟨h.toIsDiffeologicalAddGroup, h.toDSmoothSMul⟩,
   fun ⟨ha, hs⟩ ↦ { toIsDiffeologicalAddGroup := ha, toDSmoothSMul := hs }⟩

/-- Multiplication `M × M → M` is smooth on any `DSmoothMul` space. -/
@[fun_prop] theorem dSmooth_mul {M : Type*} [DiffeologicalSpace M] [Mul M] [DSmoothMul M] :
    DSmooth fun p : M × M ↦ p.1 * p.2 := DSmoothMul.dSmooth_mul

/-- Addition `A × A → A` is smooth on any `DSmoothAdd` space. -/
@[fun_prop] theorem dSmooth_add {A : Type*} [DiffeologicalSpace A] [Add A] [DSmoothAdd A] :
    DSmooth fun p : A × A ↦ p.1 + p.2 := DSmoothAdd.dSmooth_add

/-- Inversion `G → G` is smooth on any `DSmoothInv` space. -/
@[fun_prop] theorem dSmooth_inv {G : Type*} [DiffeologicalSpace G] [Inv G] [DSmoothInv G] :
    DSmooth (Inv.inv : G → G) := DSmoothInv.dSmooth_inv

/-- Negation `A → A` is smooth on any `DSmoothNeg` space. -/
@[fun_prop] theorem dSmooth_neg {A : Type*} [DiffeologicalSpace A] [Neg A] [DSmoothNeg A] :
    DSmooth (Neg.neg : A → A) := DSmoothNeg.dSmooth_neg

/-- Scalar multiplication `M × X → X` is smooth on any `DSmoothSMul M X` pair. -/
@[fun_prop] theorem dSmooth_smul {M X : Type*} [DiffeologicalSpace M] [DiffeologicalSpace X]
    [SMul M X] [DSmoothSMul M X] : DSmooth fun p : M × X ↦ p.1 • p.2 := DSmoothSMul.dSmooth_smul

/-! ### 2. Smoothness of derived operations and translation diffeomorphisms -/

section DerivedMul
variable {X M G : Type*} [DiffeologicalSpace X]

/-- Pointwise product of two smooth maps into a `DSmoothMul` space is smooth. -/
@[fun_prop] theorem DSmooth.mul [DiffeologicalSpace M] [Mul M] [DSmoothMul M]
    {f g : X → M} (hf : DSmooth f) (hg : DSmooth g) : DSmooth fun x ↦ f x * g x :=
  dSmooth_mul.comp (hf.prodMk hg)

/-- Left multiplication by a fixed element `m : M` is smooth when `M` has smooth multiplication. -/
@[fun_prop] theorem dSmooth_mul_left [DiffeologicalSpace M] [Mul M] [DSmoothMul M] (m : M) :
    DSmooth fun x : M ↦ m * x := dSmooth_const.mul dSmooth_id'

/-- Right multiplication by a fixed element `m : M` is smooth when `M` has smooth multiplication. -/
@[fun_prop] theorem dSmooth_mul_right [DiffeologicalSpace M] [Mul M] [DSmoothMul M] (m : M) :
    DSmooth fun x : M ↦ x * m := dSmooth_id'.mul dSmooth_const

/-- Pointwise inverse of a smooth map into a `DSmoothInv` space is smooth. -/
@[fun_prop] theorem DSmooth.inv [DiffeologicalSpace G] [Inv G] [DSmoothInv G]
    {f : X → G} (hf : DSmooth f) : DSmooth fun x ↦ (f x)⁻¹ :=
  dSmooth_inv.comp hf

/-- Division `(g, h) ↦ g / h` on a diffeological group `G × G → G` is smooth. -/
@[fun_prop] theorem dSmooth_div [DiffeologicalSpace G] [Group G] [IsDiffeologicalGroup G] :
    DSmooth fun p : G × G ↦ p.1 / p.2 := by
  simpa only [div_eq_mul_inv] using dSmooth_fst.mul dSmooth_snd.inv

/-- Pointwise quotient of two smooth maps into a diffeological group is smooth. -/
@[fun_prop] theorem DSmooth.div [DiffeologicalSpace G] [Group G] [IsDiffeologicalGroup G]
    {f g : X → G} (hf : DSmooth f) (hg : DSmooth g) : DSmooth fun x ↦ f x / g x :=
  dSmooth_div.comp (hf.prodMk hg)

/-- Every natural-number power map `x ↦ x ^ n` on a diffeological monoid is smooth. -/
@[fun_prop] theorem dSmooth_pow [DiffeologicalSpace M] [Monoid M] [DSmoothMul M] (n : ℕ) :
    DSmooth fun x : M ↦ x ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using dSmooth_const
  | succ k ih => simpa only [pow_succ] using ih.mul dSmooth_id'

/-- Raising a smooth map into a diffeological monoid to a natural power `n : ℕ` is smooth. -/
@[fun_prop] theorem DSmooth.pow [DiffeologicalSpace M] [Monoid M] [DSmoothMul M]
    {f : X → M} (hf : DSmooth f) (n : ℕ) : DSmooth fun x ↦ f x ^ n :=
  (dSmooth_pow n).comp hf

/-- Every integer power map `g ↦ g ^ k` on a diffeological group is smooth. -/
@[fun_prop] theorem dSmooth_zpow [DiffeologicalSpace G] [Group G] [IsDiffeologicalGroup G]
    (k : ℤ) : DSmooth fun g : G ↦ g ^ k := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using dSmooth_pow n
  | negSucc n => simpa only [zpow_negSucc] using (dSmooth_pow (n + 1)).inv

/-- Raising a smooth map into a diffeological group to an integer power `k : ℤ` is smooth. -/
@[fun_prop] theorem DSmooth.zpow [DiffeologicalSpace G] [Group G] [IsDiffeologicalGroup G]
    {f : X → G} (hf : DSmooth f) (k : ℤ) : DSmooth fun x ↦ f x ^ k :=
  (dSmooth_zpow k).comp hf
end DerivedMul

section DerivedAdd
variable {X A : Type*} [DiffeologicalSpace X] [DiffeologicalSpace A]

/-- Pointwise sum of two smooth maps into a `DSmoothAdd` space is smooth. -/
@[fun_prop] theorem DSmooth.add_comp [Add A] [DSmoothAdd A]
    {f g : X → A} (hf : DSmooth f) (hg : DSmooth g) : DSmooth fun x ↦ f x + g x :=
  dSmooth_add.comp (hf.prodMk hg)

/-- Left addition by a fixed element `a : A` is smooth when `A` has smooth addition. -/
@[fun_prop] theorem dSmooth_add_left [Add A] [DSmoothAdd A] (a : A) :
    DSmooth fun x : A ↦ a + x := dSmooth_const.add_comp dSmooth_id'

/-- Right addition by a fixed element `a : A` is smooth when `A` has smooth addition. -/
@[fun_prop] theorem dSmooth_add_right [Add A] [DSmoothAdd A] (a : A) :
    DSmooth fun x : A ↦ x + a := dSmooth_id'.add_comp dSmooth_const

/-- Pointwise negation of a smooth map into a `DSmoothNeg` space is smooth. -/
@[fun_prop] theorem DSmooth.neg_comp [Neg A] [DSmoothNeg A]
    {f : X → A} (hf : DSmooth f) : DSmooth fun x ↦ -f x :=
  dSmooth_neg.comp hf

/-- Subtraction `(x, y) ↦ x - y` on a diffeological additive group `A × A → A` is smooth. -/
@[fun_prop] theorem dSmooth_sub [AddGroup A] [IsDiffeologicalAddGroup A] :
    DSmooth fun p : A × A ↦ p.1 - p.2 := by
  simpa only [sub_eq_add_neg] using dSmooth_fst.add_comp dSmooth_snd.neg_comp

/-- Pointwise difference of two smooth maps into a diffeological additive group is smooth. -/
@[fun_prop] theorem DSmooth.sub_comp [AddGroup A] [IsDiffeologicalAddGroup A]
    {f g : X → A} (hf : DSmooth f) (hg : DSmooth g) : DSmooth fun x ↦ f x - g x :=
  dSmooth_sub.comp (hf.prodMk hg)

/-- Every natural-number multiple map `x ↦ n • x` on a diffeological additive monoid is smooth. -/
@[fun_prop] theorem dSmooth_nsmul [AddMonoid A] [DSmoothAdd A] (n : ℕ) :
    DSmooth fun x : A ↦ n • x := by
  induction n with
  | zero => simpa only [zero_nsmul] using dSmooth_const
  | succ k ih => simpa only [succ_nsmul] using ih.add_comp dSmooth_id'

/-- Scaling a smooth map into a diffeological additive monoid by `n : ℕ` is smooth. -/
@[fun_prop] theorem DSmooth.nsmul [AddMonoid A] [DSmoothAdd A]
    {f : X → A} (hf : DSmooth f) (n : ℕ) : DSmooth fun x ↦ n • f x :=
  (dSmooth_nsmul n).comp hf

/-- Every integer multiple map `x ↦ k • x` on a diffeological additive group is smooth. -/
@[fun_prop] theorem dSmooth_zsmul [AddGroup A] [IsDiffeologicalAddGroup A] (k : ℤ) :
    DSmooth fun x : A ↦ k • x := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using dSmooth_nsmul n
  | negSucc n => simpa only [negSucc_zsmul] using (dSmooth_nsmul (n + 1)).neg_comp

/-- Scaling a smooth map into a diffeological additive group by `k : ℤ` is smooth. -/
@[fun_prop] theorem DSmooth.zsmul [AddGroup A] [IsDiffeologicalAddGroup A]
    {f : X → A} (hf : DSmooth f) (k : ℤ) : DSmooth fun x ↦ k • f x :=
  (dSmooth_zsmul k).comp hf
end DerivedAdd

section DerivedSMul
variable {Z M X : Type*} [DiffeologicalSpace Z] [DiffeologicalSpace M] [DiffeologicalSpace X]
  [SMul M X] [DSmoothSMul M X]

/-- Pointwise scalar action of smooth maps `c : Z → M` and `f : Z → X` is smooth. -/
@[fun_prop] theorem DSmooth.smul_comp {c : Z → M} {f : Z → X}
    (hc : DSmooth c) (hf : DSmooth f) : DSmooth fun z ↦ c z • f z :=
  dSmooth_smul.comp (hc.prodMk hf)

/-- Action by a fixed scalar `m : M` on `X` is smooth when `DSmoothSMul M X` holds. -/
@[fun_prop] theorem dSmooth_const_smul_of_dSmoothSMul (m : M) :
    DSmooth fun x : X ↦ m • x := dSmooth_const.smul_comp dSmooth_id'
end DerivedSMul

namespace DDiffeomorph

section GroupTranslations
variable {G : Type*} [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]

variable (G) in
/-- Group inversion `g ↦ g⁻¹` as a self-diffeomorphism of a diffeological group `G`. -/
def inv : G ≃ᵈ G where
  toEquiv := Equiv.inv G
  dSmooth_toFun := dSmooth_inv
  dSmooth_invFun := dSmooth_inv

/-- Underlying equivalence of `DDiffeomorph.inv G`. -/
theorem inv_def : (DDiffeomorph.inv G).toEquiv = Equiv.inv G := rfl

/-- Applying `DDiffeomorph.inv G` to `g` returns `g⁻¹`. -/
@[simp, grind =] theorem inv_apply_group (g : G) : DDiffeomorph.inv G g = g⁻¹ := rfl

/-- Applying `(DDiffeomorph.inv G).symm` to `g` returns `g⁻¹`. -/
@[simp, grind =] theorem inv_symm_apply (g : G) : (DDiffeomorph.inv G).symm g = g⁻¹ := rfl

/-- Left translation `h ↦ g * h` as a self-diffeomorphism of a diffeological group `G`. -/
def mulLeft (g : G) : G ≃ᵈ G where
  toEquiv := Equiv.mulLeft g
  dSmooth_toFun := dSmooth_mul_left g
  dSmooth_invFun := dSmooth_mul_left g⁻¹

/-- Underlying equivalence of `mulLeft g`. -/
theorem mulLeft_def (g : G) : (mulLeft g).toEquiv = Equiv.mulLeft g := rfl

/-- Applying `mulLeft g` to `h` returns `g * h`. -/
@[simp, grind =] theorem mulLeft_apply (g h : G) : mulLeft g h = g * h := rfl

/-- Applying `(mulLeft g).symm` to `h` returns `g⁻¹ * h`. -/
@[simp, grind =] theorem mulLeft_symm_apply (g h : G) : (mulLeft g).symm h = g⁻¹ * h := rfl

/-- Right translation `h ↦ h * g` as a self-diffeomorphism of a diffeological group `G`. -/
def mulRight (g : G) : G ≃ᵈ G where
  toEquiv := Equiv.mulRight g
  dSmooth_toFun := dSmooth_mul_right g
  dSmooth_invFun := dSmooth_mul_right g⁻¹

/-- Underlying equivalence of `mulRight g`. -/
theorem mulRight_def (g : G) : (mulRight g).toEquiv = Equiv.mulRight g := rfl

/-- Applying `mulRight g` to `h` returns `h * g`. -/
@[simp, grind =] theorem mulRight_apply (g h : G) : mulRight g h = h * g := rfl

/-- Applying `(mulRight g).symm` to `h` returns `h * g⁻¹`. -/
@[simp, grind =] theorem mulRight_symm_apply (g h : G) : (mulRight g).symm h = h * g⁻¹ := rfl

/-- Inner automorphism (conjugation) `h ↦ g * h * g⁻¹` as a self-diffeomorphism of `G`. -/
def conj (g : G) : G ≃ᵈ G :=
  (mulRight g⁻¹).trans (mulLeft g)

/-- Definitional unfolding of `conj g` as `(mulRight g⁻¹).trans (mulLeft g)`. -/
theorem conj_def (g : G) : conj g = (mulRight g⁻¹).trans (mulLeft g) := rfl

/-- Applying `conj g` to `h` returns `g * h * g⁻¹`. -/
@[simp, grind =] theorem conj_apply (g h : G) : conj g h = g * h * g⁻¹ := by
  simp [conj, mul_assoc]

/-- Applying `(conj g).symm` to `h` returns `g⁻¹ * h * g`. -/
@[simp, grind =] theorem conj_symm_apply (g h : G) : (conj g).symm h = g⁻¹ * h * g := by
  simp [conj, mul_assoc]
end GroupTranslations

section AddGroupTranslations
variable {A : Type*} [AddGroup A] [DiffeologicalSpace A] [IsDiffeologicalAddGroup A]

variable (A) in
/-- Negation `x ↦ -x` as a self-diffeomorphism of a diffeological additive group `A`. -/
def neg : A ≃ᵈ A where
  toEquiv := Equiv.neg A
  dSmooth_toFun := dSmooth_neg
  dSmooth_invFun := dSmooth_neg

/-- Underlying equivalence of `DDiffeomorph.neg A`. -/
theorem neg_def : (DDiffeomorph.neg A).toEquiv = Equiv.neg A := rfl

/-- Applying `DDiffeomorph.neg A` to `a` returns `-a`. -/
@[simp, grind =] theorem neg_apply (a : A) : DDiffeomorph.neg A a = -a := rfl

/-- Applying `(DDiffeomorph.neg A).symm` to `a` returns `-a`. -/
@[simp, grind =] theorem neg_symm_apply (a : A) : (DDiffeomorph.neg A).symm a = -a := rfl

/-- Left translation `x ↦ a + x` as a self-diffeomorphism of a diffeological additive group `A`. -/
def addLeft (a : A) : A ≃ᵈ A where
  toEquiv := Equiv.addLeft a
  dSmooth_toFun := dSmooth_add_left a
  dSmooth_invFun := dSmooth_add_left (-a)

/-- Underlying equivalence of `addLeft a`. -/
theorem addLeft_def (a : A) : (addLeft a).toEquiv = Equiv.addLeft a := rfl

/-- Applying `addLeft a` to `b` returns `a + b`. -/
@[simp, grind =] theorem addLeft_apply (a b : A) : addLeft a b = a + b := rfl

/-- Applying `(addLeft a).symm` to `b` returns `-a + b`. -/
@[simp, grind =] theorem addLeft_symm_apply (a b : A) : (addLeft a).symm b = -a + b := rfl

/-- Right translation `x ↦ x + a` as a self-diffeomorphism of a diffeological additive group `A`. -/
def addRight (a : A) : A ≃ᵈ A where
  toEquiv := Equiv.addRight a
  dSmooth_toFun := dSmooth_add_right a
  dSmooth_invFun := dSmooth_add_right (-a)

/-- Underlying equivalence of `addRight a`. -/
theorem addRight_def (a : A) : (addRight a).toEquiv = Equiv.addRight a := rfl

/-- Applying `addRight a` to `b` returns `b + a`. -/
@[simp, grind =] theorem addRight_apply (a b : A) : addRight a b = b + a := rfl

/-- Applying `(addRight a).symm` to `b` returns `b + -a`. -/
@[simp, grind =] theorem addRight_symm_apply (a b : A) : (addRight a).symm b = b + -a := rfl
end AddGroupTranslations

end DDiffeomorph

/-! ### 3. Normed spaces and permanence under products and subobjects -/

section NormedSpaceInstances
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DiffeologicalSpace E]
  [IsContDiffCompatible E]

/-- Addition on any smooth-compatible real normed space is diffeologically smooth. -/
instance instDSmoothAddOfIsContDiffCompatible : DSmoothAdd E where
  dSmooth_add := dSmooth_fst.add dSmooth_snd

/-- Negation on any smooth-compatible real normed space is diffeologically smooth. -/
instance instDSmoothNegOfIsContDiffCompatible : DSmoothNeg E where
  dSmooth_neg := dSmooth_id'.neg

/-- Every smooth-compatible real normed space is a diffeological additive group. -/
instance instIsDiffeologicalAddGroupOfIsContDiffCompatible : IsDiffeologicalAddGroup E where

/-- Scalar multiplication `ℝ × E → E` on any smooth-compatible real normed space is smooth. -/
instance instDSmoothSMulRealOfIsContDiffCompatible : DSmoothSMul ℝ E where
  dSmooth_smul := dSmooth_fst.smul dSmooth_snd

/-- Every smooth-compatible real normed space is a diffeological `ℝ`-vector space. -/
instance instIsDiffeologicalModuleRealOfIsContDiffCompatible : IsDiffeologicalModule ℝ E where
end NormedSpaceInstances

/-- Multiplication on `ℝ` with its standard smooth diffeology is smooth. -/
instance instDSmoothMulReal : DSmoothMul ℝ where
  dSmooth_mul := contDiff_mul.dSmooth

/-- `ℝ` with its standard smooth diffeology is a diffeological ring. -/
instance instIsDiffeologicalRingReal : IsDiffeologicalRing ℝ where

section ProdInstances

/-- Smooth multiplication passes to binary products `M × N`. -/
instance instDSmoothMulProd {M N : Type*} [DiffeologicalSpace M] [DiffeologicalSpace N]
    [Mul M] [Mul N] [DSmoothMul M] [DSmoothMul N] : DSmoothMul (M × N) where
  dSmooth_mul := ((dSmooth_fst.comp dSmooth_fst).mul (dSmooth_fst.comp dSmooth_snd)).prodMk
    ((dSmooth_snd.comp dSmooth_fst).mul (dSmooth_snd.comp dSmooth_snd))

/-- Smooth addition passes to binary products `A × B`. -/
instance instDSmoothAddProd {A B : Type*} [DiffeologicalSpace A] [DiffeologicalSpace B]
    [Add A] [Add B] [DSmoothAdd A] [DSmoothAdd B] : DSmoothAdd (A × B) where
  dSmooth_add := ((dSmooth_fst.comp dSmooth_fst).add_comp (dSmooth_fst.comp dSmooth_snd)).prodMk
    ((dSmooth_snd.comp dSmooth_fst).add_comp (dSmooth_snd.comp dSmooth_snd))

/-- Smooth inversion passes to binary products `G × H`. -/
instance instDSmoothInvProd {G H : Type*} [DiffeologicalSpace G] [DiffeologicalSpace H]
    [Inv G] [Inv H] [DSmoothInv G] [DSmoothInv H] : DSmoothInv (G × H) where
  dSmooth_inv := dSmooth_fst.inv.prodMk dSmooth_snd.inv

/-- Smooth negation passes to binary products `A × B`. -/
instance instDSmoothNegProd {A B : Type*} [DiffeologicalSpace A] [DiffeologicalSpace B]
    [Neg A] [Neg B] [DSmoothNeg A] [DSmoothNeg B] : DSmoothNeg (A × B) where
  dSmooth_neg := dSmooth_fst.neg_comp.prodMk dSmooth_snd.neg_comp

/-- Binary products of diffeological groups are diffeological groups. -/
instance instIsDiffeologicalGroupProd {G H : Type*} [DiffeologicalSpace G] [DiffeologicalSpace H]
    [Group G] [Group H] [IsDiffeologicalGroup G] [IsDiffeologicalGroup H] :
    IsDiffeologicalGroup (G × H) where

/-- Binary products of diffeological additive groups are diffeological additive groups. -/
instance instIsDiffeologicalAddGroupProd {A B : Type*} [DiffeologicalSpace A]
    [DiffeologicalSpace B] [AddGroup A] [AddGroup B]
    [IsDiffeologicalAddGroup A] [IsDiffeologicalAddGroup B] :
    IsDiffeologicalAddGroup (A × B) where

/-- Binary products of diffeological rings are diffeological rings. -/
instance instIsDiffeologicalRingProd {R S : Type*} [DiffeologicalSpace R] [DiffeologicalSpace S]
    [Ring R] [Ring S] [IsDiffeologicalRing R] [IsDiffeologicalRing S] :
    IsDiffeologicalRing (R × S) where

/-- Diagonal scalar multiplication of `M` on `X × Y` is smooth when both factor actions are. -/
instance instDSmoothSMulProd {M X Y : Type*} [DiffeologicalSpace M] [DiffeologicalSpace X]
    [DiffeologicalSpace Y] [SMul M X] [SMul M Y] [DSmoothSMul M X] [DSmoothSMul M Y] :
    DSmoothSMul M (X × Y) where
  dSmooth_smul := (dSmooth_fst.smul_comp (dSmooth_fst.comp dSmooth_snd)).prodMk
    (dSmooth_fst.smul_comp (dSmooth_snd.comp dSmooth_snd))

/-- Binary products of diffeological `R`-modules are diffeological `R`-modules. -/
instance instIsDiffeologicalModuleProd {R M N : Type*} [Ring R] [DiffeologicalSpace R]
    [AddCommGroup M] [Module R M] [DiffeologicalSpace M] [IsDiffeologicalModule R M]
    [AddCommGroup N] [Module R N] [DiffeologicalSpace N] [IsDiffeologicalModule R N] :
    IsDiffeologicalModule R (M × N) where
end ProdInstances

section PiInstances
variable {ι : Type*}

/-- Smooth multiplication passes to indexed products `∀ i, M i`. -/
instance instDSmoothMulPi {M : ι → Type*} [∀ i, DiffeologicalSpace (M i)] [∀ i, Mul (M i)]
    [∀ i, DSmoothMul (M i)] : DSmoothMul (∀ i, M i) where
  dSmooth_mul := DSmooth.pi fun i ↦
    ((dSmooth_apply i).comp dSmooth_fst).mul ((dSmooth_apply i).comp dSmooth_snd)

/-- Smooth addition passes to indexed products `∀ i, A i`. -/
instance instDSmoothAddPi {A : ι → Type*} [∀ i, DiffeologicalSpace (A i)] [∀ i, Add (A i)]
    [∀ i, DSmoothAdd (A i)] : DSmoothAdd (∀ i, A i) where
  dSmooth_add := DSmooth.pi fun i ↦
    ((dSmooth_apply i).comp dSmooth_fst).add_comp ((dSmooth_apply i).comp dSmooth_snd)

/-- Smooth inversion passes to indexed products `∀ i, G i`. -/
instance instDSmoothInvPi {G : ι → Type*} [∀ i, DiffeologicalSpace (G i)] [∀ i, Inv (G i)]
    [∀ i, DSmoothInv (G i)] : DSmoothInv (∀ i, G i) where
  dSmooth_inv := DSmooth.pi fun i ↦ (dSmooth_apply i).inv

/-- Smooth negation passes to indexed products `∀ i, A i`. -/
instance instDSmoothNegPi {A : ι → Type*} [∀ i, DiffeologicalSpace (A i)] [∀ i, Neg (A i)]
    [∀ i, DSmoothNeg (A i)] : DSmoothNeg (∀ i, A i) where
  dSmooth_neg := DSmooth.pi fun i ↦ (dSmooth_apply i).neg_comp

/-- Indexed products of diffeological groups are diffeological groups. -/
instance instIsDiffeologicalGroupPi {G : ι → Type*} [∀ i, DiffeologicalSpace (G i)]
    [∀ i, Group (G i)] [∀ i, IsDiffeologicalGroup (G i)] :
    IsDiffeologicalGroup (∀ i, G i) where

/-- Indexed products of diffeological additive groups are diffeological additive groups. -/
instance instIsDiffeologicalAddGroupPi {A : ι → Type*} [∀ i, DiffeologicalSpace (A i)]
    [∀ i, AddGroup (A i)] [∀ i, IsDiffeologicalAddGroup (A i)] :
    IsDiffeologicalAddGroup (∀ i, A i) where

/-- Indexed products of diffeological rings are diffeological rings. -/
instance instIsDiffeologicalRingPi {R : ι → Type*} [∀ i, DiffeologicalSpace (R i)]
    [∀ i, Ring (R i)] [∀ i, IsDiffeologicalRing (R i)] :
    IsDiffeologicalRing (∀ i, R i) where

/-- Coordinatewise scalar action of `M` on `∀ i, X i` is smooth when each factor action is. -/
instance instDSmoothSMulPi {M : Type*} {X : ι → Type*} [DiffeologicalSpace M]
    [∀ i, DiffeologicalSpace (X i)] [∀ i, SMul M (X i)] [∀ i, DSmoothSMul M (X i)] :
    DSmoothSMul M (∀ i, X i) where
  dSmooth_smul := DSmooth.pi fun i ↦ dSmooth_fst.smul_comp ((dSmooth_apply i).comp dSmooth_snd)

/-- Indexed products of diffeological `R`-modules are diffeological `R`-modules. -/
instance instIsDiffeologicalModulePi {R : Type*} {M : ι → Type*} [Ring R] [DiffeologicalSpace R]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, DiffeologicalSpace (M i)]
    [∀ i, IsDiffeologicalModule R (M i)] : IsDiffeologicalModule R (∀ i, M i) where
end PiInstances

section SubobjectInstances

/-- Submonoids of a `DSmoothMul` monoid inherit smooth multiplication under the subspace
diffeology. -/
instance instDSmoothMulSubmonoid {M : Type*} [MulOneClass M] [DiffeologicalSpace M] [DSmoothMul M]
    (S : Submonoid M) : DSmoothMul S where
  dSmooth_mul := ((dSmooth_subtype_val.comp dSmooth_fst).mul
    (dSmooth_subtype_val.comp dSmooth_snd)).subtype_mk fun p ↦ S.mul_mem p.1.property p.2.property

/-- Additive submonoids of a `DSmoothAdd` additive monoid inherit smooth addition under the
subspace diffeology. -/
instance instDSmoothAddAddSubmonoid {A : Type*} [AddZeroClass A] [DiffeologicalSpace A]
    [DSmoothAdd A] (S : AddSubmonoid A) : DSmoothAdd S where
  dSmooth_add := ((dSmooth_subtype_val.comp dSmooth_fst).add_comp
    (dSmooth_subtype_val.comp dSmooth_snd)).subtype_mk fun p ↦ S.add_mem p.1.property p.2.property

/-- Subgroups of a `DSmoothMul` group inherit smooth multiplication. -/
instance instDSmoothMulSubgroup {G : Type*} [Group G] [DiffeologicalSpace G] [DSmoothMul G]
    (H : Subgroup G) : DSmoothMul H :=
  instDSmoothMulSubmonoid H.toSubmonoid

/-- Subgroups of a `DSmoothInv` group inherit smooth inversion. -/
instance instDSmoothInvSubgroup {G : Type*} [Group G] [DiffeologicalSpace G] [DSmoothInv G]
    (H : Subgroup G) : DSmoothInv H where
  dSmooth_inv := dSmooth_subtype_val.inv.subtype_mk fun x ↦ H.inv_mem x.property

/-- Subgroups of a diffeological group are diffeological groups under the subspace diffeology. -/
instance instIsDiffeologicalGroupSubgroup {G : Type*} [Group G] [DiffeologicalSpace G]
    [IsDiffeologicalGroup G] (H : Subgroup G) : IsDiffeologicalGroup H where

/-- Additive subgroups of a `DSmoothAdd` additive group inherit smooth addition. -/
instance instDSmoothAddAddSubgroup {A : Type*} [AddGroup A] [DiffeologicalSpace A] [DSmoothAdd A]
    (H : AddSubgroup A) : DSmoothAdd H :=
  instDSmoothAddAddSubmonoid H.toAddSubmonoid

/-- Additive subgroups of a `DSmoothNeg` additive group inherit smooth negation. -/
instance instDSmoothNegAddSubgroup {A : Type*} [AddGroup A] [DiffeologicalSpace A] [DSmoothNeg A]
    (H : AddSubgroup A) : DSmoothNeg H where
  dSmooth_neg := dSmooth_subtype_val.neg_comp.subtype_mk fun x ↦ H.neg_mem x.property

/-- Additive subgroups of a diffeological additive group are diffeological additive groups under
the subspace diffeology. -/
instance instIsDiffeologicalAddGroupAddSubgroup {A : Type*} [AddGroup A] [DiffeologicalSpace A]
    [IsDiffeologicalAddGroup A] (H : AddSubgroup A) : IsDiffeologicalAddGroup H where

/-- Subrings of a `DSmoothAdd` ring inherit smooth addition. -/
instance instDSmoothAddSubring {R : Type*} [Ring R] [DiffeologicalSpace R] [DSmoothAdd R]
    (S : Subring R) : DSmoothAdd S :=
  instDSmoothAddAddSubgroup S.toAddSubgroup

/-- Subrings of a `DSmoothNeg` ring inherit smooth negation. -/
instance instDSmoothNegSubring {R : Type*} [Ring R] [DiffeologicalSpace R] [DSmoothNeg R]
    (S : Subring R) : DSmoothNeg S :=
  instDSmoothNegAddSubgroup S.toAddSubgroup

/-- Subrings of a `DSmoothMul` ring inherit smooth multiplication. -/
instance instDSmoothMulSubring {R : Type*} [Ring R] [DiffeologicalSpace R] [DSmoothMul R]
    (S : Subring R) : DSmoothMul S :=
  instDSmoothMulSubmonoid S.toSubmonoid

/-- Subrings of a diffeological ring are diffeological rings under the subspace diffeology. -/
instance instIsDiffeologicalRingSubring {R : Type*} [Ring R] [DiffeologicalSpace R]
    [IsDiffeologicalRing R] (S : Subring R) : IsDiffeologicalRing S where

/-- Submodules of a `DSmoothAdd` module inherit smooth addition. -/
instance instDSmoothAddSubmodule {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [DiffeologicalSpace M] [DSmoothAdd M] (W : Submodule R M) : DSmoothAdd W :=
  instDSmoothAddAddSubmonoid W.toAddSubmonoid

/-- Submodules of a `DSmoothNeg` module inherit smooth negation. -/
instance instDSmoothNegSubmodule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DiffeologicalSpace M] [DSmoothNeg M] (W : Submodule R M) : DSmoothNeg W :=
  instDSmoothNegAddSubgroup W.toAddSubgroup

/-- Submodules of a `DSmoothSMul R M` module inherit smooth `R`-scalar multiplication. -/
instance instDSmoothSMulSubmodule {R M : Type*} [Semiring R] [DiffeologicalSpace R]
    [AddCommMonoid M] [Module R M] [DiffeologicalSpace M] [DSmoothSMul R M]
    (W : Submodule R M) : DSmoothSMul R W where
  dSmooth_smul := (dSmooth_fst.smul_comp (dSmooth_subtype_val.comp dSmooth_snd)).subtype_mk
    fun p ↦ W.smul_mem p.1 p.2.property

/-- Submodules of a diffeological `R`-module are diffeological `R`-modules under the subspace
diffeology. -/
instance instIsDiffeologicalModuleSubmodule {R M : Type*} [Ring R] [DiffeologicalSpace R]
    [AddCommGroup M] [Module R M] [DiffeologicalSpace M] [IsDiffeologicalModule R M]
    (W : Submodule R M) : IsDiffeologicalModule R W where
end SubobjectInstances

/-! ### 4. Quotient diffeological groups and quotient modules -/

section Quotients

/-- Quotient diffeology on the coset space `G ⧸ N` of a subgroup `N ≤ G`, coinduced by the
canonical projection `G → G ⧸ N`. -/
instance instDiffeologicalSpaceQuotientGroup {G : Type*} [Group G] [DiffeologicalSpace G]
    (N : Subgroup G) : DiffeologicalSpace (G ⧸ N) :=
  TauCeti.Diffeology.instDiffeologicalSpaceQuotient (QuotientGroup.leftRel N)

/-- Quotient diffeology on `A ⧸ H` for an additive subgroup `H ≤ A`, coinduced by `A → A ⧸ H`. -/
instance instDiffeologicalSpaceQuotientAddGroup {A : Type*} [AddGroup A] [DiffeologicalSpace A]
    (H : AddSubgroup A) : DiffeologicalSpace (A ⧸ H) :=
  TauCeti.Diffeology.instDiffeologicalSpaceQuotient (QuotientAddGroup.leftRel H)

/-- Quotient diffeology on the quotient module `M ⧸ W` by a submodule `W ≤ M`, coinduced by the
linear projection `W.mkQ : M →ₗ[R] M ⧸ W`. -/
instance instDiffeologicalSpaceSubmoduleQuotient {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [DiffeologicalSpace M] (W : Submodule R M) : DiffeologicalSpace (M ⧸ W) :=
  TauCeti.Diffeology.instDiffeologicalSpaceQuotient (Submodule.quotientRel W)

/-- Compatibility of the quotient topology and `D`-topology on `G ⧸ N` whenever `G` has compatible
`D`-topology. -/
instance instIsDTopologyCompatibleQuotientGroup {G : Type*} [Group G] [TopologicalSpace G]
    [DiffeologicalSpace G] [IsDTopologyCompatible G] (N : Subgroup G) :
    IsDTopologyCompatible (G ⧸ N) :=
  TauCeti.Diffeology.instIsDTopologyCompatibleQuotient (s := QuotientGroup.leftRel N)

/-- Compatibility of the quotient topology and `D`-topology on `A ⧸ H` whenever `A` has compatible
`D`-topology. -/
instance instIsDTopologyCompatibleQuotientAddGroup {A : Type*} [AddGroup A] [TopologicalSpace A]
    [DiffeologicalSpace A] [IsDTopologyCompatible A] (H : AddSubgroup A) :
    IsDTopologyCompatible (A ⧸ H) :=
  TauCeti.Diffeology.instIsDTopologyCompatibleQuotient (s := QuotientAddGroup.leftRel H)

/-- Compatibility of the quotient topology and `D`-topology on `M ⧸ W` whenever `M` has compatible
`D`-topology. -/
instance instIsDTopologyCompatibleSubmoduleQuotient {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [TopologicalSpace M] [DiffeologicalSpace M] [IsDTopologyCompatible M]
    (W : Submodule R M) : IsDTopologyCompatible (M ⧸ W) :=
  TauCeti.Diffeology.instIsDTopologyCompatibleQuotient (s := Submodule.quotientRel W)

/-- The canonical projection `QuotientGroup.mk : G → G ⧸ N` is a subduction. -/
theorem isSubduction_quotientGroup_mk {G : Type*} [Group G] [DiffeologicalSpace G]
    (N : Subgroup G) : IsSubduction (QuotientGroup.mk : G → G ⧸ N) :=
  isSubduction_quotient_mk (QuotientGroup.leftRel N)

/-- The canonical projection `QuotientAddGroup.mk : A → A ⧸ H` is a subduction. -/
theorem isSubduction_quotientAddGroup_mk {A : Type*} [AddGroup A] [DiffeologicalSpace A]
    (H : AddSubgroup A) : IsSubduction (QuotientAddGroup.mk : A → A ⧸ H) :=
  isSubduction_quotient_mk (QuotientAddGroup.leftRel H)

/-- The canonical linear projection `W.mkQ : M → M ⧸ W` onto a quotient module is a subduction. -/
theorem isSubduction_submodule_mkQ {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DiffeologicalSpace M] (W : Submodule R M) : IsSubduction (W.mkQ : M → M ⧸ W) :=
  isSubduction_quotient_mk (Submodule.quotientRel W)

/-- The canonical projection `QuotientGroup.mk : G → G ⧸ N` is smooth. -/
@[fun_prop] theorem dSmooth_quotientGroup_mk {G : Type*} [Group G] [DiffeologicalSpace G]
    (N : Subgroup G) : DSmooth (QuotientGroup.mk : G → G ⧸ N) :=
  (isSubduction_quotientGroup_mk N).dSmooth

/-- The canonical projection `QuotientAddGroup.mk : A → A ⧸ H` is smooth. -/
@[fun_prop] theorem dSmooth_quotientAddGroup_mk {A : Type*} [AddGroup A] [DiffeologicalSpace A]
    (H : AddSubgroup A) : DSmooth (QuotientAddGroup.mk : A → A ⧸ H) :=
  (isSubduction_quotientAddGroup_mk H).dSmooth

/-- The canonical linear projection `W.mkQ : M → M ⧸ W` is smooth. -/
@[fun_prop] theorem dSmooth_submodule_mkQ {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DiffeologicalSpace M] (W : Submodule R M) : DSmooth (W.mkQ : M → M ⧸ W) :=
  (isSubduction_submodule_mkQ W).dSmooth

/-- The quotient `G ⧸ N` of a diffeological group `G` by a normal subgroup `N` (not necessarily
closed in the `D`-topology) is a diffeological group. -/
instance instIsDiffeologicalGroupQuotient {G : Type*} [Group G] [DiffeologicalSpace G]
    [IsDiffeologicalGroup G] (N : Subgroup G) [N.Normal] : IsDiffeologicalGroup (G ⧸ N) where
  dSmooth_mul := by
    let π : G → G ⧸ N := QuotientGroup.mk
    rw [((isSubduction_quotientGroup_mk N).prodMap (isSubduction_quotientGroup_mk N)).dSmooth_iff]
    have hcomp : ((fun p : (G ⧸ N) × (G ⧸ N) ↦ p.1 * p.2) ∘ Prod.map π π) =
        π ∘ fun p : G × G ↦ p.1 * p.2 := funext fun ⟨_, _⟩ ↦ rfl
    rw [hcomp]; exact (dSmooth_quotientGroup_mk N).comp dSmooth_mul
  dSmooth_inv := by
    let π : G → G ⧸ N := QuotientGroup.mk
    rw [(isSubduction_quotientGroup_mk N).dSmooth_iff]
    have hcomp : (Inv.inv : G ⧸ N → G ⧸ N) ∘ π = π ∘ (Inv.inv : G → G) := funext fun _ ↦ rfl
    rw [hcomp]; exact (dSmooth_quotientGroup_mk N).comp dSmooth_inv

/-- The quotient `A ⧸ H` of a diffeological additive group `A` by a normal additive subgroup `H`
is a diffeological additive group. -/
instance instIsDiffeologicalAddGroupQuotient {A : Type*} [AddGroup A] [DiffeologicalSpace A]
    [IsDiffeologicalAddGroup A] (H : AddSubgroup A) [H.Normal] :
    IsDiffeologicalAddGroup (A ⧸ H) where
  dSmooth_add := by
    let π : A → A ⧸ H := QuotientAddGroup.mk
    rw [((isSubduction_quotientAddGroup_mk H).prodMap
      (isSubduction_quotientAddGroup_mk H)).dSmooth_iff]
    have hcomp : ((fun p : (A ⧸ H) × (A ⧸ H) ↦ p.1 + p.2) ∘ Prod.map π π) =
        π ∘ fun p : A × A ↦ p.1 + p.2 := funext fun ⟨_, _⟩ ↦ rfl
    rw [hcomp]; exact (dSmooth_quotientAddGroup_mk H).comp dSmooth_add
  dSmooth_neg := by
    let π : A → A ⧸ H := QuotientAddGroup.mk
    rw [(isSubduction_quotientAddGroup_mk H).dSmooth_iff]
    have hcomp : (Neg.neg : A ⧸ H → A ⧸ H) ∘ π = π ∘ (Neg.neg : A → A) := funext fun _ ↦ rfl
    rw [hcomp]; exact (dSmooth_quotientAddGroup_mk H).comp dSmooth_neg

/-- The quotient `M ⧸ W` of a diffeological `R`-module `M` by any submodule `W` is a diffeological
`R`-module. -/
instance instIsDiffeologicalModuleQuotient {R M : Type*} [Ring R] [DiffeologicalSpace R]
    [AddCommGroup M] [Module R M] [DiffeologicalSpace M] [IsDiffeologicalModule R M]
    (W : Submodule R M) : IsDiffeologicalModule R (M ⧸ W) where
  dSmooth_add := by
    rw [((isSubduction_submodule_mkQ W).prodMap (isSubduction_submodule_mkQ W)).dSmooth_iff]
    have hcomp : ((fun p : (M ⧸ W) × (M ⧸ W) ↦ p.1 + p.2) ∘ Prod.map W.mkQ W.mkQ) =
        W.mkQ ∘ fun p : M × M ↦ p.1 + p.2 := funext fun ⟨_, _⟩ ↦ rfl
    rw [hcomp]; exact (dSmooth_submodule_mkQ W).comp dSmooth_add
  dSmooth_neg := by
    rw [(isSubduction_submodule_mkQ W).dSmooth_iff]
    have hcomp : (Neg.neg : M ⧸ W → M ⧸ W) ∘ W.mkQ = W.mkQ ∘ (Neg.neg : M → M) :=
      funext fun _ ↦ rfl
    rw [hcomp]; exact (dSmooth_submodule_mkQ W).comp dSmooth_neg
  dSmooth_smul := by
    rw [((DDiffeomorph.refl R).isSubduction.prodMap (isSubduction_submodule_mkQ W)).dSmooth_iff]
    have hcomp : ((fun p : R × (M ⧸ W) ↦ p.1 • p.2) ∘ Prod.map (DDiffeomorph.refl R) W.mkQ) =
        W.mkQ ∘ fun p : R × M ↦ p.1 • p.2 := funext fun ⟨_, _⟩ ↦ rfl
    rw [hcomp]; exact (dSmooth_submodule_mkQ W).comp dSmooth_smul

end Quotients

/-! ### 5. Dense subgroup quotients `ℝ ⧸ Γ`, irrational tori, and non-vacuity witnesses -/

/-- For any additive subgroup `Γ ≤ ℝ`, the `D`-topology of the quotient diffeology on `ℝ ⧸ Γ`
coincides with the topological quotient of the Euclidean topology on `ℝ`. -/
theorem dTopology_quotient_real_eq (Γ : AddSubgroup ℝ) :
    (dTopology : TopologicalSpace (ℝ ⧸ Γ)) = instTopologicalSpaceQuotient :=
  IsDTopologyCompatible.dTop_eq (ℝ ⧸ Γ)

/-- The `D`-topology of `ℝ ⧸ Γ` is the indiscrete topology `⊤` if and only if `Γ` is dense in
`ℝ`. -/
theorem dTopology_quotient_real_eq_top_iff (Γ : AddSubgroup ℝ) :
    (dTopology : TopologicalSpace (ℝ ⧸ Γ)) = ⊤ ↔ Dense (Γ : Set ℝ) := by
  rw [dTopology_quotient_real_eq]
  let π : ℝ →+ ℝ ⧸ Γ := QuotientAddGroup.mk' Γ
  have hopen_map : IsOpenMap π := QuotientAddGroup.isOpenMap_coe
  have hsurj : Surjective π := QuotientAddGroup.mk_surjective
  constructor
  · intro htop
    rw [dense_iff_inter_open]
    intro U hU ⟨x₀, hx₀⟩
    have hπU_top : IsOpen[⊤] (π '' U) := htop ▸ hopen_map U hU
    rcases (TopologicalSpace.isOpen_top_iff (π '' U)).mp hπU_top with hempty | huniv
    · exact False.elim ((Set.ext_iff.mp hempty (π x₀)).mp ⟨x₀, hx₀, rfl⟩)
    · obtain ⟨u, huU, hu0⟩ : (0 : ℝ ⧸ Γ) ∈ π '' U := huniv ▸ mem_univ 0
      exact ⟨u, huU, by simpa [π, QuotientAddGroup.eq_zero_iff] using hu0⟩
  · intro hdense
    ext W
    rw [TopologicalSpace.isOpen_top_iff]
    refine ⟨fun hW ↦ ?_, ?_⟩
    · by_cases hne : W = ∅
      · exact Or.inl hne
      · refine Or.inr (eq_univ_iff_forall.mpr fun q ↦ ?_)
        obtain ⟨x, rfl⟩ := hsurj q
        obtain ⟨w, hwW⟩ := ne_empty_iff_nonempty.mp hne
        obtain ⟨y, rfl⟩ := hsurj w
        have hpre_open : IsOpen (π ⁻¹' W) := hW.preimage QuotientAddGroup.continuous_mk
        let V : Set ℝ := (fun t ↦ x - t) ⁻¹' (π ⁻¹' W)
        have hV_open : IsOpen V := hpre_open.preimage (continuous_const.sub continuous_id)
        have hV_ne : V.Nonempty := ⟨x - y, by simpa [V] using hwW⟩
        obtain ⟨γ, hγV, hγΓ⟩ := dense_iff_inter_open.mp hdense V hV_open hV_ne
        have hxγ : π (x - γ) ∈ W := hγV
        have hγ0 : π γ = 0 := (QuotientAddGroup.eq_zero_iff γ).mpr hγΓ
        have hπeq : π (x - γ) = π x := by rw [map_sub, hγ0, sub_zero]
        exact hπeq ▸ hxγ
    · rintro (rfl | rfl)
      · exact isOpen_empty
      · exact isOpen_univ

private lemma eq_on_preconnected_of_countable {s t : Set ℝ} {f : ℝ → ℝ}
    (hs : IsPreconnected s) (hf : ContinuousOn f s) (hmaps : MapsTo f s t) (ht : t.Countable)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : f a = f b := by
  by_contra hne
  have hpre : IsPreconnected (f '' s) := hs.image f hf
  have hfa : f a ∈ f '' s := mem_image_of_mem f ha
  have hfb : f b ∈ f '' s := mem_image_of_mem f hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Icc (f a) (f b) ⊆ t :=
      (hpre.Icc_subset hfa hfb).trans (image_subset_iff.mpr hmaps)
    exact not_le_of_gt hlt (Cardinal.Real.Icc_countable_iff.mp (ht.mono hsub))
  · have hsub : Icc (f b) (f a) ⊆ t :=
      (hpre.Icc_subset hfb hfa).trans (image_subset_iff.mpr hmaps)
    exact not_le_of_gt hgt (Cardinal.Real.Icc_countable_iff.mp (ht.mono hsub))

/-- No countable additive subgroup `Γ ≤ ℝ` equals all of `ℝ`. -/
theorem addSubgroup_ne_top_of_countable {Γ : AddSubgroup ℝ} (hΓ : (Γ : Set ℝ).Countable) :
    Γ ≠ ⊤ := by
  rintro rfl; exact Cardinal.not_countable_real hΓ

/-- For any countable additive subgroup `Γ ≤ ℝ`, the quotient `ℝ ⧸ Γ` is nontrivial. -/
theorem nontrivial_quotient_real_of_countable {Γ : AddSubgroup ℝ}
    (hΓ : (Γ : Set ℝ).Countable) : Nontrivial (ℝ ⧸ Γ) := by
  have hne : (Γ : Set ℝ) ≠ univ := fun huniv ↦ Cardinal.not_countable_real (huniv ▸ hΓ)
  obtain ⟨c, hc⟩ := nonempty_compl.mpr hne
  exact ⟨⟨(c : ℝ ⧸ Γ), 0, fun h ↦ hc ((QuotientAddGroup.eq_zero_iff c).mp h)⟩⟩

/-- For any countable additive subgroup `Γ ≤ ℝ`, the quotient diffeology on `ℝ ⧸ Γ` is not
discrete. -/
theorem not_isDiscreteDiffeology_quotient_real_of_countable {Γ : AddSubgroup ℝ}
    (hΓ : (Γ : Set ℝ).Countable) : ¬ IsDiscreteDiffeology (ℝ ⧸ Γ) := fun hdisc ↦ by
  have hne : (Γ : Set ℝ) ≠ univ := fun huniv ↦ Cardinal.not_countable_real (huniv ▸ hΓ)
  obtain ⟨c, hc⟩ := nonempty_compl.mpr hne
  let φ : 𝔼¹ → ℝ := EuclideanSpace.proj 0
  have hφ : IsPlot φ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.isPlot
  have hp : IsPlot ((QuotientAddGroup.mk : ℝ → ℝ ⧸ Γ) ∘ φ) :=
    (dSmooth_quotientAddGroup_mk Γ) 1 φ hφ
  have hconst := hdisc.isPlot_iff.mp hp (EuclideanSpace.single 0 c) 0
  have hconst' : (c : ℝ ⧸ Γ) = 0 := by simpa [φ] using hconst
  exact hc ((QuotientAddGroup.eq_zero_iff c).mp hconst')

/-- For any countable additive subgroup `Γ ≤ ℝ`, the quotient diffeology on `ℝ ⧸ Γ` is not coarse,
even when `Γ` is dense so that `dTopology = ⊤`. -/
theorem not_isCoarseDiffeology_quotient_real_of_countable {Γ : AddSubgroup ℝ}
    (hΓ : (Γ : Set ℝ).Countable) : ¬ IsCoarseDiffeology (ℝ ⧸ Γ) := fun hcoarse ↦ by
  classical
  have hne : (Γ : Set ℝ) ≠ univ := fun huniv ↦ Cardinal.not_countable_real (huniv ▸ hΓ)
  obtain ⟨c, hc⟩ := nonempty_compl.mpr hne
  let π : ℝ → ℝ ⧸ Γ := QuotientAddGroup.mk
  let s : 𝔼¹ → ℝ ⧸ Γ := fun z ↦ if z 0 ≤ 0 then 0 else π c
  have hs : IsPlot s := hcoarse.isPlot s
  obtain ⟨v, hv, h0v, -, lift, hlift, hπlift⟩ :=
    locallyLifts_iff.mp ((isSubduction_quotientAddGroup_mk Γ).locallyLifts hs) 0 (mem_univ 0)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hv 0 h0v
  let γ : ℝ → 𝔼¹ := fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ)
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  have hγ_maps : MapsTo γ (Ioo (-ε) ε) v := fun t ht ↦ by
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖γ t‖ = |t| := by
      rw [norm_smul, Real.norm_eq_abs,
        PiLp.norm_single 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) (1 : ℝ), norm_one, mul_one]
    rw [hnorm]; exact abs_lt.mpr ht
  have hlift_cont : ContinuousOn lift v := by
    have h := hlift.continuousOn hv
    rwa [IsDTopologyCompatible.dTop_eq ℝ] at h
  let f : ℝ → ℝ := lift ∘ γ
  have hf_cont : ContinuousOn f (Ioo (-ε) ε) := hlift_cont.comp hγ_cont.continuousOn hγ_maps
  have hf_neg_mem : MapsTo f (Ioc (-ε) 0) (Γ : Set ℝ) := fun t ht ↦ by
    have htv : γ t ∈ v := hγ_maps ⟨ht.1, ht.2.trans_lt hε⟩
    have hπeq : π (f t) = s (γ t) := hπlift htv
    have htz : (γ t) 0 ≤ 0 := by simpa [γ] using ht.2
    have hsz : s (γ t) = 0 := by simp [s, htz]
    exact (QuotientAddGroup.eq_zero_iff (f t)).mp (hπeq.trans hsz)
  have hf_pos_mem : MapsTo f (Ioo 0 ε) ((fun x ↦ c + x) '' (Γ : Set ℝ)) := fun t ht ↦ by
    have htv : γ t ∈ v := hγ_maps ⟨(neg_lt_zero.mpr hε).trans ht.1, ht.2⟩
    have hπeq : π (f t) = s (γ t) := hπlift htv
    have htz : ¬ (γ t) 0 ≤ 0 := by simpa [γ] using not_le_of_gt ht.1
    have hsz : s (γ t) = π c := by simp [s, htz]
    have hmem : -c + f t ∈ Γ := QuotientAddGroup.eq.mp (hπeq.trans hsz).symm
    exact ⟨-c + f t, hmem, by ring⟩
  have hf0_mem : f 0 ∈ Γ := hf_neg_mem ⟨neg_lt_zero.mpr hε, le_rfl⟩
  let t₁ : ℝ := ε / 2
  have ht₁_pos : t₁ ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
  obtain ⟨g₁, hg₁Γ, hft₁⟩ := hf_pos_mem ht₁_pos
  have hf_pos_const : EqOn f (fun _ ↦ f t₁) (Ioo 0 ε) := fun t ht ↦
    eq_on_preconnected_of_countable isPreconnected_Ioo
      (hf_cont.mono (Ioo_subset_Ioo_left (le_of_lt (neg_lt_zero.mpr hε))))
      hf_pos_mem (hΓ.image _) ht ht₁_pos
  have hcont0 : ContinuousAt f 0 :=
    hf_cont.continuousAt (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
  have htend_nhdsWithin : Filter.Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hcont0.continuousWithinAt
  have hev : f =ᶠ[𝓝[>] 0] fun _ ↦ f t₁ :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hε) hf_pos_const
  have htend_const : Filter.Tendsto f (𝓝[>] 0) (𝓝 (f t₁)) :=
    tendsto_const_nhds.congr' hev.symm
  have hfeq : f 0 = f t₁ := tendsto_nhds_unique htend_nhdsWithin htend_const
  have hc_eq : c = f 0 - g₁ := by linarith
  exact hc (hc_eq ▸ Γ.sub_mem hf0_mem hg₁Γ)

/-- The diffeological torus `T_α = ℝ ⧸ (ℤ + αℤ)` of slope `α : ℝ`, defined as the quotient of `ℝ`
by the additive subgroup generated by `1` and `α`. For irrational `α`, this is the classical
irrational torus of Souriau and Iglesias-Zemmour. -/
def DiffeologicalTorus (α : ℝ) : Type :=
  ℝ ⧸ AddSubgroup.closure ({1, α} : Set ℝ)

/-- Definitional unfolding of `DiffeologicalTorus α` as `ℝ ⧸ AddSubgroup.closure {1, α}`. -/
theorem DiffeologicalTorus_def (α : ℝ) :
    DiffeologicalTorus α = (ℝ ⧸ AddSubgroup.closure ({1, α} : Set ℝ)) := rfl

/-- Additive commutative group structure on `DiffeologicalTorus α`. -/
instance instAddCommGroupDiffeologicalTorus (α : ℝ) : AddCommGroup (DiffeologicalTorus α) :=
  inferInstanceAs (AddCommGroup (ℝ ⧸ AddSubgroup.closure ({1, α} : Set ℝ)))

/-- Quotient diffeology on `DiffeologicalTorus α`. -/
instance instDiffeologicalSpaceDiffeologicalTorus (α : ℝ) :
    DiffeologicalSpace (DiffeologicalTorus α) :=
  instDiffeologicalSpaceQuotientAddGroup (AddSubgroup.closure ({1, α} : Set ℝ))

/-- `DiffeologicalTorus α` is a diffeological additive group for every `α : ℝ`. -/
instance instIsDiffeologicalAddGroupDiffeologicalTorus (α : ℝ) :
    IsDiffeologicalAddGroup (DiffeologicalTorus α) :=
  instIsDiffeologicalAddGroupQuotient (AddSubgroup.closure ({1, α} : Set ℝ))

/-- Canonical additive group quotient projection `ℝ →+ DiffeologicalTorus α`. -/
def DiffeologicalTorus.mk (α : ℝ) : ℝ →+ DiffeologicalTorus α :=
  QuotientAddGroup.mk' (AddSubgroup.closure ({1, α} : Set ℝ))

/-- Unfolding identity for `DiffeologicalTorus.mk`. -/
theorem DiffeologicalTorus.mk_def (α : ℝ) :
    DiffeologicalTorus.mk α = QuotientAddGroup.mk' (AddSubgroup.closure ({1, α} : Set ℝ)) := rfl

/-- A real number projects to `0` in `DiffeologicalTorus α` if and only if it lies in the
additive subgroup generated by `1` and `α`. -/
@[simp, grind =] theorem DiffeologicalTorus.mk_eq_zero_iff {α x : ℝ} :
    DiffeologicalTorus.mk α x = 0 ↔ x ∈ AddSubgroup.closure ({1, α} : Set ℝ) :=
  QuotientAddGroup.eq_zero_iff x

/-- The canonical projection `DiffeologicalTorus.mk α` is surjective. -/
theorem DiffeologicalTorus.mk_surjective (α : ℝ) : Surjective (DiffeologicalTorus.mk α) :=
  QuotientAddGroup.mk_surjective

/-- Quotient topology on `DiffeologicalTorus α`. -/
instance instTopologicalSpaceDiffeologicalTorus (α : ℝ) :
    TopologicalSpace (DiffeologicalTorus α) :=
  inferInstanceAs (TopologicalSpace (ℝ ⧸ AddSubgroup.closure ({1, α} : Set ℝ)))

/-- Compatibility of the quotient topology and `D`-topology on `DiffeologicalTorus α`. -/
instance instIsDTopologyCompatibleDiffeologicalTorus (α : ℝ) :
    IsDTopologyCompatible (DiffeologicalTorus α) :=
  instIsDTopologyCompatibleQuotientAddGroup (AddSubgroup.closure ({1, α} : Set ℝ))

/-- The canonical projection `DiffeologicalTorus.mk α : ℝ → DiffeologicalTorus α` is a
subduction. -/
theorem isSubduction_diffeologicalTorus_mk (α : ℝ) :
    IsSubduction (DiffeologicalTorus.mk α) :=
  isSubduction_quotientAddGroup_mk (AddSubgroup.closure ({1, α} : Set ℝ))

/-- The canonical projection `DiffeologicalTorus.mk α : ℝ → DiffeologicalTorus α` is smooth. -/
@[fun_prop] theorem dSmooth_diffeologicalTorus_mk (α : ℝ) :
    DSmooth (DiffeologicalTorus.mk α) :=
  (isSubduction_diffeologicalTorus_mk α).dSmooth

private lemma countable_closure_pair_one (α : ℝ) :
    (AddSubgroup.closure ({1, α} : Set ℝ) : Set ℝ).Countable := by
  let H : AddSubgroup ℝ :=
    { carrier := range fun p : ℤ × ℤ ↦ (p.1 : ℝ) + (p.2 : ℝ) * α
      add_mem' := by
        rintro _ _ ⟨⟨m₁, n₁⟩, rfl⟩ ⟨⟨m₂, n₂⟩, rfl⟩
        exact ⟨(m₁ + m₂, n₁ + n₂), by push_cast; ring⟩
      zero_mem' := ⟨(0, 0), by simp⟩
      neg_mem' := by
        rintro _ ⟨⟨m, n⟩, rfl⟩
        exact ⟨(-m, -n), by push_cast; ring⟩ }
  have hle : AddSubgroup.closure ({1, α} : Set ℝ) ≤ H := by
    rw [AddSubgroup.closure_le, pair_subset_iff]
    exact ⟨⟨(1, 0), by simp⟩, ⟨(0, 1), by simp⟩⟩
  exact (countable_range _).mono hle

/-- Every diffeological torus `DiffeologicalTorus α` (`α : ℝ`) is nontrivial. -/
instance instNontrivialDiffeologicalTorus (α : ℝ) : Nontrivial (DiffeologicalTorus α) :=
  nontrivial_quotient_real_of_countable (countable_closure_pair_one α)

/-- For every `α : ℝ`, the diffeology on `DiffeologicalTorus α` is not discrete. -/
theorem not_isDiscreteDiffeology_diffeologicalTorus (α : ℝ) :
    ¬ IsDiscreteDiffeology (DiffeologicalTorus α) :=
  not_isDiscreteDiffeology_quotient_real_of_countable (countable_closure_pair_one α)

/-- For every `α : ℝ`, the diffeology on `DiffeologicalTorus α` is not coarse. -/
theorem not_isCoarseDiffeology_diffeologicalTorus (α : ℝ) :
    ¬ IsCoarseDiffeology (DiffeologicalTorus α) :=
  not_isCoarseDiffeology_quotient_real_of_countable (countable_closure_pair_one α)

/-- The `D`-topology of `DiffeologicalTorus α` is indiscrete (`⊤`) if and only if `α` is
irrational. -/
theorem dTopology_diffeologicalTorus_eq_top_iff (α : ℝ) :
    (dTopology : TopologicalSpace (DiffeologicalTorus α)) = ⊤ ↔ Irrational α := by
  change (dTopology : TopologicalSpace (ℝ ⧸ AddSubgroup.closure ({1, α} : Set ℝ))) = ⊤ ↔
    Irrational α
  rw [dTopology_quotient_real_eq_top_iff, pair_comm, dense_addSubgroupClosure_pair_iff, div_one]

/-- Helper asserting that a real function composed with the first-coordinate ray cannot jump at
`0` if it is continuous on `𝔼¹`. -/
private lemma not_continuous_of_ray_jump {g : 𝔼¹ → ℝ} {a b : ℝ} (hcont : Continuous g)
    (hneg : ∀ t < (0 : ℝ), g (t • EuclideanSpace.single 0 (1 : ℝ)) = a)
    (hzero : g 0 = b) (hne : a ≠ b) : False := by
  let γ : ℝ → 𝔼¹ := fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ)
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  have hg_cont : Continuous (g ∘ γ) := hcont.comp hγ_cont
  have hg_neg : EqOn (g ∘ γ) (fun _ ↦ a) (Iio 0) := fun t ht ↦ hneg t (mem_Iio.mp ht)
  have hg0 : (g ∘ γ) 0 = b := by simpa [γ] using hzero
  have htend_b : Filter.Tendsto (g ∘ γ) (𝓝[<] 0) (𝓝 b) :=
    hg0 ▸ hg_cont.continuousAt.continuousWithinAt
  have htend_a : Filter.Tendsto (g ∘ γ) (𝓝[<] 0) (𝓝 a) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hg_neg).symm
  exact hne (tendsto_nhds_unique htend_a htend_b)

/-- Non-vacuity and separation witness on `ℝ`: the diffeology induced by `abs : ℝ → ℝ` has smooth
negation (`DSmoothNeg`) but fails to have smooth addition (`¬ DSmoothAdd`), hence is not a
diffeological additive group. -/
theorem exists_diffeology_not_dSmoothAdd_real :
    ∃ d : DiffeologicalSpace ℝ, @DSmoothNeg ℝ d _ ∧ ¬ @DSmoothAdd ℝ d _ := by
  refine ⟨inducedDiffeology (abs : ℝ → ℝ), ?_, ?_⟩
  · refine @DSmoothNeg.mk ℝ (inducedDiffeology (abs : ℝ → ℝ)) _ fun n p hp ↦ ?_
    rw [isPlot_inducedDiffeology_iff] at hp ⊢
    exact (funext fun z ↦ abs_neg (p z) : ((abs : ℝ → ℝ) ∘ Neg.neg ∘ p) = abs ∘ p) ▸ hp
  · intro hadd
    classical
    let p₁ : 𝔼¹ → ℝ := fun z ↦ if 0 ≤ z 0 then 1 else -1
    let p₂ : 𝔼¹ → ℝ := fun _ ↦ 1
    have hp₁ : @IsPlot ℝ (inducedDiffeology (abs : ℝ → ℝ)) 1 p₁ := by
      rw [isPlot_inducedDiffeology_iff]
      have habs : (abs : ℝ → ℝ) ∘ p₁ = fun _ ↦ 1 := by
        ext z; by_cases hz : 0 ≤ z 0 <;> simp [p₁, hz]
      exact habs ▸ isPlot_const
    have hp₂ : @IsPlot ℝ (inducedDiffeology (abs : ℝ → ℝ)) 1 p₂ :=
      @isPlot_const ℝ (inducedDiffeology (abs : ℝ → ℝ)) 1 1
    have hpair : @IsPlot (ℝ × ℝ)
        (@instDiffeologicalSpaceProd ℝ ℝ
          (inducedDiffeology (abs : ℝ → ℝ)) (inducedDiffeology (abs : ℝ → ℝ)))
        1 (fun z ↦ (p₁ z, p₂ z)) :=
      (@isPlot_prod_iff ℝ ℝ
        (inducedDiffeology (abs : ℝ → ℝ)) (inducedDiffeology (abs : ℝ → ℝ)) 1 _).mpr ⟨hp₁, hp₂⟩
    have hsum : @IsPlot ℝ (inducedDiffeology (abs : ℝ → ℝ)) 1 (fun z ↦ p₁ z + p₂ z) :=
      @DSmoothAdd.dSmooth_add ℝ (inducedDiffeology (abs : ℝ → ℝ)) _ hadd 1 _ hpair
    have hcont : Continuous ((abs : ℝ → ℝ) ∘ fun z : 𝔼¹ ↦ p₁ z + p₂ z) :=
      ((isPlot_inducedDiffeology_iff (abs : ℝ → ℝ)).mp hsum).contDiff.continuous
    refine not_continuous_of_ray_jump (a := 0) (b := 2) hcont
      (fun t ht ↦ by simp [p₁, p₂, not_le_of_gt ht]) (by norm_num [p₁, p₂]) (by norm_num)

/-- Non-vacuity witness on `ℝ`: the diffeology induced by `x ↦ |x + 1|` fails to have smooth
negation (`¬ DSmoothNeg`). -/
theorem exists_diffeology_not_dSmoothNeg_real :
    ∃ d : DiffeologicalSpace ℝ, ¬ @DSmoothNeg ℝ d _ := by
  let φ : ℝ → ℝ := fun x ↦ |x + 1|
  refine ⟨inducedDiffeology φ, fun hneg ↦ ?_⟩
  classical
  let p : 𝔼¹ → ℝ := fun z ↦ if 0 ≤ z 0 then 0 else -2
  have hp : @IsPlot ℝ (inducedDiffeology φ) 1 p := by
    rw [isPlot_inducedDiffeology_iff]
    have hφp : φ ∘ p = fun _ ↦ 1 := by
      ext z; by_cases hz : 0 ≤ z 0 <;> norm_num [φ, p, hz]
    exact hφp ▸ isPlot_const
  have hneg_plot : @IsPlot ℝ (inducedDiffeology φ) 1 (Neg.neg ∘ p) :=
    @DSmoothNeg.dSmooth_neg ℝ (inducedDiffeology φ) _ hneg 1 p hp
  have hcont : Continuous (φ ∘ Neg.neg ∘ p) :=
    ((isPlot_inducedDiffeology_iff φ).mp hneg_plot).contDiff.continuous
  refine not_continuous_of_ray_jump (a := 3) (b := 1) hcont
    (fun t ht ↦ by norm_num [φ, p, not_le_of_gt ht]) (by norm_num [φ, p]) (by norm_num)

end Diffeology
