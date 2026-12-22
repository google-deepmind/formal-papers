module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Lie.Abelian
public import PaperLib.Algebra.Lie.BlockLieAlgebra
public import PaperLib.Algebra.Lie.QuasiDerivation

import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Block Lie Algebras $\mathcal{B}_R(q)$

This module defines the concrete family of infinite-dimensional $\mathbb{Z}^2$-graded Block Lie
algebras $\mathcal{B}_R(q)$ over an arbitrary commutative ring $R$ with parameter $q \in R$ (Block,
*Trans. Amer. Math. Soc.* 89 (1958), 421–449; Xu, *J. Algebra* 224 (2000), 23–58), factoring the
bracket, Jacobi identity, center, $\mathrm{Ann}^Q$, and derived-bracket results onto the canonical
`LieAlgebra.BlockLie` development in `PaperLib.Algebra.Lie.BlockLieAlgebra`:

1. **Carrier, basis, and Lie algebra structure (`LieAlgebra.Block`, `LieAlgebra.Block.basisL`,
   `LieAlgebra.Block.basis`, `LieAlgebra.Block.lie_basisL`)**:
   Realized as finitely supported $R$-linear combinations on $\mathbb{Z} \times \mathbb{Z}$ with
   basis $\{L_{m,i} \mid (m, i) \in \mathbb{Z}^2\}$ and Lie bracket delegated to
   `LieAlgebra.BlockLie.blockBracket (LieAlgebra.BlockLie.blockG q) (LieAlgebra.BlockLie.blockF R)`
   satisfying
   $$[L_{m,i}, L_{n,j}] = \big(n(i+q) - m(j+q)\big) L_{m+n, i+j},$$
   together with coordinate extraction (`coord`), linear and bilinear universal properties
   (`mkLinear`, `mkBilin`, `ext_basisL`, `ext_basisL₂`), non-abelianness over any nontrivial
   commutative ring (`exists_lie_ne_zero`), the involution Lie isomorphism
   $\mathcal{B}_R(q) \simeq_{\mathrm{Lie}} \mathcal{B}_R(-q)$ (`blockNegLieEquiv`, sending
   $L_{m,i} \mapsto L_{-m,-i}$), centrality of $L_{0, -q_0}$ for $q_0 \in \mathbb{Z}$
   (`ad_basisL_zero_neg_eq_zero`), and vanishing of the $(0, -n_0)$-coordinate of every bracket
   whenever $2q = n_0 \in \mathbb{Z}$ (`coord_lie_zero_neg_two_eq_zero`).
2. **Equivalence with `LieAlgebra.BlockLie.BAlg`, center, $\mathrm{Ann}^Q$, and derived subalgebra
   over characteristic-zero fields**:
   Over any field $F$, `LieAlgebra.Block.toBAlgEquiv` identifies $\mathcal{B}_F(q)$ with
   `LieAlgebra.BlockLie.BAlg F q`. Over a characteristic-zero field $K$, the center
   $Z(\mathcal{B}_K(q))$ equals $\langle L_{0, -q} \rangle$ when $q \in \mathbb{Z}$
   (`center_eq_span_of_int`) and vanishes when $q \notin \mathbb{Z}$ (`center_eq_bot_of_not_int`),
   forcing $\mathrm{Ann}^Q(\mathcal{B}_K(q)) = \bot$ (`annQ_eq_bot_of_not_int`), and every basis
   vector $L_{m,i}$ with $(m, i + 2q) \neq (0, 0)$ is a single Lie bracket
   (`exists_lie_eq_basisL_of_ne`), transferred from `LieAlgebra.BlockLie.BAlg`.

All declarations in this module rely only on standard Lean axioms.

## References

* Ivan Kaygorodov, Abror Khudoyberdiyev, Zarina Shermatova, *Quasi-derivations of Block Lie
  algebras $\mathcal{B}(q)$*, arXiv:2610.12481 (2026) (source licensed under CC0 1.0).
-/

public section

namespace LieAlgebra

/-- The Block Lie algebra $\mathcal{B}_R(q)$ over a commutative ring `R` at parameter `q : R`,
realized as finitely supported formal `R`-linear combinations on $\mathbb{Z} \times \mathbb{Z}$. -/
@[ext]
structure Block (R : Type*) [CommRing R] (q : R) where
  /-- Underlying finitely supported coordinate function `(m, i) ↦ toFinsupp (m, i)`. -/
  toFinsupp : (ℤ × ℤ) →₀ R

namespace Block

section Ring

variable {R : Type*} [CommRing R] {q : R}

noncomputable instance instZero : Zero (Block R q) := ⟨⟨0⟩⟩

noncomputable instance instAdd : Add (Block R q) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩

noncomputable instance instNeg : Neg (Block R q) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩

noncomputable instance instSub : Sub (Block R q) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩

noncomputable instance instNSMul : SMul ℕ (Block R q) := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

noncomputable instance instZSMul : SMul ℤ (Block R q) := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

noncomputable instance instSMul : SMul R (Block R q) := ⟨fun r x ↦ ⟨r • x.toFinsupp⟩⟩

noncomputable instance instInhabited : Inhabited (Block R q) := ⟨0⟩

@[simp] theorem toFinsupp_zero : (0 : Block R q).toFinsupp = 0 := by rfl

@[simp] theorem toFinsupp_add (x y : Block R q) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := by rfl

@[simp] theorem toFinsupp_neg (x : Block R q) : (-x).toFinsupp = -x.toFinsupp := by rfl

@[simp] theorem toFinsupp_sub (x y : Block R q) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by rfl

@[simp] theorem toFinsupp_nsmul (n : ℕ) (x : Block R q) :
    (n • x).toFinsupp = n • x.toFinsupp := by rfl

@[simp] theorem toFinsupp_zsmul (n : ℤ) (x : Block R q) :
    (n • x).toFinsupp = n • x.toFinsupp := by rfl

@[simp] theorem toFinsupp_smul (r : R) (x : Block R q) :
    (r • x).toFinsupp = r • x.toFinsupp := by rfl

/-- Construct an element of `Block R q` from a finitely supported function on `ℤ × ℤ`. -/
@[expose]
def ofFinsupp (f : (ℤ × ℤ) →₀ R) : Block R q := ⟨f⟩

@[simp] theorem toFinsupp_ofFinsupp (f : (ℤ × ℤ) →₀ R) :
    (ofFinsupp f : Block R q).toFinsupp = f := by rfl

@[simp] theorem ofFinsupp_toFinsupp (x : Block R q) : ofFinsupp x.toFinsupp = x := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (Block R q) where
  add_assoc x y z := Block.ext (add_assoc x.toFinsupp y.toFinsupp z.toFinsupp)
  zero_add x := Block.ext (zero_add x.toFinsupp)
  add_zero x := Block.ext (add_zero x.toFinsupp)
  nsmul := (· • ·)
  nsmul_zero x := Block.ext (zero_nsmul x.toFinsupp)
  nsmul_succ n x := Block.ext (succ_nsmul x.toFinsupp n)
  neg_add_cancel x := Block.ext (neg_add_cancel x.toFinsupp)
  sub_eq_add_neg x y := Block.ext (sub_eq_add_neg x.toFinsupp y.toFinsupp)
  zsmul := (· • ·)
  zsmul_zero' x := Block.ext (zero_zsmul x.toFinsupp)
  zsmul_succ' n x := Block.ext (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := Block.ext (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  add_comm x y := Block.ext (add_comm x.toFinsupp y.toFinsupp)

noncomputable instance instModule : Module R (Block R q) where
  one_smul x := Block.ext (one_smul R x.toFinsupp)
  mul_smul r s x := Block.ext (mul_smul r s x.toFinsupp)
  smul_zero r := Block.ext (smul_zero r)
  smul_add r x y := Block.ext (smul_add r x.toFinsupp y.toFinsupp)
  add_smul r s x := Block.ext (add_smul r s x.toFinsupp)
  zero_smul x := Block.ext (zero_smul R x.toFinsupp)

noncomputable instance instNontrivial [Nontrivial R] : Nontrivial (Block R q) := by
  refine ⟨⟨Finsupp.single (0, 0) 1⟩, 0, fun h ↦ ?_⟩
  have hc := congr_arg (fun x : Block R q ↦ x.toFinsupp (0, 0)) h
  simp at hc

variable (R q) in
/-- Linear equivalence between `Block R q` and `(ℤ × ℤ) →₀ R`. -/
noncomputable def toFinsuppLinearEquiv : Block R q ≃ₗ[R] ((ℤ × ℤ) →₀ R) where
  toFun := Block.toFinsupp
  invFun f := ⟨f⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv _ := by rfl
  right_inv _ := by rfl

@[simp] theorem toFinsuppLinearEquiv_apply (x : Block R q) :
    toFinsuppLinearEquiv R q x = x.toFinsupp := by rfl

@[simp] theorem toFinsuppLinearEquiv_symm_apply (f : (ℤ × ℤ) →₀ R) :
    (toFinsuppLinearEquiv R q).symm f = ⟨f⟩ := by rfl

variable (R q) in
/-- Standard basis element $L_{m,i} \in \mathcal{B}_R(q)$ for `m, i : ℤ`. -/
noncomputable def basisL (m i : ℤ) : Block R q := ⟨Finsupp.single (m, i) 1⟩

variable (R q) in
/-- Standard `ℤ × ℤ`-indexed `R`-module basis of `Block R q`. -/
noncomputable def basis : Module.Basis (ℤ × ℤ) R (Block R q) :=
  Finsupp.basisSingleOne.map (toFinsuppLinearEquiv R q).symm

@[simp] theorem basis_apply (p : ℤ × ℤ) : basis R q p = basisL R q p.1 p.2 := by
  simp [basis, basisL]

noncomputable instance instModuleFree : Module.Free R (Block R q) :=
  Module.Free.of_basis (basis R q)

/-- Coordinate of `x : Block R q` at the basis element $L_{m,i}$. -/
def coord (x : Block R q) (m i : ℤ) : R := x.toFinsupp (m, i)

/-- Definitional unfolding of `coord`. -/
theorem coord_def (x : Block R q) (m i : ℤ) : coord x m i = x.toFinsupp (m, i) := by rfl

@[simp] theorem coord_zero (m i : ℤ) : coord (0 : Block R q) m i = 0 := by rfl

@[simp] theorem coord_add (x y : Block R q) (m i : ℤ) :
    coord (x + y) m i = coord x m i + coord y m i := by rfl

@[simp] theorem coord_sub (x y : Block R q) (m i : ℤ) :
    coord (x - y) m i = coord x m i - coord y m i := by rfl

@[simp] theorem coord_neg (x : Block R q) (m i : ℤ) : coord (-x) m i = -coord x m i := by rfl

@[simp] theorem coord_smul (r : R) (x : Block R q) (m i : ℤ) :
    coord (r • x) m i = r * coord x m i := by rfl

/-- Coordinate of `basisL R q m i` at `(d, k)`. -/
@[simp] theorem coord_basisL (m i d k : ℤ) :
    coord (basisL R q m i) d k = if m = d ∧ i = k then 1 else 0 := by
  change Finsupp.single (m, i) (1 : R) (d, k) = if m = d ∧ i = k then 1 else 0
  by_cases h : m = d ∧ i = k
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hne : (d, k) ≠ (m, i) := fun heq ↦ h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
    simp [h, Finsupp.single_eq_of_ne hne]

theorem basisL_ne_zero [Nontrivial R] (m i : ℤ) : basisL R q m i ≠ 0 := by
  intro h
  have hc := congr_arg (fun x ↦ coord x m i) h
  simp at hc

/-- Coordinate-level extensionality on `Block R q`. -/
theorem ext_coord {x y : Block R q} (h : ∀ m i : ℤ, coord x m i = coord y m i) : x = y := by
  ext ⟨m, i⟩
  exact h m i

/-- Representation of `x : Block R q` in the standard basis `basis R q` agrees with `coord`. -/
theorem basis_repr_apply (x : Block R q) (p : ℤ × ℤ) : (basis R q).repr x p = coord x p.1 p.2 := by
  simp [basis, coord]

variable (R q) in
/-- Coordinate extraction `(m, i)` bundled as an `R`-linear form on `Block R q`. -/
noncomputable def coordLinearMap (m i : ℤ) : Block R q →ₗ[R] R where
  toFun x := coord x m i
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp] theorem coordLinearMap_apply (m i : ℤ) (x : Block R q) :
    coordLinearMap R q m i x = coord x m i := by rfl

variable (R q) in
/-- Construct an `R`-linear map out of `Block R q` from its values on `basisL R q m i`. -/
noncomputable def mkLinear {M : Type*} [AddCommGroup M] [Module R M] (F : ℤ → ℤ → M) :
    Block R q →ₗ[R] M :=
  (Finsupp.lsum R fun p : ℤ × ℤ ↦ LinearMap.toSpanSingleton R M (F p.1 p.2)) ∘ₗ
    (toFinsuppLinearEquiv R q).toLinearMap

@[simp] theorem mkLinear_basisL {M : Type*} [AddCommGroup M] [Module R M] (F : ℤ → ℤ → M)
    (m i : ℤ) : mkLinear R q F (basisL R q m i) = F m i := by
  unfold mkLinear basisL
  simp

/-- Any element `x : Block R q` decomposes as a finite sum over `x.toFinsupp.support`. -/
theorem eq_sum_support_coord (x : Block R q) :
    x = ∑ p ∈ x.toFinsupp.support, coord x p.1 p.2 • basisL R q p.1 p.2 := by
  apply Block.ext
  have h := Finsupp.sum_single x.toFinsupp
  unfold Finsupp.sum at h
  conv_lhs => rw [← h]
  have hmap : ∀ s : Finset (ℤ × ℤ),
      (∑ p ∈ s, coord x p.1 p.2 • basisL R q p.1 p.2).toFinsupp =
        ∑ p ∈ s, Finsupp.single p (x.toFinsupp p) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons p s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, toFinsupp_add, ih, toFinsupp_smul]
      congr 1; unfold coord basisL; ext q'; simp [Finsupp.single_apply]
  exact (hmap x.toFinsupp.support).symm

/-- Any `R`-linear expression vanishing on all `basisL R q m i` vanishes on all of `Block R q`. -/
theorem eq_zero_of_linear_on_basisL {M : Type*} [AddCommGroup M] [Module R M]
    (f : Block R q → M) (h0 : f 0 = 0)
    (hadd : ∀ x y : Block R q, f (x + y) = f x + f y)
    (hsmul : ∀ (r : R) (x : Block R q), f (r • x) = r • f x)
    (hb : ∀ m i : ℤ, f (basisL R q m i) = 0) (x : Block R q) : f x = 0 := by
  rw [eq_sum_support_coord x]
  generalize x.toFinsupp.support = s
  induction s using Finset.cons_induction with
  | empty => simpa using h0
  | cons p s _ ih => rw [Finset.sum_cons, hadd, hsmul, hb p.1 p.2, smul_zero, zero_add, ih]

/-- Two `R`-linear maps out of `Block R q` agree if they agree on every `basisL R q m i`. -/
theorem ext_basisL {M : Type*} [AddCommGroup M] [Module R M]
    {f g : Block R q →ₗ[R] M}
    (h : ∀ m i : ℤ, f (basisL R q m i) = g (basisL R q m i)) : f = g := by
  ext x
  exact sub_eq_zero.mp (eq_zero_of_linear_on_basisL (fun z ↦ f z - g z) (by simp)
    (fun a b ↦ by simp [add_sub_add_comm]) (fun r a ↦ by simp [smul_sub])
    (fun m i ↦ sub_eq_zero.mpr (h m i)) x)

/-- Two `R`-bilinear maps on `Block R q` agree if they agree on all basis pairs. -/
theorem ext_basisL₂ {M : Type*} [AddCommGroup M] [Module R M]
    {B₁ B₂ : Block R q →ₗ[R] Block R q →ₗ[R] M}
    (h : ∀ m i n j : ℤ, B₁ (basisL R q m i) (basisL R q n j) =
      B₂ (basisL R q m i) (basisL R q n j)) : B₁ = B₂ :=
  ext_basisL fun m i ↦ ext_basisL fun n j ↦ h m i n j

/-- Any `R`-bilinear expression vanishing on all basis pairs vanishes on all of `Block R q`. -/
theorem eq_of_bilinear_on_basisL {M : Type*} [AddCommGroup M] [Module R M]
    (B : Block R q → Block R q → M)
    (h0L : ∀ y, B 0 y = 0) (h0R : ∀ x, B x 0 = 0)
    (haddL : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (haddR : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmulL : ∀ (r : R) x y, B (r • x) y = r • B x y)
    (hsmulR : ∀ (r : R) x y, B x (r • y) = r • B x y)
    (hb : ∀ m i n j : ℤ, B (basisL R q m i) (basisL R q n j) = 0)
    (x y : Block R q) : B x y = 0 :=
  eq_zero_of_linear_on_basisL (fun u ↦ B u y) (h0L y) (fun a b ↦ haddL a b y)
    (fun r a ↦ hsmulL r a y)
    (fun m i ↦ eq_zero_of_linear_on_basisL (fun v ↦ B (basisL R q m i) v)
      (h0R _) (haddR _) (fun r a ↦ hsmulR r _ a) (hb m i) y) x

variable (R q) in
/-- Construct an `R`-bilinear map on `Block R q` from its values on `(basisL m i, basisL n j)`. -/
noncomputable def mkBilin {M : Type*} [AddCommGroup M] [Module R M]
    (G : ℤ → ℤ → ℤ → ℤ → M) : Block R q →ₗ[R] Block R q →ₗ[R] M :=
  mkLinear R q fun m i ↦ mkLinear R q fun n j ↦ G m i n j

@[simp] theorem mkBilin_basisL {M : Type*} [AddCommGroup M] [Module R M]
    (G : ℤ → ℤ → ℤ → ℤ → M) (m i n j : ℤ) :
    mkBilin R q G (basisL R q m i) (basisL R q n j) = G m i n j := by
  unfold mkBilin; simp

variable (R q) in
/-- Structure constant $n(i+q) - m(j+q)$ of the Block Lie algebra $\mathcal{B}_R(q)$. -/
def blockStructConst (m i n j : ℤ) : R :=
  (n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)

/-- Definitional unfolding of `blockStructConst`. -/
theorem blockStructConst_def (m i n j : ℤ) :
    blockStructConst R q m i n j = (n : R) * ((i : R) + q) - (m : R) * ((j : R) + q) := by rfl

@[simp] theorem blockStructConst_self (m i : ℤ) : blockStructConst R q m i m i = 0 := by
  unfold blockStructConst; ring

theorem blockStructConst_swap (m i n j : ℤ) :
    blockStructConst R q n j m i = -blockStructConst R q m i n j := by
  unfold blockStructConst; ring

private noncomputable def toAlgLinearMap : Block R q →ₗ[R] AddMonoidAlgebra R (ℤ × ℤ) where
  toFun x := AddMonoidAlgebra.ofCoeff x.toFinsupp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def ofAlgLinearMap : AddMonoidAlgebra R (ℤ × ℤ) →ₗ[R] Block R q where
  toFun a := ⟨a.coeff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (R q) in
/-- Bilinear Lie bracket map on `Block R q`, delegated to `LieAlgebra.BlockLie.blockBracket`. -/
noncomputable def blockBracket : Block R q →ₗ[R] Block R q →ₗ[R] Block R q :=
  { toFun := fun x ↦ ofAlgLinearMap.comp
      ((BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) (toAlgLinearMap x)).comp
        toAlgLinearMap)
    map_add' := fun x y ↦ by
      ext z; simp [toAlgLinearMap, ofAlgLinearMap, map_add]
    map_smul' := fun r x ↦ by
      ext z; simp [toAlgLinearMap, ofAlgLinearMap, map_smul] }

noncomputable instance instBracket : Bracket (Block R q) (Block R q) where
  bracket x y := blockBracket R q x y

/-- Defining Lie bracket formula on the standard basis of the Block Lie algebra $\mathcal{B}_R(q)$:
`⁅L_{m,i}, L_{n,j}⁆ = (n(i+q) - m(j+q)) • L_{m+n, i+j}`. -/
@[simp] theorem lie_basisL (m i n j : ℤ) :
    ⁅basisL R q m i, basisL R q n j⁆ =
      ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) • basisL R q (m + n) (i + j) := by
  apply Block.ext
  have hs : ∀ p : ℤ × ℤ, AddMonoidAlgebra.ofCoeff (Finsupp.single p (1 : R)) =
      AddMonoidAlgebra.single p 1 := fun _ ↦ rfl
  change (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R)
    (AddMonoidAlgebra.ofCoeff (Finsupp.single (m, i) (1 : R)))
    (AddMonoidAlgebra.ofCoeff (Finsupp.single (n, j) (1 : R)))).coeff = _
  rw [hs, hs, BlockLie.blockBracket_single_single, BlockLie.blockF_add_blockG_sub]
  simp [basisL, AddMonoidAlgebra.smul_single]

private theorem toFinsupp_lie (x y : Block R q) :
    (⁅x, y⁆).toFinsupp = (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R)
      (AddMonoidAlgebra.ofCoeff x.toFinsupp) (AddMonoidAlgebra.ofCoeff y.toFinsupp)).coeff := by
  change (blockBracket R q x y).toFinsupp = _
  unfold blockBracket toAlgLinearMap ofAlgLinearMap
  rfl

noncomputable instance instLieRing : LieRing (Block R q) where
  add_lie x y z := by
    change blockBracket R q (x + y) z = blockBracket R q x z + blockBracket R q y z
    rw [map_add, LinearMap.add_apply]
  lie_add x y z := map_add (blockBracket R q x) y z
  lie_self x := by
    apply Block.ext
    exact congrArg AddMonoidAlgebra.coeff
      (BlockLie.blockBracket_self (BlockLie.blockG q) (BlockLie.blockF_self R)
        (AddMonoidAlgebra.ofCoeff x.toFinsupp))
  leibniz_lie x y z := by
    apply Block.ext
    let ax := AddMonoidAlgebra.ofCoeff x.toFinsupp
    let ay := AddMonoidAlgebra.ofCoeff y.toFinsupp
    let az := AddMonoidAlgebra.ofCoeff z.toFinsupp
    have hj := BlockLie.blockBracket_jacobi_blockG_blockF q ax ay az
    rw [BlockLie.blockBracket_skew (BlockLie.blockG q) (BlockLie.blockF_self R) az ax,
      map_neg,
      BlockLie.blockBracket_skew (BlockLie.blockG q) (BlockLie.blockF_self R) az
        (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ax ay)] at hj
    have hzx : (⁅⁅x, y⁆, z⁆).toFinsupp =
        (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R)
          (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ax ay) az).coeff := by
      rw [toFinsupp_lie, toFinsupp_lie]
    have h1 : (⁅x, ⁅y, z⁆⁆).toFinsupp =
        (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ax
          (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ay az)).coeff := by
      rw [toFinsupp_lie, toFinsupp_lie]
    have h2 : (⁅y, ⁅x, z⁆⁆).toFinsupp =
        (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ay
          (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ax az)).coeff := by
      rw [toFinsupp_lie, toFinsupp_lie]
    have hj' := congrArg AddMonoidAlgebra.coeff hj
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
      AddMonoidAlgebra.coeff_zero] at hj'
    rw [← sub_eq_zero, toFinsupp_add, h1, hzx, h2]
    calc (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ax
            (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ay az)).coeff -
          ((BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R)
            (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ax ay) az).coeff +
          (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ay
            (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ax az)).coeff)
        = (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ax
            (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ay az)).coeff +
          -(BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ay
            (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ax az)).coeff +
          -(BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R)
            (BlockLie.blockBracket (BlockLie.blockG q) (BlockLie.blockF R) ax ay) az).coeff := by
            abel
      _ = 0 := hj'

noncomputable instance instLieAlgebra : LieAlgebra R (Block R q) where
  lie_smul r x y := map_smul (blockBracket R q x) r y

/-- Coordinate of a bracket `⁅x, L_{n,j}⁆` at `(d, k)`. -/
theorem coord_lie_basisL_right (x : Block R q) (n j d k : ℤ) :
    coord ⁅x, basisL R q n j⁆ d k =
      ((n : R) * (((k - j : ℤ) : R) + q) - ((d - n : ℤ) : R) * ((j : R) + q)) *
        coord x (d - n) (k - j) := by
  refine sub_eq_zero.mp ?_
  refine eq_zero_of_linear_on_basisL
    (fun u ↦ coord ⁅u, basisL R q n j⁆ d k -
      ((n : R) * (((k - j : ℤ) : R) + q) - ((d - n : ℤ) : R) * ((j : R) + q)) *
        coord u (d - n) (k - j))
    (by simp) (fun a b ↦ by simp only [add_lie, coord_add, mul_add]; ring)
    (fun r a ↦ by simp only [smul_lie, coord_smul, smul_eq_mul]; ring) (fun m i ↦ ?_) x
  rw [lie_basisL, coord_smul, coord_basisL, coord_basisL]
  by_cases h : m + n = d ∧ i + j = k
  · have hm : m = d - n := by omega
    have hi : i = k - j := by omega
    subst hm hi; simp only [h, and_self, ↓reduceIte, mul_one]; push_cast; ring
  · have h' : ¬(m = d - n ∧ i = k - j) := by omega
    simp only [h, h', ↓reduceIte, mul_zero, sub_self]

/-- Coordinate of a bracket `⁅L_{m,i}, y⁆` at `(d, k)`. -/
theorem coord_lie_basisL_left (m i : ℤ) (y : Block R q) (d k : ℤ) :
    coord ⁅basisL R q m i, y⁆ d k =
      (((d - m : ℤ) : R) * ((i : R) + q) - (m : R) * (((k - i : ℤ) : R) + q)) *
        coord y (d - m) (k - i) := by
  refine sub_eq_zero.mp ?_
  refine eq_zero_of_linear_on_basisL
    (fun v ↦ coord ⁅basisL R q m i, v⁆ d k -
      (((d - m : ℤ) : R) * ((i : R) + q) - (m : R) * (((k - i : ℤ) : R) + q)) *
        coord v (d - m) (k - i))
    (by simp) (fun a b ↦ by simp only [lie_add, coord_add, mul_add]; ring)
    (fun r a ↦ by simp only [lie_smul, coord_smul, smul_eq_mul]; ring) (fun n j ↦ ?_) y
  rw [lie_basisL, coord_smul, coord_basisL, coord_basisL]
  by_cases h : m + n = d ∧ i + j = k
  · have hn : n = d - m := by omega
    have hj : j = k - i := by omega
    subst hn hj; simp only [h, and_self, ↓reduceIte, mul_one]; push_cast; ring
  · have h' : ¬(n = d - m ∧ j = k - i) := by omega
    simp only [h, h', ↓reduceIte, mul_zero, sub_self]

variable (R q) in
/-- Involution Lie algebra isomorphism $\mathcal{B}_R(q) \simeq_{\mathrm{Lie}} \mathcal{B}_R(-q)$
given on the basis by $L_{m,i} \mapsto L_{-m,-i}$. -/
noncomputable def blockNegLieEquiv : Block R q ≃ₗ⁅R⁆ Block R (-q) :=
  let f : Block R q →ₗ[R] Block R (-q) := mkLinear R q fun m i ↦ basisL R (-q) (-m) (-i)
  let g : Block R (-q) →ₗ[R] Block R q := mkLinear R (-q) fun m i ↦ basisL R q (-m) (-i)
  { toLinearMap := f
    invFun := g
    left_inv := fun x ↦ by
      have hg : g.comp f = LinearMap.id := ext_basisL fun m i ↦ by simp [f, g]
      exact LinearMap.congr_fun hg x
    right_inv := fun y ↦ by
      have hf : f.comp g = LinearMap.id := ext_basisL fun m i ↦ by simp [f, g]
      exact LinearMap.congr_fun hf y
    map_lie' := fun {x y} ↦ sub_eq_zero.mp <|
      eq_of_bilinear_on_basisL (fun u v ↦ f ⁅u, v⁆ - ⁅f u, f v⁆)
        (fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun a b _ ↦ by simp only [add_lie, map_add]; abel)
        (fun _ a b ↦ by simp only [lie_add, map_add]; abel)
        (fun r a _ ↦ by simp only [smul_lie, map_smul, smul_sub])
        (fun r _ a ↦ by simp only [lie_smul, map_smul, smul_sub])
        (fun m i n j ↦ by
          simp only [f, lie_basisL, map_smul, mkLinear_basisL, neg_add_rev,
            add_comm (-n) (-m), add_comm (-j) (-i), ← sub_smul]
          have hc : ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) -
              (((-n : ℤ) : R) * (((-i : ℤ) : R) + -q) -
                ((-m : ℤ) : R) * (((-j : ℤ) : R) + -q)) = 0 := by push_cast; ring
          rw [hc, zero_smul])
        x y }

@[simp] theorem blockNegLieEquiv_basisL (m i : ℤ) :
    blockNegLieEquiv R q (basisL R q m i) = basisL R (-q) (-m) (-i) := by
  unfold blockNegLieEquiv
  exact mkLinear_basisL (fun m i ↦ basisL R (-q) (-m) (-i)) m i

/-- Over any nontrivial commutative ring `R`, `Block R q` has a nonzero Lie bracket
(`⁅L_{1,0}, L_{1,1}⁆ = -L_{2,1}`). -/
theorem exists_lie_ne_zero [Nontrivial R] (q : R) : ∃ x y : Block R q, ⁅x, y⁆ ≠ 0 := by
  refine ⟨basisL R q 1 0, basisL R q 1 1, ?_⟩
  rw [lie_basisL]
  have hc : ((1 : ℤ) : R) * (((0 : ℤ) : R) + q) - ((1 : ℤ) : R) * (((1 : ℤ) : R) + q) = -1 := by
    push_cast; ring
  rw [hc, neg_one_smul, neg_ne_zero]
  exact basisL_ne_zero (1 + 1) (0 + 1)

/-- For `q₀ : ℤ`, `L_{0, -q₀}` is central in `Block R (q₀ : R)` (`ad_{L_{0,-q₀}} = 0`). -/
theorem ad_basisL_zero_neg_eq_zero (q₀ : ℤ) :
    LieAlgebra.ad R (Block R (q₀ : R)) (basisL R (q₀ : R) 0 (-q₀)) = 0 := by
  refine ext_basisL fun n j ↦ ?_
  simp only [LieAlgebra.ad_apply, LinearMap.zero_apply, lie_basisL]
  have hc : ((n : R) * (((-q₀ : ℤ) : R) + (q₀ : R)) - ((0 : ℤ) : R) * ((j : R) + (q₀ : R))) =
      0 := by push_cast; ring
  rw [hc, zero_smul]

/-- For `n₀ : ℤ` and `2 * q = (n₀ : R)`, the coordinate at `(0, -n₀)` vanishes on every
Lie bracket `⁅x, y⁆` in `Block R q`. -/
theorem coord_lie_zero_neg_two_eq_zero {n₀ : ℤ} (hn₀ : 2 * q = (n₀ : R))
    (x y : Block R q) : coord ⁅x, y⁆ 0 (-n₀) = 0 := by
  refine eq_of_bilinear_on_basisL (fun u v ↦ coord ⁅u, v⁆ 0 (-n₀))
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun a b _ ↦ by simp [add_lie]) (fun _ a b ↦ by simp [lie_add])
    (fun r a _ ↦ by simp [smul_lie]) (fun r _ a ↦ by simp [lie_smul])
    (fun m i n j ↦ ?_) x y
  rw [lie_basisL, coord_smul, coord_basisL]
  by_cases h : m + n = 0 ∧ i + j = -n₀
  · have hn : n = -m := by omega
    have hj : j = -n₀ - i := by omega
    subst hn hj; simp only [h, and_self, ↓reduceIte, mul_one]; push_cast; rw [← hn₀]; ring
  · simp only [h, ↓reduceIte, mul_zero]

end Ring

section Field

variable {F : Type*} [Field F]

variable (F) in
/-- Canonical Lie algebra isomorphism `Block F q ≃ₗ⁅F⁆ BlockLie.BAlg F q`. -/
noncomputable def toBAlgEquiv (q : F) : Block F q ≃ₗ⁅F⁆ BlockLie.BAlg F q where
  toFun x := ⟨AddMonoidAlgebra.ofCoeff x.toFinsupp⟩
  invFun y := ⟨y.toAlg.coeff⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := by rfl

/-- Evaluation of `LieAlgebra.Block.toBAlgEquiv` on an element. -/
theorem toBAlgEquiv_apply (q : F) (x : Block F q) :
    toBAlgEquiv F q x = ⟨AddMonoidAlgebra.ofCoeff x.toFinsupp⟩ := by rfl

/-- Evaluation of the inverse of `LieAlgebra.Block.toBAlgEquiv` on an element. -/
theorem toBAlgEquiv_symm_apply (q : F) (y : BlockLie.BAlg F q) :
    (toBAlgEquiv F q).symm y = ⟨y.toAlg.coeff⟩ := by rfl

@[simp] theorem toBAlgEquiv_basisL (q : F) (m i : ℤ) :
    toBAlgEquiv F q (basisL F q m i) = BlockLie.u (m, i) := by rfl

@[simp] theorem toBAlgEquiv_symm_u (q : F) (m i : ℤ) :
    (toBAlgEquiv F q).symm (BlockLie.u (m, i)) = basisL F q m i := by rfl

@[simp] theorem toFinsuppEquiv_toBAlgEquiv (q : F) (x : Block F q) (m i : ℤ) :
    BlockLie.toFinsuppEquiv (toBAlgEquiv F q x) (m, i) = coord x m i := by
  unfold toBAlgEquiv coord
  rw [BlockLie.toFinsuppEquiv_apply]; rfl

@[simp] theorem coord_toBAlgEquiv_symm (q : F) (y : BlockLie.BAlg F q) (m i : ℤ) :
    coord ((toBAlgEquiv F q).symm y) m i = BlockLie.toFinsuppEquiv y (m, i) := by
  unfold toBAlgEquiv coord
  rw [BlockLie.toFinsuppEquiv_apply]; rfl

private lemma mem_center_toBAlgEquiv_iff {q : F} {x : Block F q} :
    toBAlgEquiv F q x ∈ LieAlgebra.center F (BlockLie.BAlg F q) ↔
      x ∈ LieAlgebra.center F (Block F q) := by
  simp only [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hy z
    have h := congrArg (toBAlgEquiv F q).symm (hy (toBAlgEquiv F q z))
    simpa [LieEquiv.map_lie] using h
  · intro hx y
    have h := congrArg (toBAlgEquiv F q) (hx ((toBAlgEquiv F q).symm y))
    simpa [LieEquiv.map_lie] using h

end Field

section FieldCharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Every element `x ∈ LieAlgebra.center K (Block K q)` has `coord x m i = 0` whenever
`m ≠ 0` or `(i : K) + q ≠ 0`. -/
theorem coord_eq_zero_of_mem_center {q : K} {x : Block K q}
    (hx : x ∈ LieAlgebra.center K (Block K q)) {m i : ℤ}
    (hmi : m ≠ 0 ∨ (i : K) + q ≠ 0) : coord x m i = 0 := by
  rw [← toFinsuppEquiv_toBAlgEquiv]
  exact BlockLie.BAlg.coord_eq_zero_of_mem_center (mem_center_toBAlgEquiv_iff.mpr hx) hmi

/-- For `q₀ : ℤ`, the center $Z(\mathcal{B}_K(q_0))$ as a `K`-submodule equals
$\langle L_{0, -q_0} \rangle$. -/
theorem center_eq_span_of_int (q₀ : ℤ) :
    (LieAlgebra.center K (Block K (q₀ : K))).toSubmodule =
      Submodule.span K {basisL K (q₀ : K) 0 (-q₀)} := by
  have hspan : Submodule.span K {(BlockLie.u ((0 : ℤ), -q₀) : BlockLie.BAlg K (q₀ : K))} =
      Submodule.map (toBAlgEquiv K (q₀ : K)).toLinearEquiv.toLinearMap
        (Submodule.span K {basisL K (q₀ : K) 0 (-q₀)}) := by
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have hctr : (LieAlgebra.center K (BlockLie.BAlg K (q₀ : K))).toSubmodule =
      Submodule.map (toBAlgEquiv K (q₀ : K)).toLinearEquiv.toLinearMap
        (LieAlgebra.center K (Block K (q₀ : K))).toSubmodule := by
    ext y
    simp only [Submodule.mem_map, LieSubmodule.mem_toSubmodule]
    constructor
    · intro hy
      refine ⟨(toBAlgEquiv K (q₀ : K)).symm y, mem_center_toBAlgEquiv_iff.mp (by simpa using hy),
        by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_center_toBAlgEquiv_iff.mpr hx
  rw [BlockLie.BAlg.center_eq_span_of_int q₀, hspan] at hctr
  exact (Submodule.map_injective_of_injective
    (toBAlgEquiv K (q₀ : K)).toLinearEquiv.injective hctr).symm

/-- When `q ∉ Set.range Int.cast`, the center $Z(\mathcal{B}_K(q))$ is `⊥`. -/
theorem center_eq_bot_of_not_int {q : K} (hq : ∀ n : ℤ, q ≠ (n : K)) :
    LieAlgebra.center K (Block K q) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hzero : x = 0 := ext_coord fun m i ↦ coord_eq_zero_of_mem_center hx
    (Or.inr fun hsum ↦ hq (-i) (by push_cast; linear_combination hsum))
  rw [hzero]; exact zero_mem _

/-- When `q ∉ Set.range Int.cast`, $\mathrm{Ann}^{Q}(\mathcal{B}_K(q)) = \bot$. -/
theorem annQ_eq_bot_of_not_int {q : K} (hq : ∀ n : ℤ, q ≠ (n : K)) :
    LieAlgebra.annQSubmodule K (Block K q) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_annQSubmodule_iff] at hg
  have hg0 : g = 0 := by
    ext x ⟨m, i⟩
    have hx := hg x
    rw [center_eq_bot_of_not_int hq, LieSubmodule.mem_bot] at hx
    rw [hx]; rfl
  simp [hg0]

/-- Every basis vector `L_{m, i}` with `m ≠ 0` or `(i : K) + 2 * q ≠ 0` equals a single bracket in
`Block K q`, hence lies in the derived subalgebra $[\mathcal{B}_K(q), \mathcal{B}_K(q)]$. -/
theorem exists_lie_eq_basisL_of_ne {q : K} {m i : ℤ}
    (h : m ≠ 0 ∨ (i : K) + 2 * q ≠ 0) :
    ∃ x y : Block K q, ⁅x, y⁆ = basisL K q m i := by
  obtain ⟨x, y, hxy⟩ := BlockLie.BAlg.exists_lie_eq_u_of_ne h
  refine ⟨(toBAlgEquiv K q).symm x, (toBAlgEquiv K q).symm y, ?_⟩
  apply (toBAlgEquiv K q).injective
  simpa [LieEquiv.map_lie] using hxy

end FieldCharZero

end Block

end LieAlgebra
