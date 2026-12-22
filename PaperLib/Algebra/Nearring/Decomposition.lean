module

public import PaperLib.Algebra.Nearring.Distributive
public import PaperLib.Algebra.Nearring.Hom

/-!
# Zero-Symmetric Decomposition, Transformation Nearrings, and Cayley Embedding

Structure theory of general right nearrings via zero-symmetric and constant subnearrings, unital
transformation nearrings on additive groups, and Cayley's embedding theorem:

1. Zero-symmetric right nearrings (`Nearring.IsZeroSymmetric`,
   `DistributiveNearring.toIsZeroSymmetric`), universal right-absorption of `a * 0`
   (`Nearring.mul_zero_mul`), bounded meet-semilattice operations on `Subnearring`, the
   zero-symmetric subnearring `Nearring.zeroSymmetricSubnearring` (normal in `(N, +)`), the
   constant subnearring `Nearring.constantSubnearring`, and the Peirce decomposition `N = N₀ + N_c`
   with trivial intersection and unique additive splitting
   (`Nearring.sub_mul_zero_mem_zeroSymmetricSubnearring`,
   `Nearring.mul_zero_mem_constantSubnearring`, `Nearring.eq_sub_mul_zero_add_mul_zero`,
   `Nearring.zeroSymmetricSubnearring_inf_constantSubnearring`,
   `Nearring.zeroSymmetric_add_constant_eq_univ`,
   `Nearring.existsUnique_mem_zeroSymmetric_and_constant`).
2. The transformation carrier `Nearring.Transf G` (`M(G)`) of all self-maps `G → G` equipped with
   pointwise additive group structure and composition monoid structure, forming a `UnitalNearring`
   whenever `G` is an `AddGroup`, together with constant self-maps (`Nearring.Transf.const`) and
   non-zero-symmetry / non-distributivity witnesses (`Nearring.not_isZeroSymmetric_transf`,
   `Nearring.exists_mul_zero_ne_zero_transf`, `Nearring.exists_mul_neg_ne_neg_mul_transf_int`,
   `Nearring.not_leftDistribClass_transf_int`).
3. Cayley's embedding theorem for arbitrary right nearrings (`Nearring.cayleyEmbedding`,
   `Nearring.cayleyEmbedding_injective`, `Nearring.cayleyEquivRange`), embedding any right nearring
   `A` injectively into `Nearring.Transf (A × ℤ)` without extra typeclass assumptions on `A`.

## Main declarations
- `Subnearring.instBot`, `Subnearring.instTop`, `Subnearring.instMin`,
  `Subnearring.instSemilatticeInf`: trivial, improper, and intersection subnearring operations.
- `Nearring.IsZeroSymmetric`, `Nearring.mul_zero_of_isZeroSymmetric`,
  `DistributiveNearring.toIsZeroSymmetric`, `Nearring.mul_zero_mul`: zero-symmetric nearrings and
  right-constant behavior of `a * 0`.
- `Nearring.zeroSymmetricSubnearring`, `Nearring.constantSubnearring`,
  `Nearring.mem_constantSubnearring_iff_mul_zero_eq`,
  `Nearring.coe_constantSubnearring_eq_range_mul_zero`: zero-symmetric and constant subnearrings.
- `Nearring.sub_mul_zero_mem_zeroSymmetricSubnearring`,
  `Nearring.mul_zero_mem_constantSubnearring`, `Nearring.eq_sub_mul_zero_add_mul_zero`,
  `Nearring.zeroSymmetricSubnearring_inf_constantSubnearring`,
  `Nearring.zeroSymmetric_add_constant_eq_univ`,
  `Nearring.existsUnique_mem_zeroSymmetric_and_constant`: Peirce decomposition of a right nearring.
- `Nearring.Transf`, `Nearring.Transf.equiv`, `Nearring.Transf.instNearring`,
  `Nearring.Transf.instUnitalNearring`, `Nearring.Transf.const`,
  `Nearring.not_isZeroSymmetric_transf`, `Nearring.exists_mul_zero_ne_zero_transf`,
  `Nearring.exists_mul_neg_ne_neg_mul_transf_int`, `Nearring.not_leftDistribClass_transf_int`:
  transformation nearring `M(G)` and non-zero-symmetric / non-distributive witnesses.
- `Nearring.cayleyEmbedding`, `Nearring.cayleyEmbedding_apply_zero`,
  `Nearring.cayleyEmbedding_apply_of_ne_zero`, `Nearring.cayleyEmbedding_injective`,
  `Nearring.cayleyEquivRange`: Cayley embedding of an arbitrary right nearring into
  `Nearring.Transf (A × ℤ)`.

## References

* Stefan Veldsman, *Free nearrings*, arXiv:2608.08992 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### 1. Zero-symmetric nearrings, constant elements, and Peirce decomposition -/

section PeirceDecomposition

open scoped Pointwise

namespace Subnearring

variable {N : Type*} [Nearring N]

/-- The trivial subnearring `⊥ = {0}` of a right nearring `N`. -/
instance instBot : Bot (Subnearring N) where
  bot :=
    { carrier := {0}
      zero_mem' := rfl
      add_mem' := by rintro _ _ rfl rfl; exact add_zero 0
      neg_mem' := by rintro _ rfl; exact neg_zero
      mul_mem' := by rintro _ _ rfl rfl; exact Nearring.zero_mul 0 }

variable (N) in
/-- Coercing `(⊥ : Subnearring N)` to `Set N` gives `{0}`. -/
@[simp, grind =]
theorem coe_bot : ((⊥ : Subnearring N) : Set N) = {0} := rfl

/-- Membership in `(⊥ : Subnearring N)` holds iff the element is `0`. -/
@[simp, grind =]
theorem mem_bot {x : N} : x ∈ (⊥ : Subnearring N) ↔ x = 0 := Iff.rfl

/-- The improper subnearring `⊤ = Set.univ` of a right nearring `N`. -/
instance instTop : Top (Subnearring N) where
  top :=
    { carrier := Set.univ
      zero_mem' := trivial
      add_mem' _ _ := trivial
      neg_mem' _ := trivial
      mul_mem' _ _ := trivial }

variable (N) in
/-- Coercing `(⊤ : Subnearring N)` to `Set N` gives `Set.univ`. -/
@[simp, grind =]
theorem coe_top : ((⊤ : Subnearring N) : Set N) = Set.univ := rfl

/-- Every element of `N` belongs to `(⊤ : Subnearring N)`. -/
@[simp]
theorem mem_top (x : N) : x ∈ (⊤ : Subnearring N) := trivial

/-- Binary intersection `S ⊓ T` of bundled subnearrings. -/
instance instMin : Min (Subnearring N) where
  min S T :=
    { carrier := (S : Set N) ∩ (T : Set N)
      zero_mem' := ⟨S.zero_mem, T.zero_mem⟩
      add_mem' ha hb := ⟨S.add_mem ha.1 hb.1, T.add_mem ha.2 hb.2⟩
      neg_mem' ha := ⟨S.neg_mem ha.1, T.neg_mem ha.2⟩
      mul_mem' ha hb := ⟨S.mul_mem ha.1 hb.1, T.mul_mem ha.2 hb.2⟩ }

/-- Coercing `S ⊓ T` to `Set N` yields `(S : Set N) ∩ (T : Set N)`. -/
@[simp, grind =]
theorem coe_inf (S T : Subnearring N) :
    ((S ⊓ T : Subnearring N) : Set N) = (S : Set N) ∩ (T : Set N) := rfl

/-- Membership in `S ⊓ T` holds iff the element belongs to both `S` and `T`. -/
@[simp, grind =]
theorem mem_inf {S T : Subnearring N} {x : N} : x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

/-- Meet-semilattice structure on `Subnearring N` ordered by inclusion. -/
instance instSemilatticeInf : SemilatticeInf (Subnearring N) where
  inf := (· ⊓ ·)
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩

end Subnearring

namespace Nearring

/-- A right nearring `N` is zero-symmetric if right multiplication by `0` annihilates every
element: `a * 0 = 0` for all `a : N`. -/
class IsZeroSymmetric (N : Type*) [Nearring N] : Prop where
  /-- Right multiplication by `0` vanishes in a zero-symmetric nearring. -/
  mul_zero : ∀ a : N, a * 0 = 0

/-- Right annihilation `a * 0 = 0` in a zero-symmetric right nearring. -/
@[simp, grind =]
theorem mul_zero_of_isZeroSymmetric {N : Type*} [Nearring N] [IsZeroSymmetric N] (a : N) :
    a * (0 : N) = 0 :=
  IsZeroSymmetric.mul_zero a

/-- Characterization of `Nearring.IsZeroSymmetric N` via `∀ a : N, a * 0 = 0`. -/
@[grind =]
theorem isZeroSymmetric_iff (N : Type*) [Nearring N] :
    IsZeroSymmetric N ↔ ∀ a : N, a * 0 = 0 :=
  ⟨fun h ↦ h.mul_zero, fun h ↦ ⟨h⟩⟩

end Nearring

namespace DistributiveNearring

/-- Every distributive nearring is zero-symmetric (`a * 0 = 0`). -/
instance toIsZeroSymmetric {N : Type*} [DistributiveNearring N] : Nearring.IsZeroSymmetric N where
  mul_zero := DistributiveNearring.mul_zero

end DistributiveNearring

namespace Nearring

section GeneralNearring

variable {N : Type*} [Nearring N]

/-- In any right nearring `N`, every element of the form `a * 0` is left-constant:
`(a * 0) * b = a * 0`. -/
@[simp, grind =]
theorem mul_zero_mul (a b : N) : (a * 0) * b = a * 0 := by
  rw [mul_assoc, Nearring.zero_mul]

variable (N) in
/-- The zero-symmetric part `N₀ = {a : N | a * 0 = 0}` of a right nearring `N`, bundled as a
subnearring. -/
def zeroSymmetricSubnearring : Subnearring N where
  carrier := {a : N | a * 0 = 0}
  zero_mem' := Nearring.zero_mul 0
  add_mem' ha hb := by
    change _ * 0 = 0
    rw [Nearring.add_mul, ha, hb, add_zero]
  neg_mem' ha := by
    change _ * 0 = 0
    rw [Nearring.neg_mul, ha, neg_zero]
  mul_mem' {a b} ha hb := by
    change (a * b) * 0 = 0
    rw [mul_assoc, hb, ha]

variable (N) in
/-- Explicit carrier formula for `Nearring.zeroSymmetricSubnearring`. -/
theorem zeroSymmetricSubnearring_def :
    (zeroSymmetricSubnearring N : Set N) = {a : N | a * 0 = 0} := rfl

variable (N) in
/-- Coercing `zeroSymmetricSubnearring N` to `Set N` yields `{a : N | a * 0 = 0}`. -/
@[simp, grind =]
theorem coe_zeroSymmetricSubnearring :
    (zeroSymmetricSubnearring N : Set N) = {a : N | a * 0 = 0} := rfl

/-- Membership in `zeroSymmetricSubnearring N` holds iff `a * 0 = 0`. -/
@[simp, grind =]
theorem mem_zeroSymmetricSubnearring_iff {a : N} :
    a ∈ zeroSymmetricSubnearring N ↔ a * 0 = 0 := Iff.rfl

variable (N) in
/-- The zero-symmetric subnearring `zeroSymmetricSubnearring N` is itself zero-symmetric. -/
instance instIsZeroSymmetricZeroSymmetricSubnearring :
    IsZeroSymmetric (zeroSymmetricSubnearring N) where
  mul_zero a := Subtype.ext a.property

variable (N) in
/-- The additive subgroup underlying `zeroSymmetricSubnearring N` is normal in `(N, +)` because
`(b + a - b) * 0 = b * 0 + a * 0 - b * 0 = 0` whenever `a * 0 = 0`. -/
instance instNormalToAddSubgroupZeroSymmetricSubnearring :
    (zeroSymmetricSubnearring N).toAddSubgroup.Normal where
  conj_mem a ha b := by
    change (b + a + -b) * 0 = 0
    have ha0 : a * 0 = 0 := ha
    rw [Nearring.add_mul, Nearring.add_mul, Nearring.neg_mul, ha0, add_zero, add_neg_cancel]

variable (N) in
/-- The constant part `N_c = {a : N | ∀ b : N, a * b = a}` of a right nearring `N`, bundled as a
subnearring. -/
def constantSubnearring : Subnearring N where
  carrier := {a : N | ∀ b : N, a * b = a}
  zero_mem' b := Nearring.zero_mul b
  add_mem' ha hb b := by rw [Nearring.add_mul, ha b, hb b]
  neg_mem' ha b := by rw [Nearring.neg_mul, ha b]
  mul_mem' ha hb b := by rw [mul_assoc, hb b]

variable (N) in
/-- Explicit carrier formula for `Nearring.constantSubnearring`. -/
theorem constantSubnearring_def :
    (constantSubnearring N : Set N) = {a : N | ∀ b : N, a * b = a} := rfl

variable (N) in
/-- Coercing `constantSubnearring N` to `Set N` yields `{a : N | ∀ b : N, a * b = a}`. -/
@[simp, grind =]
theorem coe_constantSubnearring :
    (constantSubnearring N : Set N) = {a : N | ∀ b : N, a * b = a} := rfl

/-- Membership in `constantSubnearring N` holds iff `∀ b : N, a * b = a`. -/
@[simp, grind =]
theorem mem_constantSubnearring_iff {a : N} :
    a ∈ constantSubnearring N ↔ ∀ b : N, a * b = a := Iff.rfl

/-- An element `a : N` belongs to `constantSubnearring N` if and only if `a * 0 = a`. -/
theorem mem_constantSubnearring_iff_mul_zero_eq {a : N} :
    a ∈ constantSubnearring N ↔ a * 0 = a :=
  ⟨fun h ↦ h 0, fun h b ↦ by rw [← h, mul_zero_mul]⟩

variable (N) in
/-- The carrier of `constantSubnearring N` equals the range of right multiplication by `0`. -/
theorem coe_constantSubnearring_eq_range_mul_zero :
    (constantSubnearring N : Set N) = Set.range (· * (0 : N)) := by
  ext a
  simp only [SetLike.mem_coe, mem_constantSubnearring_iff_mul_zero_eq, Set.mem_range]
  exact ⟨fun h ↦ ⟨a, h⟩, by rintro ⟨x, rfl⟩; exact mul_zero_mul x 0⟩

/-- Peirce projection into `N₀`: for every `a : N`, `a - a * 0` lies in
`zeroSymmetricSubnearring N`. -/
theorem sub_mul_zero_mem_zeroSymmetricSubnearring (a : N) :
    a - a * 0 ∈ zeroSymmetricSubnearring N := by
  rw [mem_zeroSymmetricSubnearring_iff, Nearring.sub_mul, mul_zero_mul, sub_self]

/-- Peirce projection into `N_c`: for every `a : N`, `a * 0` lies in `constantSubnearring N`. -/
theorem mul_zero_mem_constantSubnearring (a : N) : a * 0 ∈ constantSubnearring N :=
  fun b ↦ mul_zero_mul a b

/-- Additive Peirce identity `a = (a - a * 0) + a * 0` in any right nearring `N`. -/
theorem eq_sub_mul_zero_add_mul_zero (a : N) : a = (a - a * 0) + a * 0 :=
  (sub_add_cancel a (a * 0)).symm

/-- The zero-symmetric and constant subnearrings intersect trivially:
`zeroSymmetricSubnearring N ⊓ constantSubnearring N = ⊥`. -/
theorem zeroSymmetricSubnearring_inf_constantSubnearring :
    zeroSymmetricSubnearring N ⊓ constantSubnearring N = ⊥ := by
  ext a
  simp only [Subnearring.mem_inf, mem_zeroSymmetricSubnearring_iff,
    mem_constantSubnearring_iff_mul_zero_eq, Subnearring.mem_bot]
  exact ⟨fun ⟨h₀, hc⟩ ↦ hc.symm.trans h₀,
    fun h ↦ by subst h; exact ⟨Nearring.zero_mul 0, Nearring.zero_mul 0⟩⟩

/-- Pointwise sum decomposition
`(zeroSymmetricSubnearring N : Set N) + (constantSubnearring N : Set N) = Set.univ`. -/
theorem zeroSymmetric_add_constant_eq_univ :
    (zeroSymmetricSubnearring N : Set N) + (constantSubnearring N : Set N) = Set.univ :=
  Set.eq_univ_of_forall fun a ↦
    ⟨a - a * 0, sub_mul_zero_mem_zeroSymmetricSubnearring a,
      a * 0, mul_zero_mem_constantSubnearring a, (eq_sub_mul_zero_add_mul_zero a).symm⟩

/-- Unique Peirce decomposition: every element `a : N` of a right nearring decomposes uniquely as
`a = p.1 + p.2` with `p.1 ∈ zeroSymmetricSubnearring N` and `p.2 ∈ constantSubnearring N`. -/
theorem existsUnique_mem_zeroSymmetric_and_constant (a : N) :
    ∃! p : zeroSymmetricSubnearring N × constantSubnearring N, a = (p.1 : N) + (p.2 : N) := by
  refine ⟨(⟨a - a * 0, sub_mul_zero_mem_zeroSymmetricSubnearring a⟩,
      ⟨a * 0, mul_zero_mem_constantSubnearring a⟩),
    eq_sub_mul_zero_add_mul_zero a, ?_⟩
  rintro ⟨⟨x₀, hx₀⟩, ⟨xc, hxc⟩⟩ hsum
  have hxc_eq : xc = a * 0 := by
    have hmul := congr_arg (· * (0 : N)) hsum
    dsimp only at hmul
    rw [Nearring.add_mul, mem_zeroSymmetricSubnearring_iff.mp hx₀, hxc 0, zero_add] at hmul
    exact hmul.symm
  have hx₀_eq : x₀ = a - a * 0 := by
    dsimp only at hsum
    rw [hxc_eq] at hsum
    exact eq_sub_of_add_eq hsum.symm
  exact Prod.ext (Subtype.ext hx₀_eq) (Subtype.ext hxc_eq)

end GeneralNearring

/-! ### 2. Transformation nearring `Nearring.Transf G` ($M(G)$) -/

/-- The carrier `M(G)` of all self-maps `G → G`, equipped with pointwise additive operations and
function composition `(f * g) x = f (g x)` as multiplication. -/
structure Transf (G : Type*) where
  /-- The underlying self-map `G → G`. -/
  toFun : G → G

namespace Transf

variable {G : Type*}

/-- `FunLike` coercion from `Transf G` to `G → G`. -/
instance instFunLike : FunLike (Transf G) G G where
  coe := Transf.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Evaluating `⟨f⟩ : Transf G` at `x : G` returns `f x`. -/
@[simp, grind =]
theorem mk_apply (f : G → G) (x : G) : (⟨f⟩ : Transf G) x = f x := rfl

/-- Two transformations in `Transf G` are equal iff they agree on every element of `G`. -/
@[ext]
theorem ext {f g : Transf G} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

variable (G) in
/-- Canonical bijection between `Transf G` and `G → G`. -/
def equiv : Transf G ≃ (G → G) where
  toFun f := f
  invFun f := ⟨f⟩
  left_inv f := by cases f; rfl
  right_inv _ := rfl

variable (G) in
/-- Explicit formula for `Transf.equiv`. -/
theorem equiv_def :
    equiv G = ⟨fun f ↦ f, fun f ↦ ⟨f⟩, fun f ↦ by cases f; rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluating `Transf.equiv G f` returns the underlying function `⇑f`. -/
@[simp, grind =]
theorem equiv_apply (f : Transf G) : equiv G f = f := rfl

/-- Evaluating `(Transf.equiv G).symm g` wraps `g : G → G` into `Transf G`. -/
@[simp, grind =]
theorem equiv_symm_apply (g : G → G) : (equiv G).symm g = ⟨g⟩ := rfl

/-- Pointwise zero transformation `x ↦ 0` on `Transf G`. -/
instance instZero [Zero G] : Zero (Transf G) where
  zero := ⟨fun _ ↦ 0⟩

/-- Pointwise addition `(f + g) x = f x + g x` on `Transf G`. -/
instance instAdd [Add G] : Add (Transf G) where
  add f g := ⟨fun x ↦ f x + g x⟩

/-- Pointwise negation `(-f) x = -f x` on `Transf G`. -/
instance instNeg [Neg G] : Neg (Transf G) where
  neg f := ⟨fun x ↦ -f x⟩

/-- Pointwise subtraction `(f - g) x = f x - g x` on `Transf G`. -/
instance instSub [Sub G] : Sub (Transf G) where
  sub f g := ⟨fun x ↦ f x - g x⟩

/-- Identity transformation `(1 : Transf G) x = x`. -/
instance instOne : One (Transf G) where
  one := ⟨id⟩

/-- Composition multiplication `(f * g) x = f (g x)` on `Transf G`. -/
instance instMul : Mul (Transf G) where
  mul f g := ⟨fun x ↦ f (g x)⟩

/-- Evaluating `0 : Transf G` at `x` returns `0`. -/
@[simp, grind =]
theorem zero_apply [Zero G] (x : G) : (0 : Transf G) x = 0 := rfl

/-- Evaluating `f + g` at `x` returns `f x + g x`. -/
@[simp, grind =]
theorem add_apply [Add G] (f g : Transf G) (x : G) : (f + g) x = f x + g x := rfl

/-- Evaluating `-f` at `x` returns `-f x`. -/
@[simp, grind =]
theorem neg_apply [Neg G] (f : Transf G) (x : G) : (-f) x = -f x := rfl

/-- Evaluating `f - g` at `x` returns `f x - g x`. -/
@[simp, grind =]
theorem sub_apply [Sub G] (f g : Transf G) (x : G) : (f - g) x = f x - g x := rfl

/-- Evaluating `1 : Transf G` at `x` returns `x`. -/
@[simp, grind =]
theorem one_apply (x : G) : (1 : Transf G) x = x := rfl

/-- Evaluating `f * g` at `x` returns `f (g x)`. -/
@[simp, grind =]
theorem mul_apply (f g : Transf G) (x : G) : (f * g) x = f (g x) := rfl

/-- Pointwise `AddMonoid` structure on `Transf G` when `G` is an `AddMonoid`. -/
instance instAddMonoid [AddMonoid G] : AddMonoid (Transf G) where
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  nsmul n f := ⟨fun x ↦ n • f x⟩
  nsmul_zero f := ext fun x ↦ zero_nsmul (f x)
  nsmul_succ n f := ext fun x ↦ succ_nsmul (f x) n

/-- Evaluating `n • f` (`n : ℕ`) at `x` returns `n • f x`. -/
@[simp, grind =]
theorem nsmul_apply [AddMonoid G] (n : ℕ) (f : Transf G) (x : G) : (n • f) x = n • f x := rfl

/-- Pointwise `AddGroup` structure on `Transf G` when `G` is an `AddGroup`. -/
instance instAddGroup [AddGroup G] : AddGroup (Transf G) where
  toAddMonoid := instAddMonoid
  neg_add_cancel f := ext fun x ↦ neg_add_cancel (f x)
  sub_eq_add_neg f g := ext fun x ↦ sub_eq_add_neg (f x) (g x)
  zsmul k f := ⟨fun x ↦ k • f x⟩
  zsmul_zero' f := ext fun x ↦ zero_zsmul (f x)
  zsmul_succ' n f := ext fun x ↦ SubNegMonoid.zsmul_succ' n (f x)
  zsmul_neg' n f := ext fun x ↦ SubNegMonoid.zsmul_neg' n (f x)

/-- Evaluating `k • f` (`k : ℤ`) at `x` returns `k • f x`. -/
@[simp, grind =]
theorem zsmul_apply [AddGroup G] (k : ℤ) (f : Transf G) (x : G) : (k • f) x = k • f x := rfl

/-- Pointwise `AddCommGroup` structure on `Transf G` when `G` is an `AddCommGroup`. -/
instance instAddCommGroup [AddCommGroup G] : AddCommGroup (Transf G) where
  toAddGroup := instAddGroup
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)

/-- Composition `Semigroup` structure on `Transf G`. -/
instance instSemigroup : Semigroup (Transf G) where
  mul_assoc _ _ _ := rfl

/-- Composition `Monoid` structure on `Transf G`. -/
instance instMonoid : Monoid (Transf G) where
  toSemigroup := instSemigroup
  one_mul _ := rfl
  mul_one _ := rfl

/-- Right nearring structure on `Transf G` under pointwise addition and function composition. -/
instance instNearring [AddGroup G] : Nearring (Transf G) where
  toAddGroup := instAddGroup
  toSemigroup := instSemigroup
  right_distrib _ _ _ := rfl

/-- Unital right nearring structure on `Transf G` under pointwise addition, `id`, and function
composition. -/
instance instUnitalNearring [AddGroup G] : UnitalNearring (Transf G) where
  toNearring := instNearring
  __ := instMonoid

/-- The canonical unital nearring homomorphism `ℤ →ₙᵣ₁ Transf G` sends `k : ℤ` to the scalar
multiplication map `x ↦ k • x`. -/
@[grind =]
theorem intCastHom_apply [AddGroup G] (k : ℤ) (x : G) :
    UnitalNearring.intCastHom (Transf G) k x = k • x := rfl

variable (G) in
/-- The constant self-map `x ↦ c` bundled as an element of `Transf G`. -/
def const (c : G) : Transf G := ⟨fun _ ↦ c⟩

variable (G) in
/-- Explicit formula for `Transf.const`. -/
theorem const_def (c : G) : (const G c : G → G) = fun _ ↦ c := rfl

/-- Evaluating `Transf.const G c` at any `x : G` returns `c`. -/
@[simp, grind =]
theorem const_apply (c x : G) : const G c x = c := rfl

end Transf

/-- On any nontrivial additive group `G`, there exists a transformation `f : Transf G` satisfying
`f * 0 ≠ 0`. -/
theorem exists_mul_zero_ne_zero_transf {G : Type*} [AddGroup G] [Nontrivial G] :
    ∃ f : Transf G, f * 0 ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_ne (0 : G)
  refine ⟨Transf.const G c, fun h ↦ hc ?_⟩
  simpa using DFunLike.congr_fun h 0

/-- On any nontrivial additive group `G`, the transformation nearring `Transf G` is not
zero-symmetric. -/
theorem not_isZeroSymmetric_transf {G : Type*} [AddGroup G] [Nontrivial G] :
    ¬ IsZeroSymmetric (Transf G) := by
  intro _
  obtain ⟨f, hf⟩ := exists_mul_zero_ne_zero_transf (G := G)
  exact hf (mul_zero_of_isZeroSymmetric f)

/-- On `Transf ℤ`, right negation extraction fails: there exist `f, g : Transf ℤ` such that
`f * (-g) ≠ -(f * g)`. -/
theorem exists_mul_neg_ne_neg_mul_transf_int :
    ∃ f g : Transf ℤ, f * (-g) ≠ -(f * g) := by
  refine ⟨⟨fun x ↦ x * x⟩, 1, fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h 1
  simp at h1

/-- The transformation nearring `Transf ℤ` does not satisfy `LeftDistribClass`. -/
theorem not_leftDistribClass_transf_int : ¬ LeftDistribClass (Transf ℤ) := fun h ↦ by
  have h0 := DFunLike.congr_fun (h.left_distrib (Transf.const ℤ 1) 0 0) 0
  simp at h0

/-! ### 3. Cayley's embedding theorem for right nearrings -/

section CayleyEmbedding

variable {A : Type*} [Nearring A]

variable (A) in
/-- Cayley's nearring homomorphism `A →ₙᵣ Transf (A × ℤ)` sending `a : A` to the transformation
`p ↦ if p.2 = 0 then (a * p.1, 0) else (a, 0)`. -/
def cayleyEmbedding : A →ₙᵣ Transf (A × ℤ) :=
  NearringHom.mk'
    (fun a ↦ ⟨fun p ↦ if p.2 = 0 then (a * p.1, 0) else (a, 0)⟩)
    (fun a b ↦ Transf.ext fun ⟨x, k⟩ ↦ by
      by_cases hk : k = 0 <;> simp [hk, Nearring.add_mul])
    (fun a b ↦ Transf.ext fun ⟨x, k⟩ ↦ by
      by_cases hk : k = 0 <;> simp [hk, mul_assoc])

variable (A) in
/-- Explicit formula for `Nearring.cayleyEmbedding`. -/
theorem cayleyEmbedding_def (a : A) (p : A × ℤ) :
    cayleyEmbedding A a p = if p.2 = 0 then (a * p.1, 0) else (a, 0) := rfl

/-- Evaluating `cayleyEmbedding A a` at `(x, k) : A × ℤ`. -/
theorem cayleyEmbedding_apply (a x : A) (k : ℤ) :
    cayleyEmbedding A a (x, k) = if k = 0 then (a * x, 0) else (a, 0) := rfl

/-- At second coordinate `0`, `cayleyEmbedding A a (x, 0) = (a * x, 0)`. -/
@[simp, grind =]
theorem cayleyEmbedding_apply_zero (a x : A) :
    cayleyEmbedding A a (x, 0) = (a * x, 0) := rfl

/-- At any nonzero second coordinate `k ≠ 0`, `cayleyEmbedding A a (x, k) = (a, 0)`. -/
@[simp, grind =]
theorem cayleyEmbedding_apply_of_ne_zero (a x : A) {k : ℤ} (hk : k ≠ 0) :
    cayleyEmbedding A a (x, k) = (a, 0) := by simp [cayleyEmbedding_apply, hk]

variable (A) in
/-- Cayley's embedding theorem for right nearrings: `cayleyEmbedding A : A →ₙᵣ Transf (A × ℤ)` is
injective for every right nearring `A`. -/
theorem cayleyEmbedding_injective : Function.Injective (cayleyEmbedding A) := by
  intro a b hab
  have h1 := DFunLike.congr_fun hab (0, 1)
  simpa using congr_arg Prod.fst h1

variable (A) in
/-- Every right nearring `A` is isomorphic as a right nearring to its Cayley image subnearring
`(cayleyEmbedding A).range` inside the transformation nearring `Transf (A × ℤ)`. -/
noncomputable def cayleyEquivRange : A ≃ₙᵣ (cayleyEmbedding A).range :=
  NearringEquiv.ofInjective (cayleyEmbedding_injective A)

variable (A) in
/-- Explicit definition of `Nearring.cayleyEquivRange`. -/
theorem cayleyEquivRange_def :
    cayleyEquivRange A = NearringEquiv.ofInjective (cayleyEmbedding_injective A) := rfl

/-- Coercing `cayleyEquivRange A a` into `Transf (A × ℤ)` recovers `cayleyEmbedding A a`. -/
@[simp, grind =]
theorem coe_cayleyEquivRange_apply (a : A) :
    (cayleyEquivRange A a : Transf (A × ℤ)) = cayleyEmbedding A a := rfl

end CayleyEmbedding

end Nearring

end PeirceDecomposition
