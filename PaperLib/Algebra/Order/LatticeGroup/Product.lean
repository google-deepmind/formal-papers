module

public import PaperLib.Algebra.Order.LatticeGroup.Hom
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-!
# Products, Bounded Products, and Lexicographic Extensions of Lattice-Ordered Groups

This module constructs binary, indexed, bounded, and lexicographic products of
not-necessarily-commutative additive lattice-ordered groups: translation monotonicity instances on
`G × H`, `∀ i, G i`, and `G ×ₗ H`; stability and failure of strong order units under binary, finite,
and infinite products; the bounded product subgroup `AddSubgroup.boundedPi` with its lattice-ordered
group structure, distinguished strong order unit (`AddSubgroup.boundedPiUnit`), and universal lift
(`AddSubgroup.boundedPiLift`); and the diamond-free lexicographic $\ell$-group extension
`LexLatticeProd` together with its short exact sequence and strong-unit characterization.

## Main declarations

- `Prod.instAddLeftMono`, `Prod.instAddRightMono`, `Pi.instAddLeftMono`, `Pi.instAddRightMono`,
  `Prod.Lex.instAddLeftMono`, `Prod.Lex.instAddRightMono`: translation monotonicity for binary,
  indexed, and lexicographic products.
- `Order.IsStrongOrderUnit.prod`, `Order.IsStrongOrderUnit.pi_of_finite`,
  `Order.not_isStrongOrderUnit_const_one_nat_int`: finite product stability and infinite product
  failure of strong order units.
- `AddSubgroup.boundedPi`, `AddSubgroup.sup_mem_boundedPi`, `AddSubgroup.inf_mem_boundedPi`,
  `AddSubgroup.boundedPiSubtypeHom`, `AddSubgroup.boundedPiProj`, `AddSubgroup.boundedPiUnit`,
  `AddSubgroup.isStrongOrderUnit_boundedPiUnit`, `AddSubgroup.boundedPiLift`: uniformly bounded
  $\ell$-group products and their universal property.
- `LexLatticeProd`, `LexLatticeProd.orderAddEquivProdLex`, `LexLatticeProd.fstHom`,
  `LexLatticeProd.inrHom`, `LexLatticeProd.range_inrHom_eq_ker_fstHom`,
  `LexLatticeProd.isStrongOrderUnit_mk_of_pos`, `LexLatticeProd.isStrongOrderUnit_mk_iff`:
  lexicographic $\ell$-group extensions and strong order unit criteria.

## References

* Jean B. Nganou, *MV-frames*, arXiv:2405.03604 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section TranslationMonoProducts

namespace Prod

/-- Coordinatewise left addition is monotone on `G × H`. -/
instance instAddLeftMono {G H : Type*} [Add G] [LE G] [AddLeftMono G]
    [Add H] [LE H] [AddLeftMono H] : AddLeftMono (G × H) where
  elim a _ _ h := ⟨add_le_add_right h.1 a.1, add_le_add_right h.2 a.2⟩

/-- Coordinatewise right addition is monotone on `G × H`. -/
instance instAddRightMono {G H : Type*} [Add G] [LE G] [AddRightMono G]
    [Add H] [LE H] [AddRightMono H] : AddRightMono (G × H) where
  elim a _ _ h := ⟨add_le_add_left h.1 a.1, add_le_add_left h.2 a.2⟩

end Prod

namespace Pi

/-- Coordinatewise left addition is monotone on `∀ i, G i`. -/
instance instAddLeftMono {ι : Type*} {G : ι → Type*} [∀ i, Add (G i)] [∀ i, LE (G i)]
    [∀ i, AddLeftMono (G i)] : AddLeftMono (∀ i, G i) where
  elim a _ _ h i := add_le_add_right (h i) (a i)

/-- Coordinatewise right addition is monotone on `∀ i, G i`. -/
instance instAddRightMono {ι : Type*} {G : ι → Type*} [∀ i, Add (G i)] [∀ i, LE (G i)]
    [∀ i, AddRightMono (G i)] : AddRightMono (∀ i, G i) where
  elim a _ _ h i := add_le_add_left (h i) (a i)

end Pi

namespace Prod.Lex

/-- Left addition is monotone on `G ×ₗ H` when `G` is a left-ordered group and `H` is
left-monotone. -/
instance instAddLeftMono {G H : Type*} [AddGroup G] [PartialOrder G] [AddLeftMono G]
    [Add H] [Preorder H] [AddLeftMono H] : AddLeftMono (G ×ₗ H) where
  elim c _ _ hxy := by
    rcases Prod.Lex.le_iff.mp hxy with hlt | ⟨heq, hle⟩
    · exact Prod.Lex.le_iff.mpr (Or.inl
        (lt_of_le_of_ne (add_le_add_right hlt.le (ofLex c).1) fun hEq ↦
          hlt.ne (add_left_cancel hEq)))
    · exact Prod.Lex.le_iff.mpr (Or.inr ⟨congrArg ((ofLex c).1 + ·) heq,
        add_le_add_right hle (ofLex c).2⟩)

/-- Right addition is monotone on `G ×ₗ H` when `G` is a right-ordered group and `H` is
right-monotone. -/
instance instAddRightMono {G H : Type*} [AddGroup G] [PartialOrder G] [AddRightMono G]
    [Add H] [Preorder H] [AddRightMono H] : AddRightMono (G ×ₗ H) where
  elim c _ _ hxy := by
    rcases Prod.Lex.le_iff.mp hxy with hlt | ⟨heq, hle⟩
    · exact Prod.Lex.le_iff.mpr (Or.inl
        (lt_of_le_of_ne (add_le_add_left hlt.le (ofLex c).1) fun hEq ↦
          hlt.ne (add_right_cancel hEq)))
    · exact Prod.Lex.le_iff.mpr (Or.inr ⟨congrArg (· + (ofLex c).1) heq,
        add_le_add_left hle (ofLex c).2⟩)

end Prod.Lex

end TranslationMonoProducts

section ProductStrongUnits

/-- Pairing two strong order units gives a strong order unit in `G × H`. -/
theorem Order.IsStrongOrderUnit.prod {G H : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddGroup H] [Lattice H] [AddLeftMono H] {u : G} {v : H}
    (hu : Order.IsStrongOrderUnit u) (hv : Order.IsStrongOrderUnit v) :
    Order.IsStrongOrderUnit (u, v) := by
  refine ⟨⟨hu.1, hv.1⟩, fun p ↦ ?_⟩
  obtain ⟨m, hm⟩ := hu.2 p.1; obtain ⟨n, hn⟩ := hv.2 p.2
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (le_max_left m n)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right m n)
  refine ⟨max m n, hm.trans ?_, hn.trans ?_⟩
  · change m • u ≤ max m n • u
    rw [hc, add_nsmul]; exact le_add_of_nonneg_right (nsmul_nonneg hu.1 c)
  · change n • v ≤ max m n • v
    rw [hd, add_nsmul]; exact le_add_of_nonneg_right (nsmul_nonneg hv.1 d)

/-- Finite products of strong order units are strong order units in `∀ i, G i`. -/
theorem Order.IsStrongOrderUnit.pi_of_finite {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, AddGroup (G i)] [∀ i, Lattice (G i)] [∀ i, AddLeftMono (G i)] {u : ∀ i, G i}
    (hu : ∀ i, Order.IsStrongOrderUnit (u i)) :
    Order.IsStrongOrderUnit u := by
  cases nonempty_fintype ι
  refine ⟨fun i ↦ (hu i).1, fun x ↦ ?_⟩
  choose f hf using fun i ↦ (hu i).2 (x i)
  refine ⟨Finset.univ.sup f, fun i ↦ (hf i).trans ?_⟩
  obtain ⟨c, hEq⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (Finset.mem_univ i))
  change f i • u i ≤ (Finset.univ.sup f) • u i
  rw [hEq, add_nsmul]
  exact le_add_of_nonneg_right (nsmul_nonneg (hu i).1 c)

/-- In the infinite product `ℕ → ℤ`, the constant sequence `1` is not a strong order unit. -/
theorem Order.not_isStrongOrderUnit_const_one_nat_int :
    ¬ Order.IsStrongOrderUnit (fun _ : ℕ ↦ (1 : ℤ)) := by
  rintro ⟨_, h⟩
  obtain ⟨N, hN⟩ := h (fun k : ℕ ↦ (k + 1 : ℤ))
  have hle : (N + 1 : ℤ) ≤ N • (1 : ℤ) := (le_abs_self _).trans (hN N)
  simp only [nsmul_eq_mul, mul_one] at hle; omega

end ProductStrongUnits

namespace AddSubgroup

section BoundedPi

variable {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)] [∀ i, Lattice (G i)]
  [∀ i, AddLeftMono (G i)] [∀ i, AddRightMono (G i)]

/-- Bounded product subgroup of `∀ i, G i` consisting of families uniformly bounded in absolute
value by `n • u` for some `n : ℕ`. -/
def boundedPi (u : ∀ i, G i) : AddSubgroup (∀ i, G i) where
  carrier := {x : ∀ i, G i | ∃ n : ℕ, ∀ i, |x i| ≤ n • u i}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' {x y} := by
    rintro ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n + m, fun i ↦ ?_⟩
    calc |x i + y i| ≤ |x i| + |y i| + |x i| := abs_add_le_triple (x i) (y i)
      _ ≤ m • u i + n • u i + m • u i := add_le_add (add_le_add (hm i) (hn i)) (hm i)
      _ = (m + n + m) • u i := by rw [add_nsmul, add_nsmul]
  neg_mem' {x} := by rintro ⟨n, hn⟩; exact ⟨n, fun i ↦ by simpa [abs_neg] using hn i⟩

/-- Membership characterization of `AddSubgroup.boundedPi u`. -/
@[simp, grind =] theorem mem_boundedPi_iff {u x : ∀ i, G i} :
    x ∈ boundedPi u ↔ ∃ n : ℕ, ∀ i, |x i| ≤ n • u i := Iff.rfl

/-- Definitional unfolding of `AddSubgroup.boundedPi u`. -/
lemma boundedPi_def (u : ∀ i, G i) :
    boundedPi u =
      { carrier := {x : ∀ i, G i | ∃ n : ℕ, ∀ i, |x i| ≤ n • u i}
        zero_mem' := (boundedPi u).zero_mem'
        add_mem' := (boundedPi u).add_mem'
        neg_mem' := (boundedPi u).neg_mem' } := rfl

/-- `AddSubgroup.boundedPi u` is closed under coordinatewise binary suprema. -/
theorem sup_mem_boundedPi {u x y : ∀ i, G i} (hx : x ∈ boundedPi u)
    (hy : y ∈ boundedPi u) : x ⊔ y ∈ boundedPi u := by
  obtain ⟨m, hm⟩ := hx; obtain ⟨n, hn⟩ := hy
  refine ⟨m + n, fun i ↦ ?_⟩
  have hmu : 0 ≤ m • u i := (abs_nonneg (x i)).trans (hm i)
  have hnu : 0 ≤ n • u i := (abs_nonneg (y i)).trans (hn i)
  refine sup_le ?_ ?_
  · rw [Pi.sup_apply, add_nsmul]
    exact sup_le (((le_abs_self _).trans (hm i)).trans (le_add_of_nonneg_right hnu))
      (((le_abs_self _).trans (hn i)).trans (le_add_of_nonneg_left hmu))
  · rw [Pi.sup_apply, neg_sup, add_nsmul]
    exact inf_le_of_left_le (((neg_le_abs _).trans (hm i)).trans (le_add_of_nonneg_right hnu))

/-- `AddSubgroup.boundedPi u` is closed under coordinatewise binary infima. -/
theorem inf_mem_boundedPi {u x y : ∀ i, G i} (hx : x ∈ boundedPi u)
    (hy : y ∈ boundedPi u) : x ⊓ y ∈ boundedPi u := by
  convert neg_mem (sup_mem_boundedPi (neg_mem hx) (neg_mem hy)) using 1
  ext i; simp [neg_sup]

/-- Coordinatewise lattice structure on `AddSubgroup.boundedPi u`. -/
instance instLatticeBoundedPi (u : ∀ i, G i) : Lattice (boundedPi u) where
  sup a b := ⟨a.val ⊔ b.val, sup_mem_boundedPi a.property b.property⟩
  inf a b := ⟨a.val ⊓ b.val, inf_mem_boundedPi a.property b.property⟩
  le_sup_left a b := le_sup_left (a := a.val) (b := b.val)
  le_sup_right a b := le_sup_right (a := a.val) (b := b.val)
  sup_le _ _ _ h1 h2 i := sup_le (h1 i) (h2 i)
  inf_le_left a b := inf_le_left (a := a.val) (b := b.val)
  inf_le_right a b := inf_le_right (a := a.val) (b := b.val)
  le_inf _ _ _ h1 h2 i := le_inf (h1 i) (h2 i)

/-- Coercion of a binary supremum in `AddSubgroup.boundedPi u` to `∀ i, G i`. -/
@[simp, grind =] lemma coe_sup_boundedPi (u : ∀ i, G i) (a b : boundedPi u) :
    ((a ⊔ b : boundedPi u) : ∀ i, G i) = (a : ∀ i, G i) ⊔ (b : ∀ i, G i) := rfl

/-- Coercion of a binary infimum in `AddSubgroup.boundedPi u` to `∀ i, G i`. -/
@[simp, grind =] lemma coe_inf_boundedPi (u : ∀ i, G i) (a b : boundedPi u) :
    ((a ⊓ b : boundedPi u) : ∀ i, G i) = (a : ∀ i, G i) ⊓ (b : ∀ i, G i) := rfl

/-- Left translation monotonicity on `AddSubgroup.boundedPi u`. -/
instance instAddLeftMonoBoundedPi (u : ∀ i, G i) : AddLeftMono (boundedPi u) where
  elim a _ _ h i := add_le_add_right (h i) (a.val i)

/-- Right translation monotonicity on `AddSubgroup.boundedPi u`. -/
instance instAddRightMonoBoundedPi (u : ∀ i, G i) : AddRightMono (boundedPi u) where
  elim a _ _ h i := add_le_add_left (h i) (a.val i)

/-- Subtype inclusion `AddSubgroup.boundedPi u → ∀ i, G i` as a `LatticeAddMonoidHom`. -/
def boundedPiSubtypeHom (u : ∀ i, G i) : LatticeAddMonoidHom (boundedPi u) (∀ i, G i) :=
  ⟨(boundedPi u).subtype, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Evaluation of `AddSubgroup.boundedPiSubtypeHom u`. -/
@[simp, grind =] lemma boundedPiSubtypeHom_apply (u : ∀ i, G i) (x : boundedPi u) :
    boundedPiSubtypeHom u x = (x : ∀ i, G i) := rfl

/-- Coordinate projection `AddSubgroup.boundedPi u → G j` as a `LatticeAddMonoidHom`. -/
def boundedPiProj (u : ∀ i, G i) (j : ι) : LatticeAddMonoidHom (boundedPi u) (G j) :=
  (LatticeAddMonoidHom.proj G j).comp (boundedPiSubtypeHom u)

/-- Evaluation of the coordinate projection `AddSubgroup.boundedPiProj u j`. -/
@[simp, grind =] lemma boundedPiProj_apply (u : ∀ i, G i) (j : ι) (x : boundedPi u) :
    boundedPiProj u j x = (x : ∀ i, G i) j := rfl

/-- Distinguished order unit `u` inside `AddSubgroup.boundedPi u` when `0 ≤ u i` for all `i`. -/
def boundedPiUnit {u : ∀ i, G i} (hu : ∀ i, 0 ≤ u i) : boundedPi u :=
  ⟨u, 1, fun i ↦ by rw [one_nsmul, abs_of_nonneg (hu i)]⟩

/-- Coercion of `AddSubgroup.boundedPiUnit hu` to `∀ i, G i`. -/
@[simp, grind =] lemma coe_boundedPiUnit {u : ∀ i, G i} (hu : ∀ i, 0 ≤ u i) :
    ((boundedPiUnit hu : boundedPi u) : ∀ i, G i) = u := rfl

/-- `AddSubgroup.boundedPiUnit hu` is a strong order unit of `AddSubgroup.boundedPi u`. -/
theorem isStrongOrderUnit_boundedPiUnit {u : ∀ i, G i} (hu : ∀ i, 0 ≤ u i) :
    Order.IsStrongOrderUnit (boundedPiUnit hu) :=
  ⟨hu, fun x ↦ let ⟨n, hn⟩ := x.property; ⟨n, fun i ↦ hn i⟩⟩

/-- Universal lift into `AddSubgroup.boundedPi u` of a family of unital `LatticeAddMonoidHom`s out
of `(K, v)` with strong order unit `v`. -/
def boundedPiLift {K : Type*} [AddGroup K] [Lattice K] {v : K} (hv : Order.IsStrongOrderUnit v)
    {u : ∀ i, G i} (f : ∀ i, LatticeAddMonoidHom K (G i)) (hf : ∀ i, f i v = u i) :
    LatticeAddMonoidHom K (boundedPi u) where
  toFun k := ⟨fun i ↦ f i k, by
    obtain ⟨n, hn⟩ := hv.2 k
    refine ⟨n, fun i ↦ ?_⟩
    calc |f i k| = f i |k| := (LatticeHomClass.map_abs (f i) k).symm
      _ ≤ f i (n • v) := OrderHomClass.mono (f i) hn
      _ = n • u i := by rw [map_nsmul, hf i]⟩
  map_zero' := Subtype.ext (funext fun i ↦ map_zero (f i))
  map_add' a b := Subtype.ext (funext fun i ↦ map_add (f i) a b)
  map_sup' a b := Subtype.ext (funext fun i ↦ SupHomClass.map_sup (f i) a b)
  map_inf' a b := Subtype.ext (funext fun i ↦ InfHomClass.map_inf (f i) a b)

/-- Coordinate evaluation of `AddSubgroup.boundedPiLift hv f hf`. -/
@[simp, grind =] lemma coe_boundedPiLift_apply {K : Type*} [AddGroup K] [Lattice K] {v : K}
    (hv : Order.IsStrongOrderUnit v) {u : ∀ i, G i} (f : ∀ i, LatticeAddMonoidHom K (G i))
    (hf : ∀ i, f i v = u i) (k : K) (i : ι) :
    (boundedPiLift hv f hf k : ∀ j, G j) i = f i k := rfl

/-- `AddSubgroup.boundedPiLift hv f hf` sends the unit `v` to `AddSubgroup.boundedPiUnit hu`. -/
@[simp, grind =] lemma boundedPiLift_unit {K : Type*} [AddGroup K] [Lattice K] {v : K}
    (hv : Order.IsStrongOrderUnit v) {u : ∀ i, G i} (hu : ∀ i, 0 ≤ u i)
    (f : ∀ i, LatticeAddMonoidHom K (G i)) (hf : ∀ i, f i v = u i) :
    boundedPiLift hv f hf v = boundedPiUnit hu :=
  Subtype.ext (funext hf)

end BoundedPi

end AddSubgroup

/-- Dedicated pair carrier for the lexicographic $\ell$-group extension of a linearly ordered
group `G` by a lattice-ordered group `H`, transporting `AddGroup` and `PartialOrder` via `G ×ₗ H`
without creating a `Max`/`Min` diamond with `Prod.Lex.instLinearOrder`. -/
structure LexLatticeProd (G H : Type*) where
  /-- First (dominating) coordinate in `G`. -/
  fst : G
  /-- Second (fiber) coordinate in `H`. -/
  snd : H

namespace LexLatticeProd

/-- Coordinatewise extensionality for `LexLatticeProd G H`. -/
@[ext] theorem ext {G H : Type*} {p q : LexLatticeProd G H} (h₁ : p.fst = q.fst)
    (h₂ : p.snd = q.snd) : p = q := by cases p; cases q; cases h₁; cases h₂; rfl

/-- Canonical equivalence between `LexLatticeProd G H` and `G ×ₗ H`. -/
def equivProdLex (G H : Type*) : LexLatticeProd G H ≃ G ×ₗ H where
  toFun p := toLex (p.fst, p.snd)
  invFun q := ⟨(ofLex q).1, (ofLex q).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `LexLatticeProd.equivProdLex G H`. -/
@[simp, grind =] lemma equivProdLex_apply {G H : Type*} (p : LexLatticeProd G H) :
    equivProdLex G H p = toLex (p.fst, p.snd) := rfl

/-- Inverse evaluation of `LexLatticeProd.equivProdLex G H`. -/
@[simp, grind =] lemma equivProdLex_symm_apply {G H : Type*} (q : G ×ₗ H) :
    (equivProdLex G H).symm q = ⟨(ofLex q).1, (ofLex q).2⟩ := rfl

section AddGroup

variable {G H : Type*} [AddGroup G] [AddGroup H]

/-- Coordinatewise zero on `LexLatticeProd G H`. -/
instance instZero : Zero (LexLatticeProd G H) := ⟨⟨0, 0⟩⟩

/-- Coordinatewise addition on `LexLatticeProd G H`. -/
instance instAdd : Add (LexLatticeProd G H) := ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩

/-- Coordinatewise negation on `LexLatticeProd G H`. -/
instance instNeg : Neg (LexLatticeProd G H) := ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩

/-- Coordinatewise subtraction on `LexLatticeProd G H`. -/
instance instSub : Sub (LexLatticeProd G H) := ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩

/-- First coordinate of `0` in `LexLatticeProd G H`. -/
@[simp, grind =] lemma zero_fst : (0 : LexLatticeProd G H).fst = 0 := rfl

/-- Second coordinate of `0` in `LexLatticeProd G H`. -/
@[simp, grind =] lemma zero_snd : (0 : LexLatticeProd G H).snd = 0 := rfl

/-- First coordinate of `p + q` in `LexLatticeProd G H`. -/
@[simp, grind =] lemma add_fst (p q : LexLatticeProd G H) : (p + q).fst = p.fst + q.fst := rfl

/-- Second coordinate of `p + q` in `LexLatticeProd G H`. -/
@[simp, grind =] lemma add_snd (p q : LexLatticeProd G H) : (p + q).snd = p.snd + q.snd := rfl

/-- First coordinate of `-p` in `LexLatticeProd G H`. -/
@[simp, grind =] lemma neg_fst (p : LexLatticeProd G H) : (-p).fst = -p.fst := rfl

/-- Second coordinate of `-p` in `LexLatticeProd G H`. -/
@[simp, grind =] lemma neg_snd (p : LexLatticeProd G H) : (-p).snd = -p.snd := rfl

/-- First coordinate of `p - q` in `LexLatticeProd G H`. -/
@[simp, grind =] lemma sub_fst (p q : LexLatticeProd G H) : (p - q).fst = p.fst - q.fst := rfl

/-- Second coordinate of `p - q` in `LexLatticeProd G H`. -/
@[simp, grind =] lemma sub_snd (p q : LexLatticeProd G H) : (p - q).snd = p.snd - q.snd := rfl

/-- Coordinatewise `AddGroup` structure on `LexLatticeProd G H` transported from `G ×ₗ H`. -/
instance instAddGroup : AddGroup (LexLatticeProd G H) :=
  let _ : SMul ℕ (LexLatticeProd G H) := ⟨fun n p ↦ ⟨n • p.fst, n • p.snd⟩⟩
  let _ : SMul ℤ (LexLatticeProd G H) := ⟨fun z p ↦ ⟨z • p.fst, z • p.snd⟩⟩
  (equivProdLex G H).injective.addGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- First coordinate of `n • p` in `LexLatticeProd G H`. -/
@[simp, grind =] lemma nsmul_fst (n : ℕ) (p : LexLatticeProd G H) : (n • p).fst = n • p.fst := rfl

/-- Second coordinate of `n • p` in `LexLatticeProd G H`. -/
@[simp, grind =] lemma nsmul_snd (n : ℕ) (p : LexLatticeProd G H) : (n • p).snd = n • p.snd := rfl

/-- First coordinate of `z • p` in `LexLatticeProd G H`. -/
@[simp, grind =] lemma zsmul_fst (z : ℤ) (p : LexLatticeProd G H) : (z • p).fst = z • p.fst := rfl

/-- Second coordinate of `z • p` in `LexLatticeProd G H`. -/
@[simp, grind =] lemma zsmul_snd (z : ℤ) (p : LexLatticeProd G H) : (z • p).snd = z • p.snd := rfl

end AddGroup

/-- Coordinatewise `AddCommGroup` structure on `LexLatticeProd G H`. -/
instance instAddCommGroup {G H : Type*} [AddCommGroup G] [AddCommGroup H] :
    AddCommGroup (LexLatticeProd G H) where
  add_comm p q := ext (add_comm p.fst q.fst) (add_comm p.snd q.snd)

section Lattice

variable {G H : Type*} [LinearOrder G] [Lattice H]

/-- Lexicographic `PartialOrder` on `LexLatticeProd G H` lifted directly from `G ×ₗ H`. -/
instance instPartialOrder : PartialOrder (LexLatticeProd G H) :=
  PartialOrder.lift (equivProdLex G H) (equivProdLex G H).injective

/-- Lexicographic `≤` characterization on `LexLatticeProd G H`. -/
@[simp, grind =] theorem le_iff {p q : LexLatticeProd G H} :
    p ≤ q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧ p.snd ≤ q.snd := Prod.Lex.toLex_le_toLex

/-- Lexicographic `<` characterization on `LexLatticeProd G H`. -/
@[simp, grind =] theorem lt_iff {p q : LexLatticeProd G H} :
    p < q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧ p.snd < q.snd := Prod.Lex.toLex_lt_toLex

/-- Lexicographic `Lattice` structure on `LexLatticeProd G H` extending the lifted partial order. -/
instance instLattice : Lattice (LexLatticeProd G H) where
  __ := instPartialOrder
  sup p q := if p.fst < q.fst then q else if q.fst < p.fst then p else ⟨p.fst, p.snd ⊔ q.snd⟩
  inf p q := if p.fst < q.fst then p else if q.fst < p.fst then q else ⟨p.fst, p.snd ⊓ q.snd⟩
  le_sup_left p q := by
    split_ifs with h1 h2
    exacts [le_iff.mpr (Or.inl h1), le_rfl, le_iff.mpr (Or.inr ⟨rfl, le_sup_left⟩)]
  le_sup_right p q := by
    split_ifs with h1 h2
    exacts [le_rfl, le_iff.mpr (Or.inl h2),
      le_iff.mpr (Or.inr ⟨(le_antisymm (not_lt.mp h2) (not_lt.mp h1)).symm, le_sup_right⟩)]
  sup_le p q r hpr hqr := by
    split_ifs with h1 h2
    · exact hqr
    · exact hpr
    · have heq : p.fst = q.fst := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      rcases le_iff.mp hpr with h1' | ⟨e1, h1'⟩
      · exact le_iff.mpr (Or.inl h1')
      · rcases le_iff.mp hqr with h2' | ⟨_, h2'⟩
        · exact le_iff.mpr (Or.inl (heq.trans_lt h2'))
        · exact le_iff.mpr (Or.inr ⟨e1, sup_le h1' h2'⟩)
  inf_le_left p q := by
    split_ifs with h1 h2
    exacts [le_rfl, le_iff.mpr (Or.inl h2), le_iff.mpr (Or.inr ⟨rfl, inf_le_left⟩)]
  inf_le_right p q := by
    split_ifs with h1 h2
    exacts [le_iff.mpr (Or.inl h1), le_rfl,
      le_iff.mpr (Or.inr ⟨le_antisymm (not_lt.mp h2) (not_lt.mp h1), inf_le_right⟩)]
  le_inf r p q hrp hrq := by
    split_ifs with h1 h2
    · exact hrp
    · exact hrq
    · have heq : p.fst = q.fst := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      rcases le_iff.mp hrp with h1' | ⟨e1, h1'⟩
      · exact le_iff.mpr (Or.inl h1')
      · rcases le_iff.mp hrq with h2' | ⟨_, h2'⟩
        · exact le_iff.mpr (Or.inl (h2'.trans_eq heq.symm))
        · exact le_iff.mpr (Or.inr ⟨e1, le_inf h1' h2'⟩)

/-- Definitional formula for binary suprema in `LexLatticeProd G H`. -/
lemma sup_def (p q : LexLatticeProd G H) :
    p ⊔ q = if p.fst < q.fst then q else if q.fst < p.fst then p else ⟨p.fst, p.snd ⊔ q.snd⟩ := rfl

/-- Definitional formula for binary infima in `LexLatticeProd G H`. -/
lemma inf_def (p q : LexLatticeProd G H) :
    p ⊓ q = if p.fst < q.fst then p else if q.fst < p.fst then q else ⟨p.fst, p.snd ⊓ q.snd⟩ := rfl

/-- When `p.fst < q.fst`, `p ⊔ q = q` in `LexLatticeProd G H`. -/
theorem sup_of_lt {p q : LexLatticeProd G H} (h : p.fst < q.fst) : p ⊔ q = q :=
  sup_eq_right.mpr (le_iff.mpr (Or.inl h))

/-- When `q.fst < p.fst`, `p ⊔ q = p` in `LexLatticeProd G H`. -/
theorem sup_of_gt {p q : LexLatticeProd G H} (h : q.fst < p.fst) : p ⊔ q = p :=
  sup_eq_left.mpr (le_iff.mpr (Or.inl h))

/-- Fiberwise supremum `⟨g, h₁⟩ ⊔ ⟨g, h₂⟩ = ⟨g, h₁ ⊔ h₂⟩`. -/
@[simp, grind =] theorem sup_same (g : G) (h₁ h₂ : H) :
    (⟨g, h₁⟩ : LexLatticeProd G H) ⊔ ⟨g, h₂⟩ = ⟨g, h₁ ⊔ h₂⟩ := by simp [sup_def]

/-- When `p.fst < q.fst`, `p ⊓ q = p` in `LexLatticeProd G H`. -/
theorem inf_of_lt {p q : LexLatticeProd G H} (h : p.fst < q.fst) : p ⊓ q = p :=
  inf_eq_left.mpr (le_iff.mpr (Or.inl h))

/-- When `q.fst < p.fst`, `p ⊓ q = q` in `LexLatticeProd G H`. -/
theorem inf_of_gt {p q : LexLatticeProd G H} (h : q.fst < p.fst) : p ⊓ q = q :=
  inf_eq_right.mpr (le_iff.mpr (Or.inl h))

/-- Fiberwise infimum `⟨g, h₁⟩ ⊓ ⟨g, h₂⟩ = ⟨g, h₁ ⊓ h₂⟩`. -/
@[simp, grind =] theorem inf_same (g : G) (h₁ h₂ : H) :
    (⟨g, h₁⟩ : LexLatticeProd G H) ⊓ ⟨g, h₂⟩ = ⟨g, h₁ ⊓ h₂⟩ := by simp [inf_def]

end Lattice

section MorphismsAndLGroup

variable {G H : Type*} [AddGroup G] [LinearOrder G] [AddGroup H] [Lattice H]

/-- Order-preserving additive equivalence `LexLatticeProd G H ≃+o G ×ₗ H`. -/
def orderAddEquivProdLex : LexLatticeProd G H ≃+o G ×ₗ H where
  toEquiv := equivProdLex G H
  map_add' _ _ := rfl
  map_le_map_iff' := Iff.rfl

/-- Forward evaluation of `LexLatticeProd.orderAddEquivProdLex`. -/
@[simp, grind =] lemma orderAddEquivProdLex_apply (p : LexLatticeProd G H) :
    orderAddEquivProdLex p = toLex (p.fst, p.snd) := rfl

/-- Inverse evaluation of `LexLatticeProd.orderAddEquivProdLex`. -/
@[simp, grind =] lemma orderAddEquivProdLex_symm_apply (q : G ×ₗ H) :
    orderAddEquivProdLex.symm q = ⟨(ofLex q).1, (ofLex q).2⟩ := rfl

/-- Left addition is monotone on `LexLatticeProd G H`, transported from `G ×ₗ H`. -/
instance instAddLeftMono [AddLeftMono G] [AddLeftMono H] : AddLeftMono (LexLatticeProd G H) where
  elim c _ _ hxy := add_le_add_right (α := G ×ₗ H) hxy (orderAddEquivProdLex c)

/-- Right addition is monotone on `LexLatticeProd G H`, transported from `G ×ₗ H`. -/
instance instAddRightMono [AddRightMono G] [AddRightMono H] :
    AddRightMono (LexLatticeProd G H) where
  elim c _ _ hxy := add_le_add_left (α := G ×ₗ H) hxy (orderAddEquivProdLex c)

variable (G H) in
/-- First coordinate projection `LexLatticeProd G H → G` as a `LatticeAddMonoidHom`. -/
def fstHom : LatticeAddMonoidHom (LexLatticeProd G H) G where
  toFun := fst
  map_zero' := rfl
  map_add' _ _ := rfl
  map_sup' p q := by
    rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
    · rw [sup_of_lt hlt, sup_eq_right.mpr hlt.le]
    · cases p; cases q; dsimp only at heq; subst heq; rw [sup_same, sup_idem]
    · rw [sup_of_gt hgt, sup_eq_left.mpr hgt.le]
  map_inf' p q := by
    rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
    · rw [inf_of_lt hlt, inf_eq_left.mpr hlt.le]
    · cases p; cases q; dsimp only at heq; subst heq; rw [inf_same, inf_idem]
    · rw [inf_of_gt hgt, inf_eq_right.mpr hgt.le]

variable (G H) in
/-- Fiber inclusion `h ↦ ⟨0, h⟩` into `LexLatticeProd G H` as a `LatticeAddMonoidHom`. -/
def inrHom : LatticeAddMonoidHom H (LexLatticeProd G H) where
  toFun h := ⟨0, h⟩
  map_zero' := rfl
  map_add' _ _ := ext (add_zero (0 : G)).symm rfl
  map_sup' a b := (sup_same (0 : G) a b).symm
  map_inf' a b := (inf_same (0 : G) a b).symm

/-- Evaluation of the first coordinate projection `LexLatticeProd.fstHom G H`. -/
@[simp, grind =] lemma fstHom_apply (p : LexLatticeProd G H) : fstHom G H p = p.fst := rfl

/-- Evaluation of the fiber inclusion `LexLatticeProd.inrHom G H`. -/
@[simp, grind =] lemma inrHom_apply (h : H) : inrHom G H h = ⟨0, h⟩ := rfl

/-- The first projection `LexLatticeProd.fstHom G H` is surjective. -/
theorem fstHom_surjective : Function.Surjective (fstHom G H) := fun g ↦ ⟨⟨g, 0⟩, rfl⟩

/-- The fiber inclusion `LexLatticeProd.inrHom G H` is injective. -/
theorem inrHom_injective : Function.Injective (inrHom G H) := fun _ _ h ↦ congrArg snd h

/-- Exactness at `LexLatticeProd G H`: `range (inrHom G H) = ker (fstHom G H)`. -/
theorem range_inrHom_eq_ker_fstHom :
    (inrHom G H).toAddMonoidHom.range = (fstHom G H).toAddMonoidHom.ker := by
  ext p
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, LatticeAddMonoidHom.toAddMonoidHom_apply]
  exact ⟨by rintro ⟨_, rfl⟩; rfl, fun hp ↦ ⟨p.snd, ext hp.symm rfl⟩⟩

/-- If `u > 0` is a strong order unit of `G`, then `⟨u, h⟩` is a strong order unit of
`LexLatticeProd G H` for every `h : H`. -/
theorem isStrongOrderUnit_mk_of_pos [AddLeftMono G] {u : G} (hu : Order.IsStrongOrderUnit u)
    (hpos : 0 < u) (h : H) : Order.IsStrongOrderUnit (⟨u, h⟩ : LexLatticeProd G H) := by
  refine ⟨le_iff.mpr (Or.inl hpos), fun p ↦ ?_⟩
  obtain ⟨n, hn⟩ := hu.2 p.fst
  refine ⟨n + 1, le_iff.mpr (Or.inl ?_)⟩
  have hfst : |p|.fst = |p.fst| := LatticeHomClass.map_abs (fstHom G H) p
  calc |p|.fst = |p.fst| := hfst
    _ ≤ n • u := hn
    _ < n • u + u := lt_add_of_pos_right (n • u) hpos
    _ = (n + 1) • u := (succ_nsmul u n).symm

/-- When `G` is nontrivial, `⟨u, h⟩` is a strong order unit of `LexLatticeProd G H` iff `u` is a
strong order unit of `G`. -/
theorem isStrongOrderUnit_mk_iff [AddLeftMono G] [AddRightMono G] [Nontrivial G] {u : G} {h : H} :
    Order.IsStrongOrderUnit (⟨u, h⟩ : LexLatticeProd G H) ↔ Order.IsStrongOrderUnit u :=
  ⟨fun huH ↦ huH.map_surjective (fstHom G H) fstHom_surjective,
   fun hu ↦ isStrongOrderUnit_mk_of_pos hu hu.pos h⟩

end MorphismsAndLGroup

end LexLatticeProd
