module

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Algebra.Quotient
public import Mathlib.Basic.SetLike.Basic

/-!
# Right Krasner Hypermodules, Subhypermodules, Quotients, and the First Isomorphism Theorem

Building on `PaperLib.Algebra.Hyperstructure.KrasnerHyperring`, this module develops right
Krasner hypermodules with single-valued external action `rsmul : M → R → M`:

1. **Right Krasner hypermodules (`KrasnerHypermodule`, `UnitalKrasnerHypermodule`)**: derived
   `zero_rsmul`, sign laws (`neg_rsmul`, `rsmul_neg`), setwise and list distributivity, regular
   self-hypermodule instances, `compHom`, and `DiscreteHyper` lifts of right `R`-modules.
2. **Subhypermodules and simplicity (`Subhypermodule`, `KrasnerHypermodule.IsSimple`)**: `ofSub`,
   induced hypermodule structures on `↥N`, constructive `CompleteLattice (Subhypermodule R M)`,
   cyclic subhypermodules `m R` (`Subhypermodule.cyclic`), total scalar image `M R`
   (`Subhypermodule.topRsmul`), and Jacobson simplicity (`∀ m ≠ 0, m R = M`).
3. **Strong morphisms, quotients, and the First Isomorphism Theorem (`HypermoduleHom`,
   `HypermoduleEquiv`, `Subhypermodule.Quotient`)**: `mkOfHadd`, `ofBijective`,
   `HypermoduleEquiv.isSimple_iff`, `M ⧸ K` (`mkQ`, `liftQ`), and
   `HypermoduleHom.quotientKerEquivRange` / `HypermoduleHom.quotientKerEquivOfSurjective`.

## Main declarations
- `KrasnerHypermodule`, `UnitalKrasnerHypermodule`, `KrasnerHypermodule.zero_rsmul`,
  `KrasnerHypermodule.neg_rsmul`, `KrasnerHypermodule.rsmul_neg`,
  `KrasnerHypermodule.image_rsmul_haddSet`, `KrasnerHypermodule.image_haddSet_rsmul`,
  `KrasnerHypermodule.image_rsmul_haddList`, `KrasnerHypermodule.image_haddList_rsmul`,
  `KrasnerHypermodule.instSelfKrasnerHypermodule`,
  `KrasnerHypermodule.instSelfUnitalKrasnerHypermodule`, `KrasnerHypermodule.compHom`,
  `DiscreteHyper.instKrasnerHypermodule`, `DiscreteHyper.instUnitalKrasnerHypermodule`,
  `DiscreteHyper.instCommModule`.
- `Subhypermodule`, `Subhypermodule.ofSub`, `Subhypermodule.instCompleteLattice`,
  `Subhypermodule.cyclic`, `Subhypermodule.topRsmul`, `KrasnerHypermodule.IsSimple`,
  `KrasnerHypermodule.isSimple_iff_cyclic_eq_top`.
- `HypermoduleHom`, `HypermoduleEquiv`, `HypermoduleEquiv.ofBijective`,
  `HypermoduleEquiv.isSimple_iff`, `Subhypermodule.Quotient`, `Subhypermodule.mkQ`,
  `Subhypermodule.liftQ`, `HypermoduleHom.quotientKerEquivRange`,
  `HypermoduleHom.quotientKerEquivOfSurjective`.

## References

* Bijan Davvaz, Amartya Goswami, Karin-Therese Howell, *Primitive hyperideals and hyperstructure
  spaces of hyperrings*, arXiv:2212.14770 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
universe u v w u'

/-! ### Section 1: Right Krasner Hypermodules and Derived Scalar Calculus -/
/-- A right Krasner `R`-hypermodule over a `NonUnitalKrasnerHyperring R`: an additive canonical
hypergroup `M` with single-valued `rsmul : M → R → M` distributing bilaterally over hyperaddition,
associating with multiplication in `R`, and satisfying `rsmul m 0 = 0`. -/
class KrasnerHypermodule (R : Type u) (M : Type v) [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] where
  /-- Single-valued right scalar action `m · r` of `R` on `M`. -/
  rsmul : M → R → M
  /-- Right scalar multiplication distributes over hyperaddition in `M`. -/
  hadd_rsmul : ∀ (m₁ m₂ : M) (r : R),
    (rsmul · r) '' HyperAdd.hadd m₁ m₂ = HyperAdd.hadd (rsmul m₁ r) (rsmul m₂ r)
  /-- Right scalar multiplication distributes over hyperaddition in `R`. -/
  rsmul_hadd : ∀ (m : M) (r₁ r₂ : R),
    rsmul m '' HyperAdd.hadd r₁ r₂ = HyperAdd.hadd (rsmul m r₁) (rsmul m r₂)
  /-- Associativity of right scalar multiplication with multiplication in `R`. -/
  rsmul_mul : ∀ (m : M) (r₁ r₂ : R), rsmul m (r₁ * r₂) = rsmul (rsmul m r₁) r₂
  /-- Right absorption of `0 : R` by every element of `M`. -/
  rsmul_zero : ∀ m : M, rsmul m (0 : R) = 0
attribute [simp, grind =] KrasnerHypermodule.rsmul_zero
/-- A unital right Krasner `R`-hypermodule over a `KrasnerHyperring R` (`rsmul m 1 = m`). -/
class UnitalKrasnerHypermodule (R : Type u) (M : Type v) [KrasnerHyperring R]
    [AddCanonicalHypergroup M] extends KrasnerHypermodule R M where
  /-- Right identity law `m · 1 = m` for `1 : R`. -/
  rsmul_one : ∀ m : M, rsmul m (1 : R) = m
attribute [simp, grind =] UnitalKrasnerHypermodule.rsmul_one

namespace KrasnerHypermodule
section BasicCalculus
variable {R : Type u} {M : Type v} [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
  [KrasnerHypermodule R M]
/-- Left absorption `0 · r = (0 · 0) · r = 0 · (0 * r) = 0 · 0 = 0`. -/
@[simp, grind =] theorem zero_rsmul (r : R) : rsmul (0 : M) r = 0 := by
  rw [← rsmul_zero (R := R) (0 : M), ← rsmul_mul, zero_mul, rsmul_zero]

/-- Negation in `M` commutes with right scalar multiplication: `(-m) · r = -(m · r)`. -/
@[simp, grind =] theorem neg_rsmul (m : M) (r : R) : rsmul (-m) r = -rsmul m r := by
  have h0 : (0 : M) ∈ (rsmul · r) '' HyperAdd.hadd m (-m) :=
    ⟨0, Polygroup.zero_mem_hadd_neg m, zero_rsmul r⟩
  rwa [hadd_rsmul, Polygroup.zero_mem_hadd_iff] at h0

/-- Negation in `R` negates right scalar products: `m · (-r) = -(m · r)`. -/
@[simp, grind =] theorem rsmul_neg (m : M) (r : R) : rsmul m (-r) = -rsmul m r := by
  have h0 : (0 : M) ∈ rsmul m '' HyperAdd.hadd r (-r) :=
    ⟨0, Polygroup.zero_mem_hadd_neg r, rsmul_zero m⟩
  rwa [rsmul_hadd, Polygroup.zero_mem_hadd_iff] at h0

/-- Compatibility between negation on `M` and negation on `R`: `(-m) · r = m · (-r)`. -/
theorem neg_rsmul_eq_rsmul_neg (m : M) (r : R) : rsmul (-m) r = rsmul m (-r) :=
  (neg_rsmul m r).trans (rsmul_neg m r).symm

/-- Right scalar multiplication by `m : M` distributes over `haddSet` in `R`. -/
theorem image_rsmul_haddSet (m : M) (S₁ S₂ : Set R) :
    rsmul m '' haddSet S₁ S₂ = haddSet (rsmul m '' S₁) (rsmul m '' S₂) :=
  (⟨rsmul m, rsmul_zero m, rsmul_hadd m⟩ : HypergroupHom R M).image_haddSet S₁ S₂

/-- Right scalar multiplication by `r : R` distributes over `haddSet` in `M`. -/
theorem image_haddSet_rsmul (A B : Set M) (r : R) :
    (rsmul · r) '' haddSet A B = haddSet ((rsmul · r) '' A) ((rsmul · r) '' B) :=
  (⟨(rsmul · r), zero_rsmul r, fun m₁ m₂ ↦ hadd_rsmul m₁ m₂ r⟩ :
    HypergroupHom M M).image_haddSet A B

/-- Right scalar multiplication by `m : M` commutes with finite-list hypersums `haddList` in `R`. -/
theorem image_rsmul_haddList (m : M) (l : List R) :
    rsmul m '' haddList l = haddList (l.map (rsmul m)) :=
  (⟨rsmul m, rsmul_zero m, rsmul_hadd m⟩ : HypergroupHom R M).image_haddList l

/-- Right scalar multiplication by `r : R` commutes with finite-list hypersums `haddList` in `M`. -/
theorem image_haddList_rsmul (l : List M) (r : R) :
    (rsmul · r) '' haddList l = haddList (l.map (rsmul · r)) :=
  (⟨(rsmul · r), zero_rsmul r, fun m₁ m₂ ↦ hadd_rsmul m₁ m₂ r⟩ :
    HypergroupHom M M).image_haddList l
end BasicCalculus
section CanonicalConstructions
/-- Regular right `R`-hypermodule structure on `R` via `rsmul r s = r * s`. -/
instance instSelfKrasnerHypermodule {R : Type u} [NonUnitalKrasnerHyperring R] :
    KrasnerHypermodule R R where
  rsmul r s := r * s
  hadd_rsmul := NonUnitalKrasnerHyperring.hadd_mul
  rsmul_hadd := NonUnitalKrasnerHyperring.mul_hadd
  rsmul_mul r s₁ s₂ := (mul_assoc r s₁ s₂).symm
  rsmul_zero := mul_zero

@[simp, grind =] theorem rsmul_self_eq_mul {R : Type u} [NonUnitalKrasnerHyperring R] (r s : R) :
    rsmul r s = r * s := rfl

/-- Regular unital right `R`-hypermodule structure on a `KrasnerHyperring R`. -/
instance instSelfUnitalKrasnerHypermodule {R : Type u} [KrasnerHyperring R] :
    UnitalKrasnerHypermodule R R := { instSelfKrasnerHypermodule with rsmul_one := mul_one }

/-- Restriction of scalars along `φ : KrasnerHom R S` (`rsmul m r = rsmul m (φ r)`). -/
@[reducible] def compHom {R : Type u} {S : Type w} (M : Type v) [NonUnitalKrasnerHyperring R]
    [NonUnitalKrasnerHyperring S] [AddCanonicalHypergroup M] [KrasnerHypermodule S M]
    (φ : KrasnerHom R S) : KrasnerHypermodule R M where
  rsmul m r := rsmul m (φ r)
  hadd_rsmul m₁ m₂ r := hadd_rsmul m₁ m₂ (φ r)
  rsmul_hadd m r₁ r₂ := by
    change (rsmul m ∘ φ) '' HyperAdd.hadd r₁ r₂ = HyperAdd.hadd (rsmul m (φ r₁)) (rsmul m (φ r₂))
    rw [Set.image_comp, φ.image_hadd, rsmul_hadd]
  rsmul_mul m r₁ r₂ := by rw [φ.map_mul, rsmul_mul]
  rsmul_zero m := by rw [φ.map_zero, rsmul_zero]
end CanonicalConstructions
end KrasnerHypermodule
namespace DiscreteHyper
/-- Discrete right Krasner hypermodule structure on `DiscreteHyper M` over `DiscreteHyper R`
induced by `Module Rᵐᵒᵖ M` (`rsmul ⟨m⟩ ⟨r⟩ = ⟨op r • m⟩`). -/
instance instKrasnerHypermodule {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] : KrasnerHypermodule (DiscreteHyper R) (DiscreteHyper M) where
  rsmul m r := ⟨MulOpposite.op r.val • m.val⟩
  hadd_rsmul := fun ⟨m₁⟩ ⟨m₂⟩ ⟨r⟩ ↦ by
    rw [hadd_mk, Set.image_singleton]
    exact congrArg singleton (DiscreteHyper.ext (smul_add (MulOpposite.op r) m₁ m₂))
  rsmul_hadd := fun ⟨m⟩ ⟨r₁⟩ ⟨r₂⟩ ↦ by
    rw [hadd_mk, Set.image_singleton]
    exact congrArg singleton (DiscreteHyper.ext (by rw [MulOpposite.op_add, add_smul]))
  rsmul_mul := fun ⟨m⟩ ⟨r₁⟩ ⟨r₂⟩ ↦
    DiscreteHyper.ext (by simp only [val_mul, MulOpposite.op_mul, mul_smul])
  rsmul_zero m := DiscreteHyper.ext (by
    change MulOpposite.op (0 : R) • m.val = 0; rw [MulOpposite.op_zero, zero_smul])

/-- Discrete `UnitalKrasnerHypermodule` structure induced by `Module Rᵐᵒᵖ M`. -/
instance instUnitalKrasnerHypermodule {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] : UnitalKrasnerHypermodule (DiscreteHyper R) (DiscreteHyper M) :=
  { instKrasnerHypermodule with rsmul_one := fun m ↦ DiscreteHyper.ext (one_smul Rᵐᵒᵖ m.val) }

@[simp, grind =] theorem val_rsmul {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (m : DiscreteHyper M) (r : DiscreteHyper R) :
    (KrasnerHypermodule.rsmul m r).val = MulOpposite.op r.val • m.val := rfl

@[simp, grind =] theorem rsmul_mk {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (m : M) (r : R) :
    KrasnerHypermodule.rsmul (⟨m⟩ : DiscreteHyper M) (⟨r⟩ : DiscreteHyper R) =
      ⟨MulOpposite.op r • m⟩ := rfl

/-- Helper constructing `UnitalKrasnerHypermodule (DiscreteHyper R) (DiscreteHyper M)` from
`Module R M` over `CommRing R` via `r • m` (`@[reducible] def`, avoiding `M = R` diamonds). -/
@[reducible] def instCommModule {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] : UnitalKrasnerHypermodule (DiscreteHyper R) (DiscreteHyper M) where
  rsmul m r := ⟨r.val • m.val⟩
  hadd_rsmul := fun ⟨m₁⟩ ⟨m₂⟩ ⟨r⟩ ↦ by
    rw [hadd_mk, Set.image_singleton]
    exact congrArg singleton (DiscreteHyper.ext (smul_add r m₁ m₂))
  rsmul_hadd := fun ⟨m⟩ ⟨r₁⟩ ⟨r₂⟩ ↦ by
    rw [hadd_mk, Set.image_singleton]
    exact congrArg singleton (DiscreteHyper.ext (add_smul r₁ r₂ m))
  rsmul_mul := fun ⟨m⟩ ⟨r₁⟩ ⟨r₂⟩ ↦ DiscreteHyper.ext (by
    change (r₁ * r₂) • m = r₂ • (r₁ • m); rw [mul_comm r₁ r₂, mul_smul])
  rsmul_zero m := DiscreteHyper.ext (zero_smul R m.val)
  rsmul_one m := DiscreteHyper.ext (one_smul R m.val)
end DiscreteHyper

/-! ### Section 2: Subhypermodules, Complete Lattice, Cyclic Generation, and Simplicity -/
/-- A subhypermodule of a right Krasner `R`-hypermodule `M`: an additive canonical subhypergroup
of `M` closed under right scalar multiplication by `R`. -/
structure Subhypermodule (R : Type u) (M : Type v) [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] where
  /-- Underlying carrier subset of `M`. -/
  carrier : Set M
  /-- The scalar zero belongs to `carrier`. -/
  zero_mem' : (0 : M) ∈ carrier
  /-- Closure under binary hyperaddition: `x, y ∈ carrier → hadd x y ⊆ carrier`. -/
  hadd_subset' : ∀ {x y : M}, x ∈ carrier → y ∈ carrier → HyperAdd.hadd x y ⊆ carrier
  /-- Closure under additive negation: `x ∈ carrier → -x ∈ carrier`. -/
  neg_mem' : ∀ {x : M}, x ∈ carrier → -x ∈ carrier
  /-- Closure under right scalar multiplication by `R`. -/
  rsmul_mem' : ∀ {m : M} (r : R), m ∈ carrier → KrasnerHypermodule.rsmul m r ∈ carrier

namespace Subhypermodule
section Basic
variable {R : Type u} {M : Type v} [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
  [KrasnerHypermodule R M]
/-- `SetLike` membership coercion on `Subhypermodule R M`. -/
instance instSetLike : SetLike (Subhypermodule R M) M where
  coe N := N.carrier
  coe_injective N₁ N₂ h := by cases N₁; cases N₂; congr

/-- Partial order on `Subhypermodule R M` ordered by carrier inclusion. -/
instance instPartialOrder : PartialOrder (Subhypermodule R M) := .ofSetLike (Subhypermodule R M)

/-- Extensionality for subhypermodules: equality holds iff elementwise membership agrees. -/
@[ext] theorem ext {N₁ N₂ : Subhypermodule R M} (h : ∀ x : M, x ∈ N₁ ↔ x ∈ N₂) : N₁ = N₂ :=
  SetLike.ext h

@[simp, grind =] theorem mem_carrier {N : Subhypermodule R M} {x : M} :
    x ∈ N.carrier ↔ x ∈ N := Iff.rfl

@[simp] theorem zero_mem (N : Subhypermodule R M) : (0 : M) ∈ N := N.zero_mem'

/-- Hyperaddition of two elements of `N` is contained in `N`. -/
theorem hadd_subset (N : Subhypermodule R M) {x y : M} (hx : x ∈ N) (hy : y ∈ N) :
    HyperAdd.hadd x y ⊆ N := N.hadd_subset' hx hy

/-- Any element of `hadd x y` with `x, y ∈ N` belongs to `N`. -/
theorem hadd_mem (N : Subhypermodule R M) {x y z : M} (hx : x ∈ N) (hy : y ∈ N)
    (hz : z ∈ HyperAdd.hadd x y) : z ∈ N := N.hadd_subset hx hy hz

/-- Negation closure of a subhypermodule `N`. -/
theorem neg_mem (N : Subhypermodule R M) {x : M} (hx : x ∈ N) : -x ∈ N := N.neg_mem' hx

@[simp, grind =] theorem neg_mem_iff {N : Subhypermodule R M} {x : M} : -x ∈ N ↔ x ∈ N :=
  ⟨fun h ↦ neg_neg x ▸ N.neg_mem h, N.neg_mem⟩

/-- Right scalar multiplication closure of a subhypermodule `N`. -/
theorem rsmul_mem (N : Subhypermodule R M) {m : M} (r : R) (hm : m ∈ N) :
    KrasnerHypermodule.rsmul m r ∈ N := N.rsmul_mem' r hm

/-- Subtraction-test constructor for `Subhypermodule R M` from `S.Nonempty`, `x + (-y) ⊆ S`, and
right `R`-action closure. -/
def ofSub (S : Set M) (hS : S.Nonempty)
    (hsub : ∀ {x y : M}, x ∈ S → y ∈ S → HyperAdd.hadd x (-y) ⊆ S)
    (hrsmul : ∀ {m : M} (r : R), m ∈ S → KrasnerHypermodule.rsmul m r ∈ S) :
    Subhypermodule R M where
  carrier := S
  zero_mem' := let ⟨m₀, hm₀⟩ := hS; hsub hm₀ hm₀ (Polygroup.zero_mem_hadd_neg m₀)
  neg_mem' hx :=
    let ⟨m₀, hm₀⟩ := hS; hsub (hsub hm₀ hm₀ (Polygroup.zero_mem_hadd_neg m₀)) hx (by simp)
  hadd_subset' {x y} hx hy := by
    rcases hS with ⟨m₀, hm₀⟩
    have hny : -y ∈ S := hsub (hsub hm₀ hm₀ (Polygroup.zero_mem_hadd_neg m₀)) hy (by simp)
    simpa only [neg_neg] using hsub hx hny
  rsmul_mem' := hrsmul

@[simp, grind =] theorem mem_ofSub {S : Set M} {hS hsub hrsmul} {x : M} :
    x ∈ ofSub (R := R) S hS hsub hrsmul ↔ x ∈ S := Iff.rfl

/-- Setwise hyperaddition of two subsets contained in `N` remains inside `N`. -/
theorem haddSet_subset (N : Subhypermodule R M) {A B : Set M} (hA : A ⊆ N) (hB : B ⊆ N) :
    haddSet A B ⊆ N := fun _ hz ↦
  let ⟨_, ha, _, hb, hzab⟩ := mem_haddSet_iff.mp hz; N.hadd_mem (hA ha) (hB hb) hzab

/-- Finite-list hypersum of any list of elements of `N` is contained in `N`. -/
theorem haddList_subset (N : Subhypermodule R M) {l : List M} (hl : ∀ x ∈ l, x ∈ N) :
    haddList l ⊆ N := by
  induction l with
  | nil => simp [N.zero_mem]
  | cons a as ih =>
    rw [Polygroup.haddList_cons]; intro z hz; rcases mem_haddLeft_iff.mp hz with ⟨b, hb, hzab⟩
    exact N.hadd_mem (hl a List.mem_cons_self)
      (ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)) hb) hzab

/-- Scalar zero on `↥N`. -/
instance instZero (N : Subhypermodule R M) : Zero N := ⟨⟨0, N.zero_mem⟩⟩

/-- Unary negation on `↥N`. -/
instance instNeg (N : Subhypermodule R M) : Neg N := ⟨fun x ↦ ⟨-x.val, N.neg_mem x.property⟩⟩

/-- Restricted binary hyperaddition on `↥N`. -/
instance instHyperAdd (N : Subhypermodule R M) : HyperAdd N :=
  ⟨fun x y ↦ Subtype.val ⁻¹' HyperAdd.hadd x.val y.val⟩

@[simp] theorem coe_zero (N : Subhypermodule R M) : ((0 : N) : M) = 0 := rfl

@[simp] theorem coe_neg (N : Subhypermodule R M) (x : N) : ((-x : N) : M) = -(x : M) := rfl

@[simp, grind =] theorem mem_hadd_subtype_iff {N : Subhypermodule R M} {x y z : N} :
    z ∈ HyperAdd.hadd x y ↔ (z : M) ∈ HyperAdd.hadd (x : M) (y : M) := Iff.rfl

/-- Direct image of `HyperAdd.hadd x y` under `Subtype.val : N → M` equals `hadd x.1 y.1`. -/
theorem image_coe_hadd (N : Subhypermodule R M) (x y : N) :
    Subtype.val '' HyperAdd.hadd x y = HyperAdd.hadd (x : M) (y : M) := by
  ext z; simp only [Set.mem_image, Subtype.exists, mem_hadd_subtype_iff]
  exact ⟨fun ⟨_, _, hw, rfl⟩ ↦ hw, fun hz ↦ ⟨z, N.hadd_mem x.property y.property hz, hz, rfl⟩⟩

/-- Induced `AddCanonicalHypergroup` structure on `↥N` for any subhypermodule `N`. -/
instance instAddCanonicalHypergroup (N : Subhypermodule R M) : AddCanonicalHypergroup N where
  hadd_nonempty x y :=
    let ⟨z, hz⟩ := Polygroup.hadd_nonempty x.val y.val; ⟨⟨z, N.hadd_mem x.property y.property hz⟩,
      hz⟩
  hadd_assoc a b c := by
    ext z; simp only [mem_haddRight_iff, mem_haddLeft_iff, Subtype.exists, mem_hadd_subtype_iff]
    constructor
    · rintro ⟨u, -, huab, hzuc⟩
      have h := Polygroup.hadd_assoc a.val b.val c.val ▸ mem_haddRight_iff.mpr ⟨u, huab, hzuc⟩
      rcases mem_haddLeft_iff.mp h with ⟨v, hvbc, hza⟩
      exact ⟨v, N.hadd_mem b.property c.property hvbc, hvbc, hza⟩
    · rintro ⟨v, -, hvbc, hza⟩
      have h := (Polygroup.hadd_assoc a.val b.val c.val).symm ▸ mem_haddLeft_iff.mpr ⟨v, hvbc, hza⟩
      rcases mem_haddRight_iff.mp h with ⟨u, huab, hzuc⟩
      exact ⟨u, N.hadd_mem a.property b.property huab, huab, hzuc⟩
  zero_hadd x := by
    ext z; simp only [mem_hadd_subtype_iff, coe_zero, Polygroup.zero_hadd, Set.mem_singleton_iff,
      Subtype.ext_iff]
  hadd_zero x := by
    ext z; simp only [mem_hadd_subtype_iff, coe_zero, Polygroup.hadd_zero, Set.mem_singleton_iff,
      Subtype.ext_iff]
  mem_hadd_rev hz := Polygroup.mem_hadd_rev hz
  hadd_comm x y := by
    ext z; exact Set.ext_iff.mp (AddCanonicalHypergroup.hadd_comm x.val y.val) z.val

/-- Induced right `KrasnerHypermodule R N` structure on `↥N`. -/
instance instKrasnerHypermodule (N : Subhypermodule R M) : KrasnerHypermodule R N where
  rsmul x r := ⟨KrasnerHypermodule.rsmul x.val r, N.rsmul_mem r x.property⟩
  hadd_rsmul x y r := by
    ext w; simp only [Set.mem_image, Subtype.exists, mem_hadd_subtype_iff, Subtype.ext_iff]
    rw [← KrasnerHypermodule.hadd_rsmul x.val y.val r, Set.mem_image]
    exact ⟨fun ⟨z, _, hz, hw⟩ ↦ ⟨z, hz, hw⟩, fun ⟨z, hz, hw⟩ ↦ ⟨z,
      N.hadd_mem x.property y.property hz, hz, hw⟩⟩
  rsmul_hadd x r₁ r₂ := by
    ext w; simp only [Set.mem_image, mem_hadd_subtype_iff, Subtype.ext_iff]
    exact Set.ext_iff.mp (KrasnerHypermodule.rsmul_hadd x.val r₁ r₂) w.val
  rsmul_mul x r₁ r₂ := Subtype.ext (KrasnerHypermodule.rsmul_mul x.val r₁ r₂)
  rsmul_zero x := Subtype.ext (KrasnerHypermodule.rsmul_zero x.val)

@[simp] theorem coe_rsmul (N : Subhypermodule R M) (x : N) (r : R) :
    ((KrasnerHypermodule.rsmul x r : N) : M) = KrasnerHypermodule.rsmul (x : M) r := rfl

private lemma haddList_append_eq (l₁ l₂ : List M) :
    haddList (l₁ ++ l₂) = haddSet (haddList l₁) (haddList l₂) := by
  induction l₁ with
  | nil => ext z; simp [Polygroup.zero_hadd]
  | cons a as ih =>
    rw [List.cons_append, Polygroup.haddList_cons, Polygroup.haddList_cons,
      ← haddSet_singleton_left, ← haddSet_singleton_left, AddMartyHypergroup.haddSet_assoc, ih]

/-- Constructive `CompleteLattice` on `Subhypermodule R M` (`⊥ = {0}`, `⊤ = Set.univ`,
`N₁ ⊓ N₂ = N₁ ∩ N₂`, `N₁ ⊔ N₂ = haddSet N₁ N₂`, `sInf` as intersection, and `sSup` via `haddList`).
-/
instance instCompleteLattice : CompleteLattice (Subhypermodule R M) where
  bot :=
    { carrier := {0}, zero_mem' := rfl,
      hadd_subset' := fun hx hy ↦ by rw [hx, hy, Polygroup.zero_hadd],
      neg_mem' := fun hx ↦ by rw [hx, Polygroup.neg_zero]; rfl,
      rsmul_mem' := fun r hm ↦ by rw [hm, KrasnerHypermodule.zero_rsmul]; rfl }
  bot_le N _ hx := hx.symm ▸ N.zero_mem
  top :=
    { carrier := Set.univ, zero_mem' := trivial, hadd_subset' := fun _ _ ↦ Set.subset_univ _,
      neg_mem' := fun _ ↦ trivial, rsmul_mem' := fun _ _ ↦ trivial }
  le_top _ _ _ := trivial
  inf N₁ N₂ :=
    { carrier := (N₁ : Set M) ∩ (N₂ : Set M), zero_mem' := ⟨N₁.zero_mem, N₂.zero_mem⟩,
      hadd_subset' := fun hx hy _ hz ↦ ⟨N₁.hadd_mem hx.1 hy.1 hz, N₂.hadd_mem hx.2 hy.2 hz⟩,
      neg_mem' := fun hx ↦ ⟨N₁.neg_mem hx.1, N₂.neg_mem hx.2⟩,
      rsmul_mem' := fun r hm ↦ ⟨N₁.rsmul_mem r hm.1, N₂.rsmul_mem r hm.2⟩ }
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sup N₁ N₂ :=
    { carrier := haddSet (N₁ : Set M) (N₂ : Set M)
      zero_mem' := mem_haddSet_iff.mpr ⟨0, N₁.zero_mem, 0, N₂.zero_mem, by simp⟩
      hadd_subset' := fun hx hy z hz ↦ by
        have hmem := mem_haddSet_iff.mpr ⟨_, hx, _, hy, hz⟩
        rw [AddMartyHypergroup.haddSet_assoc,
          ← AddMartyHypergroup.haddSet_assoc (N₂ : Set M) N₁ N₂,
          AddCanonicalHypergroup.haddSet_comm (N₂ : Set M) N₁,
          AddMartyHypergroup.haddSet_assoc (N₁ : Set M) N₂ N₂,
          ← AddMartyHypergroup.haddSet_assoc] at hmem
        exact haddSet_mono (N₁.haddSet_subset .rfl .rfl) (N₂.haddSet_subset .rfl .rfl) hmem
      neg_mem' := fun {x} hx ↦ by
        have hneg : -x ∈ (- ·) '' haddSet (N₁ : Set M) N₂ := ⟨x, hx, rfl⟩
        rw [AddCanonicalHypergroup.image_neg_haddSet] at hneg
        exact haddSet_mono (by rintro _ ⟨a, ha, rfl⟩; exact N₁.neg_mem ha)
          (by rintro _ ⟨b, hb, rfl⟩; exact N₂.neg_mem hb) hneg
      rsmul_mem' := fun {m} r hm ↦ by
        have hr : KrasnerHypermodule.rsmul m r ∈ (KrasnerHypermodule.rsmul · r) ''
            haddSet (N₁ : Set M) N₂ := ⟨m, hm, rfl⟩
        rw [KrasnerHypermodule.image_haddSet_rsmul] at hr
        exact haddSet_mono (by rintro _ ⟨a, ha, rfl⟩; exact N₁.rsmul_mem r ha)
          (by rintro _ ⟨b, hb, rfl⟩; exact N₂.rsmul_mem r hb) hr }
  le_sup_left N₁ N₂ x hx := mem_haddSet_iff.mpr ⟨x, hx, 0, N₂.zero_mem, by simp⟩
  le_sup_right N₁ N₂ y hy := mem_haddSet_iff.mpr ⟨0, N₁.zero_mem, y, hy, by simp⟩
  sup_le N₁ N₂ K h₁ h₂ := K.haddSet_subset h₁ h₂
  sInf S :=
    { carrier := ⋂ N ∈ S, (N : Set M), zero_mem' := Set.mem_iInter₂.mpr fun N _ ↦ N.zero_mem,
      hadd_subset' := fun hx hy _ hz ↦ Set.mem_iInter₂.mpr fun N hN ↦
        N.hadd_mem (Set.mem_iInter₂.mp hx N hN) (Set.mem_iInter₂.mp hy N hN) hz,
      neg_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun N hN ↦ N.neg_mem (Set.mem_iInter₂.mp hx N hN),
      rsmul_mem' := fun r hm ↦ Set.mem_iInter₂.mpr fun N hN ↦
        N.rsmul_mem r (Set.mem_iInter₂.mp hm N hN) }
  isGLB_sInf _ := ⟨fun N hN _ hx ↦ Set.mem_iInter₂.mp hx N hN,
    fun _ hK _ hx ↦ Set.mem_iInter₂.mpr fun N hN ↦ hK hN hx⟩
  sSup S :=
    { carrier := {x : M | ∃ l : List M, (∀ y ∈ l, ∃ N ∈ S, y ∈ N) ∧ x ∈ haddList l}
      zero_mem' := ⟨[], fun _ h ↦ absurd h List.not_mem_nil, by simp⟩
      hadd_subset' := fun ⟨l₁, hl₁, hx⟩ ⟨l₂, hl₂, hy⟩ _ hz ↦
        ⟨l₁ ++ l₂, fun w hw ↦ (List.mem_append.mp hw).elim (hl₁ w) (hl₂ w),
          by rw [haddList_append_eq]; exact mem_haddSet_iff.mpr ⟨_, hx, _, hy, hz⟩⟩
      neg_mem' := fun {x} ⟨l, hl, hx⟩ ↦
        ⟨l.map (- ·), fun w hw ↦ by
            rcases List.mem_map.mp hw with ⟨y, hy, rfl⟩
            rcases hl y hy with ⟨N, hNS, hyN⟩; exact ⟨N, hNS, N.neg_mem hyN⟩,
          by rw [← AddCanonicalHypergroup.image_neg_haddList]; exact ⟨x, hx, rfl⟩⟩
      rsmul_mem' := fun {m} r ⟨l, hl, hm⟩ ↦
        ⟨l.map (KrasnerHypermodule.rsmul · r), fun w hw ↦ by
            rcases List.mem_map.mp hw with ⟨y, hy, rfl⟩
            rcases hl y hy with ⟨N, hNS, hyN⟩; exact ⟨N, hNS, N.rsmul_mem r hyN⟩,
          by rw [← KrasnerHypermodule.image_haddList_rsmul]; exact ⟨m, hm, rfl⟩⟩ }
  isLUB_sSup _ :=
    ⟨fun N hN x hx ↦ ⟨[x], fun _ hy ↦ ⟨N, hN, (List.mem_singleton.mp hy) ▸ hx⟩, by simp⟩,
      fun K hK _ ⟨l, hl, hx⟩ ↦
        K.haddList_subset (fun y hy ↦ let ⟨N, hN, hyN⟩ := hl y hy; hK hN hyN) hx⟩

/-- Default `Inhabited` instance on `Subhypermodule R M` given by `⊥`. -/
instance instInhabited : Inhabited (Subhypermodule R M) := ⟨⊥⟩

@[simp] theorem coe_bot : ((⊥ : Subhypermodule R M) : Set M) = {0} := rfl

@[simp, grind =] theorem mem_bot {x : M} : x ∈ (⊥ : Subhypermodule R M) ↔ x = 0 := Iff.rfl

@[simp] theorem coe_top : ((⊤ : Subhypermodule R M) : Set M) = Set.univ := rfl

@[simp] theorem mem_top (x : M) : x ∈ (⊤ : Subhypermodule R M) := trivial

@[simp] theorem coe_inf (N₁ N₂ : Subhypermodule R M) :
    (↑(N₁ ⊓ N₂) : Set M) = (N₁ : Set M) ∩ N₂ := rfl

@[simp, grind =] theorem mem_inf {N₁ N₂ : Subhypermodule R M} {x : M} :
    x ∈ N₁ ⊓ N₂ ↔ x ∈ N₁ ∧ x ∈ N₂ := Iff.rfl

@[simp] theorem coe_sInf (S : Set (Subhypermodule R M)) : (↑(sInf S) : Set M) = ⋂ N ∈ S, ↑N := rfl

@[simp, grind =] theorem mem_sInf {S : Set (Subhypermodule R M)} {x : M} :
    x ∈ sInf S ↔ ∀ N ∈ S, x ∈ N := Set.mem_iInter₂

@[simp] theorem coe_iInf {ι : Sort*} (N : ι → Subhypermodule R M) :
    (↑(⨅ i, N i) : Set M) = ⋂ i, ↑(N i) := by ext x; simp [iInf]

@[simp, grind =] theorem mem_iInf {ι : Sort*} {N : ι → Subhypermodule R M} {x : M} :
    x ∈ ⨅ i, N i ↔ ∀ i, x ∈ N i := by simp [iInf]

/-- Underlying carrier of `N₁ ⊔ N₂` equals `haddSet N₁ N₂`. -/
theorem coe_sup (N₁ N₂ : Subhypermodule R M) : (↑(N₁ ⊔ N₂) : Set M) = haddSet N₁ N₂ := rfl

/-- Membership characterization for the binary join `N₁ ⊔ N₂`. -/
theorem mem_sup_iff {N₁ N₂ : Subhypermodule R M} {x : M} :
    x ∈ N₁ ⊔ N₂ ↔ ∃ m₁ ∈ N₁, ∃ m₂ ∈ N₂, x ∈ HyperAdd.hadd m₁ m₂ := mem_haddSet_iff

/-- Membership characterization for `sSup S` via finite-list hypersums. -/
theorem mem_sSup_iff {S : Set (Subhypermodule R M)} {x : M} :
    x ∈ sSup S ↔ ∃ l : List M, (∀ y ∈ l, ∃ N ∈ S, y ∈ N) ∧ x ∈ haddList l := Iff.rfl

/-- Membership characterization for `⨆ i, N i` via finite-list hypersums. -/
theorem mem_iSup_iff {ι : Sort*} {N : ι → Subhypermodule R M} {x : M} :
    x ∈ ⨆ i, N i ↔ ∃ l : List M, (∀ y ∈ l, ∃ i, y ∈ N i) ∧ x ∈ haddList l := by
  simp only [iSup, mem_sSup_iff, Set.mem_range, exists_exists_eq_and]

theorem eq_bot_iff {N : Subhypermodule R M} : N = ⊥ ↔ ∀ x ∈ N, x = 0 :=
  ⟨fun h x hx ↦ by rwa [h, mem_bot] at hx, fun h ↦ le_antisymm h bot_le⟩

theorem ne_bot_iff {N : Subhypermodule R M} : N ≠ ⊥ ↔ ∃ x ∈ N, x ≠ 0 := by
  rw [ne_eq, eq_bot_iff]; push Not; rfl

theorem eq_top_iff' {N : Subhypermodule R M} : N = ⊤ ↔ ∀ x : M, x ∈ N :=
  ⟨fun h x ↦ h.symm ▸ mem_top x, fun h ↦ top_unique fun x _ ↦ h x⟩
end Basic
/-- Cyclic right subhypermodule `m R` with carrier `Set.range (rsmul m : R → M)`. -/
def cyclic (R : Type u) {M : Type v} [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
    [KrasnerHypermodule R M] (m : M) : Subhypermodule R M where
  carrier := Set.range (KrasnerHypermodule.rsmul (R := R) m)
  zero_mem' := ⟨0, KrasnerHypermodule.rsmul_zero m⟩
  hadd_subset' := by
    rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩ z hz
    rw [← KrasnerHypermodule.rsmul_hadd] at hz; rcases hz with ⟨s, -, rfl⟩; exact ⟨s, rfl⟩
  neg_mem' := by rintro _ ⟨r, rfl⟩; exact ⟨-r, KrasnerHypermodule.rsmul_neg m r⟩
  rsmul_mem' := by rintro _ s ⟨r, rfl⟩; exact ⟨r * s, KrasnerHypermodule.rsmul_mul m r s⟩

/-- Total scalar action subhypermodule `M R = ⨆ m : M, cyclic R m`. -/
def topRsmul (R : Type u) (M : Type v) [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
    [KrasnerHypermodule R M] : Subhypermodule R M := ⨆ m : M, cyclic R m

section CyclicAPI
variable {R : Type u} {M : Type v} [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
  [KrasnerHypermodule R M]
@[simp] theorem coe_cyclic (m : M) :
    (cyclic R m : Set M) = Set.range (KrasnerHypermodule.rsmul (R := R) m) := rfl

@[simp, grind =] theorem mem_cyclic_iff {m x : M} :
    x ∈ cyclic R m ↔ ∃ r : R, KrasnerHypermodule.rsmul m r = x := Iff.rfl

/-- If `m ∈ N`, then the cyclic subhypermodule `m R` is contained in `N`. -/
theorem cyclic_le_of_mem {N : Subhypermodule R M} {m : M} (hm : m ∈ N) : cyclic R m ≤ N := by
  rintro _ ⟨r, rfl⟩; exact N.rsmul_mem r hm

@[simp, grind =] theorem cyclic_eq_bot_iff {m : M} :
    cyclic R m = ⊥ ↔ ∀ r : R, KrasnerHypermodule.rsmul m r = 0 := by rw [eq_bot_iff]; simp

/-- The total scalar subhypermodule `M R` vanishes iff `R` acts trivially on `M`. -/
@[simp, grind =] theorem topRsmul_eq_bot_iff :
    topRsmul R M = ⊥ ↔ ∀ (m : M) (r : R), KrasnerHypermodule.rsmul m r = 0 := by
  simp [topRsmul, iSup_eq_bot]
end CyclicAPI

section Unital
variable {R : Type u} {M : Type v} [KrasnerHyperring R] [AddCanonicalHypergroup M]
  [UnitalKrasnerHypermodule R M]
/-- Induced `UnitalKrasnerHypermodule` structure on `↥N` for any subhypermodule `N`. -/
instance instUnitalKrasnerHypermodule (N : Subhypermodule R M) : UnitalKrasnerHypermodule R N :=
  { N.instKrasnerHypermodule with
    rsmul_one := fun x ↦ Subtype.ext (UnitalKrasnerHypermodule.rsmul_one x.val) }

/-- Over a unital hypermodule, every element `m` lies in its cyclic subhypermodule `m R`. -/
theorem self_mem_cyclic (m : M) : m ∈ cyclic R m := ⟨1, UnitalKrasnerHypermodule.rsmul_one m⟩

@[simp, grind =] theorem cyclic_le_iff {N : Subhypermodule R M} {m : M} :
    cyclic R m ≤ N ↔ m ∈ N := ⟨fun h ↦ h (self_mem_cyclic m), cyclic_le_of_mem⟩

@[simp] theorem topRsmul_eq_top : topRsmul R M = ⊤ :=
  eq_top_iff'.mpr fun m ↦ le_iSup (cyclic R) m (self_mem_cyclic m)
end Unital
end Subhypermodule

namespace KrasnerHypermodule
/-- A right Krasner `R`-hypermodule `M` is simple (irreducible) if `M R ≠ ⊥` and `M` has no
subhypermodules other than `⊥` and `⊤`. -/
class IsSimple (R : Type u) (M : Type v) [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
    [KrasnerHypermodule R M] : Prop where
  /-- Non-triviality of the external action: `M R ≠ ⊥`. -/
  topRsmul_ne_bot : Subhypermodule.topRsmul R M ≠ ⊥
  /-- Every subhypermodule of `M` is either `⊥` or `⊤`. -/
  eq_bot_or_eq_top : ∀ N : Subhypermodule R M, N = ⊥ ∨ N = ⊤

section Simplicity
variable {R : Type u} {M : Type v} [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
  [KrasnerHypermodule R M]
@[grind =] theorem isSimple_iff :
    IsSimple R M ↔ Subhypermodule.topRsmul R M ≠ ⊥ ∧ ∀ N : Subhypermodule R M, N = ⊥ ∨ N = ⊤ :=
  ⟨fun h ↦ ⟨h.topRsmul_ne_bot, h.eq_bot_or_eq_top⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every simple right Krasner hypermodule has a nontrivial underlying carrier. -/
theorem IsSimple.nontrivial [h : IsSimple R M] : Nontrivial M := by
  have hne := h.topRsmul_ne_bot; rw [ne_eq, Subhypermodule.topRsmul_eq_bot_iff] at hne
  push Not at hne; rcases hne with ⟨m, r, hmr⟩; exact ⟨⟨rsmul m r, 0, hmr⟩⟩

private def trivialActionSubhypermodule : Subhypermodule R M where
  carrier := {x : M | ∀ r : R, rsmul x r = 0}
  zero_mem' := zero_rsmul
  hadd_subset' {x y} hx hy z hz r := by
    have hmem : rsmul z r ∈ (rsmul · r) '' HyperAdd.hadd x y := ⟨z, hz, rfl⟩
    rwa [hadd_rsmul, hx r, hy r, Polygroup.zero_hadd, Set.mem_singleton_iff] at hmem
  neg_mem' hx r := by rw [neg_rsmul, hx r, Polygroup.neg_zero]
  rsmul_mem' s hm r := by rw [← rsmul_mul, hm (s * r)]

/-- Cyclic transitivity characterization: a nontrivial right Krasner `R`-hypermodule `M` is simple
iff `m R = M` (`Subhypermodule.cyclic R m = ⊤`) for every nonzero `m : M`. -/
theorem isSimple_iff_cyclic_eq_top (hM : Nontrivial M) :
    IsSimple R M ↔ ∀ m : M, m ≠ 0 → Subhypermodule.cyclic R m = ⊤ := by
  rw [isSimple_iff]; constructor
  · rintro ⟨htop, hdich⟩ m hm
    have hann_bot : trivialActionSubhypermodule (R := R) (M := M) = ⊥ :=
      (hdich _).resolve_right fun htop' ↦ htop (Subhypermodule.topRsmul_eq_bot_iff.mpr fun x r ↦
        (Subhypermodule.eq_top_iff'.mp htop') x r)
    exact (hdich (Subhypermodule.cyclic R m)).resolve_left fun hc ↦ hm <| by
      have hm_ann : m ∈ trivialActionSubhypermodule (R := R) (M := M) :=
        Subhypermodule.cyclic_eq_bot_iff.mp hc
      rwa [hann_bot, Subhypermodule.mem_bot] at hm_ann
  · intro hcyc; refine ⟨?_, fun N ↦ ?_⟩
    · obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M); intro hbot
      rcases Subhypermodule.mem_cyclic_iff.mp
        ((hcyc m₀ hm₀).symm ▸ Subhypermodule.mem_top m₀) with ⟨r, hr⟩
      exact hm₀ (hr ▸ Subhypermodule.topRsmul_eq_bot_iff.mp hbot m₀ r)
    · classical
      exact (em (N = ⊥)).imp id fun hN ↦
        let ⟨m, hmN, hm0⟩ := Subhypermodule.ne_bot_iff.mp hN
        top_unique ((hcyc m hm0).symm.trans_le (Subhypermodule.cyclic_le_of_mem hmN))
end Simplicity
/-- Every `KrasnerHyperfield K` is simple as a right `K`-hypermodule over itself. -/
instance instIsSimpleSelfOfHyperfield {K : Type u} [KrasnerHyperfield K] : IsSimple K K :=
  (isSimple_iff_cyclic_eq_top inferInstance).mpr fun x hx ↦
    Subhypermodule.eq_top_iff'.mpr fun y ↦ Subhypermodule.mem_cyclic_iff.mpr
      ⟨x⁻¹ * y, by rw [rsmul_self_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]⟩
end KrasnerHypermodule

/-! ### Section 3: Strong Hypermodule Homomorphisms and Isomorphisms -/
/-- Bundled strong homomorphism of right Krasner `R`-hypermodules: a good canonical hypergroup
homomorphism `M → N` commuting with right scalar multiplication by `R`. -/
@[ext] structure HypermoduleHom (R : Type u) (M : Type v) (N : Type w)
    [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M] [AddCanonicalHypergroup N]
    [KrasnerHypermodule R M] [KrasnerHypermodule R N] extends HypergroupHom M N where
  /-- Equivariance with respect to right scalar multiplication by `R`. -/
  map_rsmul' : ∀ (m : M) (r : R),
    toFun (KrasnerHypermodule.rsmul m r) = KrasnerHypermodule.rsmul (toFun m) r
namespace HypermoduleHom
/-- Identity strong `R`-hypermodule homomorphism on `M`. -/
protected def id (R : Type u) (M : Type v) [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
    [KrasnerHypermodule R M] : HypermoduleHom R M M := ⟨HypergroupHom.id M, fun _ _ ↦ rfl⟩
section Basic
variable {R : Type u} {M : Type v} {N : Type w} {P : Type u'} [NonUnitalKrasnerHyperring R]
  [AddCanonicalHypergroup M] [AddCanonicalHypergroup N] [AddCanonicalHypergroup P]
  [KrasnerHypermodule R M] [KrasnerHypermodule R N] [KrasnerHypermodule R P]
/-- `FunLike` coercion on `HypermoduleHom R M N`. -/
instance instFunLike : FunLike (HypermoduleHom R M N) M N where
  coe := fun f ↦ f.toFun
  coe_injective f g h := by
    cases f with | mk f _ => cases g with | mk g _ => congr; exact DFunLike.coe_injective h

/-- Constructor building a `HypermoduleHom` from `image_hadd'` and `map_rsmul'` alone, deducing
`f 0 = 0` via `f 0 = f (0 · 0) = f 0 · 0 = 0`. -/
def mkOfHadd (f : M → N)
    (hhadd : ∀ x y : M, f '' HyperAdd.hadd x y = HyperAdd.hadd (f x) (f y))
    (hrsmul : ∀ (m : M) (r : R),
      f (KrasnerHypermodule.rsmul m r) = KrasnerHypermodule.rsmul (f m) r) :
    HypermoduleHom R M N :=
  ⟨⟨f, by rw [← KrasnerHypermodule.rsmul_zero (R := R) (0 : M), hrsmul,
    KrasnerHypermodule.rsmul_zero (R := R) (f 0)], hhadd⟩, hrsmul⟩

@[simp, grind =] theorem mkOfHadd_apply (f : M → N) (hhadd hrsmul) (m : M) :
    mkOfHadd (R := R) f hhadd hrsmul m = f m := rfl

@[simp] theorem coe_toHypergroupHom (f : HypermoduleHom R M N) : ⇑f.toHypergroupHom = f := rfl

@[simp, grind =] theorem id_apply (m : M) : HypermoduleHom.id R M m = m := rfl

@[simp, grind =] theorem map_zero (f : HypermoduleHom R M N) : f 0 = 0 := f.map_zero'

@[simp, grind =] theorem map_neg (f : HypermoduleHom R M N) (m : M) : f (-m) = -f m :=
  f.toHypergroupHom.map_neg m

@[simp, grind =] theorem image_hadd (f : HypermoduleHom R M N) (m₁ m₂ : M) :
    f '' HyperAdd.hadd m₁ m₂ = HyperAdd.hadd (f m₁) (f m₂) := f.toHypergroupHom.image_hadd m₁ m₂

@[simp, grind =] theorem map_rsmul (f : HypermoduleHom R M N) (m : M) (r : R) :
    f (KrasnerHypermodule.rsmul m r) = KrasnerHypermodule.rsmul (f m) r := f.map_rsmul' m r

/-- A strong hypermodule homomorphism commutes with setwise hyperaddition `haddSet`. -/
theorem image_haddSet (f : HypermoduleHom R M N) (A B : Set M) :
    f '' haddSet A B = haddSet (f '' A) (f '' B) := f.toHypergroupHom.image_haddSet A B

/-- A strong hypermodule homomorphism commutes with finite-list hypersums `haddList`. -/
theorem image_haddList (f : HypermoduleHom R M N) (l : List M) :
    f '' haddList l = haddList (l.map f) := f.toHypergroupHom.image_haddList l

/-- Composition of strong `R`-hypermodule homomorphisms. -/
protected def comp (g : HypermoduleHom R N P) (f : HypermoduleHom R M N) : HypermoduleHom R M P :=
  ⟨g.toHypergroupHom.comp f.toHypergroupHom, fun m r ↦ by
    change g (f (KrasnerHypermodule.rsmul m r)) = KrasnerHypermodule.rsmul (g (f m)) r; simp⟩

@[simp, grind =] theorem comp_apply (g : HypermoduleHom R N P) (f : HypermoduleHom R M N)
    (m : M) : g.comp f m = g (f m) := rfl
end Basic
end HypermoduleHom
namespace Subhypermodule
section MapComap
variable {R : Type u} {M : Type v} {N : Type w} [NonUnitalKrasnerHyperring R]
  [AddCanonicalHypergroup M] [AddCanonicalHypergroup N] [KrasnerHypermodule R M]
  [KrasnerHypermodule R N]
/-- Canonical strong inclusion `↥L → M` of a subhypermodule `L : Subhypermodule R M`. -/
def subtype (L : Subhypermodule R M) : HypermoduleHom R L M :=
  ⟨⟨Subtype.val, rfl, L.image_coe_hadd⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem subtype_apply (L : Subhypermodule R M) (x : L) :
    L.subtype x = (x : M) := rfl

/-- Preimage of a subhypermodule `K : Subhypermodule R N` along `f : HypermoduleHom R M N`. -/
def comap (f : HypermoduleHom R M N) (K : Subhypermodule R N) : Subhypermodule R M :=
  ⟨f ⁻¹' K, by simp [K.zero_mem],
    fun hx hy z hz ↦ K.hadd_mem hx hy (by rw [← f.image_hadd]; exact ⟨z, hz, rfl⟩),
    fun hx ↦ by simp [K.neg_mem hx], fun r hm ↦ by simp [K.rsmul_mem r hm]⟩

@[simp, grind =] theorem mem_comap {f : HypermoduleHom R M N} {K : Subhypermodule R N} {m : M} :
    m ∈ K.comap f ↔ f m ∈ K := Iff.rfl

/-- Direct image of a subhypermodule `L : Subhypermodule R M` along `f : HypermoduleHom R M N`. -/
def map (f : HypermoduleHom R M N) (L : Subhypermodule R M) : Subhypermodule R N where
  carrier := f '' L
  zero_mem' := ⟨0, L.zero_mem, f.map_zero⟩
  hadd_subset' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ w hw
    rw [← f.image_hadd] at hw; rcases hw with ⟨z, hz, rfl⟩; exact ⟨z, L.hadd_mem hx hy hz, rfl⟩
  neg_mem' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, L.neg_mem hx, f.map_neg x⟩
  rsmul_mem' := by
    rintro _ r ⟨m, hm, rfl⟩; exact ⟨KrasnerHypermodule.rsmul m r, L.rsmul_mem r hm, f.map_rsmul m r⟩

@[simp, grind =] theorem mem_map {f : HypermoduleHom R M N} {L : Subhypermodule R M} {n : N} :
    n ∈ L.map f ↔ ∃ m ∈ L, f m = n := Iff.rfl
end MapComap
end Subhypermodule
/-- Bundled isomorphism of right Krasner `R`-hypermodules: a `HypergroupEquiv` commuting with
right scalar multiplication by `R`. -/
@[ext] structure HypermoduleEquiv (R : Type u) (M : Type v) (N : Type w)
    [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M] [AddCanonicalHypergroup N]
    [KrasnerHypermodule R M] [KrasnerHypermodule R N] extends HypergroupEquiv M N where
  /-- Equivariance with respect to right scalar multiplication by `R`. -/
  map_rsmul' : ∀ (m : M) (r : R),
    toFun (KrasnerHypermodule.rsmul m r) = KrasnerHypermodule.rsmul (toFun m) r

namespace HypermoduleEquiv
/-- Reflexive `R`-hypermodule isomorphism on `M`. -/
protected def refl (R : Type u) (M : Type v) [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] : HypermoduleEquiv R M M :=
  ⟨HypergroupEquiv.refl M, fun _ _ ↦ rfl⟩

section Basic
variable {R : Type u} {M : Type v} {N : Type w} {P : Type u'} [NonUnitalKrasnerHyperring R]
  [AddCanonicalHypergroup M] [AddCanonicalHypergroup N] [AddCanonicalHypergroup P]
  [KrasnerHypermodule R M] [KrasnerHypermodule R N] [KrasnerHypermodule R P]
/-- `EquivLike` instance on `HypermoduleEquiv R M N`. -/
instance instEquivLike : EquivLike (HypermoduleEquiv R M N) M N where
  coe := fun e ↦ e.toFun
  inv := fun e ↦ e.invFun
  left_inv := fun e ↦ e.left_inv
  right_inv := fun e ↦ e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk e₁ _ => cases e₂ with | mk e₂ _ => congr; exact DFunLike.coe_injective h₁

/-- Underlying strong `HypermoduleHom` of a `HypermoduleEquiv`. -/
def toHypermoduleHom (e : HypermoduleEquiv R M N) : HypermoduleHom R M N :=
  ⟨e.toHypergroupEquiv.toHypergroupHom, e.map_rsmul'⟩

@[simp] theorem coe_toHypergroupEquiv (e : HypermoduleEquiv R M N) : ⇑e.toHypergroupEquiv = e := rfl

@[simp] theorem coe_toHypermoduleHom (e : HypermoduleEquiv R M N) : ⇑e.toHypermoduleHom = e := rfl

@[simp, grind =] theorem refl_apply (m : M) : HypermoduleEquiv.refl R M m = m := rfl

@[simp, grind =] theorem map_zero (e : HypermoduleEquiv R M N) : e 0 = 0 := e.map_zero'

@[simp, grind =] theorem map_neg (e : HypermoduleEquiv R M N) (m : M) : e (-m) = -e m :=
  e.toHypergroupEquiv.map_neg m

@[simp, grind =] theorem image_hadd (e : HypermoduleEquiv R M N) (m₁ m₂ : M) :
    e '' HyperAdd.hadd m₁ m₂ = HyperAdd.hadd (e m₁) (e m₂) := e.toHypergroupEquiv.image_hadd m₁ m₂

@[simp, grind =] theorem map_rsmul (e : HypermoduleEquiv R M N) (m : M) (r : R) :
    e (KrasnerHypermodule.rsmul m r) = KrasnerHypermodule.rsmul (e m) r := e.map_rsmul' m r

/-- Inverse `R`-hypermodule isomorphism `N ≃ M`. -/
protected def symm (e : HypermoduleEquiv R M N) : HypermoduleEquiv R N M :=
  ⟨e.toHypergroupEquiv.symm, fun n r ↦ EquivLike.injective e <| by
    change e (e.toHypergroupEquiv.symm (KrasnerHypermodule.rsmul n r)) =
      e (KrasnerHypermodule.rsmul (e.toHypergroupEquiv.symm n) r)
    rw [e.map_rsmul, ← coe_toHypergroupEquiv, e.toHypergroupEquiv.apply_symm_apply,
      e.toHypergroupEquiv.apply_symm_apply]⟩

@[simp, grind =] theorem symm_apply_apply (e : HypermoduleEquiv R M N) (m : M) :
    e.symm (e m) = m := e.toHypergroupEquiv.symm_apply_apply m

@[simp, grind =] theorem apply_symm_apply (e : HypermoduleEquiv R M N) (n : N) :
    e (e.symm n) = n := e.toHypergroupEquiv.apply_symm_apply n

/-- Transitive composition of `R`-hypermodule isomorphisms. -/
protected def trans (e₁ : HypermoduleEquiv R M N) (e₂ : HypermoduleEquiv R N P) :
    HypermoduleEquiv R M P :=
  ⟨e₁.toHypergroupEquiv.trans e₂.toHypergroupEquiv, fun m r ↦ by
    change e₂ (e₁ (KrasnerHypermodule.rsmul m r)) = KrasnerHypermodule.rsmul (e₂ (e₁ m)) r; simp⟩

@[simp, grind =] theorem trans_apply (e₁ : HypermoduleEquiv R M N) (e₂ : HypermoduleEquiv R N P)
    (m : M) : e₁.trans e₂ m = e₂ (e₁ m) := rfl

/-- Any bijective strong `R`-hypermodule homomorphism upgrades to a `HypermoduleEquiv`. -/
noncomputable def ofBijective (f : HypermoduleHom R M N) (hf : Function.Bijective f) :
    HypermoduleEquiv R M N := ⟨⟨Equiv.ofBijective f hf, f.map_zero, f.image_hadd⟩, f.map_rsmul⟩

@[simp, grind =] theorem ofBijective_apply (f : HypermoduleHom R M N) (hf : Function.Bijective f)
    (m : M) : ofBijective f hf m = f m := rfl

private lemma isSimple_of_equiv (e : HypermoduleEquiv R M N)
    [hM : KrasnerHypermodule.IsSimple R M] : KrasnerHypermodule.IsSimple R N where
  topRsmul_ne_bot hbot := hM.topRsmul_ne_bot <|
    Subhypermodule.topRsmul_eq_bot_iff.mpr fun m r ↦ EquivLike.injective e <| by
      rw [e.map_rsmul, Subhypermodule.topRsmul_eq_bot_iff.mp hbot (e m) r, e.map_zero]
  eq_bot_or_eq_top K := (hM.eq_bot_or_eq_top (K.comap e.toHypermoduleHom)).imp
    (fun hbot ↦ Subhypermodule.eq_bot_iff.mpr fun y hy ↦ by
      have hmem : e.symm y ∈ K.comap e.toHypermoduleHom := by simp [hy]
      rw [hbot, Subhypermodule.mem_bot] at hmem; simpa [hmem] using (e.apply_symm_apply y).symm)
    (fun htop ↦ Subhypermodule.eq_top_iff'.mpr fun y ↦ by
      simpa using (htop.symm ▸ Subhypermodule.mem_top (e.symm y) :
        e.symm y ∈ K.comap e.toHypermoduleHom))

/-- Hypermodule isomorphisms preserve and reflect simplicity (`IsSimple`). -/
theorem isSimple_iff (e : HypermoduleEquiv R M N) :
    KrasnerHypermodule.IsSimple R M ↔ KrasnerHypermodule.IsSimple R N :=
  ⟨fun h ↦ @isSimple_of_equiv R M N _ _ _ _ _ e h,
    fun h ↦ @isSimple_of_equiv R N M _ _ _ _ _ e.symm h⟩
end Basic
end HypermoduleEquiv

/-! ### Section 4: Kernels, Ranges, Quotient Hypermodules `M ⧸ K`, and First Isomorphism Theorem -/

namespace HypermoduleHom
section KerRange
variable {R : Type u} {M : Type v} {N : Type w} [NonUnitalKrasnerHyperring R]
  [AddCanonicalHypergroup M] [AddCanonicalHypergroup N] [KrasnerHypermodule R M]
  [KrasnerHypermodule R N]
/-- Kernel `{m : M | μ m = 0}` of a strong hypermodule homomorphism `μ : HypermoduleHom R M N`. -/
def ker (μ : HypermoduleHom R M N) : Subhypermodule R M := (⊥ : Subhypermodule R N).comap μ

@[simp, grind =] theorem mem_ker {μ : HypermoduleHom R M N} {m : M} : m ∈ μ.ker ↔ μ m = 0 := Iff.rfl

/-- A strong homomorphism `μ` is injective iff `μ.ker = ⊥`. -/
@[simp] theorem ker_eq_bot_iff (μ : HypermoduleHom R M N) : μ.ker = ⊥ ↔ Function.Injective μ := by
  rw [Subhypermodule.eq_bot_iff]; constructor
  · intro hker x y hxy
    have h0 : (0 : N) ∈ μ '' HyperAdd.hadd x (-y) := by
      rw [μ.image_hadd, μ.map_neg, hxy]; exact Polygroup.zero_mem_hadd_neg (μ y)
    rcases h0 with ⟨k, hk, hμk⟩
    rw [hker k hμk, Polygroup.zero_mem_hadd_iff, neg_inj] at hk; exact hk.symm
  · exact fun hinj _ hm ↦ hinj (hm.trans μ.map_zero.symm)

/-- Range `{n : N | ∃ m : M, μ m = n}` of a strong hypermodule homomorphism `μ`. -/
def range (μ : HypermoduleHom R M N) : Subhypermodule R N :=
  ⟨Set.range μ, ⟨0, μ.map_zero⟩,
    by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ w hw; rw [← μ.image_hadd] at hw
       rcases hw with ⟨z, -, rfl⟩; exact ⟨z, rfl⟩,
    by rintro _ ⟨x, rfl⟩; exact ⟨-x, μ.map_neg x⟩,
    by rintro _ r ⟨m, rfl⟩; exact ⟨KrasnerHypermodule.rsmul m r, μ.map_rsmul m r⟩⟩

@[simp] theorem coe_range (μ : HypermoduleHom R M N) : (μ.range : Set N) = Set.range μ := rfl

@[simp, grind =] theorem mem_range {μ : HypermoduleHom R M N} {n : N} :
    n ∈ μ.range ↔ ∃ m : M, μ m = n := Iff.rfl

@[simp] theorem range_eq_top_iff (μ : HypermoduleHom R M N) :
    μ.range = ⊤ ↔ Function.Surjective μ := by rw [Subhypermodule.eq_top_iff']; rfl

/-- Corestriction of `μ : HypermoduleHom R M N` onto its image subhypermodule `μ.range`. -/
def rangeRestrict (μ : HypermoduleHom R M N) : HypermoduleHom R M μ.range :=
  ⟨⟨fun m ↦ ⟨μ m, ⟨m, rfl⟩⟩, Subtype.ext μ.map_zero, fun x y ↦ by
    ext w; simp only [Set.mem_image, Subhypermodule.mem_hadd_subtype_iff, Subtype.ext_iff]
    exact Set.ext_iff.mp (μ.image_hadd x y) w.val⟩, fun m r ↦ Subtype.ext (μ.map_rsmul m r)⟩

@[simp, grind =] theorem coe_rangeRestrict_apply (μ : HypermoduleHom R M N) (m : M) :
    (μ.rangeRestrict m : N) = μ m := rfl

theorem rangeRestrict_surjective (μ : HypermoduleHom R M N) :
    Function.Surjective μ.rangeRestrict := fun ⟨_, m, rfl⟩ ↦ ⟨m, rfl⟩

@[simp] theorem ker_rangeRestrict (μ : HypermoduleHom R M N) :
    μ.rangeRestrict.ker = μ.ker := by ext m; simp [Subtype.ext_iff]
end KerRange
end HypermoduleHom

namespace Subhypermodule
section QuotientConstruction
variable {R : Type u} {M : Type v} [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
  [KrasnerHypermodule R M]
/-- Additive coset equivalence relation modulo `K`: `x ≈ y ↔ (hadd x (-y) ∩ K).Nonempty`. -/
def quotientRel (K : Subhypermodule R M) (x y : M) : Prop := (HyperAdd.hadd x (-y) ∩ K).Nonempty

@[grind =] theorem quotientRel_iff {K : Subhypermodule R M} {x y : M} :
    quotientRel K x y ↔ ∃ k ∈ K, k ∈ HyperAdd.hadd x (-y) :=
  ⟨fun ⟨k, hk, hkK⟩ ↦ ⟨k, hkK, hk⟩, fun ⟨k, hkK, hk⟩ ↦ ⟨k, hk, hkK⟩⟩

/-- Coset elementwise characterization `(x + (-y)) ∩ K ≠ ∅ ↔ ∃ k ∈ K, x ∈ k + y`. -/
theorem quotientRel_iff_exists_mem_hadd {K : Subhypermodule R M} {x y : M} :
    quotientRel K x y ↔ ∃ k ∈ K, x ∈ HyperAdd.hadd k y :=
  quotientRel_iff.trans ⟨fun ⟨k, hkK, hk⟩ ↦ ⟨k, hkK, by
      simpa only [neg_neg] using (Polygroup.mem_hadd_rev hk).1⟩,
    fun ⟨k, hkK, hx⟩ ↦ ⟨k, hkK, (Polygroup.mem_hadd_rev hx).1⟩⟩

theorem quotientRel_refl (K : Subhypermodule R M) (x : M) : quotientRel K x x :=
  ⟨0, Polygroup.zero_mem_hadd_neg x, K.zero_mem⟩

theorem quotientRel_symm {K : Subhypermodule R M} {x y : M} (h : quotientRel K x y) :
    quotientRel K y x := by
  rcases quotientRel_iff.mp h with ⟨k, hkK, hk⟩
  have hneg : -k ∈ (- ·) '' HyperAdd.hadd x (-y) := ⟨k, hk, rfl⟩
  rw [Polygroup.image_neg_hadd, neg_neg] at hneg
  exact quotientRel_iff.mpr ⟨-k, K.neg_mem hkK, hneg⟩

theorem quotientRel_trans {K : Subhypermodule R M} {x y z : M}
    (hxy : quotientRel K x y) (hyz : quotientRel K y z) : quotientRel K x z := by
  rcases quotientRel_iff_exists_mem_hadd.mp hxy with ⟨k₁, hk₁K, hx⟩
  rcases quotientRel_iff_exists_mem_hadd.mp hyz with ⟨k₂, hk₂K, hy⟩
  have hmem := (Polygroup.hadd_assoc k₁ k₂ z).symm ▸ mem_haddLeft_iff.mpr ⟨y, hy, hx⟩
  rcases mem_haddRight_iff.mp hmem with ⟨k₃, hk₃, hxz⟩
  exact quotientRel_iff_exists_mem_hadd.mpr ⟨k₃, K.hadd_mem hk₁K hk₂K hk₃, hxz⟩

/-- Setoid on `M` associated to `K : Subhypermodule R M`. -/
def quotientSetoid (K : Subhypermodule R M) : Setoid M :=
  ⟨quotientRel K, quotientRel_refl K, quotientRel_symm, quotientRel_trans⟩

/-- Quotient carrier of a right Krasner hypermodule `M` modulo a subhypermodule `K`. -/
abbrev Quotient (K : Subhypermodule R M) : Type v := _root_.Quotient K.quotientSetoid

/-- `HasQuotient` instance enabling the standard notation `M ⧸ K`. -/
instance instHasQuotient : HasQuotient M (Subhypermodule R M) := ⟨Subhypermodule.Quotient⟩

namespace Quotient
/-- Raw coset projection `M → M ⧸ K`. -/
def mk (K : Subhypermodule R M) (m : M) : M ⧸ K := _root_.Quotient.mk'' m

@[elab_as_elim] protected theorem ind {K : Subhypermodule R M} {P : M ⧸ K → Prop}
    (h : ∀ m : M, P (mk K m)) (q : M ⧸ K) : P q := _root_.Quotient.ind h q

@[elab_as_elim] protected theorem ind₂ {K : Subhypermodule R M} {P : M ⧸ K → M ⧸ K → Prop}
    (h : ∀ x y : M, P (mk K x) (mk K y)) (q₁ q₂ : M ⧸ K) : P q₁ q₂ := _root_.Quotient.ind₂ h q₁ q₂

@[elab_as_elim] protected theorem ind₃ {K : Subhypermodule R M}
    {P : M ⧸ K → M ⧸ K → M ⧸ K → Prop} (h : ∀ x y z : M, P (mk K x) (mk K y) (mk K z))
    (q₁ q₂ q₃ : M ⧸ K) : P q₁ q₂ q₃ := _root_.Quotient.inductionOn₃ q₁ q₂ q₃ h

theorem mk_surjective (K : Subhypermodule R M) : Function.Surjective (mk K) :=
  _root_.Quotient.mk''_surjective

@[grind =] theorem mk_eq_mk_iff {K : Subhypermodule R M} {x y : M} :
    mk K x = mk K y ↔ (HyperAdd.hadd x (-y) ∩ K).Nonempty := _root_.Quotient.eq''

/-- Scalar zero `0 = mk K 0` on `M ⧸ K`. -/
instance instZero (K : Subhypermodule R M) : Zero (M ⧸ K) := ⟨_root_.Quotient.mk'' 0⟩

/-- Default `Inhabited` instance on `M ⧸ K`. -/
instance instInhabited (K : Subhypermodule R M) : Inhabited (M ⧸ K) := ⟨0⟩

@[simp, grind =] theorem mk_zero (K : Subhypermodule R M) : mk K (0 : M) = 0 := rfl

@[simp, grind =] theorem mk_eq_zero_iff {K : Subhypermodule R M} {m : M} : mk K m = 0 ↔ m ∈ K := by
  rw [← mk_zero K, mk_eq_mk_iff, Polygroup.neg_zero, Polygroup.hadd_zero]; simp

/-- Well-defined unary negation `-mk K m = mk K (-m)` on `M ⧸ K`. -/
instance instNeg (K : Subhypermodule R M) : Neg (M ⧸ K) where
  neg := _root_.Quotient.map' (- ·) fun _ _ hxy ↦ by
    rcases quotientRel_iff.mp (quotientRel_symm hxy) with ⟨k, hkK, hk⟩
    exact quotientRel_iff.mpr ⟨k, hkK, by rwa [neg_neg, AddCanonicalHypergroup.hadd_comm]⟩

@[simp, grind =] theorem neg_mk (K : Subhypermodule R M) (m : M) : -mk K m = mk K (-m) := rfl

private lemma image_mk_hadd_subset {K : Subhypermodule R M} {x₁ x₂ y₁ y₂ : M}
    (hx : quotientRel K x₂ x₁) (hy : quotientRel K y₂ y₁) :
    mk K '' HyperAdd.hadd x₂ y₂ ⊆ mk K '' HyperAdd.hadd x₁ y₁ := by
  rintro _ ⟨z', hz', rfl⟩
  rcases quotientRel_iff_exists_mem_hadd.mp hx with ⟨k₁, hk₁K, hx₂⟩
  rcases quotientRel_iff_exists_mem_hadd.mp hy with ⟨k₂, hk₂K, hy₂⟩
  have hmem := mem_haddSet_iff.mpr ⟨x₂, hx₂, y₂, hy₂, hz'⟩
  rw [← haddLeft_singleton k₁, ← haddSet_singleton_left k₁,
    ← haddLeft_singleton k₂, ← haddSet_singleton_left k₂, AddMartyHypergroup.haddSet_assoc,
    ← AddMartyHypergroup.haddSet_assoc {x₁} {k₂} {y₁},
    AddCanonicalHypergroup.haddSet_comm {x₁} {k₂},
    AddMartyHypergroup.haddSet_assoc {k₂} {x₁} {y₁}, ← AddMartyHypergroup.haddSet_assoc,
    haddSet_singleton_left, haddLeft_singleton, haddSet_singleton_left, haddLeft_singleton] at hmem
  rcases mem_haddSet_iff.mp hmem with ⟨k₃, hk₃, z, hz, hz'⟩
  exact ⟨z, hz, (_root_.Quotient.sound
    (quotientRel_iff_exists_mem_hadd.mpr ⟨k₃, K.hadd_mem hk₁K hk₂K hk₃, hz'⟩)).symm⟩

/-- Quotient binary hyperaddition `mk K x + mk K y = mk K '' (x + y)` on `M ⧸ K`. -/
instance instHyperAdd (K : Subhypermodule R M) : HyperAdd (M ⧸ K) where
  hadd := _root_.Quotient.lift₂ (fun x y : M ↦ mk K '' HyperAdd.hadd x y) (by
    intro x₁ y₁ x₂ y₂ (hx : quotientRel K x₁ x₂) (hy : quotientRel K y₁ y₂)
    exact Set.Subset.antisymm (image_mk_hadd_subset hx hy)
      (image_mk_hadd_subset (quotientRel_symm hx) (quotientRel_symm hy)))

@[simp, grind =] theorem hadd_mk (K : Subhypermodule R M) (x y : M) :
    HyperAdd.hadd (mk K x) (mk K y) = mk K '' HyperAdd.hadd x y := rfl

private lemma image_mk_haddSet (K : Subhypermodule R M) (A B : Set M) :
    mk K '' haddSet A B = haddSet (mk K '' A) (mk K '' B) := by
  ext q; simp only [Set.mem_image, mem_haddSet_iff]; constructor
  · rintro ⟨z, ⟨a, ha, b, hb, hzab⟩, rfl⟩
    exact ⟨mk K a, ⟨a, ha, rfl⟩, mk K b, ⟨b, hb, rfl⟩, hadd_mk K a b ▸ ⟨z, hzab, rfl⟩⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hq⟩
    rw [hadd_mk] at hq; rcases hq with ⟨z, hzab, rfl⟩; exact ⟨z, ⟨a, ha, b, hb, hzab⟩, rfl⟩

/-- Induced `AddCanonicalHypergroup` structure on the quotient `M ⧸ K`. -/
instance instAddCanonicalHypergroup (K : Subhypermodule R M) : AddCanonicalHypergroup (M ⧸ K) where
  hadd_nonempty := Quotient.ind₂ fun x y ↦ (Polygroup.hadd_nonempty x y).image (mk K)
  hadd_assoc := Quotient.ind₃ fun a b c ↦ by
    rw [← haddSet_singleton_right, ← haddSet_singleton_left, hadd_mk, hadd_mk,
      ← Set.image_singleton (f := mk K) (a := c), ← Set.image_singleton (f := mk K) (a := a),
      ← image_mk_haddSet, ← image_mk_haddSet, haddSet_singleton_right, haddSet_singleton_left,
      Polygroup.hadd_assoc]
  zero_hadd := Quotient.ind fun x ↦ by rw [← mk_zero K, hadd_mk, Polygroup.zero_hadd]; simp
  hadd_zero := Quotient.ind fun x ↦ by rw [← mk_zero K, hadd_mk, Polygroup.hadd_zero]; simp
  mem_hadd_rev := by
    intro qx qy qz; refine Quotient.ind₃ (fun x y z hz ↦ ?_) qx qy qz
    rw [hadd_mk] at hz; rcases hz with ⟨z', hz', hmk⟩; have hrev := Polygroup.mem_hadd_rev hz'
    rw [← hmk, neg_mk, neg_mk, hadd_mk, hadd_mk]; exact ⟨⟨x, hrev.1, rfl⟩, ⟨y, hrev.2, rfl⟩⟩
  hadd_comm := Quotient.ind₂ fun x y ↦ by rw [hadd_mk, hadd_mk, AddCanonicalHypergroup.hadd_comm]

/-- Descended right scalar multiplication `(mk K m) · r = mk K (m · r)` on `M ⧸ K`. -/
def quotientRsmul (K : Subhypermodule R M) (q : M ⧸ K) (r : R) : M ⧸ K :=
  _root_.Quotient.map' (KrasnerHypermodule.rsmul · r) (by
    intro x y hxy; rcases quotientRel_iff.mp hxy with ⟨k, hkK, hk⟩
    refine quotientRel_iff.mpr ⟨KrasnerHypermodule.rsmul k r, K.rsmul_mem r hkK, ?_⟩
    have hmem : KrasnerHypermodule.rsmul k r ∈
        (KrasnerHypermodule.rsmul · r) '' HyperAdd.hadd x (-y) := ⟨k, hk, rfl⟩
    rwa [KrasnerHypermodule.hadd_rsmul, KrasnerHypermodule.neg_rsmul] at hmem) q

/-- Induced right `KrasnerHypermodule R (M ⧸ K)` structure on the quotient `M ⧸ K`. -/
instance instKrasnerHypermodule (K : Subhypermodule R M) : KrasnerHypermodule R (M ⧸ K) where
  rsmul := quotientRsmul K
  hadd_rsmul := Quotient.ind₂ fun m₁ m₂ r ↦ by
    change (quotientRsmul K · r) '' (mk K '' HyperAdd.hadd m₁ m₂) =
      mk K '' HyperAdd.hadd (KrasnerHypermodule.rsmul m₁ r) (KrasnerHypermodule.rsmul m₂ r)
    rw [Set.image_image, ← KrasnerHypermodule.hadd_rsmul, Set.image_image]; rfl
  rsmul_hadd := Quotient.ind fun m r₁ r₂ ↦ by
    change (fun r : R ↦ mk K (KrasnerHypermodule.rsmul m r)) '' HyperAdd.hadd r₁ r₂ =
      mk K '' HyperAdd.hadd (KrasnerHypermodule.rsmul m r₁) (KrasnerHypermodule.rsmul m r₂)
    rw [← Set.image_image, KrasnerHypermodule.rsmul_hadd]
  rsmul_mul := Quotient.ind fun m r₁ r₂ ↦ congrArg (mk K) (KrasnerHypermodule.rsmul_mul m r₁ r₂)
  rsmul_zero := Quotient.ind fun m ↦ congrArg (mk K) (KrasnerHypermodule.rsmul_zero m)

@[simp, grind =] theorem mk_rsmul (K : Subhypermodule R M) (m : M) (r : R) :
    KrasnerHypermodule.rsmul (mk K m) r = mk K (KrasnerHypermodule.rsmul m r) := rfl
end Quotient
/-- Canonical surjective strong `R`-hypermodule projection `M → M ⧸ K`. -/
def mkQ (K : Subhypermodule R M) : HypermoduleHom R M (M ⧸ K) :=
  ⟨⟨Quotient.mk K, rfl, fun x y ↦ (Quotient.hadd_mk K x y).symm⟩, fun _ _ ↦ rfl⟩

@[grind =] theorem mkQ_apply (K : Subhypermodule R M) (m : M) : mkQ K m = Quotient.mk K m :=
  rfl

/-- The quotient projection `Subhypermodule.mkQ K : M → M ⧸ K` is surjective. -/
theorem mkQ_surjective (K : Subhypermodule R M) : Function.Surjective (mkQ K) :=
  Quotient.mk_surjective K

@[simp, grind =] theorem mkQ_eq_zero_iff {K : Subhypermodule R M} {m : M} : mkQ K m = 0 ↔ m ∈ K :=
  Quotient.mk_eq_zero_iff

theorem mkQ_eq_mkQ_iff {K : Subhypermodule R M} {x y : M} :
    mkQ K x = mkQ K y ↔ (HyperAdd.hadd x (-y) ∩ K).Nonempty := Quotient.mk_eq_mk_iff

/-- The kernel of `Subhypermodule.mkQ K` recovers `K`. -/
@[simp, grind =] theorem ker_mkQ (K : Subhypermodule R M) : (mkQ K).ker = K := by
  ext m; exact mkQ_eq_zero_iff
end QuotientConstruction
section QuotientUnital
variable {R : Type u} {M : Type v} [KrasnerHyperring R] [AddCanonicalHypergroup M]
  [UnitalKrasnerHypermodule R M]
/-- Induced `UnitalKrasnerHypermodule` structure on `M ⧸ K` over a unital `KrasnerHyperring R`. -/
instance Quotient.instUnitalKrasnerHypermodule (K : Subhypermodule R M) :
    UnitalKrasnerHypermodule R (M ⧸ K) :=
  { Quotient.instKrasnerHypermodule K with
    rsmul_one := Quotient.ind fun m ↦
      congrArg (Quotient.mk K) (UnitalKrasnerHypermodule.rsmul_one m) }
end QuotientUnital
section LiftQ
variable {R : Type u} {M : Type v} {N : Type w} [NonUnitalKrasnerHyperring R]
  [AddCanonicalHypergroup M] [AddCanonicalHypergroup N] [KrasnerHypermodule R M]
  [KrasnerHypermodule R N]
/-- Universal quotient descent for strong `R`-hypermodule homomorphisms (`K ≤ μ.ker`). -/
def liftQ (K : Subhypermodule R M) (μ : HypermoduleHom R M N) (hK : K ≤ μ.ker) :
    HypermoduleHom R (M ⧸ K) N :=
  ⟨⟨_root_.Quotient.lift μ (by
      intro x y (hxy : quotientRel K x y); rcases quotientRel_iff.mp hxy with ⟨k, hkK, hk⟩
      have h0 : (0 : N) ∈ HyperAdd.hadd (μ x) (-μ y) := by
        rw [← μ.map_neg, ← μ.image_hadd]; exact ⟨k, hk, hK hkK⟩
      rw [Polygroup.zero_mem_hadd_iff, neg_inj] at h0; exact h0.symm),
    μ.map_zero,
    Quotient.ind₂ fun x y ↦ by rw [Quotient.hadd_mk, Set.image_image]; exact μ.image_hadd x y⟩,
    Quotient.ind fun m r ↦ μ.map_rsmul m r⟩

@[simp, grind =] theorem liftQ_mkQ (K : Subhypermodule R M) (μ : HypermoduleHom R M N)
    (hK : K ≤ μ.ker) (m : M) : liftQ K μ hK (mkQ K m) = μ m := rfl

@[simp] theorem liftQ_comp_mkQ (K : Subhypermodule R M) (μ : HypermoduleHom R M N)
    (hK : K ≤ μ.ker) : (liftQ K μ hK).comp (mkQ K) = μ := by ext m; rfl

/-- Uniqueness of the descended strong homomorphism `liftQ K μ hK`. -/
theorem liftQ_unique {K : Subhypermodule R M} {μ : HypermoduleHom R M N} (hK : K ≤ μ.ker)
    {g : HypermoduleHom R (M ⧸ K) N} (hg : g.comp (mkQ K) = μ) : g = liftQ K μ hK :=
  DFunLike.ext _ _ (Quotient.ind fun m ↦ DFunLike.congr_fun hg m)

/-- Injectivity characterization of `liftQ K μ hK`: `liftQ K μ hK` is injective iff `μ.ker ≤ K`. -/
theorem injective_liftQ_iff (K : Subhypermodule R M) (μ : HypermoduleHom R M N)
    (hK : K ≤ μ.ker) : Function.Injective (liftQ K μ hK) ↔ μ.ker ≤ K :=
  ⟨fun hinj m hm ↦ mkQ_eq_zero_iff.mp (hinj (by rw [liftQ_mkQ, (liftQ K μ hK).map_zero]; exact hm)),
    fun hle ↦ (HypermoduleHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr (Quotient.ind fun _ hm ↦
      mkQ_eq_zero_iff.mpr (hle hm)))⟩
end LiftQ
end Subhypermodule
namespace HypermoduleHom
section FirstIsomorphismTheorem
variable {R : Type u} {M : Type v} {N : Type w} [NonUnitalKrasnerHyperring R]
  [AddCanonicalHypergroup M] [AddCanonicalHypergroup N] [KrasnerHypermodule R M]
  [KrasnerHypermodule R N]
/-- **First Isomorphism Theorem**: `M ⧸ μ.ker` is canonically isomorphic via `HypermoduleEquiv` to
the image subhypermodule `μ.range` for any strong homomorphism `μ : HypermoduleHom R M N`. -/
noncomputable def quotientKerEquivRange (μ : HypermoduleHom R M N) :
    HypermoduleEquiv R (M ⧸ μ.ker) μ.range :=
  have hker : μ.ker ≤ μ.rangeRestrict.ker := by rw [ker_rangeRestrict]
  HypermoduleEquiv.ofBijective (Subhypermodule.liftQ μ.ker μ.rangeRestrict hker)
    ⟨(Subhypermodule.injective_liftQ_iff μ.ker μ.rangeRestrict hker).mpr
        (by rw [ker_rangeRestrict]),
      fun y ↦ let ⟨m, hm⟩ := μ.rangeRestrict_surjective y; ⟨Subhypermodule.mkQ μ.ker m, hm⟩⟩

@[simp, grind =] theorem quotientKerEquivRange_apply_mkQ (μ : HypermoduleHom R M N) (m : M) :
    μ.quotientKerEquivRange (Subhypermodule.mkQ μ.ker m) = μ.rangeRestrict m := rfl

@[grind =] theorem coe_quotientKerEquivRange_apply_mkQ (μ : HypermoduleHom R M N) (m : M) :
    (μ.quotientKerEquivRange (Subhypermodule.mkQ μ.ker m) : N) = μ m := rfl

/-- **Surjective First Isomorphism Theorem**: a surjective strong homomorphism
`μ : HypermoduleHom R M N` induces a `HypermoduleEquiv` from `M ⧸ μ.ker` onto `N`. -/
noncomputable def quotientKerEquivOfSurjective (μ : HypermoduleHom R M N)
    (hμ : Function.Surjective μ) : HypermoduleEquiv R (M ⧸ μ.ker) N :=
  HypermoduleEquiv.ofBijective (Subhypermodule.liftQ μ.ker μ le_rfl)
    ⟨(Subhypermodule.injective_liftQ_iff μ.ker μ le_rfl).mpr le_rfl,
      fun n ↦ let ⟨m, hm⟩ := hμ n; ⟨Subhypermodule.mkQ μ.ker m, hm⟩⟩

@[simp, grind =] theorem quotientKerEquivOfSurjective_apply_mkQ (μ : HypermoduleHom R M N)
    (hμ : Function.Surjective μ) (m : M) :
    μ.quotientKerEquivOfSurjective hμ (Subhypermodule.mkQ μ.ker m) = μ m := rfl
end FirstIsomorphismTheorem
end HypermoduleHom
end
