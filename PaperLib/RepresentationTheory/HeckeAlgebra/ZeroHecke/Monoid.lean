module

public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import PaperLib.Geometry.Building.ZeroHecke
public import PaperLib.GroupTheory.Coxeter.ParabolicLattice
public import PaperLib.GroupTheory.Coxeter.TitsCone
public import Mathlib.Algebra.PresentedMonoid.Basic

import PaperLib.GroupTheory.Braid.ArtinMonoid.Basic
import PaperLib.GroupTheory.Braid.ArtinMonoid.Defs

/-!
# The Zero-Hecke Monoid, Demazure Multiplication, and J-Triviality

Let `M` be a Coxeter matrix on `B` and let `cs : CoxeterSystem M W` be a Coxeter system of type `M`
on a group `W`. Replacing `sᵢ² = 1` by idempotence `τᵢ² = τᵢ` while retaining the homogeneous
Coxeter braid relations yields the **0-Hecke monoid** `PaperLib.ZeroHeckeMonoid M`, canonically
isomorphic to `PaperLib.CoxeterSystem.DemazureMonoid cs` equipped with intrinsic Demazure
multiplication `cs.demazureMul`.

## Main definitions

* `PaperLib.ZeroHeckeMonoid`, `PaperLib.ZeroHeckeMonoid.gen`, `PaperLib.ZeroHeckeMonoid.lift`,
  `PaperLib.ZeroHeckeMonoid.parabolic`: presented 0-Hecke monoid, standard generators, universal
  homomorphism, and parabolic submonoids.
* `PaperLib.CoxeterSystem.leftDescentSet`, `PaperLib.CoxeterSystem.rightDescentSet`,
  `PaperLib.CoxeterSystem.DemazureMonoid`, `PaperLib.CoxeterSystem.demazureRevEquiv`,
  `PaperLib.CoxeterSystem.demazureParabolic`: descent sets, bundled Demazure monoid carrier,
  reversal anti-isomorphism, and parabolic Demazure submonoids.

## Main results

* `PaperLib.ZeroHeckeMonoid.ofCoxeter`, `PaperLib.ZeroHeckeMonoid.demazureMonoidEquiv`,
  `PaperLib.ZeroHeckeMonoid.reverseOp`, `PaperLib.ZeroHeckeMonoid.reverse`,
  `PaperLib.CoxeterSystem.support_demazureMul`, `PaperLib.ZeroHeckeMonoid.parabolicEquiv`,
  `PaperLib.ZeroHeckeMonoid.parabolicDemazureEquiv`: Matsumoto map, normal-form isomorphism,
  reversal anti-automorphisms, and parabolic restriction.
* `PaperLib.CoxeterSystem.rightWeakLE_iff_exists_demazureMul`,
  `PaperLib.CoxeterSystem.leftWeakLE_iff_exists_demazureMul`,
  `PaperLib.CoxeterSystem.eq_of_demazureMul_twoSided`,
  `PaperLib.ZeroHeckeMonoid.eq_of_mul_twoSided`,
  `PaperLib.ZeroHeckeMonoid.pow_succ_eq_pow_length_longestElement`,
  `PaperLib.ZeroHeckeMonoid.finite_range_pow_succ_iff`,
  `PaperLib.ZeroHeckeMonoid.coxeterMatrixA_two_structure`,
  `PaperLib.ZeroHeckeMonoid.infiniteDihedral_pow_infinite`:
  weak-order divisibility, `J`-triviality, longest-element zero, power stabilization, and rank-two /
  dihedral computations.

## References

* P. N. Norton, *0-Hecke algebras*, J. Austral. Math. Soc. Ser. A **27** (1979), 337–357,
  doi:10.1017/s1446788700012453.
* M. Demazure, *Désingularisation des variétés de Schubert généralisées*, Ann. Sci. École Norm.
  Sup. (4) **7** (1974), 53–88, doi:10.24033/asens.1261.
* R. W. Richardson and T. A. Springer, *The Bruhat order on symmetric varieties*, Geom. Dedicata
  **35** (1990), 389–436, doi:10.1007/bf00147354.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics
  **231**, Springer, 2005, doi:10.1007/3-540-27596-7.
* Jan Dymara, *Old recurrence formulae for growth series of Coxeter groups*, arXiv:2012.10808
  (2020) (source licensed under CC BY 4.0).

## Tags

zero-Hecke monoid, Demazure product, Coxeter system, J-trivial monoid
-/

public section

namespace PaperLib

open _root_.CoxeterSystem

/-- Generating relations for the 0-Hecke monoid of a Coxeter matrix `M`: idempotence and the
homogeneous Coxeter braid relations on `braidWord M i j`. -/
inductive ZeroHeckeMonoid.Rel {B : Type*} (M : CoxeterMatrix B) :
    FreeMonoid B → FreeMonoid B → Prop
  /-- Idempotence relation `i * i ~ i` for each generator index `i : B`. -/
  | mul_self (i : B) : Rel M (FreeMonoid.of i * FreeMonoid.of i) (FreeMonoid.of i)
  /-- Homogeneous Coxeter braid relation `braidWord M i j ~ braidWord M j i` for `i, j : B`. -/
  | braid (i j : B) :
      Rel M (FreeMonoid.ofList (braidWord M i j)) (FreeMonoid.ofList (braidWord M j i))

/-- The **0-Hecke monoid** `H₀(M)` presented on `B` by `τᵢ * τᵢ = τᵢ` and the homogeneous Coxeter
braid relations of `M`. -/
@[expose] def ZeroHeckeMonoid {B : Type*} (M : CoxeterMatrix B) : Type _ :=
  PresentedMonoid (ZeroHeckeMonoid.Rel M)

namespace ZeroHeckeMonoid
section Presentation
variable {B N : Type*} (M : CoxeterMatrix B) [Monoid N]
/-- Monoid structure on `ZeroHeckeMonoid M` inherited from `PresentedMonoid`. -/
instance instMonoid : Monoid (ZeroHeckeMonoid M) :=
  inferInstanceAs (Monoid (PresentedMonoid (Rel M)))

/-- Inhabited instance on `ZeroHeckeMonoid M` pointed at `1`. -/
instance instInhabited : Inhabited (ZeroHeckeMonoid M) := ⟨1⟩

/-- The standard idempotent generator `τᵢ` of `ZeroHeckeMonoid M` attached to `i : B`. -/
def gen (i : B) : ZeroHeckeMonoid M := PresentedMonoid.of (Rel M) i

/-- Definitional unfolding of `ZeroHeckeMonoid.gen M i` as `PresentedMonoid.of (Rel M) i`. -/
theorem gen_def (i : B) : gen M i = PresentedMonoid.of (Rel M) i := (rfl)

private lemma mk_ofList_eq_prod_map_gen (ω : List B) :
    (PresentedMonoid.mk (Rel M) (FreeMonoid.ofList ω) : ZeroHeckeMonoid M) =
      (ω.map (gen M)).prod := by
  induction ω with
  | nil => rfl
  | cons i ω ih => rw [FreeMonoid.ofList_cons, map_mul, List.map_cons, List.prod_cons, ← ih]; rfl

/-- Every standard generator `gen M i` is idempotent: `gen M i * gen M i = gen M i`. -/
@[simp, grind =] theorem gen_mul_self (i : B) : gen M i * gen M i = gen M i :=
  PresentedMonoid.mk_eq_mk_of_rel (Rel.mul_self i)

/-- Every standard generator `gen M i` is an idempotent element of `ZeroHeckeMonoid M`. -/
theorem isIdempotentElem_gen (i : B) : IsIdempotentElem (gen M i) := gen_mul_self M i

/-- The standard generators of `ZeroHeckeMonoid M` satisfy the Coxeter braid relations of `M`. -/
theorem prod_map_gen_braidWord (i j : B) :
    ((braidWord M i j).map (gen M)).prod = ((braidWord M j i).map (gen M)).prod := by
  rw [← mk_ofList_eq_prod_map_gen M, ← mk_ofList_eq_prod_map_gen M]
  exact PresentedMonoid.mk_eq_mk_of_rel (Rel.braid i j)

/-- Generators at Coxeter-matrix entry `M i j = 2` commute in `ZeroHeckeMonoid M`. -/
theorem gen_comm_of_eq_two {M : CoxeterMatrix B} {i j : B} (h : M i j = 2) :
    ZeroHeckeMonoid.gen M i * ZeroHeckeMonoid.gen M j =
      ZeroHeckeMonoid.gen M j * ZeroHeckeMonoid.gen M i := by
  let φ := TauCeti.ArtinMonoid.lift M (ZeroHeckeMonoid.gen M) (prod_map_gen_braidWord M)
  simpa only [φ, map_mul, TauCeti.ArtinMonoid.lift_gen] using
    congrArg φ (TauCeti.ArtinMonoid.gen_mul_gen_comm h)

/-- Generators at Coxeter-matrix entry `M i j = 3` satisfy the length-3 braid relation. -/
theorem gen_braid_of_eq_three {M : CoxeterMatrix B} {i j : B} (h : M i j = 3) :
    ZeroHeckeMonoid.gen M i * ZeroHeckeMonoid.gen M j * ZeroHeckeMonoid.gen M i =
      ZeroHeckeMonoid.gen M j * ZeroHeckeMonoid.gen M i * ZeroHeckeMonoid.gen M j := by
  let φ := TauCeti.ArtinMonoid.lift M (ZeroHeckeMonoid.gen M) (prod_map_gen_braidWord M)
  simpa only [φ, map_mul, TauCeti.ArtinMonoid.lift_gen] using
    congrArg φ (TauCeti.ArtinMonoid.gen_braid h)

/-- The standard generators `{gen M i | i : B}` generate `ZeroHeckeMonoid M` as a monoid. -/
@[simp] theorem closure_range_gen : Submonoid.closure (Set.range (ZeroHeckeMonoid.gen M)) = ⊤ :=
  PresentedMonoid.closure_range_of (Rel M)

/-- Universal property of `ZeroHeckeMonoid M`: any family `f : B → N` of idempotents satisfying the
braid relations of `M` extends to a monoid homomorphism `ZeroHeckeMonoid M →* N`. -/
def lift (f : B → N) (hidem : ∀ i, f i * f i = f i)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod) :
    ZeroHeckeMonoid M →* N :=
  PresentedMonoid.lift (rels := Rel M) f (by
    rintro _ _ (⟨i⟩ | ⟨i, j⟩)
    · simpa only [map_mul, FreeMonoid.lift_eval_of] using hidem i
    · simpa only [FreeMonoid.lift_ofList] using hbraid i j)

/-- Definitional unfolding of `ZeroHeckeMonoid.lift` in terms of `PresentedMonoid.lift`. -/
theorem lift_def (f : B → N) (hidem : ∀ i, f i * f i = f i)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod) :
    lift M f hidem hbraid = PresentedMonoid.lift (rels := Rel M) f (by
      rintro _ _ (⟨i⟩ | ⟨i, j⟩)
      · simpa only [map_mul, FreeMonoid.lift_eval_of] using hidem i
      · simpa only [FreeMonoid.lift_ofList] using hbraid i j) := (rfl)

/-- Evaluating `ZeroHeckeMonoid.lift M f hidem hbraid` on `gen M i` recovers `f i`. -/
@[simp, grind =] theorem lift_gen {M : CoxeterMatrix B} (f : B → N) (hidem : ∀ i, f i * f i = f i)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod) (i : B) :
    lift M f hidem hbraid (gen M i) = f i := (rfl)

/-- Monoid homomorphisms out of `ZeroHeckeMonoid M` are determined by their values on `gen M`. -/
@[ext high] theorem hom_ext {M : CoxeterMatrix B} {φ ψ : ZeroHeckeMonoid M →* N}
    (h : ∀ i, φ (gen M i) = ψ (gen M i)) : φ = ψ := PresentedMonoid.ext (Rel M) h

/-- Existence and uniqueness of the universal monoid homomorphism out of `ZeroHeckeMonoid M`. -/
theorem existsUnique_lift (f : B → N) (hidem : ∀ i, f i * f i = f i)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod) :
    ∃! φ : ZeroHeckeMonoid M →* N, ∀ i, φ (gen M i) = f i :=
  ⟨lift M f hidem hbraid, lift_gen f hidem hbraid,
    fun _ hφ ↦ hom_ext fun i ↦ (hφ i).trans (lift_gen f hidem hbraid i).symm⟩

/-- The **standard parabolic 0-Hecke submonoid** `H_{0, J}(M)` generated by `{gen M j | j ∈ J}`. -/
def parabolic (J : Set B) : Submonoid (ZeroHeckeMonoid M) := Submonoid.closure (gen M '' J)

/-- Definitional unfolding of `ZeroHeckeMonoid.parabolic M J` as `Submonoid.closure`. -/
theorem parabolic_def (J : Set B) : parabolic M J = Submonoid.closure (gen M '' J) := (rfl)

/-- Every generator `gen M i` with `i ∈ J` belongs to `ZeroHeckeMonoid.parabolic M J`. -/
theorem gen_mem_parabolic {M : CoxeterMatrix B} {J : Set B} {i : B} (hi : i ∈ J) :
    gen M i ∈ parabolic M J := Submonoid.subset_closure ⟨i, hi, rfl⟩

/-- Inclusion of index sets induces inclusion of standard parabolic 0-Hecke submonoids. -/
theorem parabolic_mono {M : CoxeterMatrix B} {I J : Set B} (h : I ⊆ J) :
    parabolic M I ≤ parabolic M J := Submonoid.closure_mono (Set.image_mono h)

/-- The standard parabolic 0-Hecke submonoid on the empty index set is `⊥`. -/
@[simp] theorem parabolic_empty : parabolic M ∅ = ⊥ := by simp [parabolic]

/-- The standard parabolic 0-Hecke submonoid on `Set.univ` is `⊤`. -/
@[simp] theorem parabolic_univ : parabolic M Set.univ = ⊤ := by
  rw [parabolic, Set.image_univ, closure_range_gen]
end Presentation
end ZeroHeckeMonoid

namespace CoxeterSystem
section DemazureMul
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- The **left descent set** `Des_L(w) = {i : B | cs.IsLeftDescent w i}` of `w : W`. -/
def leftDescentSet (w : W) : Set B := {i : B | cs.IsLeftDescent w i}

/-- The **right descent set** `Des_R(w) = {i : B | cs.IsRightDescent w i}` of `w : W`. -/
def rightDescentSet (w : W) : Set B := {i : B | cs.IsRightDescent w i}

/-- Definitional unfolding of `cs.leftDescentSet w` as `{i : B | cs.IsLeftDescent w i}`. -/
theorem leftDescentSet_def (w : W) : leftDescentSet cs w = {i : B | cs.IsLeftDescent w i} := (rfl)

/-- Definitional unfolding of `cs.rightDescentSet w` as `{i | cs.IsRightDescent w i}`. -/
theorem rightDescentSet_def (w : W) : rightDescentSet cs w = {i | cs.IsRightDescent w i} := (rfl)

/-- Membership in `cs.leftDescentSet w` is equivalent to `cs.IsLeftDescent w i`. -/
@[simp, grind =] theorem mem_leftDescentSet {w : W} {i : B} :
    i ∈ leftDescentSet cs w ↔ cs.IsLeftDescent w i := Iff.rfl

/-- Membership in `cs.rightDescentSet w` is equivalent to `cs.IsRightDescent w i`. -/
@[simp, grind =] theorem mem_rightDescentSet {w : W} {i : B} :
    i ∈ rightDescentSet cs w ↔ cs.IsRightDescent w i := Iff.rfl

/-- The identity element has empty left descent set. -/
@[simp, grind =] theorem leftDescentSet_one : leftDescentSet cs 1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr cs.not_isLeftDescent_one

/-- The identity element has empty right descent set. -/
@[simp, grind =] theorem rightDescentSet_one : rightDescentSet cs 1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr cs.not_isRightDescent_one

/-- The right descent set of `w⁻¹` equals the left descent set of `w`. -/
@[simp, grind =] theorem rightDescentSet_inv (w : W) :
    rightDescentSet cs w⁻¹ = leftDescentSet cs w := Set.ext fun _ ↦ cs.isRightDescent_inv_iff

/-- The left descent set of `w⁻¹` equals the right descent set of `w`. -/
@[simp, grind =] theorem leftDescentSet_inv (w : W) :
    leftDescentSet cs w⁻¹ = rightDescentSet cs w := Set.ext fun _ ↦ cs.isLeftDescent_inv_iff

/-- Every left descent of `w` belongs to the parabolic support `cs.support w`. -/
theorem leftDescentSet_subset_support (w : W) : leftDescentSet cs w ⊆ cs.support w := fun i hi ↦ by
  obtain ⟨σ, hσ, hσw⟩ := cs.exists_isReduced (cs.simple i * w)
  have hred : cs.IsReduced (i :: σ) := cs.isReduced_cons_of_isLeftDescent hi hσ hσw.symm
  have hw : cs.wordProd (i :: σ) = w := by
    rw [cs.wordProd_cons, ← hσw, cs.simple_mul_simple_cancel_left]
  exact hw ▸ (cs.mem_support_iff_of_isReduced hred).mpr List.mem_cons_self

/-- Every right descent of `w` belongs to the parabolic support `cs.support w`. -/
theorem rightDescentSet_subset_support (w : W) : rightDescentSet cs w ⊆ cs.support w := by
  rw [← leftDescentSet_inv cs, ← cs.support_inv]; exact leftDescentSet_subset_support cs w⁻¹

include cs in
/-- If the Coxeter group `W` is finite, then the index type `B` of simple generators is finite. -/
theorem finite_index [Finite W] : Finite B := Finite.of_injective cs.simple cs.simple_injective

/-- Subword-product characterization of `cs.demazureProd (ω₁ ++ ω₂)`: `z ≤ δ(ω₁ ++ ω₂)` iff
`z = x * y` for some `x ≤ δ(ω₁)` and `y ≤ δ(ω₂)`. -/
theorem bruhatLE_demazureProd_append_iff {z : W} {ω₁ ω₂ : List B} :
    cs.BruhatLE z (cs.demazureProd (ω₁ ++ ω₂)) ↔ ∃ x y : W,
      cs.BruhatLE x (cs.demazureProd ω₁) ∧ cs.BruhatLE y (cs.demazureProd ω₂) ∧ z = x * y := by
  rw [cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq]
  refine ⟨fun ⟨σ, hσ, h⟩ ↦ ?_, fun ⟨x, y, hx, hy, h⟩ ↦ ?_⟩
  · obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := List.sublist_append_iff.mp hσ
    exact ⟨cs.wordProd σ₁, cs.wordProd σ₂,
      cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.mpr ⟨σ₁, hσ₁, rfl⟩,
      cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.mpr ⟨σ₂, hσ₂, rfl⟩,
      h.symm.trans (cs.wordProd_append σ₁ σ₂)⟩
  · obtain ⟨σ₁, hσ₁, rfl⟩ := cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.mp hx
    obtain ⟨σ₂, hσ₂, rfl⟩ := cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.mp hy
    exact ⟨σ₁ ++ σ₂, hσ₁.append hσ₂, (cs.wordProd_append σ₁ σ₂).trans h.symm⟩

/-- For reduced words `ω₁, ω₂`, `cs.demazureMul (cs.wordProd ω₁) (cs.wordProd ω₂)` equals
`cs.demazureProd (ω₁ ++ ω₂)`. -/
theorem demazureMul_wordProd_of_isReduced {ω₁ ω₂ : List B}
    (h₁ : cs.IsReduced ω₁) (h₂ : cs.IsReduced ω₂) :
    cs.demazureMul (cs.wordProd ω₁) (cs.wordProd ω₂) = cs.demazureProd (ω₁ ++ ω₂) := by
  rw [cs.demazureProd_append, cs.demazureProd_eq_wordProd_of_isReduced h₁,
    cs.demazureProd_eq_wordProd_of_isReduced h₂]

private lemma exists_demazureProd_eq (w : W) : ∃ ω : List B, cs.demazureProd ω = w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  exact ⟨ω, cs.demazureProd_eq_wordProd_of_isReduced hω⟩

/-- When lengths add (`ℓ(u * v) = ℓ(u) + ℓ(v)`), Demazure multiplication equals `u * v`. -/
theorem demazureMul_eq_mul_of_length_add {u v : W}
    (h : cs.length (u * v) = cs.length u + cs.length v) : cs.demazureMul u v = u * v := by
  obtain ⟨ω₁, h₁, rfl⟩ := cs.exists_isReduced u; obtain ⟨ω₂, h₂, rfl⟩ := cs.exists_isReduced v
  have hred : cs.IsReduced (ω₁ ++ ω₂) := by
    rw [_root_.CoxeterSystem.IsReduced, cs.wordProd_append, h, h₁.eq, h₂.eq, List.length_append]
  rw [demazureMul_wordProd_of_isReduced cs h₁ h₂,
    cs.demazureProd_eq_wordProd_of_isReduced hred, cs.wordProd_append]
end DemazureMul

/-- The **Demazure monoid** `W^Dem` of `cs`: `W` equipped with `1` and `cs.demazureMul`. -/
@[ext] structure DemazureMonoid {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) where
  /-- Construct an element of `cs.DemazureMonoid` from `w : W`. -/
  ofGroupFun ::
  /-- The underlying element of `W`. -/
  toGroup : W

namespace DemazureMonoid
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
/-- Canonical bijection `W ≃ cs.DemazureMonoid` packaging elements of `W` into `W^Dem`. -/
def ofGroup : W ≃ (DemazureMonoid cs) := ⟨ofGroupFun, toGroup, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `DemazureMonoid.ofGroup w` as `⟨w⟩`. -/
theorem ofGroup_def (w : W) : ofGroup (cs := cs) w = ⟨w⟩ := (rfl)

/-- Extracting the underlying group element from `DemazureMonoid.ofGroup w` returns `w`. -/
@[simp, grind =] theorem toGroup_ofGroup (w : W) : (ofGroup (cs := cs) w).toGroup = w := (rfl)

/-- Repackaging `x.toGroup` via `DemazureMonoid.ofGroup` recovers `x`. -/
@[simp, grind =] theorem ofGroup_toGroup (x : DemazureMonoid cs) : ofGroup x.toGroup = x := (rfl)

/-- The inverse equivalence `DemazureMonoid.ofGroup.symm` sends `x` to `x.toGroup`. -/
@[simp, grind =] theorem ofGroup_symm_apply (x : DemazureMonoid cs) :
    ofGroup.symm x = x.toGroup := (rfl)

/-- `DemazureMonoid.ofGroup` is injective: `ofGroup u = ofGroup v ↔ u = v`. -/
@[grind =] theorem ofGroup_inj {u v : W} : ofGroup (cs := cs) u = ofGroup v ↔ u = v :=
  ofGroup.injective.eq_iff

/-- Unital associative monoid structure on `cs.DemazureMonoid` given by `cs.demazureMul`. -/
noncomputable instance instMonoid : Monoid (DemazureMonoid cs) where
  one := ofGroupFun 1
  mul x y := ofGroupFun (cs.demazureMul x.toGroup y.toGroup)
  one_mul x := DemazureMonoid.ext (cs.one_demazureMul x.toGroup)
  mul_one x := DemazureMonoid.ext (cs.demazureMul_one x.toGroup)
  mul_assoc x y z := DemazureMonoid.ext (cs.demazureMul_assoc x.toGroup y.toGroup z.toGroup)

/-- Inhabited instance on `cs.DemazureMonoid` pointed at `1`. -/
noncomputable instance instInhabited : Inhabited (DemazureMonoid cs) := ⟨1⟩

/-- Subsingleton instance on `cs.DemazureMonoid` when `W` is a subsingleton. -/
instance instSubsingleton [Subsingleton W] : Subsingleton (DemazureMonoid cs) :=
  ofGroup.symm.injective.subsingleton

/-- Nontriviality of `cs.DemazureMonoid` when `W` is nontrivial. -/
instance instNontrivial [Nontrivial W] : Nontrivial (DemazureMonoid cs) := ofGroup.symm.nontrivial

/-- Finiteness of `cs.DemazureMonoid` when `W` is finite. -/
instance instFinite [Finite W] : Finite (DemazureMonoid cs) := Finite.of_equiv W ofGroup

/-- `Fintype` structure on `cs.DemazureMonoid` transported from `W`. -/
instance instFintype [Fintype W] : Fintype (DemazureMonoid cs) := Fintype.ofEquiv W ofGroup

/-- Decidable equality on `cs.DemazureMonoid` transported from `W`. -/
instance instDecidableEq [DecidableEq W] : DecidableEq (DemazureMonoid cs) :=
  ofGroup.symm.injective.decidableEq

/-- The underlying group element of `1 : cs.DemazureMonoid` is `1 : W`. -/
@[simp, grind =] theorem one_toGroup : (1 : DemazureMonoid cs).toGroup = 1 := (rfl)

/-- Multiplication in `cs.DemazureMonoid` corresponds to `cs.demazureMul` on `W`. -/
@[simp, grind =] theorem mul_toGroup (x y : DemazureMonoid cs) :
    (x * y).toGroup = cs.demazureMul x.toGroup y.toGroup := (rfl)

/-- `DemazureMonoid.ofGroup` maps `1 : W` to `1 : cs.DemazureMonoid`. -/
@[simp, grind =] theorem ofGroup_one : ofGroup (cs := cs) 1 = 1 := (rfl)

/-- `DemazureMonoid.ofGroup` sends `cs.demazureMul u v` to `ofGroup u * ofGroup v`. -/
@[simp, grind =] theorem ofGroup_mul (u v : W) :
    ofGroup (cs := cs) (cs.demazureMul u v) = ofGroup u * ofGroup v := (rfl)

/-- Evaluating a word of simple reflections in `cs.DemazureMonoid` produces `cs.demazureProd ω`. -/
@[simp, grind =] theorem list_prod_map_ofGroup_simple (ω : List B) :
    (ω.map fun i ↦ ofGroup (cs := cs) (cs.simple i)).prod = ofGroup (cs.demazureProd ω) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, ih, ← ofGroup_mul, cs.simple_demazureMul,
      cs.demazureProd_cons_eq_demazureLeftStep]
end DemazureMonoid
end CoxeterSystem

namespace ZeroHeckeMonoid
section Isomorphism
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- The **Matsumoto reduced-word map** `W → ZeroHeckeMonoid M`, sending `w` to `τ_{i₁} ⋯ τ_{iₖ}`. -/
noncomputable def ofCoxeter (w : W) : ZeroHeckeMonoid M :=
  (TauCeti.existsUnique_reducedWordLift cs (gen M) (prod_map_gen_braidWord M)).exists.choose w

/-- Definitional unfolding of `ofCoxeter cs w` via `TauCeti.existsUnique_reducedWordLift`. -/
theorem ofCoxeter_def (w : W) : ofCoxeter cs w = (TauCeti.existsUnique_reducedWordLift cs (gen M)
    (prod_map_gen_braidWord M)).exists.choose w := (rfl)

/-- On any reduced word `ω`, `ofCoxeter cs (cs.wordProd ω)` equals `(ω.map (gen M)).prod`. -/
theorem ofCoxeter_wordProd {ω : List B} (hω : cs.IsReduced ω) :
    ofCoxeter cs (cs.wordProd ω) = (ω.map (gen M)).prod :=
  (TauCeti.existsUnique_reducedWordLift cs (gen M)
    (prod_map_gen_braidWord M)).exists.choose_spec ω hω

/-- `ofCoxeter cs` sends `1 : W` to `1 : ZeroHeckeMonoid M`. -/
@[simp, grind =] theorem ofCoxeter_one : ofCoxeter cs 1 = 1 := by
  have hnil : cs.IsReduced ([] : List B) := by
    rw [_root_.CoxeterSystem.IsReduced, cs.wordProd_nil, cs.length_one]; rfl
  simpa using ofCoxeter_wordProd cs hnil

/-- `ofCoxeter cs` sends each simple reflection `cs.simple i` to `gen M i`. -/
@[simp, grind =] theorem ofCoxeter_simple (i : B) : ofCoxeter cs (cs.simple i) = gen M i := by
  have h1 : cs.IsReduced [i] := by
    rw [_root_.CoxeterSystem.IsReduced, cs.wordProd_singleton, cs.length_simple]; rfl
  simpa using ofCoxeter_wordProd cs h1

/-- For every word `ω : List B`, `ofCoxeter cs (cs.demazureProd ω) = (ω.map (gen M)).prod`. -/
theorem ofCoxeter_demazureProd (ω : List B) :
    ofCoxeter cs (cs.demazureProd ω) = (ω.map (gen M)).prod := by
  obtain ⟨σ, hσ, hprod⟩ := cs.exists_isReduced (cs.demazureProd ω)
  rw [hprod, ofCoxeter_wordProd cs hσ]
  exact (cs.prod_map_eq_of_wordProd_eq_demazureProd (gen M)
    (prod_map_gen_braidWord M) (gen_mul_self M) hσ hprod.symm).symm

/-- `ofCoxeter cs` sends Demazure products `cs.demazureMul u v` to products. -/
@[simp, grind =] theorem ofCoxeter_demazureMul (u v : W) :
    ofCoxeter cs (cs.demazureMul u v) = ofCoxeter cs u * ofCoxeter cs v := by
  obtain ⟨ω₁, h₁, rfl⟩ := cs.exists_isReduced u; obtain ⟨ω₂, h₂, rfl⟩ := cs.exists_isReduced v
  rw [CoxeterSystem.demazureMul_wordProd_of_isReduced cs h₁ h₂, ofCoxeter_demazureProd,
    List.map_append,
    List.prod_append, ofCoxeter_wordProd cs h₁, ofCoxeter_wordProd cs h₂]

private noncomputable def toDemazureMonoidHom :
    ZeroHeckeMonoid M →* CoxeterSystem.DemazureMonoid cs :=
  lift M (fun i ↦ CoxeterSystem.DemazureMonoid.ofGroup (cs.simple i))
    (fun i ↦ CoxeterSystem.DemazureMonoid.ext (by
      change cs.demazureMul (cs.simple i) (cs.simple i) = cs.simple i
      rw [cs.simple_demazureMul, cs.demazureLeftStep_simple_self]))
    fun i j ↦ by
      rw [CoxeterSystem.DemazureMonoid.list_prod_map_ofGroup_simple,
        CoxeterSystem.DemazureMonoid.list_prod_map_ofGroup_simple,
        cs.demazureProd_eq_wordProd_of_isReduced (cs.isReduced_braidWord i j),
        cs.demazureProd_eq_wordProd_of_isReduced (cs.isReduced_braidWord j i),
        cs.wordProd_braidWord_eq]

private lemma toDemazureMonoidHom_prod_map_gen (ω : List B) :
    toDemazureMonoidHom cs ((ω.map (gen M)).prod) =
      CoxeterSystem.DemazureMonoid.ofGroup (cs.demazureProd ω) := by
  rw [map_list_prod,
    List.map_map]; exact CoxeterSystem.DemazureMonoid.list_prod_map_ofGroup_simple ω

/-- **Normal-form isomorphism**: `ZeroHeckeMonoid M` is canonically isomorphic to
`cs.DemazureMonoid` via `gen M i ↦ DemazureMonoid.ofGroup (cs.simple i)` and inverse
`x ↦ ofCoxeter cs x.toGroup`. -/
noncomputable def demazureMonoidEquiv : ZeroHeckeMonoid M ≃* CoxeterSystem.DemazureMonoid cs where
  toFun := toDemazureMonoidHom cs
  invFun x := ofCoxeter cs x.toGroup
  left_inv x := PresentedMonoid.inductionOn x fun a ↦ by
    change ofCoxeter cs (toDemazureMonoidHom cs (PresentedMonoid.mk (Rel M) a)).toGroup = _
    rw [← FreeMonoid.ofList_toList a, mk_ofList_eq_prod_map_gen, toDemazureMonoidHom_prod_map_gen,
      CoxeterSystem.DemazureMonoid.toGroup_ofGroup, ofCoxeter_demazureProd]
  right_inv x := by
    obtain ⟨ω, hω, hprod⟩ :=
      cs.exists_isReduced x.toGroup; refine CoxeterSystem.DemazureMonoid.ext ?_
    change (toDemazureMonoidHom cs (ofCoxeter cs x.toGroup)).toGroup = x.toGroup
    rw [hprod, ofCoxeter_wordProd cs hω, toDemazureMonoidHom_prod_map_gen,
      CoxeterSystem.DemazureMonoid.toGroup_ofGroup, cs.demazureProd_eq_wordProd_of_isReduced hω]
  map_mul' := map_mul (toDemazureMonoidHom cs)

/-- `demazureMonoidEquiv cs` sends `gen M i` to `DemazureMonoid.ofGroup (cs.simple i)`. -/
@[simp, grind =] theorem demazureMonoidEquiv_gen (i : B) :
    demazureMonoidEquiv cs (gen M i) = CoxeterSystem.DemazureMonoid.ofGroup (cs.simple i) := (rfl)

/-- The inverse of `demazureMonoidEquiv cs` sends `x` to `ofCoxeter cs x.toGroup`. -/
@[simp, grind =] theorem demazureMonoidEquiv_symm_apply (x : CoxeterSystem.DemazureMonoid cs) :
    (demazureMonoidEquiv cs).symm x = ofCoxeter cs x.toGroup := (rfl)

/-- `demazureMonoidEquiv cs` sends `ofCoxeter cs w` to `DemazureMonoid.ofGroup w`. -/
@[simp, grind =] theorem demazureMonoidEquiv_ofCoxeter (w : W) :
    demazureMonoidEquiv cs (ofCoxeter cs w) = CoxeterSystem.DemazureMonoid.ofGroup w :=
  (demazureMonoidEquiv cs).apply_symm_apply (CoxeterSystem.DemazureMonoid.ofGroup w)

/-- `ofCoxeter cs : W → ZeroHeckeMonoid M` is a bijection. -/
theorem ofCoxeter_bijective : Function.Bijective (ofCoxeter cs) :=
  ((demazureMonoidEquiv cs).symm.toEquiv.bijective).comp
    CoxeterSystem.DemazureMonoid.ofGroup.bijective

/-- `ofCoxeter cs : W → ZeroHeckeMonoid M` is injective. -/
theorem ofCoxeter_injective : Function.Injective (ofCoxeter cs) := (ofCoxeter_bijective cs).1

/-- `ofCoxeter cs u = ofCoxeter cs v` holds iff `u = v`. -/
@[simp, grind =] theorem ofCoxeter_inj {u v : W} : ofCoxeter cs u = ofCoxeter cs v ↔ u = v :=
  (ofCoxeter_injective cs).eq_iff

/-- `ofCoxeter cs : W → ZeroHeckeMonoid M` is surjective. -/
theorem ofCoxeter_surjective : Function.Surjective (ofCoxeter cs) := (ofCoxeter_bijective cs).2

/-- The generator map `gen M : B → ZeroHeckeMonoid M` is injective for every Coxeter matrix `M`. -/
theorem gen_injective (M : CoxeterMatrix B) : Function.Injective (ZeroHeckeMonoid.gen M) :=
  fun _ _ hij ↦ M.toCoxeterSystem.simple_injective
    (congrArg (fun x ↦ (demazureMonoidEquiv M.toCoxeterSystem x).toGroup) hij)

/-- `ZeroHeckeMonoid M` has the same `Nat.card` as any Coxeter group `W` of type `M`. -/
theorem natCard_eq (cs : CoxeterSystem M W) : Nat.card (ZeroHeckeMonoid M) = Nat.card W :=
  Nat.card_congr ((demazureMonoidEquiv cs).toEquiv.trans CoxeterSystem.DemazureMonoid.ofGroup.symm)

/-- When `W` is finite, `ZeroHeckeMonoid M` is finite. -/
theorem finite_of_finite (cs : CoxeterSystem M W) [Finite W] : Finite (ZeroHeckeMonoid M) :=
  Finite.of_equiv (CoxeterSystem.DemazureMonoid cs) (demazureMonoidEquiv cs).symm.toEquiv
end Isomorphism
end ZeroHeckeMonoid

namespace CoxeterSystem
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- Group inversion `w ↦ w⁻¹` as an isomorphism `cs.DemazureMonoid ≃* cs.DemazureMonoidᵐᵒᵖ`. -/
noncomputable def demazureRevEquiv : DemazureMonoid cs ≃* (DemazureMonoid cs)ᵐᵒᵖ where
  toFun x := MulOpposite.op (DemazureMonoid.ofGroup x.toGroup⁻¹)
  invFun y := DemazureMonoid.ofGroup (MulOpposite.unop y).toGroup⁻¹
  left_inv x := DemazureMonoid.ext (inv_inv x.toGroup)
  right_inv _ := MulOpposite.unop_injective (DemazureMonoid.ext (inv_inv _))
  map_mul' x y := MulOpposite.unop_injective <|
    DemazureMonoid.ext (cs.inv_demazureMul x.toGroup y.toGroup)

/-- Definitional unfolding of `cs.demazureRevEquiv x` as `MulOpposite.op (ofGroup x.toGroup⁻¹)`. -/
theorem demazureRevEquiv_def (x : DemazureMonoid cs) :
    demazureRevEquiv cs x = MulOpposite.op (DemazureMonoid.ofGroup x.toGroup⁻¹) := (rfl)

/-- `cs.demazureRevEquiv` sends `DemazureMonoid.ofGroup w` to `MulOpposite.op (ofGroup w⁻¹)`. -/
@[simp, grind =] theorem demazureRevEquiv_apply (w : W) :
    demazureRevEquiv cs (DemazureMonoid.ofGroup w) =
      MulOpposite.op (DemazureMonoid.ofGroup w⁻¹) := (rfl)

/-- `cs.demazureRevEquiv.symm` sends `MulOpposite.op (ofGroup w)` to `ofGroup w⁻¹`. -/
@[simp, grind =] theorem demazureRevEquiv_symm_apply (w : W) :
    (demazureRevEquiv cs).symm (MulOpposite.op (DemazureMonoid.ofGroup w)) =
      DemazureMonoid.ofGroup w⁻¹ := (rfl)
end CoxeterSystem

namespace ZeroHeckeMonoid
section Reversal
variable {B W : Type*} [Group W] (M : CoxeterMatrix B)
private lemma op_gen_braid {M : CoxeterMatrix B} (i j : B) :
    ((braidWord M i j).map fun k ↦ MulOpposite.op (gen M k)).prod =
      ((braidWord M j i).map fun k ↦ MulOpposite.op (gen M k)).prod := by
  have hop : ∀ ω : List B, (ω.map fun k ↦ MulOpposite.op (gen M k)).prod =
      MulOpposite.op ((ω.reverse.map (gen M)).prod) := fun ω ↦ by
    induction ω with
    | nil => rfl
    | cons k ω ih =>
      rw [List.map_cons, List.prod_cons, ih, List.reverse_cons, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, MulOpposite.op_mul]
  rw [hop, hop]; apply congrArg MulOpposite.op
  rw [braidWord, braidWord, M.symmetric j i, TauCeti.reverse_alternatingWord,
    TauCeti.reverse_alternatingWord]
  by_cases he : Even (M i j) <;> simp only [he, ↓reduceIte]
  · simpa only [braidWord, M.symmetric j i] using prod_map_gen_braidWord M j i
  · simpa only [braidWord, M.symmetric j i] using prod_map_gen_braidWord M i j

private def reverseHom (M : CoxeterMatrix B) : ZeroHeckeMonoid M →* (ZeroHeckeMonoid M)ᵐᵒᵖ :=
  lift M (fun i ↦ MulOpposite.op (gen M i))
    (fun i ↦ by rw [← MulOpposite.op_mul, gen_mul_self]) op_gen_braid

private def reverseInvHom (M : CoxeterMatrix B) : (ZeroHeckeMonoid M)ᵐᵒᵖ →* ZeroHeckeMonoid M where
  toFun y := MulOpposite.unop (reverseHom M (MulOpposite.unop y))
  map_one' := rfl
  map_mul' _ _ := by simp only [MulOpposite.unop_mul, map_mul]

/-- The involutive **word-reversal anti-automorphism** `ZeroHeckeMonoid M ≃* (ZeroHeckeMonoid M)ᵐᵒᵖ`
fixing every generator `gen M i`. -/
def reverseOp : ZeroHeckeMonoid M ≃* (ZeroHeckeMonoid M)ᵐᵒᵖ where
  toFun := reverseHom M
  invFun := reverseInvHom M
  left_inv x := DFunLike.congr_fun
    (hom_ext (φ := (reverseInvHom M).comp (reverseHom M)) (ψ := MonoidHom.id _) fun _ ↦ rfl) x
  right_inv y := MulOpposite.unop_injective <| DFunLike.congr_fun
    (hom_ext (φ := (reverseInvHom M).comp (reverseHom M)) (ψ := MonoidHom.id _) fun _ ↦ rfl)
    (MulOpposite.unop y)
  map_mul' := map_mul (reverseHom M)

/-- `reverseOp M` sends each generator `gen M i` to `MulOpposite.op (gen M i)`. -/
@[simp, grind =] theorem reverseOp_gen {M : CoxeterMatrix B} (i : B) :
    reverseOp M (gen M i) = MulOpposite.op (gen M i) := (rfl)

/-- The involutive **reversal map** `ZeroHeckeMonoid M → ZeroHeckeMonoid M` reversing products of
generators and sending `ofCoxeter cs w` to `ofCoxeter cs w⁻¹`. -/
def reverse (x : ZeroHeckeMonoid M) : ZeroHeckeMonoid M := MulOpposite.unop (reverseOp M x)

/-- Definitional unfolding of `reverse M x` as `(reverseOp M x).unop`. -/
theorem reverse_def (x : ZeroHeckeMonoid M) : reverse M x = (reverseOp M x).unop := (rfl)

/-- `reverse M` fixes every standard generator `gen M i`. -/
@[simp, grind =] theorem reverse_gen {M : CoxeterMatrix B} (i : B) :
    reverse M (gen M i) = gen M i := (rfl)

/-- `reverse M` fixes `1`. -/
@[simp, grind =] theorem reverse_one : reverse M 1 = 1 := (rfl)

/-- `reverse M` is anti-multiplicative: `reverse M (x * y) = reverse M y * reverse M x`. -/
@[simp, grind =] theorem reverse_mul {M : CoxeterMatrix B} (x y : ZeroHeckeMonoid M) :
    reverse M (x * y) = reverse M y * reverse M x := by simp [reverse, map_mul]

/-- Under `ofCoxeter cs`, `reverse M` corresponds to group inversion `w ↦ w⁻¹`. -/
@[simp, grind =] theorem reverse_ofCoxeter {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) :
    reverse M (ofCoxeter cs w) = ofCoxeter cs w⁻¹ := by
  have hhom : (reverseOp M).toMonoidHom =
      (demazureMonoidEquiv cs).symm.toMonoidHom.op.comp
        ((CoxeterSystem.demazureRevEquiv cs).toMonoidHom.comp (demazureMonoidEquiv cs).toMonoidHom)
          :=
    hom_ext fun i ↦ by simp
  simpa [reverse] using congrArg MulOpposite.unop (DFunLike.congr_fun hhom (ofCoxeter cs w))

/-- `reverse M` is an involution: `reverse M (reverse M x) = x`. -/
@[simp, grind =] theorem reverse_reverse {M : CoxeterMatrix B} (x : ZeroHeckeMonoid M) :
    reverse M (reverse M x) = x := by
  obtain ⟨w, rfl⟩ := ofCoxeter_surjective M.toCoxeterSystem x
  rw [reverse_ofCoxeter, reverse_ofCoxeter, inv_inv]
end Reversal
end ZeroHeckeMonoid

namespace CoxeterSystem
section Parabolic
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- Left factor lies below `cs.demazureMul u v` in the strong Bruhat order. -/
theorem bruhatLE_demazureMul_left (u v : W) : cs.BruhatLE u (cs.demazureMul u v) := by
  obtain ⟨ω₁, h₁, rfl⟩ := cs.exists_isReduced u; obtain ⟨ω₂, h₂, rfl⟩ := cs.exists_isReduced v
  rw [demazureMul_wordProd_of_isReduced cs h₁ h₂, ← cs.demazureProd_eq_wordProd_of_isReduced h₁]
  exact cs.bruhatLE_demazureProd_of_sublist (List.sublist_append_left ω₁ ω₂)

/-- Right factor lies below `cs.demazureMul u v` in the strong Bruhat order. -/
theorem bruhatLE_demazureMul_right (u v : W) : cs.BruhatLE v (cs.demazureMul u v) := by
  obtain ⟨ω₁, h₁, rfl⟩ := cs.exists_isReduced u; obtain ⟨ω₂, h₂, rfl⟩ := cs.exists_isReduced v
  rw [demazureMul_wordProd_of_isReduced cs h₁ h₂, ← cs.demazureProd_eq_wordProd_of_isReduced h₂]
  exact cs.bruhatLE_demazureProd_of_sublist (List.sublist_append_right ω₁ ω₂)

private lemma support_mono_of_bruhatLE {u v : W} (h : cs.BruhatLE u v) :
    cs.support u ⊆ cs.support v := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v
  obtain ⟨σ, hσω, rfl⟩ := (cs.bruhatLE_iff_exists_sublist_wordProd_eq hω).mp h
  exact fun _ hi ↦ (cs.mem_support_iff_of_isReduced hω).mpr
    (hσω.subset (cs.support_wordProd_subset σ hi))

/-- **Parabolic support of a Demazure product**:
`cs.support (cs.demazureMul u v) = cs.support u ∪ cs.support v`. -/
@[simp, grind =] theorem support_demazureMul (u v : W) :
    cs.support (cs.demazureMul u v) = cs.support u ∪ cs.support v := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (support_mono_of_bruhatLE cs (bruhatLE_demazureMul_left cs u v))
      (support_mono_of_bruhatLE cs (bruhatLE_demazureMul_right cs u v)))
  obtain ⟨ω₁, h₁, rfl⟩ := cs.exists_isReduced u; obtain ⟨ω₂, h₂, rfl⟩ := cs.exists_isReduced v
  rw [demazureMul_wordProd_of_isReduced cs h₁ h₂]
  obtain ⟨σ, hsub, hred, hprod⟩ := cs.exists_sublist_isReduced_wordProd_eq_demazureProd (ω₁ ++ ω₂)
  intro i hi; rw [← hprod, cs.mem_support_iff_of_isReduced hred] at hi
  exact (List.mem_append.mp (hsub.subset hi)).imp
    (cs.mem_support_iff_of_isReduced h₁).mpr (cs.mem_support_iff_of_isReduced h₂).mpr

/-- A Demazure product lies in `cs.parabolic J` iff both factors do. -/
@[simp, grind =] theorem demazureMul_mem_parabolic_iff {J : Set B} {u v : W} :
    cs.demazureMul u v ∈ cs.parabolic J ↔ u ∈ cs.parabolic J ∧ v ∈ cs.parabolic J := by
  simp only [cs.mem_parabolic_iff_support_subset, support_demazureMul cs, Set.union_subset_iff]

/-- The **standard parabolic Demazure submonoid** `W_J^Dem ≤ cs.DemazureMonoid` on `J : Set B`. -/
noncomputable def demazureParabolic (J : Set B) : Submonoid (DemazureMonoid cs) where
  carrier := {x | x.toGroup ∈ cs.parabolic J}
  one_mem' := one_mem (cs.parabolic J)
  mul_mem' hu hv := (demazureMul_mem_parabolic_iff cs).mpr ⟨hu, hv⟩

/-- Definitional unfolding of the carrier of `cs.demazureParabolic J`. -/
theorem demazureParabolic_def (J : Set B) :
    (demazureParabolic cs J : Set (DemazureMonoid cs)) = {x | x.toGroup ∈ cs.parabolic J} := (rfl)

/-- `x ∈ cs.demazureParabolic J` holds iff `x.toGroup ∈ cs.parabolic J`. -/
@[simp, grind =] theorem mem_demazureParabolic_iff {J : Set B} {x : DemazureMonoid cs} :
    x ∈ demazureParabolic cs J ↔ x.toGroup ∈ cs.parabolic J := Iff.rfl

private lemma parabolicSystem_isLeftDescent_iff (J : Set B) (x : cs.parabolic J) (i : J) :
    (cs.parabolicSystem J).IsLeftDescent x i ↔ cs.IsLeftDescent x.val i.val := by
  rw [(cs.parabolicSystem J).isLeftDescent_iff, cs.isLeftDescent_iff, cs.parabolicSystem_length,
    cs.parabolicSystem_length, Subgroup.coe_mul, cs.parabolicSystem_simple]

private lemma parabolicSystem_demazureProd_coe (J : Set B) (ω : List J) :
    (((cs.parabolicSystem J).demazureProd ω : cs.parabolic J) : W) =
      cs.demazureProd (ω.map Subtype.val) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    by_cases h : (cs.parabolicSystem J).IsLeftDescent ((cs.parabolicSystem J).demazureProd ω) i
    · have h' : cs.IsLeftDescent (cs.demazureProd (ω.map Subtype.val)) i.val :=
        ih ▸ (parabolicSystem_isLeftDescent_iff cs J _ i).mp h
      rw [(cs.parabolicSystem J).demazureProd_cons_of_isLeftDescent h, List.map_cons,
        cs.demazureProd_cons_of_isLeftDescent h', ih]
    · have h' : ¬ cs.IsLeftDescent (cs.demazureProd (ω.map Subtype.val)) i.val :=
        ih ▸ mt (parabolicSystem_isLeftDescent_iff cs J _ i).mpr h
      rw [(cs.parabolicSystem J).demazureProd_cons_of_not_isLeftDescent h, Subgroup.coe_mul,
        cs.parabolicSystem_simple, List.map_cons, cs.demazureProd_cons_of_not_isLeftDescent h', ih]

/-- Intrinsic Demazure multiplication on `cs.parabolicSystem J` agrees with `cs.demazureMul`. -/
@[simp, grind =] theorem parabolicSystem_demazureMul (J : Set B) (x y : cs.parabolic J) :
    (((cs.parabolicSystem J).demazureMul x y : cs.parabolic J) : W) =
      cs.demazureMul x.val y.val := by
  obtain ⟨ω₁, h₁, rfl⟩ := (cs.parabolicSystem J).exists_isReduced x
  obtain ⟨ω₂, h₂, rfl⟩ := (cs.parabolicSystem J).exists_isReduced y
  rw [(demazureMul_wordProd_of_isReduced (cs.parabolicSystem J)) h₁ h₂,
    parabolicSystem_demazureProd_coe, cs.parabolicSystem_wordProd, cs.parabolicSystem_wordProd,
    demazureMul_wordProd_of_isReduced cs ((cs.parabolicSystem_isReduced_iff J ω₁).mp h₁)
      ((cs.parabolicSystem_isReduced_iff J ω₂).mp h₂), List.map_append]

/-- Canonical monoid isomorphism between `(cs.parabolicSystem J).DemazureMonoid` and
`cs.demazureParabolic J`. -/
noncomputable def parabolicSystemDemazureEquiv (J : Set B) :
    (DemazureMonoid (cs.parabolicSystem J)) ≃* demazureParabolic cs J where
  toFun x := ⟨DemazureMonoid.ofGroup x.toGroup.val, x.toGroup.property⟩
  invFun y := DemazureMonoid.ofGroup ⟨y.val.toGroup, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := Subtype.ext <| DemazureMonoid.ext <| parabolicSystem_demazureMul cs J _ _

/-- `cs.parabolicSystemDemazureEquiv J` preserves the underlying element of `W`. -/
@[simp, grind =] theorem parabolicSystemDemazureEquiv_apply_toGroup (J : Set B)
    (x : (DemazureMonoid (cs.parabolicSystem J))) :
    (parabolicSystemDemazureEquiv cs J x : DemazureMonoid cs).toGroup = x.toGroup.val := (rfl)
end Parabolic
end CoxeterSystem

namespace ZeroHeckeMonoid
section ParabolicRestriction
variable {B W : Type*} [Group W] (M : CoxeterMatrix B)
/-- Image of `ZeroHeckeMonoid.parabolic M J` under `demazureMonoidEquiv cs` is
`cs.demazureParabolic J`. -/
theorem map_parabolic_demazureMonoidEquiv {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (J : Set B) :
    (parabolic M J).map (demazureMonoidEquiv cs).toMonoidHom =
      CoxeterSystem.demazureParabolic cs J := by
  refine le_antisymm ?_ ?_
  · rw [Submonoid.map_le_iff_le_comap, parabolic_def, Submonoid.closure_le]
    rintro _ ⟨j, hj, rfl⟩; exact cs.simple_mem_parabolic hj
  · intro x hx
    obtain ⟨ω, hω, hJ, hprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hx
    refine ⟨ofCoxeter cs x.toGroup, ?_, by simp⟩
    rw [← hprod, ofCoxeter_wordProd cs hω, parabolic_def]
    exact Submonoid.list_prod_mem _ fun y hy ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy; exact Submonoid.subset_closure ⟨j, hJ j hj, rfl⟩

/-- `ofCoxeter cs w` belongs to `ZeroHeckeMonoid.parabolic M J` iff `w ∈ cs.parabolic J`. -/
@[simp, grind =] theorem ofCoxeter_mem_parabolic_iff {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {J : Set B} {w : W} : ofCoxeter cs w ∈ parabolic M J ↔ w ∈ cs.parabolic J := by
  have hmem : CoxeterSystem.DemazureMonoid.ofGroup (cs :=
    cs) w ∈ CoxeterSystem.demazureParabolic cs J ↔ w ∈ cs.parabolic J :=
    Iff.rfl
  rw [← hmem, ← demazureMonoidEquiv_ofCoxeter cs w, ← map_parabolic_demazureMonoidEquiv cs J]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨y, hy, heq⟩ ↦ (demazureMonoidEquiv cs).injective heq ▸ hy⟩

/-- Canonical monoid isomorphism `H_{0, J}(M) ≃* W_J^Dem` restricting `demazureMonoidEquiv cs`. -/
noncomputable def parabolicDemazureEquiv {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (J : Set B) : parabolic M J ≃* CoxeterSystem.demazureParabolic cs J :=
  (Submonoid.equivMapOfInjective (parabolic M J) (demazureMonoidEquiv cs).toMonoidHom
    (demazureMonoidEquiv cs).injective).trans
    (MulEquiv.submonoidCongr (map_parabolic_demazureMonoidEquiv cs J))

/-- Applying `parabolicDemazureEquiv cs J` agrees with `demazureMonoidEquiv cs` on coercions. -/
@[simp, grind =] theorem coe_parabolicDemazureEquiv_apply {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) (x : parabolic M J) :
    (parabolicDemazureEquiv cs J x : CoxeterSystem.DemazureMonoid cs) =
      demazureMonoidEquiv cs x.val := (rfl)

/-- The inverse of `parabolicDemazureEquiv cs J` sends `y` to `ofCoxeter cs y.1.toGroup`. -/
@[simp, grind =] theorem coe_parabolicDemazureEquiv_symm_apply {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) (y : CoxeterSystem.demazureParabolic cs J) :
    ((parabolicDemazureEquiv cs J).symm y : ZeroHeckeMonoid M) = ofCoxeter cs y.val.toGroup := by
  apply (demazureMonoidEquiv cs).injective
  rw [demazureMonoidEquiv_ofCoxeter, CoxeterSystem.DemazureMonoid.ofGroup_toGroup]
  exact congrArg Subtype.val ((parabolicDemazureEquiv cs J).apply_symm_apply y)

/-- **Parabolic restriction isomorphism**: the 0-Hecke monoid of the restricted Coxeter matrix
`M|_J` is canonically isomorphic to `ZeroHeckeMonoid.parabolic M J`. -/
noncomputable def parabolicEquiv (J : Set B) :
    ZeroHeckeMonoid (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective) ≃*
      parabolic M J :=
  let cs := M.toCoxeterSystem
  ((demazureMonoidEquiv (cs.parabolicSystem J)).trans
    (CoxeterSystem.parabolicSystemDemazureEquiv cs J)).trans (parabolicDemazureEquiv cs J).symm

/-- `parabolicEquiv M J` sends each generator `i : J` of `H₀(M|_J)` to `gen M i.1`. -/
@[simp, grind =] theorem coe_parabolicEquiv_gen {M : CoxeterMatrix B} (J : Set B) (i : J) :
    (parabolicEquiv M J
      (gen (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective) i) :
      ZeroHeckeMonoid M) = gen M i.val := by
  simp only [parabolicEquiv, MulEquiv.trans_apply, demazureMonoidEquiv_gen,
    coe_parabolicDemazureEquiv_symm_apply,
    CoxeterSystem.parabolicSystemDemazureEquiv_apply_toGroup,
    CoxeterSystem.DemazureMonoid.toGroup_ofGroup, parabolicSystem_simple, ofCoxeter_simple]
end ParabolicRestriction
end ZeroHeckeMonoid

namespace CoxeterSystem
section DivisibilityAndPowers
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- Length monotonicity on the left factor: `ℓ(u) ≤ ℓ(u ⋆ v)`. -/
theorem length_le_length_demazureMul_left (u v : W) :
    cs.length u ≤ cs.length (cs.demazureMul u v) := (bruhatLE_demazureMul_left cs u v).length_le

/-- Length monotonicity on the right factor: `ℓ(v) ≤ ℓ(u ⋆ v)`. -/
theorem length_le_length_demazureMul_right (u v : W) :
    cs.length v ≤ cs.length (cs.demazureMul u v) := (bruhatLE_demazureMul_right cs u v).length_le

/-- Length subadditivity of Demazure multiplication: `ℓ(u ⋆ v) ≤ ℓ(u) + ℓ(v)`. -/
theorem length_demazureMul_le_add (u v : W) :
    cs.length (cs.demazureMul u v) ≤ cs.length u + cs.length v := by
  obtain ⟨ω₁, h₁, rfl⟩ := cs.exists_isReduced u; obtain ⟨ω₂, h₂, rfl⟩ := cs.exists_isReduced v
  rw [demazureMul_wordProd_of_isReduced cs h₁ h₂, h₁.eq, h₂.eq, ← List.length_append]
  exact cs.length_demazureProd_le (ω₁ ++ ω₂)

/-- `ℓ(u ⋆ v) = ℓ(u) + ℓ(v)` if and only if `ℓ(u * v) = ℓ(u) + ℓ(v)`. -/
theorem length_demazureMul_eq_add_iff {u v : W} :
    cs.length (cs.demazureMul u v) = cs.length u + cs.length v ↔
      cs.length (u * v) = cs.length u + cs.length v := by
  obtain ⟨ω₁, h₁, rfl⟩ := cs.exists_isReduced u; obtain ⟨ω₂, h₂, rfl⟩ := cs.exists_isReduced v
  rw [demazureMul_wordProd_of_isReduced cs h₁ h₂, h₁.eq, h₂.eq, ← List.length_append,
    cs.length_demazureProd_eq_length_iff, _root_.CoxeterSystem.IsReduced, cs.wordProd_append]

/-- Right absorption characterization: `u ⋆ v = u` iff `cs.support v ⊆ cs.rightDescentSet u`. -/
theorem demazureMul_eq_left_iff {u v : W} :
    cs.demazureMul u v = u ↔ cs.support v ⊆ rightDescentSet cs u := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v; refine ⟨fun huv i hi ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨ω₁, ω₂, rfl⟩ := List.append_of_mem ((cs.mem_support_iff_of_isReduced hω).mp hi)
    have h₁ : cs.IsReduced ω₁ := by simpa [List.take_left] using hω.take ω₁.length
    have h₂ : cs.IsReduced (i :: ω₂) := by simpa [List.drop_left] using hω.drop ω₁.length
    have h₃ : cs.IsReduced ω₂ := by simpa using h₂.drop 1
    have hsplit : cs.wordProd (ω₁ ++ i :: ω₂) =
        cs.demazureMul (cs.demazureMul (cs.wordProd ω₁) (cs.simple i)) (cs.wordProd ω₂) := by
      rw [← cs.demazureProd_eq_wordProd_of_isReduced hω,
        show ω₁ ++ i :: ω₂ = (ω₁ ++ [i]) ++ ω₂ by simp, cs.demazureProd_append,
        cs.demazureProd_append, cs.demazureProd_eq_wordProd_of_isReduced h₁,
        cs.demazureProd_singleton, cs.demazureProd_eq_wordProd_of_isReduced h₃]
    set a := cs.demazureMul u (cs.wordProd ω₁); set b := cs.demazureMul a (cs.simple i)
    have hb : cs.demazureMul b (cs.wordProd ω₂) = u := by
      simpa [a, b, cs.demazureMul_assoc, hsplit] using huv
    have hle₁ := bruhatLE_demazureMul_left cs u (cs.wordProd ω₁)
    have hle₂ := bruhatLE_demazureMul_left cs a (cs.simple i)
    have hle₃ : cs.BruhatLE b u := hb ▸ bruhatLE_demazureMul_left cs b _
    have hua : a = u := (hle₂.trans hle₃).antisymm hle₁
    have hus : cs.demazureMul u (cs.simple i) = u := by
      simpa [b, hua] using hle₃.antisymm (hua ▸ hle₂)
    rw [mem_rightDescentSet cs]; by_contra hni
    rw [cs.demazureMul_simple, cs.demazureRightStep_of_not_isRightDescent hni] at hus
    have hlen := congrArg cs.length hus
    rw [cs.not_isRightDescent_iff.mp hni] at hlen; omega
  · have hword : ∀ τ : List B, (∀ i ∈ τ, i ∈ rightDescentSet cs u) →
        cs.demazureMul u (cs.demazureProd τ) = u := fun τ ↦ by
      induction τ using List.reverseRecOn with
      | nil => intro _; simp
      | append_singleton τ i ih =>
        intro hτ; rw [cs.demazureProd_append, cs.demazureProd_singleton, ← cs.demazureMul_assoc,
          ih (fun j hj ↦ hτ j (by simp [hj])), cs.demazureMul_simple,
          cs.demazureRightStep_of_isRightDescent (hτ i (by simp))]
    rw [← cs.demazureProd_eq_wordProd_of_isReduced hω]
    exact hword ω fun i hi ↦ hsub ((cs.mem_support_iff_of_isReduced hω).mpr hi)

/-- Left absorption characterization: `u ⋆ v = v` iff `cs.support u ⊆ cs.leftDescentSet v`. -/
theorem demazureMul_eq_right_iff {u v : W} :
    cs.demazureMul u v = v ↔ cs.support u ⊆ leftDescentSet cs v := by
  rw [← inv_inj, cs.inv_demazureMul, demazureMul_eq_left_iff cs, cs.support_inv,
    rightDescentSet_inv cs]

/-- Triviality of Demazure products: `u ⋆ v = 1 ↔ u = 1 ∧ v = 1`. -/
@[simp, grind =] theorem demazureMul_eq_one_iff {u v : W} :
    cs.demazureMul u v = 1 ↔ u = 1 ∧ v = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ by rw [hu, hv, cs.one_demazureMul]⟩
  have hu := length_le_length_demazureMul_left cs u v
  have hv := length_le_length_demazureMul_right cs u v
  rw [h, cs.length_one] at hu hv
  exact ⟨cs.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu),
    cs.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv)⟩

/-- `cs.DemazureMonoid` has trivial unit group: `IsUnit x ↔ x = 1`. -/
@[simp, grind =] theorem DemazureMonoid.isUnit_iff_eq_one {cs : CoxeterSystem M W}
    {x : DemazureMonoid cs} : IsUnit x ↔ x = 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ h ▸ isUnit_one⟩
  have h1 : cs.demazureMul u.val.toGroup u.inv.toGroup = 1 :=
    congrArg DemazureMonoid.toGroup u.val_inv
  exact hu ▸ DemazureMonoid.ext ((demazureMul_eq_one_iff cs).mp h1).1

/-- **Right weak order vs. right multiples**: `cs.RightWeakLE x y` holds iff `y = x ⋆ z` for some
`z : W`. -/
theorem rightWeakLE_iff_exists_demazureMul {x y : W} :
    cs.RightWeakLE x y ↔ ∃ z : W, cs.demazureMul x z = y := by
  refine ⟨fun hxy ↦ ⟨x⁻¹ * y, ?_⟩, ?_⟩
  · rw [demazureMul_eq_mul_of_length_add cs, mul_inv_cancel_left]
    rw [mul_inv_cancel_left]; exact (cs.rightWeakLE_iff.mp hxy).symm
  · rintro ⟨z, rfl⟩; obtain ⟨ω, rfl⟩ := exists_demazureProd_eq cs z
    induction ω using List.reverseRecOn with
    | nil => simp [cs.rightWeakLE_refl]
    | append_singleton ω i ih =>
      rw [cs.demazureProd_append, cs.demazureProd_singleton, ← cs.demazureMul_assoc]
      set u := cs.demazureMul x (cs.demazureProd ω); rw [cs.demazureMul_simple]
      by_cases hi : cs.IsRightDescent u i
      · rwa [cs.demazureRightStep_of_isRightDescent hi]
      · rw [cs.demazureRightStep_of_not_isRightDescent hi]
        refine ih.trans (cs.rightWeakLE_iff.mpr ?_)
        rw [inv_mul_cancel_left, cs.length_simple, cs.not_isRightDescent_iff.mp hi]

/-- **Left weak order vs. left multiples**: `cs.LeftWeakLE x y` holds iff `y = z ⋆ x` for some
`z : W`. -/
theorem leftWeakLE_iff_exists_demazureMul {x y : W} :
    cs.LeftWeakLE x y ↔ ∃ z : W, cs.demazureMul z x = y := by
  rw [cs.leftWeakLE_iff_rightWeakLE_inv, rightWeakLE_iff_exists_demazureMul cs]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z⁻¹, inv_inj.mp (by rw [cs.inv_demazureMul, inv_inv, hz])⟩,
    fun ⟨z, hz⟩ ↦ ⟨z⁻¹, by rw [← cs.inv_demazureMul, hz]⟩⟩

/-- **Two-sided Bruhat monotonicity**: if `y = (a ⋆ x) ⋆ b`, then `cs.BruhatLE x y`. -/
theorem bruhatLE_of_demazureMul_twoSided {a x b y : W}
    (h : cs.demazureMul (cs.demazureMul a x) b = y) : cs.BruhatLE x y :=
  h ▸ (bruhatLE_demazureMul_right cs a x).trans (bruhatLE_demazureMul_left cs _ b)

/-- **`J`-triviality of `cs.DemazureMonoid`**: mutual two-sided Demazure divisibility implies
equality. -/
theorem eq_of_demazureMul_twoSided {a b c d x y : W}
    (hxy : cs.demazureMul (cs.demazureMul a x) b = y)
    (hyx : cs.demazureMul (cs.demazureMul c y) d = x) : x = y :=
  (bruhatLE_of_demazureMul_twoSided cs hxy).antisymm (bruhatLE_of_demazureMul_twoSided cs hyx)

/-- `R`-triviality of `W^Dem`: mutual right Demazure divisibility implies equality. -/
theorem eq_of_demazureMul_right {a b x y : W}
    (hxy : cs.demazureMul x a = y) (hyx : cs.demazureMul y b = x) : x = y :=
  eq_of_demazureMul_twoSided cs (a := 1) (b := a) (c := 1) (d := b)
    (by simpa using hxy) (by simpa using hyx)

/-- `L`-triviality of `W^Dem`: mutual left Demazure divisibility implies equality. -/
theorem eq_of_demazureMul_left {a b x y : W}
    (hxy : cs.demazureMul a x = y) (hyx : cs.demazureMul b y = x) : x = y :=
  eq_of_demazureMul_twoSided cs (a := a) (b := 1) (c := b) (d := 1)
    (by simpa using hxy) (by simpa using hyx)

/-- In a finite Coxeter system, `cs.longestElement` is a left zero for Demazure multiplication. -/
@[simp, grind =] theorem longestElement_demazureMul [Finite W] (x : W) :
    cs.demazureMul cs.longestElement x = cs.longestElement :=
  (demazureMul_eq_left_iff cs).mpr fun i _ ↦ cs.isLongest_longestElement.isRightDescent i

/-- In a finite Coxeter system, `cs.longestElement` is a right zero for Demazure multiplication. -/
@[simp, grind =] theorem demazureMul_longestElement [Finite W] (x : W) :
    cs.demazureMul x cs.longestElement = cs.longestElement :=
  (demazureMul_eq_right_iff cs).mpr fun i _ ↦ cs.isLongest_longestElement.isLeftDescent i

private lemma pow_add_eq_of_pow_succ_eq {N : Type*} [Monoid N] {x : N} {k : ℕ}
    (hk : x ^ (k + 1) = x ^ k) (d : ℕ) : x ^ (k + d) = x ^ k := by
  induction d with
  | zero => simp
  | succ d ih => rw [← add_assoc, pow_succ, ih, ← pow_succ, hk]

private lemma bruhatLE_pow_succ_le_pow_add (x : DemazureMonoid cs) (a d : ℕ) :
    cs.BruhatLE (x ^ (a + 1)).toGroup (x ^ (a + 1 + d)).toGroup := by
  induction d with
  | zero => exact cs.bruhatLE_refl _
  | succ d ih =>
    rw [← add_assoc, pow_succ, DemazureMonoid.mul_toGroup]
    exact ih.trans (bruhatLE_demazureMul_left cs _ _)

/-- **Bounded aperiodicity of `cs.DemazureMonoid`**: in a finite Coxeter system, every element `x`
stabilizes by the length of `cs.longestElement`, i.e., `x ^ (ℓ(w₀) + 1) = x ^ ℓ(w₀)`. -/
theorem DemazureMonoid.pow_succ_eq_pow_length_longestElement {cs : CoxeterSystem M W} [Finite W]
    (x : DemazureMonoid cs) :
    x ^ (cs.length cs.longestElement + 1) = x ^ cs.length cs.longestElement := by
  set N := cs.length cs.longestElement
  have hstep : ∀ m : ℕ, cs.RightWeakLE (x ^ m).toGroup (x ^ (m + 1)).toGroup := fun m ↦
    (rightWeakLE_iff_exists_demazureMul cs).mpr ⟨x.toGroup, by rw [pow_succ, mul_toGroup]⟩
  by_contra hne
  have hstrict : ∀ m ≤ N, cs.length (x ^ m).toGroup < cs.length (x ^ (m + 1)).toGroup := by
    intro m hm; refine (hstep m).length_lt_of_ne fun heq ↦ hne ?_
    have hpow : x ^ (m + 1) = x ^ m := DemazureMonoid.ext heq.symm
    have hN : N = m + (N - m) := (Nat.add_sub_of_le hm).symm
    have hN1 : N + 1 = m + (N + 1 - m) := by omega
    rw [hN1, pow_add_eq_of_pow_succ_eq hpow, hN, pow_add_eq_of_pow_succ_eq hpow]
  have hlow : ∀ m ≤ N + 1, m ≤ cs.length (x ^ m).toGroup := fun m hm ↦ by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => have := ih (by omega); have := hstrict m (by omega); omega
  have := cs.length_le_length_longestElement (x ^ (N + 1)).toGroup
  have := hlow (N + 1) le_rfl; omega

/-- **Power-finiteness criterion**: the positive powers `{x ^ (m + 1) | m : ℕ}` in
`cs.DemazureMonoid` form a finite set iff `x ^ (k + 1) = x ^ k` for some `k ≥ 1`. -/
theorem DemazureMonoid.finite_range_pow_succ_iff {cs : CoxeterSystem M W}
    (x : DemazureMonoid cs) :
    (Set.range fun m : ℕ ↦ x ^ (m + 1)).Finite ↔ ∃ k ≥ 1, x ^ (k + 1) = x ^ k := by
  classical
  refine ⟨fun hfin ↦ ?_, fun ⟨k, hk1, hk⟩ ↦ ?_⟩
  · have : Finite (Set.range fun m : ℕ ↦ x ^ (m + 1)) := hfin.to_subtype
    obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun m : ℕ ↦ (⟨x ^ (m + 1), ⟨m, rfl⟩⟩ : Set.range fun m : ℕ ↦ x ^ (m + 1)))
    wlog hab : a < b generalizing a b
    · exact this b a hne.symm heq.symm (Nat.lt_of_le_of_ne (not_lt.mp hab) hne.symm)
    have heq' : x ^ (a + 1) = x ^ (b + 1) := congrArg Subtype.val heq
    refine ⟨a + 1, Nat.succ_pos a, DemazureMonoid.ext ?_⟩
    have hle1 : cs.BruhatLE (x ^ (a + 1)).toGroup (x ^ (a + 2)).toGroup := by
      rw [show a + 2 = (a + 1) + 1 from rfl, pow_succ, mul_toGroup]
      exact bruhatLE_demazureMul_left cs _ _
    have hle2 : cs.BruhatLE (x ^ (a + 2)).toGroup (x ^ (a + 1)).toGroup := by
      have hd : b + 1 = (a + 1 + 1) + (b - 1 - a) := by omega
      have hbr := bruhatLE_pow_succ_le_pow_add cs x (a + 1) (b - 1 - a)
      rwa [← hd, ← heq'] at hbr
    exact hle2.antisymm hle1
  · refine ((Finset.Icc 1 k).image fun m ↦ x ^ m).finite_toSet.subset ?_
    rintro _ ⟨m, rfl⟩; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
    by_cases hle : m + 1 ≤ k
    · exact ⟨m + 1, ⟨by omega, hle⟩, rfl⟩
    · refine ⟨k, ⟨hk1, le_rfl⟩, ?_⟩
      have hd : m + 1 = k + (m + 1 - k) := by omega
      rw [hd, pow_add_eq_of_pow_succ_eq hk]
end DivisibilityAndPowers
end CoxeterSystem

namespace ZeroHeckeMonoid
section ConsequencesAndWitnesses
variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
/-- `ZeroHeckeMonoid M` has trivial unit group: `IsUnit x ↔ x = 1`. -/
@[simp, grind =] theorem isUnit_iff_eq_one {x : ZeroHeckeMonoid M} : IsUnit x ↔ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ isUnit_one⟩
  let cs := M.toCoxeterSystem
  exact (map_eq_one_iff _ (demazureMonoidEquiv cs).injective).mp
    (CoxeterSystem.DemazureMonoid.isUnit_iff_eq_one.mp
      (hx.map (demazureMonoidEquiv cs).toMonoidHom))

/-- **`J`-triviality of `ZeroHeckeMonoid M`**: if `a * x * b = y` and `c * y * d = x`, then
`x = y`. -/
theorem eq_of_mul_twoSided {a b c d x y : ZeroHeckeMonoid M}
    (hxy : a * x * b = y) (hyx : c * y * d = x) : x = y := by
  let cs := M.toCoxeterSystem
  apply (demazureMonoidEquiv cs).injective; apply CoxeterSystem.DemazureMonoid.ext
  exact CoxeterSystem.eq_of_demazureMul_twoSided cs
    (by simpa [map_mul] using congrArg (fun z ↦ (demazureMonoidEquiv cs z).toGroup) hxy)
    (by simpa [map_mul] using congrArg (fun z ↦ (demazureMonoidEquiv cs z).toGroup) hyx)

/-- `R`-triviality of `ZeroHeckeMonoid M`: `x * a = y` and `y * b = x` imply `x = y`. -/
theorem eq_of_mul_right {a b x y : ZeroHeckeMonoid M} (hxy : x * a = y) (hyx : y * b = x) : x = y :=
  eq_of_mul_twoSided (a := 1) (b := a) (c := 1) (d := b) (by simpa using hxy) (by simpa using hyx)

/-- `L`-triviality of `ZeroHeckeMonoid M`: `a * x = y` and `b * y = x` imply `x = y`. -/
theorem eq_of_mul_left {a b x y : ZeroHeckeMonoid M} (hxy : a * x = y) (hyx : b * y = x) : x = y :=
  eq_of_mul_twoSided (a := a) (b := 1) (c := b) (d := 1) (by simpa using hxy) (by simpa using hyx)

/-- In a finite Coxeter system `cs`, `x ^ (ℓ(w₀) + 1) = x ^ ℓ(w₀)` for every `x`. -/
theorem pow_succ_eq_pow_length_longestElement (cs : CoxeterSystem M W) [Finite W]
    (x : ZeroHeckeMonoid M) :
    x ^ (cs.length cs.longestElement + 1) = x ^ cs.length cs.longestElement :=
  (demazureMonoidEquiv cs).injective <| by
    simpa only [map_pow] using
      CoxeterSystem.DemazureMonoid.pow_succ_eq_pow_length_longestElement (demazureMonoidEquiv cs x)

/-- In a finite Coxeter system `cs`, `x ^ cs.length cs.longestElement` is idempotent. -/
theorem isIdempotentElem_pow_length_longestElement (cs : CoxeterSystem M W) [Finite W]
    (x : ZeroHeckeMonoid M) : IsIdempotentElem (x ^ cs.length cs.longestElement) := by
  change x ^ cs.length cs.longestElement * x ^ cs.length cs.longestElement = _; rw [← pow_add]
  exact CoxeterSystem.pow_add_eq_of_pow_succ_eq (pow_succ_eq_pow_length_longestElement cs x) _

/-- General power-finiteness criterion in `ZeroHeckeMonoid M`: `{x ^ (m + 1) | m : ℕ}` is finite
iff `x ^ (k + 1) = x ^ k` for some `k ≥ 1`. -/
theorem finite_range_pow_succ_iff (x : ZeroHeckeMonoid M) :
    (Set.range fun m : ℕ ↦ x ^ (m + 1)).Finite ↔ ∃ k ≥ 1, x ^ (k + 1) = x ^ k := by
  let cs := M.toCoxeterSystem
  have himg : (demazureMonoidEquiv cs) '' (Set.range fun m : ℕ ↦ x ^ (m + 1)) =
      Set.range fun m : ℕ ↦ (demazureMonoidEquiv cs x) ^ (m + 1) := by ext y; simp [map_pow]
  rw [← Set.finite_image_iff (demazureMonoidEquiv cs).injective.injOn, himg,
    CoxeterSystem.DemazureMonoid.finite_range_pow_succ_iff]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [← map_pow, ← map_pow, (demazureMonoidEquiv cs).injective.eq_iff]

/-- `ZeroHeckeMonoid (CoxeterMatrix.A 2)` is nontrivial. -/
scoped instance instNontrivialCoxeterMatrixATwo :
    Nontrivial (ZeroHeckeMonoid (CoxeterMatrix.A 2)) :=
  (demazureMonoidEquiv (TauCeti.permCoxeterSystem 3)).toEquiv.nontrivial

/-- Structural properties of `ZeroHeckeMonoid (CoxeterMatrix.A 2)`: cardinality `6`,
noncommutativity, and uniform power stabilization. -/
theorem coxeterMatrixA_two_structure :
    Nat.card (ZeroHeckeMonoid (CoxeterMatrix.A 2)) = 6 ∧
      gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1 ≠
        gen (CoxeterMatrix.A 2) 1 * gen (CoxeterMatrix.A 2) 0 ∧
      ∀ x : ZeroHeckeMonoid (CoxeterMatrix.A 2), ∃ k ≥ 1, x ^ (k + 1) = x ^ k := by
  let cs := TauCeti.permCoxeterSystem 3
  have hcard : Nat.card (ZeroHeckeMonoid (CoxeterMatrix.A 2)) = 6 := by
    rw [natCard_eq cs, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hnc : gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1 ≠
      gen (CoxeterMatrix.A 2) 1 * gen (CoxeterMatrix.A 2) 0 := by
    intro heq; have h := congrArg (fun z ↦ (demazureMonoidEquiv cs z).toGroup) heq
    simp only [map_mul, demazureMonoidEquiv_gen, CoxeterSystem.DemazureMonoid.mul_toGroup,
      CoxeterSystem.DemazureMonoid.toGroup_ofGroup] at h
    have h01 : ¬ cs.IsLeftDescent (cs.simple 1) 0 := fun hd ↦ by
      have hmem := CoxeterSystem.leftDescentSet_subset_support cs (cs.simple 1) hd
      rw [cs.support_simple, Set.mem_singleton_iff] at hmem; exact absurd hmem (by decide)
    have h10 : ¬ cs.IsLeftDescent (cs.simple 0) 1 := fun hd ↦ by
      have hmem := CoxeterSystem.leftDescentSet_subset_support cs (cs.simple 0) hd
      rw [cs.support_simple, Set.mem_singleton_iff] at hmem; exact absurd hmem (by decide)
    rw [cs.simple_demazureMul, cs.demazureLeftStep_of_not_isLeftDescent h01,
      cs.simple_demazureMul, cs.demazureLeftStep_of_not_isLeftDescent h10,
      TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple] at h
    have hval := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ (σ 0 : ℕ)) h
    simp only [Equiv.Perm.coe_mul, Function.comp_apply,
      TauCeti.BraidGroup.val_transposition_apply] at hval; norm_num at hval
  have : Finite (ZeroHeckeMonoid (CoxeterMatrix.A 2)) := finite_of_finite cs
  exact ⟨hcard, hnc, fun x ↦ (finite_range_pow_succ_iff x).mp (Set.toFinite _)⟩

/-- In `ZeroHeckeMonoid CoxeterMatrix.infiniteDihedral`, the element `x = gen M 0 * gen M 1` has
Demazure length `2 * m` at `x ^ m` and infinite positive-power set. -/
theorem infiniteDihedral_pow_infinite :
    let M := CoxeterMatrix.infiniteDihedral
    let cs := M.toCoxeterSystem
    let x := gen M 0 * gen M 1
    (∀ m : ℕ, cs.length (demazureMonoidEquiv cs (x ^ m)).toGroup = 2 * m) ∧
      (Set.range fun m : ℕ ↦ x ^ (m + 1)).Infinite := by
  intro M cs x
  have hlen : ∀ m : ℕ, cs.length (demazureMonoidEquiv cs (x ^ m)).toGroup = 2 * m := fun m ↦ by
    have hred : cs.IsReduced (alternatingWord (0 : Fin 2) 1 (2 * m)) :=
      cs.isReduced_alternatingWord (.inr CoxeterMatrix.infiniteDihedral_zero_one)
    have hpow : x ^ m = ofCoxeter cs (cs.wordProd (alternatingWord 0 1 (2 * m))) := by
      rw [ofCoxeter_wordProd cs hred, TauCeti.prod_map_alternatingWord]; simp [x]
    rw [hpow, demazureMonoidEquiv_ofCoxeter, CoxeterSystem.DemazureMonoid.toGroup_ofGroup, hred.eq,
      length_alternatingWord]
  refine ⟨hlen, fun hfin ↦ ?_⟩
  obtain ⟨k, _, hk⟩ := (finite_range_pow_succ_iff x).mp hfin
  have hklen := congrArg (fun z ↦ cs.length (demazureMonoidEquiv cs z).toGroup) hk
  rw [hlen (k + 1), hlen k] at hklen; omega
end ConsequencesAndWitnesses
end ZeroHeckeMonoid

end PaperLib
