module

public import PaperLib.Algebra.Band.Rings
public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring

import Mathlib.Algebra.BigOperators.Fin

/-!
# Bands Associated with Commutative Krasner Hyperrings and Non-Hyperring Idylls

This module constructs the canonical band functor `HyperringBand` from commutative Krasner
hyperrings to bands (after Baker--Jin--Lorscheid), proves its full faithfulness, identifies
`HyperringBand (DiscreteHyper R)` with `Band.ofCommRing R`, and constructs a three-element
idyll not arising from any commutative Krasner hyperring.

## Main declarations

- `UnitalKrasnerInclHom`, `KrasnerEquiv.toUnitalInclHom`, `Polygroup.haddList_zero_cons`,
  `AddCanonicalHypergroup.haddLeft_comm`, `AddCanonicalHypergroup.haddList_perm`
- `HyperringBand`, `HyperringBand.evalHyper`, `HyperringBand.instBand`, `HyperringBand.addInv_of`,
  `HyperringBand.eps_eq`, `HyperringBand.isIdyll_iff`, `HyperringBand.instIsIdyll`,
  `HyperringBand.mapHom`, `HyperringBand.mapEquiv`, `HyperringBand.toUnitalInclHom`,
  `HyperringBand.inclHomEquivBandHom`, `HyperringBand.toKrasnerEquiv`,
  `HyperringBand.krasnerEquivEquivBandEquiv`,
  `HyperringBand.nonempty_krasnerEquiv_iff_nonempty_bandEquiv`
- `HyperringBand.discreteEquivCommRing`, `Band.isEmpty_bandEquiv_hyperringBand_of_add_notMem`,
  `Band.isEmpty_bandEquiv_hyperringBand_of_add_notMem'`,
  `Band.pmOneSubband_isEmpty_bandEquiv_hyperringBand`,
  `Band.pmOneSubband_isEmpty_bandEquiv_hyperfieldBand`,
  `Band.isEmpty_signSubbandRat_bandEquiv_hyperringBand`,
  `Band.isEmpty_signSubbandRat_bandEquiv_hyperfieldBand`,
  `Band.exists_idyll_not_bandEquiv_hyperringBand`

## References

* Toshiro Hiranouchi, *Krasner Completions of Filtered Bands*, arXiv:2609.00820 (2026) (source
  licensed under CC BY 4.0).
-/

universe u v w

open scoped Band

public section

/-! ### Section 1: Unital Krasner Inclusion Homomorphisms and `haddList` Invariance -/

section UnitalMorphisms

/-- Bundled unital Krasner inclusion homomorphism: preserves `0`, `1`, and multiplication, and
satisfies `f '' (x + y) ⊆ f x + f y`. -/
@[ext]
structure UnitalKrasnerInclHom (H₁ : Type u) (H₂ : Type v)
    [HyperAdd H₁] [Zero H₁] [One H₁] [Mul H₁] [HyperAdd H₂] [Zero H₂] [One H₂] [Mul H₂]
    extends KrasnerInclHom H₁ H₂ where
  /-- Preservation of the multiplicative identity `1`. -/
  map_one' : toFun 1 = 1

/-- Reinterpret a `UnitalKrasnerInclHom` as a `KrasnerInclHom`. -/
add_decl_doc UnitalKrasnerInclHom.toKrasnerInclHom

namespace UnitalKrasnerInclHom

/-- Identity unital Krasner inclusion homomorphism on `H`. -/
protected def id (H : Type u) [HyperAdd H] [Zero H] [One H] [Mul H] :
    UnitalKrasnerInclHom H H :=
  ⟨KrasnerInclHom.id H, rfl⟩

section Basic
variable {H₁ : Type u} {H₂ : Type v} {H₃ : Type w}
  [HyperAdd H₁] [Zero H₁] [One H₁] [Mul H₁] [HyperAdd H₂] [Zero H₂] [One H₂] [Mul H₂]
  [HyperAdd H₃] [Zero H₃] [One H₃] [Mul H₃]

/-- `FunLike` instance for `UnitalKrasnerInclHom`. -/
instance instFunLike : FunLike (UnitalKrasnerInclHom H₁ H₂) H₁ H₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ => cases g with | mk g _ => congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toKrasnerInclHom (f : UnitalKrasnerInclHom H₁ H₂) :
    ⇑f.toKrasnerInclHom = f := by rfl

theorem coe_toHypergroupInclHom (f : UnitalKrasnerInclHom H₁ H₂) :
    ⇑f.toHypergroupInclHom = f := by rfl

@[simp, grind =] theorem id_apply (x : H₁) : UnitalKrasnerInclHom.id H₁ x = x := by rfl

@[simp, grind =] theorem map_zero (f : UnitalKrasnerInclHom H₁ H₂) : f 0 = 0 := f.map_zero'

@[simp, grind =] theorem map_one (f : UnitalKrasnerInclHom H₁ H₂) : f 1 = 1 := f.map_one'

@[simp, grind =] theorem map_mul (f : UnitalKrasnerInclHom H₁ H₂) (x y : H₁) :
    f (x * y) = f x * f y := f.map_mul' x y

/-- Setwise inclusion compatibility `f '' (x + y) ⊆ f x + f y`. -/
theorem image_hadd_subset (f : UnitalKrasnerInclHom H₁ H₂) (x y : H₁) :
    f '' HyperAdd.hadd x y ⊆ HyperAdd.hadd (f x) (f y) :=
  f.toKrasnerInclHom.image_hadd_subset x y

/-- Elementwise inclusion compatibility `z ∈ x + y → f z ∈ f x + f y`. -/
theorem mem_hadd_map (f : UnitalKrasnerInclHom H₁ H₂) {x y z : H₁}
    (hz : z ∈ HyperAdd.hadd x y) : f z ∈ HyperAdd.hadd (f x) (f y) :=
  f.toKrasnerInclHom.mem_hadd_map hz

/-- Setwise inclusion compatibility `f '' (A + B) ⊆ f '' A + f '' B`. -/
theorem image_haddSet_subset (f : UnitalKrasnerInclHom H₁ H₂) (A B : Set H₁) :
    f '' haddSet A B ⊆ haddSet (f '' A) (f '' B) :=
  f.toHypergroupInclHom.image_haddSet_subset A B

/-- Finite-list hypersum inclusion `f '' haddList l ⊆ haddList (l.map f)`. -/
theorem image_haddList_subset (f : UnitalKrasnerInclHom H₁ H₂) :
    ∀ l : List H₁, f '' haddList l ⊆ haddList (l.map f)
  | [] | [_] => by simp
  | x :: y :: xs => by
      rw [haddList_cons_cons, ← haddSet_singleton_left]
      refine (f.image_haddSet_subset _ _).trans ?_
      rw [Set.image_singleton]
      exact (haddSet_mono Set.Subset.rfl (f.image_haddList_subset (y :: xs))).trans_eq
        (by simp [List.map_cons, haddSet_singleton_left])

/-- Composition of unital Krasner inclusion homomorphisms. -/
protected def comp (g : UnitalKrasnerInclHom H₂ H₃) (f : UnitalKrasnerInclHom H₁ H₂) :
    UnitalKrasnerInclHom H₁ H₃ :=
  ⟨g.toKrasnerInclHom.comp f.toKrasnerInclHom, by change g (f 1) = 1; simp⟩

@[simp, grind =] theorem comp_apply (g : UnitalKrasnerInclHom H₂ H₃)
    (f : UnitalKrasnerInclHom H₁ H₂) (x : H₁) : g.comp f x = g (f x) := by rfl

@[simp] theorem comp_id (f : UnitalKrasnerInclHom H₁ H₂) : f.comp (.id H₁) = f := by ext; rfl

@[simp] theorem id_comp (f : UnitalKrasnerInclHom H₁ H₂) :
    (UnitalKrasnerInclHom.id H₂).comp f = f := by ext; rfl

/-- Associativity of composition of unital Krasner inclusion homomorphisms. -/
theorem comp_assoc {H₄ : Type*} [HyperAdd H₄] [Zero H₄] [One H₄] [Mul H₄]
    (h : UnitalKrasnerInclHom H₃ H₄) (g : UnitalKrasnerInclHom H₂ H₃)
    (f : UnitalKrasnerInclHom H₁ H₂) : (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

end Basic

/-- Every unital Krasner inclusion homomorphism between polygroups preserves negation. -/
@[simp, grind =]
theorem map_neg {H₁ : Type u} {H₂ : Type v} [Polygroup H₁] [One H₁] [Mul H₁]
    [Polygroup H₂] [One H₂] [Mul H₂] (f : UnitalKrasnerInclHom H₁ H₂) (x : H₁) :
    f (-x) = -f x :=
  f.toKrasnerInclHom.map_neg x

end UnitalKrasnerInclHom

/-- View a `KrasnerEquiv` between unital hyperstructures as a `UnitalKrasnerInclHom`. -/
def KrasnerEquiv.toUnitalInclHom {H₁ : Type u} {H₂ : Type v}
    [HyperAdd H₁] [MonoidWithZero H₁] [HyperAdd H₂] [MonoidWithZero H₂]
    (e : KrasnerEquiv H₁ H₂) : UnitalKrasnerInclHom H₁ H₂ :=
  ⟨e.toInclHom, e.map_one⟩

/-- Definitional unfolding of `KrasnerEquiv.toUnitalInclHom`. -/
lemma KrasnerEquiv.toUnitalInclHom_def {H₁ : Type u} {H₂ : Type v}
    [HyperAdd H₁] [MonoidWithZero H₁] [HyperAdd H₂] [MonoidWithZero H₂]
    (e : KrasnerEquiv H₁ H₂) : e.toUnitalInclHom = ⟨e.toInclHom, e.map_one⟩ := by rfl

/-- Evaluation of `KrasnerEquiv.toUnitalInclHom`. -/
@[simp, grind =]
lemma KrasnerEquiv.toUnitalInclHom_apply {H₁ : Type u} {H₂ : Type v}
    [HyperAdd H₁] [MonoidWithZero H₁] [HyperAdd H₂] [MonoidWithZero H₂]
    (e : KrasnerEquiv H₁ H₂) (x : H₁) : e.toUnitalInclHom x = e x := by rfl

end UnitalMorphisms

private lemma polygroup_zero_haddLeft {H : Type u} [Polygroup H] (B : Set H) :
    haddLeft (0 : H) B = B := by ext z; simp

private lemma polygroup_haddList_append {H : Type u} [Polygroup H] (l₁ l₂ : List H) :
    haddList (l₁ ++ l₂) = haddSet (haddList l₁) (haddList l₂) := by
  induction l₁ with
  | nil => simp [polygroup_zero_haddLeft, haddSet_singleton_left]
  | cons _ _ ih =>
      rw [List.cons_append, Polygroup.haddList_cons, Polygroup.haddList_cons, ih,
        ← haddSet_singleton_left, ← haddSet_singleton_left, AddMartyHypergroup.haddSet_assoc]

namespace Polygroup

/-- Prepending `0` leaves finite-list hypersums unchanged in any polygroup. -/
@[simp, grind =]
theorem haddList_zero_cons {H : Type u} [Polygroup H] (l : List H) :
    haddList (0 :: l) = haddList l := by
  rw [Polygroup.haddList_cons, polygroup_zero_haddLeft]

end Polygroup

namespace AddCanonicalHypergroup
variable {H : Type u} [AddCanonicalHypergroup H]

/-- Left element-to-set hyperadditions commute in an `AddCanonicalHypergroup`. -/
private theorem haddLeft_comm (x y : H) (B : Set H) :
    haddLeft x (haddLeft y B) = haddLeft y (haddLeft x B) := by
  rw [← haddSet_singleton_left, ← haddSet_singleton_left, ← AddMartyHypergroup.haddSet_assoc,
    haddSet_comm {x} {y}, AddMartyHypergroup.haddSet_assoc, haddSet_singleton_left,
    haddSet_singleton_left]

/-- Finite-list hypersums `haddList` in an `AddCanonicalHypergroup` are invariant under list
permutations. -/
theorem haddList_perm {l₁ l₂ : List H} (h : l₁.Perm l₂) : haddList l₁ = haddList l₂ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [Polygroup.haddList_cons, Polygroup.haddList_cons, ih]
  | swap _ _ _ =>
      rw [Polygroup.haddList_cons, Polygroup.haddList_cons, Polygroup.haddList_cons,
        Polygroup.haddList_cons, haddLeft_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end AddCanonicalHypergroup

/-! ### Section 2: Bands Associated with Commutative Krasner Hyperrings (`HyperringBand`) -/

/-- Type wrapper equipping a commutative Krasner hyperring `H` with its associated band
structure on `(H, *, 0, 1)`. -/
@[ext]
structure HyperringBand (H : Type u) : Type u where
  /-- Underlying element of `H`. -/
  val : H

namespace HyperringBand

section Basic
variable {H : Type u}

/-- Wrap an element of `H` in `HyperringBand H`. -/
@[expose] def of (x : H) : HyperringBand H := ⟨x⟩

@[simp, grind =] lemma val_of (x : H) : (of x).val = x := rfl

@[simp] lemma of_val (x : HyperringBand H) : of x.val = x := rfl

lemma of_injective : Function.Injective (of (H := H)) := fun _ _ h ↦ congrArg val h

lemma val_injective : Function.Injective (val (H := H)) := fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

@[simp, grind =] lemma of_inj {x y : H} : of x = of y ↔ x = y := of_injective.eq_iff

@[simp, grind =] lemma val_inj {x y : HyperringBand H} : x.val = y.val ↔ x = y :=
  val_injective.eq_iff

instance instSubsingleton [Subsingleton H] : Subsingleton (HyperringBand H) :=
  val_injective.subsingleton

instance instNontrivial [Nontrivial H] : Nontrivial (HyperringBand H) :=
  of_injective.nontrivial

lemma nontrivial_iff : Nontrivial (HyperringBand H) ↔ Nontrivial H :=
  (⟨of, val, fun _ ↦ rfl, fun _ ↦ rfl⟩ : H ≃ HyperringBand H).symm.nontrivial_congr

instance instZero [Zero H] : Zero (HyperringBand H) := ⟨⟨0⟩⟩

instance instOne [One H] : One (HyperringBand H) := ⟨⟨1⟩⟩

instance instMul [Mul H] : Mul (HyperringBand H) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

instance instPowNat [Pow H ℕ] : Pow (HyperringBand H) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩

@[simp, grind =] lemma val_zero [Zero H] : (0 : HyperringBand H).val = 0 := rfl

@[simp, grind =] lemma val_one [One H] : (1 : HyperringBand H).val = 1 := rfl

@[simp, grind =] lemma val_mul [Mul H] (x y : HyperringBand H) :
    (x * y).val = x.val * y.val := rfl

@[simp, grind =] lemma of_zero [Zero H] : of (0 : H) = 0 := rfl

@[simp, grind =] lemma of_one [One H] : of (1 : H) = 1 := rfl

@[simp, grind =] lemma of_mul [Mul H] (x y : H) : of (x * y) = of x * of y := rfl

end Basic

section MonoidWithZero
variable {H : Type u} [CommMonoidWithZero H]

/-- `CommMonoidWithZero` structure on `HyperringBand H` inherited from `H`. -/
instance instCommMonoidWithZero : CommMonoidWithZero (HyperringBand H) :=
  val_injective.commMonoidWithZero val rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Multiplicative equivalence `H ≃* HyperringBand H`. -/
def mulEquiv : H ≃* HyperringBand H := ⟨⟨of, val, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma mulEquiv_apply (x : H) : mulEquiv x = of x := by rfl

@[simp, grind =] lemma mulEquiv_symm_apply (x : HyperringBand H) :
    mulEquiv.symm x = x.val := by rfl

/-- Canonical multiplicative isomorphism `Hˣ ≃* (HyperringBand H)ˣ` on unit groups. -/
def unitsEquiv : Hˣ ≃* (HyperringBand H)ˣ := Units.mapEquiv mulEquiv

@[simp, grind =] lemma val_unitsEquiv_apply (u : Hˣ) :
    ((unitsEquiv u : (HyperringBand H)ˣ) : HyperringBand H) = of (u : H) := by rfl

@[simp, grind =] lemma val_unitsEquiv_symm_apply (u : (HyperringBand H)ˣ) :
    ((unitsEquiv.symm u : Hˣ) : H) = (u : HyperringBand H).val := by rfl

end MonoidWithZero

section EvalHyper
variable {H : Type u} [CommKrasnerHyperring H]

private lemma haddMultiset_add (m₁ m₂ : Multiset H) :
    ((m₁ + m₂).liftOn haddList fun _ _ h ↦ AddCanonicalHypergroup.haddList_perm h) =
      haddSet (m₁.liftOn haddList fun _ _ h ↦ AddCanonicalHypergroup.haddList_perm h)
        (m₂.liftOn haddList fun _ _ h ↦ AddCanonicalHypergroup.haddList_perm h) :=
  Quotient.inductionOn₂ m₁ m₂ fun l₁ l₂ ↦ polygroup_haddList_append l₁ l₂

/-- Hypersum evaluation `PointedFormalSum (HyperringBand H) → Set H` defined by lifting
`haddList` along permutation-invariant multisets of nonzero summands. -/
def evalHyper (s : PointedFormalSum (HyperringBand H)) : Set H :=
  (s.toMultiset.map val).liftOn haddList fun _ _ h ↦ AddCanonicalHypergroup.haddList_perm h

lemma evalHyper_def (s : PointedFormalSum (HyperringBand H)) :
    evalHyper s = ((s.toMultiset.map val).liftOn haddList
      fun _ _ h ↦ AddCanonicalHypergroup.haddList_perm h) := by rfl

@[simp, grind =]
lemma evalHyper_zero : evalHyper (0 : PointedFormalSum (HyperringBand H)) = {0} := by
  rw [evalHyper_def, PointedFormalSum.toMultiset_zero, Multiset.map_zero]; rfl

@[simp, grind =]
lemma evalHyper_of (x : H) : evalHyper (PointedFormalSum.of (of x)) = {x} := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hof : of x ≠ 0 := fun h ↦ hx (congrArg val h)
    rw [evalHyper_def, PointedFormalSum.toMultiset_of_of_ne_zero hof]; rfl

lemma evalHyper_of_val (y : HyperringBand H) : evalHyper (PointedFormalSum.of y) = {y.val} :=
  evalHyper_of y.val

/-- Hypersum evaluation turns formal addition into setwise hyperaddition `haddSet`. -/
theorem evalHyper_add (s t : PointedFormalSum (HyperringBand H)) :
    evalHyper (s + t) = haddSet (evalHyper s) (evalHyper t) := by
  rw [evalHyper_def, PointedFormalSum.toMultiset_add, Multiset.map_add, haddMultiset_add]; rfl

/-- Hypersum evaluation on a formal list sum agrees with `haddList` (including zero entries). -/
theorem evalHyper_list_sum (l : List H) :
    evalHyper ((l.map (PointedFormalSum.of ∘ of)).sum) = haddList l := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
      rw [List.map_cons, List.sum_cons, Function.comp_apply, evalHyper_add, evalHyper_of, ih,
        haddSet_singleton_left, ← Polygroup.haddList_cons]

/-- Hypersum evaluation on a `Fin r`-indexed formal sum agrees with `haddList (List.ofFn a)`. -/
@[simp]
theorem evalHyper_fin_sum {r : ℕ} (a : Fin r → H) :
    evalHyper (∑ i, PointedFormalSum.of (of (a i))) = haddList (List.ofFn a) := by
  have h : (∑ i, PointedFormalSum.of (of (a i))) =
      ((List.ofFn a).map (PointedFormalSum.of ∘ of)).sum := by
    rw [Fin.sum_univ_def, List.ofFn_eq_map, List.map_map]; rfl
  rw [h, evalHyper_list_sum]

/-- Band structure on `HyperringBand H` for `[CommKrasnerHyperring H]`, with null set
characterized by `0 ∈ haddList`. -/
noncomputable instance instBand : Band (HyperringBand H) where
  toCommMonoidWithZero := instCommMonoidWithZero
  nullSet := {m : Multiset (HyperringBand H) |
    (0 : H) ∈ (m.map val).liftOn haddList fun _ _ h ↦ AddCanonicalHypergroup.haddList_perm h}
  zero_mem_nullSet := by change (0 : H) ∈ haddList ([] : List H); simp
  zero_cons_mem_nullSet m := Quotient.inductionOn m fun l ↦ by
    change (0 : H) ∈ haddList (0 :: l.map val) ↔ (0 : H) ∈ haddList (l.map val)
    rw [Polygroup.haddList_zero_cons]
  add_mem_nullSet m₁ m₂ hm₁ hm₂ := Quotient.inductionOn₂ m₁ m₂ (fun l₁ l₂ h₁ h₂ ↦ by
    change (0 : H) ∈ haddList ((l₁ ++ l₂).map val)
    rw [List.map_append, polygroup_haddList_append]
    exact mem_haddSet_iff.mpr ⟨0, h₁, 0, h₂, by simp⟩) hm₁ hm₂
  mul_mem_nullSet a m hm := Quotient.inductionOn m (fun l hl ↦ by
    change (0 : H) ∈ haddList ((l.map (a * ·)).map val)
    have hmap : (l.map (a * ·)).map val = (l.map val).map (a.val * ·) := by
      rw [List.map_map, List.map_map]; rfl
    rw [hmap, ← NonUnitalKrasnerHyperring.image_mul_left_haddList]
    exact ⟨0, hl, mul_zero a.val⟩) hm
  existsUnique_add_mem_nullSet a := by
    refine ⟨of (-a.val), ?_, fun b hb ↦ ?_⟩
    · change (0 : H) ∈ haddList [a.val, -a.val]
      rw [haddList_cons_cons, haddList_singleton, haddLeft_singleton]
      exact Polygroup.zero_mem_hadd_neg a.val
    · change (0 : H) ∈ haddList [a.val, b.val] at hb
      rw [haddList_cons_cons, haddList_singleton, haddLeft_singleton,
        Polygroup.zero_mem_hadd_iff] at hb
      exact HyperringBand.ext hb

/-- Membership characterization for `Band.nullSet` in `HyperringBand H`. -/
theorem mem_nullSet_iff {m : Multiset (HyperringBand H)} :
    m ∈ Band.nullSet ↔
      (0 : H) ∈ (m.map val).liftOn haddList fun _ _ h ↦ AddCanonicalHypergroup.haddList_perm h :=
  Iff.rfl

/-- Membership characterization for `Band.nullIdeal` in `HyperringBand H`. -/
@[grind =]
theorem mem_nullIdeal_iff {s : PointedFormalSum (HyperringBand H)} :
    s ∈ Band.nullIdeal (HyperringBand H) ↔ (0 : H) ∈ evalHyper s := by
  rw [Band.mem_nullIdeal_iff, mem_nullSet_iff, evalHyper_def]

/-- List-sum nullity characterization in `HyperringBand H`. -/
theorem list_sum_of_mem_nullIdeal_iff (l : List H) :
    (l.map (PointedFormalSum.of ∘ of)).sum ∈ Band.nullIdeal (HyperringBand H) ↔
      (0 : H) ∈ haddList l := by
  rw [mem_nullIdeal_iff, evalHyper_list_sum]

/-- `Fin r`-indexed formal sum nullity characterization in `HyperringBand H`. -/
theorem fin_sum_of_mem_nullIdeal_iff {r : ℕ} (a : Fin r → H) :
    (∑ i, PointedFormalSum.of (of (a i))) ∈ Band.nullIdeal (HyperringBand H) ↔
      (0 : H) ∈ haddList (List.ofFn a) := by
  rw [mem_nullIdeal_iff, evalHyper_fin_sum]

/-- `Fin r`-indexed null family characterization in `HyperringBand H`. -/
theorem fin_isNullFamily_iff {r : ℕ} (a : Fin r → H) :
    Band.IsNullFamily (Finset.univ : Finset (Fin r)) (fun i ↦ of (a i)) ↔
      (0 : H) ∈ haddList (List.ofFn a) := by
  rw [← Band.sum_of_mem_nullIdeal_iff, fin_sum_of_mem_nullIdeal_iff]

/-- Additive inversion in `HyperringBand H` coincides with negation in `H`:
`Band.addInv (of x) = of (-x)`. -/
@[simp, grind =]
theorem addInv_of (x : H) : Band.addInv (of x) = of (-x) := by
  refine (Band.addInv_unique ?_).symm
  rw [mem_nullSet_iff]
  change (0 : H) ∈ haddList [x, -x]
  rw [haddList_cons_cons, haddList_singleton, haddLeft_singleton]
  exact Polygroup.zero_mem_hadd_neg x

/-- Fundamental involution in `HyperringBand H`: `Band.eps (HyperringBand H) = of (-1)`. -/
@[simp]
theorem eps_eq : Band.eps (HyperringBand H) = of (-1) := by
  have h := (Band.addInv_eq_eps_mul (1 : HyperringBand H)).symm
  rwa [mul_one, ← of_one, addInv_of] at h

/-- The band `HyperringBand H` of a commutative Krasner hyperring `H` is an idyll iff `H` is
nontrivial and every nonzero element of `H` is a unit. -/
theorem isIdyll_iff :
    Band.IsIdyll (HyperringBand H) ↔ Nontrivial H ∧ ∀ x : H, x ≠ 0 → IsUnit x := by
  rw [Band.isIdyll_iff, nontrivial_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h x hx ↦ by
      simpa using (h (of x) fun e ↦ hx (congrArg val e)).map mulEquiv.symm.toMonoidHom,
     fun h x hx ↦ by
      simpa using (h x.val fun e ↦ hx (HyperringBand.ext e)).map mulEquiv.toMonoidHom⟩

end EvalHyper

section KrasnerHyperfield
variable {K : Type u} [KrasnerHyperfield K]

/-- Every Krasner hyperfield `K` induces a `Band.IsIdyll` structure on `HyperringBand K`. -/
instance instIsIdyll : Band.IsIdyll (HyperringBand K) :=
  isIdyll_iff.mpr ⟨inferInstance, fun _ hx ↦ Ne.isUnit hx⟩

end KrasnerHyperfield

/-! #### Functoriality and Full Faithfulness of `HyperringBand` -/

section Functoriality
variable {H₁ : Type u} {H₂ : Type v} {H₃ : Type w}
  [CommKrasnerHyperring H₁] [CommKrasnerHyperring H₂] [CommKrasnerHyperring H₃]

/-- Functorial band morphism `HyperringBand H₁ →ᵇ HyperringBand H₂` induced by
`f : UnitalKrasnerInclHom H₁ H₂`. -/
def mapHom (f : UnitalKrasnerInclHom H₁ H₂) : HyperringBand H₁ →ᵇ HyperringBand H₂ where
  toFun x := of (f x.val)
  map_zero' := HyperringBand.ext f.map_zero
  map_one' := HyperringBand.ext f.map_one
  map_mul' x y := HyperringBand.ext (f.map_mul x.val y.val)
  map_nullSet' m hm := Quotient.inductionOn m (fun l hl ↦ by
    change (0 : H₁) ∈ haddList (l.map val) at hl
    change (0 : H₂) ∈ haddList ((l.map fun x ↦ of (f x.val)).map val)
    have hmap : (l.map fun x ↦ of (f x.val)).map val = (l.map val).map f := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact f.image_haddList_subset (l.map val) ⟨0, hl, f.map_zero⟩) hm

lemma mapHom_def (f : UnitalKrasnerInclHom H₁ H₂) :
    (mapHom f : HyperringBand H₁ → HyperringBand H₂) = fun x ↦ of (f x.val) := by rfl

@[simp, grind =] lemma val_mapHom_apply (f : UnitalKrasnerInclHom H₁ H₂)
    (x : HyperringBand H₁) : (mapHom f x).val = f x.val := by rfl

@[simp, grind =] lemma mapHom_of (f : UnitalKrasnerInclHom H₁ H₂) (x : H₁) :
    mapHom f (of x) = of (f x) := by rfl

@[simp] lemma mapHom_id :
    mapHom (UnitalKrasnerInclHom.id H₁) = BandHom.id (HyperringBand H₁) := by ext; rfl

lemma mapHom_comp (g : UnitalKrasnerInclHom H₂ H₃) (f : UnitalKrasnerInclHom H₁ H₂) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by ext; rfl

/-- Functorial band isomorphism `HyperringBand H₁ ≃ᵇ HyperringBand H₂` induced by
`e : KrasnerEquiv H₁ H₂`. -/
noncomputable def mapEquiv (e : KrasnerEquiv H₁ H₂) : HyperringBand H₁ ≃ᵇ HyperringBand H₂ :=
  BandEquiv.ofBandHom (mapHom e.toUnitalInclHom) (mapHom e.symm.toUnitalInclHom)
    (by ext x; exact e.symm_apply_apply x.val)
    (by ext y; exact e.apply_symm_apply y.val)

lemma mapEquiv_def (e : KrasnerEquiv H₁ H₂) :
    (mapEquiv e : HyperringBand H₁ → HyperringBand H₂) = fun x ↦ of (e x.val) := by rfl

@[simp, grind =] lemma val_mapEquiv_apply (e : KrasnerEquiv H₁ H₂) (x : HyperringBand H₁) :
    (mapEquiv e x).val = e x.val := by rfl

@[simp, grind =] lemma mapEquiv_of (e : KrasnerEquiv H₁ H₂) (x : H₁) :
    mapEquiv e (of x) = of (e x) := by rfl

@[simp] lemma toBandHom_mapEquiv (e : KrasnerEquiv H₁ H₂) :
    (mapEquiv e).toBandHom = mapHom e.toUnitalInclHom := by ext; rfl

@[simp] lemma mapEquiv_refl :
    mapEquiv (KrasnerEquiv.refl H₁) = BandEquiv.refl (HyperringBand H₁) := by ext; rfl

@[simp] lemma mapEquiv_symm (e : KrasnerEquiv H₁ H₂) :
    (mapEquiv e).symm = mapEquiv e.symm := by ext; rfl

lemma mapEquiv_trans (e₁ : KrasnerEquiv H₁ H₂) (e₂ : KrasnerEquiv H₂ H₃) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by ext; rfl

/-- Extract the underlying unital Krasner inclusion homomorphism `UnitalKrasnerInclHom H₁ H₂`
from `g : HyperringBand H₁ →ᵇ HyperringBand H₂`, via polygroup reversibility on
`0 ∈ (x + y) + (-z)` and `BandHom.map_addInv`. -/
noncomputable def toUnitalInclHom (g : HyperringBand H₁ →ᵇ HyperringBand H₂) :
    UnitalKrasnerInclHom H₁ H₂ where
  toFun x := (g (of x)).val
  map_zero' := by rw [of_zero, map_zero, val_zero]
  map_one' := by rw [of_one, map_one, val_one]
  map_mul' x y := by rw [of_mul, map_mul, val_mul]
  image_hadd_subset' x y := by
    rintro _ ⟨z, hz, rfl⟩
    have hnull : PointedFormalSum.of (of x) + PointedFormalSum.of (of y) +
        PointedFormalSum.of (of (-z)) ∈ Band.nullIdeal (HyperringBand H₁) := by
      rw [mem_nullIdeal_iff, evalHyper_add, evalHyper_add, evalHyper_of, evalHyper_of,
        evalHyper_of, haddSet_singleton_singleton, haddSet_singleton_right]
      exact mem_haddRight_iff.mpr ⟨z, hz, Polygroup.zero_mem_hadd_neg z⟩
    have hmap := g.map_null hnull
    have hneg : g (of (-z)) = of (-(g (of z)).val) := calc
      g (of (-z)) = g (Band.addInv (of z)) := by rw [addInv_of]
      _ = Band.addInv (g (of z)) := g.map_addInv (of z)
      _ = Band.addInv (of (g (of z)).val) := congrArg Band.addInv (of_val (g (of z))).symm
      _ = of (-(g (of z)).val) := addInv_of _
    rw [map_add, map_add, PointedFormalSum.map_of, PointedFormalSum.map_of,
      PointedFormalSum.map_of, BandHom.coe_toMonoidWithZeroHom, hneg, mem_nullIdeal_iff,
      evalHyper_add, evalHyper_add, evalHyper_of_val, evalHyper_of_val, evalHyper_of,
      haddSet_singleton_singleton, haddSet_singleton_right] at hmap
    rcases mem_haddRight_iff.mp hmap with ⟨w, hw, hw0⟩
    have hzw : (g (of z)).val = w := neg_injective (Polygroup.zero_mem_hadd_iff.mp hw0)
    change (g (of z)).val ∈ _
    exact hzw ▸ hw

lemma toUnitalInclHom_def (g : HyperringBand H₁ →ᵇ HyperringBand H₂) :
    (toUnitalInclHom g : H₁ → H₂) = fun x ↦ (g (of x)).val := by rfl

@[simp, grind =] lemma toUnitalInclHom_apply (g : HyperringBand H₁ →ᵇ HyperringBand H₂) (x : H₁) :
    toUnitalInclHom g x = (g (of x)).val := by rfl

@[simp] lemma toUnitalInclHom_mapHom (f : UnitalKrasnerInclHom H₁ H₂) :
    toUnitalInclHom (mapHom f) = f := by ext; rfl

@[simp] lemma mapHom_toUnitalInclHom (g : HyperringBand H₁ →ᵇ HyperringBand H₂) :
    mapHom (toUnitalInclHom g) = g := by ext; rfl

@[simp] lemma toUnitalInclHom_id :
    toUnitalInclHom (BandHom.id (HyperringBand H₁)) = UnitalKrasnerInclHom.id H₁ := by ext; rfl

lemma toUnitalInclHom_comp (h : HyperringBand H₂ →ᵇ HyperringBand H₃)
    (g : HyperringBand H₁ →ᵇ HyperringBand H₂) :
    toUnitalInclHom (h.comp g) = (toUnitalInclHom h).comp (toUnitalInclHom g) := by ext; rfl

/-- Full faithfulness of `H ↦ HyperringBand H`:
`UnitalKrasnerInclHom H₁ H₂ ≃ (HyperringBand H₁ →ᵇ HyperringBand H₂)`. -/
noncomputable def inclHomEquivBandHom :
    UnitalKrasnerInclHom H₁ H₂ ≃ (HyperringBand H₁ →ᵇ HyperringBand H₂) :=
  ⟨mapHom, toUnitalInclHom, toUnitalInclHom_mapHom, mapHom_toUnitalInclHom⟩

@[simp, grind =] lemma inclHomEquivBandHom_apply (f : UnitalKrasnerInclHom H₁ H₂) :
    inclHomEquivBandHom f = mapHom f := by rfl

@[simp, grind =] lemma inclHomEquivBandHom_symm_apply (g : HyperringBand H₁ →ᵇ HyperringBand H₂) :
    inclHomEquivBandHom.symm g = toUnitalInclHom g := by rfl

/-- Extract the underlying `KrasnerEquiv H₁ H₂` from `e : HyperringBand H₁ ≃ᵇ HyperringBand H₂`. -/
noncomputable def toKrasnerEquiv (e : HyperringBand H₁ ≃ᵇ HyperringBand H₂) :
    KrasnerEquiv H₁ H₂ :=
  let f := toUnitalInclHom e.toBandHom
  let g := toUnitalInclHom e.symm.toBandHom
  { toFun := f
    invFun := g
    left_inv := fun x ↦ congrArg val (e.symm_apply_apply (of x))
    right_inv := fun y ↦ congrArg val (e.apply_symm_apply (of y))
    map_zero' := f.map_zero
    map_mul' := f.map_mul
    image_hadd' := fun x y ↦ Set.Subset.antisymm (f.image_hadd_subset x y) fun w hw ↦ by
      have hgw := g.mem_hadd_map hw
      have hgx : g (f x) = x := congrArg val (e.symm_apply_apply (of x))
      have hgy : g (f y) = y := congrArg val (e.symm_apply_apply (of y))
      rw [hgx, hgy] at hgw
      exact ⟨g w, hgw, congrArg val (e.apply_symm_apply (of w))⟩ }

@[simp, grind =] lemma toKrasnerEquiv_apply (e : HyperringBand H₁ ≃ᵇ HyperringBand H₂) (x : H₁) :
    toKrasnerEquiv e x = (e (of x)).val := by rfl

@[simp, grind =] lemma toKrasnerEquiv_symm_apply (e : HyperringBand H₁ ≃ᵇ HyperringBand H₂)
    (y : H₂) : (toKrasnerEquiv e).symm y = (e.symm (of y)).val := by rfl

/-- Bijection `KrasnerEquiv H₁ H₂ ≃ (HyperringBand H₁ ≃ᵇ HyperringBand H₂)`. -/
noncomputable def krasnerEquivEquivBandEquiv :
    KrasnerEquiv H₁ H₂ ≃ (HyperringBand H₁ ≃ᵇ HyperringBand H₂) :=
  ⟨mapEquiv, toKrasnerEquiv, fun _ ↦ DFunLike.coe_injective rfl, fun _ ↦ by ext; rfl⟩

@[simp, grind =] lemma krasnerEquivEquivBandEquiv_apply (e : KrasnerEquiv H₁ H₂) :
    krasnerEquivEquivBandEquiv e = mapEquiv e := by rfl

@[simp, grind =] lemma krasnerEquivEquivBandEquiv_symm_apply
    (e : HyperringBand H₁ ≃ᵇ HyperringBand H₂) :
    krasnerEquivEquivBandEquiv.symm e = toKrasnerEquiv e := by rfl

/-- Two commutative Krasner hyperrings are isomorphic iff their associated bands are. -/
theorem nonempty_krasnerEquiv_iff_nonempty_bandEquiv :
    Nonempty (KrasnerEquiv H₁ H₂) ↔ Nonempty (HyperringBand H₁ ≃ᵇ HyperringBand H₂) :=
  krasnerEquivEquivBandEquiv.nonempty_congr

end Functoriality

/-! ### Section 3: Bridge Between `HyperringBand (DiscreteHyper R)` and `Band.ofCommRing` -/

section DiscreteBridge
variable {R : Type u} [CommRing R]

/-- Canonical band isomorphism `HyperringBand (DiscreteHyper R) ≃ᵇ R` against `Band.ofCommRing`. -/
noncomputable def discreteEquivCommRing : HyperringBand (DiscreteHyper R) ≃ᵇ R :=
  let eMul : HyperringBand (DiscreteHyper R) ≃* R :=
    { toFun := fun x ↦ x.val.val, invFun := fun r ↦ of ⟨r⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  BandEquiv.ofNullSet eMul fun m ↦ Quotient.inductionOn m fun l ↦ by
    change (l.map fun x ↦ x.val.val).sum = 0 ↔ (0 : DiscreteHyper R) ∈ haddList (l.map val)
    have hmap : l.map val = (l.map fun x ↦ x.val.val).map DiscreteHyper.mk := by
      rw [List.map_map]; rfl
    rw [hmap, DiscreteHyper.haddList_eq, Set.mem_singleton_iff, ← DiscreteHyper.mk_zero,
      DiscreteHyper.ext_iff]
    exact eq_comm

@[simp, grind =] lemma discreteEquivCommRing_apply (x : HyperringBand (DiscreteHyper R)) :
    discreteEquivCommRing x = x.val.val := by rfl

lemma discreteEquivCommRing_of (r : R) : discreteEquivCommRing (of ⟨r⟩) = r := by rfl

@[simp, grind =] lemma discreteEquivCommRing_symm_apply (r : R) :
    discreteEquivCommRing.symm r = of ⟨r⟩ := by rfl

lemma val_discreteEquivCommRing_symm_apply (r : R) :
    (discreteEquivCommRing.symm r).val = ⟨r⟩ := by rfl

end DiscreteBridge

end HyperringBand

/-! #### Non-Hyperring Obstruction Criterion and Three-Element Sign Idyll Witness -/

namespace Band

section Obstruction
variable {R : Type u} [CommRing R]

/-- General additive-closure obstruction: if a subband `S : Subband R` contains two elements
`a, b : S` whose ring sum `(a : R) + (b : R)` does not belong to `S`, then `S` is not isomorphic
as a band to `HyperringBand H` for any commutative Krasner hyperring `H` in any universe. -/
theorem isEmpty_bandEquiv_hyperringBand_of_add_notMem (S : Subband R) {a b : S}
    (hab : ∀ c : S, (c : R) ≠ (a : R) + (b : R)) (H : Type w) [CommKrasnerHyperring H] :
    IsEmpty (S ≃ᵇ HyperringBand H) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty (e a).val (e b).val
  let c : S := e.symm (HyperringBand.of z)
  have hec : e c = HyperringBand.of z := e.apply_symm_apply _
  have hnullH : PointedFormalSum.map e.toBandHom.toMonoidWithZeroHom
      (PointedFormalSum.of a + PointedFormalSum.of b + PointedFormalSum.of (Band.addInv c)) ∈
        Band.nullIdeal (HyperringBand H) := by
    rw [map_add, map_add, PointedFormalSum.map_of, PointedFormalSum.map_of,
      PointedFormalSum.map_of, BandHom.coe_toMonoidWithZeroHom, BandEquiv.coe_toBandHom,
      e.map_addInv, hec, HyperringBand.addInv_of, HyperringBand.mem_nullIdeal_iff,
      HyperringBand.evalHyper_add, HyperringBand.evalHyper_add, HyperringBand.evalHyper_of_val,
      HyperringBand.evalHyper_of_val, HyperringBand.evalHyper_of, haddSet_singleton_singleton,
      haddSet_singleton_right]
    exact mem_haddRight_iff.mpr ⟨z, hz, Polygroup.zero_mem_hadd_neg z⟩
  have hnullR := (Subband.mem_nullIdeal_iff S).mp (e.map_null_iff.mp hnullH)
  rw [map_add, map_add, PointedFormalSum.map_of, PointedFormalSum.map_of,
    PointedFormalSum.map_of, SubmonoidWithZero.subtype_apply, SubmonoidWithZero.subtype_apply,
    SubmonoidWithZero.subtype_apply, Subband.coe_addInv, Band.addInv_ofCommRing,
    Band.mem_nullIdeal_ofCommRing_iff, map_add, map_add, Band.evalSum_of, Band.evalSum_of,
    Band.evalSum_of] at hnullR
  exact hab c (eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])).symm

/-- Variant of `Band.isEmpty_bandEquiv_hyperringBand_of_add_notMem` phrased via non-membership
`(a : R) + (b : R) ∉ S`. -/
theorem isEmpty_bandEquiv_hyperringBand_of_add_notMem' (S : Subband R) {a b : S}
    (hab : (a : R) + (b : R) ∉ S) (H : Type w) [CommKrasnerHyperring H] :
    IsEmpty (S ≃ᵇ HyperringBand H) :=
  isEmpty_bandEquiv_hyperringBand_of_add_notMem S (fun c hc ↦ hab (hc ▸ c.property)) H

/-- Over any commutative ring `R` in which `(2 : R) ≠ 0` and `(3 : R) ≠ 0`, the three-element
idyll `Band.pmOneSubband R = {0, 1, -1}` is not isomorphic as a band to `HyperringBand H` for any
commutative Krasner hyperring `H` (and hence not for any Krasner hyperfield `H`). -/
theorem pmOneSubband_isEmpty_bandEquiv_hyperringBand (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    (H : Type w) [CommKrasnerHyperring H] :
    IsEmpty (pmOneSubband R ≃ᵇ HyperringBand H) := by
  refine isEmpty_bandEquiv_hyperringBand_of_add_notMem (pmOneSubband R)
    (a := 1) (b := 1) (fun c hc ↦ ?_) H
  have hc' : (c : R) = 2 := hc.trans one_add_one_eq_two
  rcases coe_eq_zero_or_one_or_neg_one_of_pmOneSubband c with h | h | h
  · exact h2 (hc'.symm.trans h)
  · have h12 : (1 : R) = 2 := h.symm.trans hc'
    have h10 : (1 : R) = 0 := by
      have hsub := congrArg (· - (1 : R)) h12
      rwa [sub_self, ← one_add_one_eq_two, add_sub_cancel_right, eq_comm] at hsub
    exact h2 (by rw [← one_add_one_eq_two, h10, add_zero])
  · exact h3 (by rw [← two_add_one_eq_three, ← hc', h, neg_add_cancel])

/-- Specialization of `Band.pmOneSubband_isEmpty_bandEquiv_hyperringBand` to Krasner hyperfields.
-/
theorem pmOneSubband_isEmpty_bandEquiv_hyperfieldBand (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    (K : Type w) [KrasnerHyperfield K] : IsEmpty (pmOneSubband R ≃ᵇ HyperringBand K) :=
  pmOneSubband_isEmpty_bandEquiv_hyperringBand h2 h3 K

end Obstruction

/-- `Band.signSubbandRat` is not band-isomorphic to `HyperringBand H` for any
`CommKrasnerHyperring H`. -/
theorem isEmpty_signSubbandRat_bandEquiv_hyperringBand (H : Type u) [CommKrasnerHyperring H] :
    IsEmpty (signSubbandRat ≃ᵇ HyperringBand H) :=
  pmOneSubband_isEmpty_bandEquiv_hyperringBand
    (by decide : (2 : ℚ) ≠ 0) (by decide : (3 : ℚ) ≠ 0) H

/-- `Band.signSubbandRat` is not band-isomorphic to `HyperringBand K` for any
`KrasnerHyperfield K`. -/
theorem isEmpty_signSubbandRat_bandEquiv_hyperfieldBand (K : Type u) [KrasnerHyperfield K] :
    IsEmpty (signSubbandRat ≃ᵇ HyperringBand K) :=
  isEmpty_signSubbandRat_bandEquiv_hyperringBand K

/-- Concrete separation witness: a nontrivial three-element idyll (`Band.IsIdyll`) in `Type` not
isomorphic in the category of bands to `HyperringBand H` for any commutative Krasner hyperring `H`
in `Type u`. -/
theorem exists_idyll_not_bandEquiv_hyperringBand :
    ∃ (B : Type) (_ : Band B), Band.IsIdyll B ∧ Nonempty (Fin 3 ≃ B) ∧
      ∀ (H : Type u) [CommKrasnerHyperring H], IsEmpty (B ≃ᵇ HyperringBand H) :=
  ⟨signSubbandRat, inferInstance, inferInstance, ⟨signSubbandRatEquivFinThree⟩,
    fun H _ ↦ isEmpty_signSubbandRat_bandEquiv_hyperringBand H⟩

end Band

end
